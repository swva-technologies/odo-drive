// SPDX-License-Identifier: MIT
//! Runs the whole driver of an SMMU with one that lies, is slow, stalls and keeps what it read for as long as it may, and with devices behind it that
//! try every address.
//!
//! The stand-in finds its tables as an SMMU does, by its own code: it knows the registers and the memory that they share, and nothing of
//! the driver. For each word it may take what is there, what was there when it last forgot everything, or what the processor wrote and did not
//! make visible yet. So whatever a real one could hold is tried in time. The caller here keeps its own account of what is lent to whom.

use core::cell::RefCell;

use odo_drive_core::{Buffer, Fault, Lines, Machine};
use odo_drive_smmu::{
    rings_length, shut, Driver, Event, Job, Memory, Refusal, Refused, Settings, Submitted, Ticket,
};

use crate::dice::Dice;
use crate::vectors::{ensure, Failure};

/// A page.
const PAGE: u64 = 4096;
/// The words of the memory for rings: a table for 256 streams, three devices with a first table of two pages, and the orders.
const WORDS: usize = (4 + 3 * 10 + 1) * 1024;
/// The most devices.
const DEVICES: usize = 3;
/// How many lives there are, and how many turns each has.
const LIVES: u64 = 40;
const TURNS: usize = 1500;

/// Registers.
const CONTROL: u32 = 0x20;
const CONTROL_DONE: u32 = 0x24;
const BYPASS: u32 = 0x44;
const INTERRUPTS: u32 = 0x50;
const INTERRUPTS_DONE: u32 = 0x54;
const STREAMS: u32 = 0x80;
const STREAMS_SIZE: u32 = 0x88;
const ORDERS: u32 = 0x90;
const ORDERS_END: u32 = 0x98;
const ORDERS_DONE: u32 = 0x9c;

/// How the SMMU behaves.
#[derive(Clone, Copy, Debug, Default)]
struct Manners {
    /// Once in so many reads, a register says anything. 0 stands for never.
    lies: u64,
    /// Once in so many turns, it gets something done.
    slow: u64,
    /// Once in so many times that it is given something to do, it stands still until it is told to stop.
    stalls: u64,
    /// Once in so many accesses of the driver, it and the devices go on in the meantime.
    hurries: u64,
}

/// What was seen.
#[derive(Clone, Copy, Debug, Default)]
struct Counts {
    lies: usize,
    stalls: usize,
    flushes: usize,
    /// How often a device got somewhere, and how often it did not.
    reached: usize,
    /// How often it got somewhere when the SMMU had said that it is off.
    late: usize,
    kept_out: usize,
    /// How often that was a page and a block of each size.
    sizes: [usize; 3],
}

/// What a device has.
#[derive(Clone, Copy, Debug)]
struct Lent {
    ticket: Ticket,
    stream: u32,
    ranges: [Buffer; 2],
    finished: bool,
}

/// An SMMU, the memory that it reads, and what the caller lent to the devices.
struct Guard {
    dice: Dice,
    manners: Manners,
    base: u64,
    bits: u64,
    devices: Buffer,
    line: u64,
    settings: Settings,
    /// What the SMMU sees, what the processor wrote, and what was there at the last flush.
    memory: [u32; WORDS],
    near: [u32; WORDS],
    stale: [u32; WORDS],
    /// Registers: as written, and as far as they have taken effect.
    registers: [u32; 40],
    control: u32,
    interrupts: u32,
    /// How long it still takes until a change of what runs has taken effect.
    late: u32,
    /// It translated since it last forgot everything, so requests that it took in then can still be under way.
    under_way: bool,
    /// How many times the register for requests while it is off still says that it is busy.
    busy: u32,
    done: u32,
    stalled: bool,
    abilities: [u32; 3],
    /// The driver has it. Before that, devices go where firmware lets them.
    ours: bool,
    lent: [Option<Lent>; DEVICES],
    seen: Counts,
    steps: usize,
    wrong: Option<&'static str>,
}

impl Guard {
    fn new(seed: u64, manners: Manners) -> Self {
        let mut dice = Dice(seed);
        let bits = dice.one_of([32, 36, 39, 40]);
        let top = if bits == 32 { 0 } else { 1 << (bits - 1) };
        let cached = dice.rarely(2);
        let line = if cached { 0 } else { dice.one_of([0, 64]) };
        let mut guard = Self {
            manners,
            base: top + 0x40_0000,
            bits,
            devices: Buffer {
                // Blocks of 1 GiB have room, but on the small machine.
                address: top + if bits == 32 { 0x1000_0000 } else { 1 << 30 },
                length: if bits == 32 {
                    0x2fff_f000
                } else {
                    0x2_4000_0000
                },
            },
            line,
            settings: Settings {
                depth: dice.one_of([7, 8]) as u32,
                devices: 1 + dice.below(DEVICES as u64) as usize,
                limit: 10_000,
                cached,
            },
            memory: [0; WORDS],
            near: [0; WORDS],
            stale: [0; WORDS],
            registers: [0; 40],
            control: 0,
            interrupts: 0,
            late: 0,
            under_way: false,
            busy: 0,
            done: 0,
            stalled: false,
            // It can do everything, tables without the caches included, and has queues of 2^19 entries.
            abilities: [0x0000_041b, 19 << 21 | 16, 0x74],
            ours: false,
            lent: [None; DEVICES],
            seen: Counts::default(),
            steps: 0,
            wrong: None,
            dice,
        };
        // What was in memory before can be anything, and mostly looks valid.
        for i in 0..WORDS {
            let word = guard.dice.next() as u32 | 3;
            (guard.memory[i], guard.near[i], guard.stale[i]) = (word, word, word);
        }
        // Firmware left it at work, or stopped and open.
        guard.control = guard.dice.one_of([0, 0xd, 1]) as u32;
        *guard.at(CONTROL) = guard.control;
        *guard.at(BYPASS) = guard.dice.one_of([0, 0x1000, 0x10_0000]) as u32;
        guard.interrupts = guard.dice.one_of([0, 5]) as u32;
        *guard.at(INTERRUPTS) = guard.interrupts;
        // Its last changes may not have taken effect yet.
        if guard.dice.rarely(2) {
            guard.control = guard.dice.one_of([0, 0xd, 1]) as u32;
            guard.interrupts = guard.dice.one_of([0, 5]) as u32;
            guard.late = guard.dice.one_of([1, 20, 200]) as u32;
        }
        guard
    }

    fn at(&mut self, register: u32) -> &mut u32 {
        &mut self.registers[register as usize / 4]
    }

    fn blame(&mut self, what: &'static str) {
        self.wrong = self.wrong.or(Some(what));
    }

    fn check(&mut self, holds: bool, what: &'static str) {
        if !holds {
            self.blame(what);
        }
    }

    /// Whether this is a moment for something that happens once in so many times.
    fn strikes(&mut self, often: u64) -> bool {
        often != 0 && self.dice.rarely(often)
    }

    fn rings_length(&self) -> u64 {
        rings_length(&self.settings, self.bits) as u64
    }

    /// The number of the word at an address in the memory for rings.
    fn place(&self, address: u64) -> Option<usize> {
        let offset = address.checked_sub(self.base)?;
        let inside = offset < self.rings_length() && offset.is_multiple_of(4);
        inside.then_some((offset / 4) as usize)
    }

    /// The SMMU reads a word: any value that it may still have.
    fn held(&mut self, address: u64) -> u32 {
        let Some(i) = self.place(address) else {
            self.blame("the SMMU reads outside of the memory for rings");
            return 0;
        };
        match self.dice.below(4) {
            0 => self.stale[i],
            1 => self.near[i],
            _ => self.memory[i],
        }
    }

    /// Two of them.
    fn long(&mut self, address: u64) -> u64 {
        u64::from(self.held(address)) | u64::from(self.held(address + 4)) << 32
    }

    /// Whether anything is translated: it is, from when the bit is written to when its end has taken effect.
    fn translates(&mut self) -> bool {
        (*self.at(CONTROL) | self.control) & 1 != 0
    }

    /// Where a device gets with an address, by the tables, and whether that is a page or a block of which size. `None` if it is refused.
    fn walk(&mut self, stream: u32, from: u64) -> Option<(u64, usize)> {
        if !self.translates() {
            let refuses = *self.at(BYPASS) >> 20 & 1 != 0;
            self.check(refuses, "the SMMU is off, and every device is free");
            // What it took in before goes on, by the tables that it had then.
            if !self.under_way || self.dice.rarely(2) {
                return None;
            }
        }
        let size = *self.at(STREAMS_SIZE);
        self.check(size >> 16 == 0, "the table of streams has two levels");
        if stream >> (size & 63) != 0 {
            return None;
        }
        let table = u64::from(*self.at(STREAMS + 4)) << 32 | u64::from(*self.at(STREAMS));
        let table = table & ((1 << 52) - 1) & !((64 << (size & 63)) - 1);
        let entry = table + 64 * u64::from(stream);
        // Each part is read by itself.
        if self.held(entry) & 1 == 0 {
            return None;
        }
        let first = self.long(entry);
        match first >> 1 & 7 {
            _ if first & 1 == 0 => return None,
            0 => return None,
            6 => {}
            _ => {
                self.blame("an entry lets a device pass, or has it translate for itself");
                return None;
            }
        }
        let second = self.long(entry + 8);
        self.check(
            second >> 28 & 3 == 0,
            "a device's own translations are allowed",
        );
        let third = self.long(entry + 16);
        let (short, start) = (third >> 32 & 63, third >> 38 & 3);
        let right = third >> 46 & 3 == 0 && third >> 51 & 1 == 1 && third >> 52 & 1 == 0;
        self.check(right, "tables of another kind");
        let level = 2_u32.wrapping_sub(start as u32);
        let bits = 64 - short;
        // The first table is one of level 1, or up to sixteen of them side by side.
        self.check(
            level == 1 && (32..=43).contains(&bits),
            "the first table is another one",
        );
        if self.wrong.is_some() || from >> bits != 0 {
            return None;
        }
        // An address may have so many bits.
        let reach = [32, 36, 40, 42, 44, 48][(third >> 48 & 7).min(5) as usize];
        self.check(reach >= self.bits, "an entry says that addresses are short");
        let mut table = self.long(entry + 24) & ((1 << 52) - 1);
        let mut count = 1 << (bits - 30);
        for level in 1..=3 {
            let shift = 39 - 9 * level;
            table &= !(8 * count - 1);
            let descriptor = self.long(table + 8 * (from >> shift & (count - 1)));
            let next = descriptor & 0xffff_ffff_f000;
            match (descriptor & 3, level) {
                (3, 1 | 2) => {
                    table = next;
                    count = 512;
                }
                (1, 1 | 2) | (3, 3) => {
                    // It may read and write, and the page was used before.
                    let usable = descriptor >> 6 & 3 == 3 && descriptor >> 10 & 1 == 1;
                    self.check(usable, "a page that nobody can use");
                    self.check(next.trailing_zeros() >= shift, "a block lies askew");
                    self.check(descriptor >> 48 == 0, "a descriptor says too much");
                    return Some((next | from & ((1 << shift) - 1), level as usize - 1));
                }
                _ => return None,
            }
        }
        None
    }

    /// A device tries an address. What it reaches is its own, or it reaches nothing.
    fn attempt(&mut self, stream: u32, from: u64) {
        let found = self.walk(stream, from);
        match found {
            Some((to, size)) => {
                self.seen.reached += 1;
                self.seen.late += usize::from(!self.translates());
                self.seen.sizes[size] += 1;
                self.check(to == from, "an address leads to another one");
                let its = self.lent.iter().flatten().any(|lent| {
                    lent.stream == stream && lent.ranges.iter().any(|range| holds(range, to))
                });
                self.check(its, "a device reaches memory that is not its own");
            }
            None => self.seen.kept_out += 1,
        }
    }

    /// An address of a device: near the ends of something that is lent, or anywhere.
    fn target(&mut self) -> u64 {
        let which = self.dice.below(DEVICES as u64 + 1) as usize;
        let range = match self.lent.get(which).copied().flatten() {
            Some(lent) => lent.ranges[self.dice.below(2) as usize],
            None => self.devices,
        };
        match self.dice.below(5) {
            0 => range.address,
            1 => range.address + range.length - 1,
            2 => range.address.wrapping_sub(1),
            3 => range.address + range.length,
            _ => range.address + self.dice.next() % range.length,
        }
    }

    /// The SMMU and the devices do something.
    fn go_on(&mut self) {
        for _ in 0..if self.ours { 2 } else { 0 } {
            let which = self.dice.below(DEVICES as u64 + 1) as usize;
            let stream = match self.lent.get(which).copied().flatten() {
                Some(lent) => lent.stream,
                None => self.dice.below(300) as u32,
            };
            let from = self.target();
            self.attempt(stream, from);
        }
        self.busy = self.busy.saturating_sub(1);
        if self.busy == 0 {
            *self.at(BYPASS) &= !(1 << 31);
        }
        if self.manners.slow > 1 && !self.dice.rarely(self.manners.slow) {
            return;
        }
        self.late = self.late.saturating_sub(1);
        if self.late == 0 {
            self.interrupts = *self.at(INTERRUPTS);
            self.control = *self.at(CONTROL);
        }
        if self.control == 0 {
            self.stalled = false;
        }
        if self.control & 8 != 0 && !self.stalled {
            self.obey();
        }
    }

    /// The SMMU carries out orders. They are read as they are in memory.
    fn obey(&mut self) {
        let low = *self.at(ORDERS);
        let base = u64::from(*self.at(ORDERS + 4)) << 32 | u64::from(low & !31);
        let (count, end) = (1 << (low & 31), *self.at(ORDERS_END));
        self.check(low & 31 <= 19, "a queue that is too long");
        let mut kinds = [0; 8];
        let mut given = 0;
        while self.done != end && self.wrong.is_none() {
            let at = base + 16 * u64::from(self.done % count);
            let words: [u32; 4] = core::array::from_fn(|i| {
                self.place(at + 4 * i as u64)
                    .map_or(0xff, |place| self.memory[place])
            });
            let known = match words[0] & 0xff {
                // Forget the entries of all streams.
                4 => words[2] & 31 == 31 && words[3] == 0,
                // Forget all addresses.
                0x30 => words[1..] == [0; 3],
                // Say when that is done, and send nothing.
                0x46 => words[0] >> 12 & 3 == 0 && words[2..] == [0; 2],
                _ => false,
            };
            self.check(known, "an order that nobody knows");
            if let Some(kind) = kinds.get_mut(given) {
                *kind = words[0] & 0xff;
            }
            given += 1;
            self.done = (self.done + 1) % (2 * count);
        }
        if given != 0 {
            // Entries go first. An address that is found by one in between would stay.
            self.check(
                kinds == [4, 0x46, 0x30, 0x46, 0, 0, 0, 0],
                "orders that do not make it forget everything",
            );
            self.seen.flushes += 1;
            self.stale = self.memory;
            self.under_way = self.translates();
        }
    }

    /// A device whose driver may start reaches everything that it was lent.
    fn whole(&mut self, stream: u32) {
        let lent = self.lent.iter().flatten().find(|l| l.stream == stream);
        let Some(&Lent { ranges, .. }) = lent else {
            self.blame("a device has memory that nobody lent it");
            return;
        };
        for range in ranges {
            for at in [0, range.length - 1, self.dice.next() % range.length] {
                let from = range.address + at;
                let found = self.walk(stream, from).map(|(to, _)| to);
                self.check(
                    found == Some(from),
                    "a device does not reach its own memory",
                );
            }
        }
    }
}

/// Whether an address lies in a range.
fn holds(range: &Buffer, address: u64) -> bool {
    address
        .checked_sub(range.address)
        .is_some_and(|offset| offset < range.length)
}

/// Whether two ranges share something.
fn meet(a: &Buffer, b: &Buffer) -> bool {
    a.address < b.address + b.length && b.address < a.address + a.length
}

/// The driver's way to the stand-in.
#[derive(Clone, Copy)]
struct Watched<'a>(&'a RefCell<Guard>);

impl Watched<'_> {
    /// Something happens in the meantime.
    fn meantime(&self) {
        let guard = &mut *self.0.borrow_mut();
        guard.steps += 1;
        if guard.strikes(guard.manners.hurries) {
            guard.go_on();
        }
    }
}

impl Machine for Watched<'_> {
    fn rings(&self) -> Buffer {
        let guard = self.0.borrow();
        Buffer {
            address: guard.base,
            length: guard.rings_length(),
        }
    }
    fn buffers(&self, _: usize) -> Option<Buffer> {
        None
    }
    fn lines(&self) -> Lines {
        Lines {
            rings: self.0.borrow().line,
            buffers: 0,
        }
    }
    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.meantime();
        let guard = &mut *self.0.borrow_mut();
        match register {
            CONTROL => {
                let guarded = *guard.at(BYPASS) >> 20 == 1;
                guard.check(
                    guarded,
                    "it was stopped or started while it lets devices pass",
                );
                // Any device that asks for it could come with addresses that it says are translated.
                let checks = value & 1 == 0 || value & 0x10 != 0;
                guard.check(checks, "devices can pass by saying that they were here");
            }
            BYPASS => {
                let free = *guard.at(BYPASS) >> 31 == 0;
                guard.check(free && value >> 31 == 1, "a change of a register is lost");
                guard.busy = 3;
            }
            INTERRUPTS => {
                guard.check(value == 0, "the SMMU sends messages");
                let settled = guard.interrupts == *guard.at(INTERRUPTS);
                guard.check(
                    settled,
                    "messages were changed before the last change took effect",
                );
            }
            0x28 | 0x2c | 0x80..=0x88 => {
                let off = !guard.translates();
                guard.check(off, "a register was changed that is in use");
            }
            0x90 | 0x94 | ORDERS_DONE => {
                let off = (*guard.at(CONTROL) | guard.control) & 8 == 0;
                guard.check(off, "the queue was moved while it is in use");
                if register == ORDERS_DONE {
                    guard.done = value;
                }
            }
            ORDERS_END => {}
            _ => guard.blame("a register was written that is nobody's"),
        }
        if register == CONTROL {
            // Otherwise any of the values can count in the end.
            let settled = guard.control == *guard.at(CONTROL);
            guard.check(settled, "a change came before the last one took effect");
            guard.under_way |= guard.ours && value & 1 != 0;
        }
        *guard.at(register) = value;
        if matches!(register, ORDERS_END | CONTROL) && guard.strikes(guard.manners.stalls) {
            // A change of what runs takes effect in the end. Orders may wait until it is stopped.
            if register == CONTROL {
                guard.late = guard.dice.one_of([20, 200, 2000]) as u32;
            } else {
                guard.stalled = true;
            }
            guard.seen.stalls += 1;
        }
        Ok(())
    }
    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.meantime();
        let guard = &mut *self.0.borrow_mut();
        let truth = match register {
            0x00 => guard.abilities[0],
            0x04 => guard.abilities[1],
            0x14 => guard.abilities[2],
            CONTROL_DONE => guard.control,
            INTERRUPTS_DONE => guard.interrupts,
            ORDERS_DONE => guard.done,
            _ => *guard.at(register),
        };
        if guard.strikes(guard.manners.lies) {
            let lie = guard.dice.one_of([0, 1, 4, 8, 0x18, 0x19, 0xffff_ffff]) as u32;
            // One lie would hurt, and no driver could know: that something is done which is not.
            let told = match register {
                ORDERS_DONE => *guard.at(ORDERS_END),
                CONTROL_DONE => *guard.at(CONTROL) & 0x1f,
                _ => return Ok(truth),
            };
            if lie & 0x1f != told & 0x1f {
                guard.seen.lies += 1;
                return Ok(lie);
            }
        }
        Ok(truth)
    }
    fn board(&mut self, register: u32, _: u32) -> Result<(), Fault> {
        Err(Fault::Register(register))
    }
    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.meantime();
        let guard = &mut *self.0.borrow_mut();
        let place = guard.place(address).ok_or(Fault::Address(address))?;
        guard.near[place] = word;
        if guard.line == 0 {
            guard.memory[place] = word;
        }
        Ok(())
    }
    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        Err(Fault::Address(address))
    }
    fn writes_first(&mut self) {}
    fn reads_first(&mut self) {}
    fn clean_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        let guard = &mut *self.0.borrow_mut();
        let fault = Fault::Address(descriptor.address);
        let place = guard.place(descriptor.address).ok_or(fault)?;
        for i in place..place + (descriptor.length / 4) as usize {
            guard.memory[i] = guard.near[i];
        }
        Ok(())
    }
    fn refresh_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(descriptor.address))
    }
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(buffer.address))
    }
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(buffer.address))
    }
}

/// The caller, with its own account.
struct Caller<'a> {
    driver: Driver<'a, Watched<'a>>,
    guard: &'a RefCell<Guard>,
    dice: Dice,
    now: u64,
    /// The highest ticket.
    last: Option<u64>,
    /// The device that is to be cut off, by which request, and since when.
    cut: Option<(Ticket, u32, u64)>,
    /// What was accepted, refused, and what ended well and badly.
    accepted: usize,
    refused: usize,
    ends: [usize; 2],
    most_steps: usize,
    wrong: Option<&'static str>,
}

impl Caller<'_> {
    fn hear(&mut self, event: Event) {
        let guard = &mut *self.guard.borrow_mut();
        let (Event::Finished(ticket, _) | Event::Returned(ticket)) = event;
        if let Some((cut, stream, since)) = self.cut {
            if cut == ticket {
                match event {
                    Event::Finished(_, end) => {
                        self.ends[usize::from(end.is_err())] += 1;
                        if self.now - since > guard.settings.limit {
                            self.wrong = Some("it took too long to cut a device off");
                        }
                        if end.is_ok() && guard.lent.iter().flatten().any(|l| l.stream == stream) {
                            self.wrong = Some("a device was cut off, and its memory is not back");
                        }
                    }
                    Event::Returned(_) => self.cut = None,
                }
                return;
            }
        }
        let mut open = guard.lent.iter_mut();
        let Some(place) = open.find(|l| l.is_some_and(|l| l.ticket == ticket)) else {
            self.wrong = Some("news of a request that is not open");
            return;
        };
        let Some(lent) = place else { return };
        match event {
            Event::Finished(..) => {
                if core::mem::replace(&mut lent.finished, true) {
                    self.wrong = Some("a request ended twice");
                }
            }
            Event::Returned(_) => {
                if !lent.finished {
                    self.wrong = Some("memory came back before its request ended");
                }
                *place = None;
            }
        }
    }

    /// Looks whether something went wrong.
    fn look(&mut self) -> Result<(), &'static str> {
        let guard = &mut *self.guard.borrow_mut();
        self.most_steps = self.most_steps.max(core::mem::take(&mut guard.steps));
        for stream in 0..8 {
            if self.driver.opened(stream) {
                guard.whole(stream);
            }
        }
        match self.wrong.or(guard.wrong) {
            Some(wrong) => Err(wrong),
            None => Ok(()),
        }
    }

    /// Calls the driver when it wants to be called, or before.
    fn turn(&mut self) -> Result<(), &'static str> {
        let wake = self.driver.wake().unwrap_or(0);
        let idle = self.driver.ready();
        if idle != (wake == u64::MAX) {
            return Err("an idle driver wants to be called");
        }
        // At the time that it names, or before that.
        self.now = if idle || self.dice.rarely(4) {
            (self.now + self.dice.below(8)).min(wake.max(self.now))
        } else {
            wake.max(self.now)
        };
        for _ in 0..self.dice.below(3) {
            self.guard.borrow_mut().go_on();
        }
        let mut events = [None; 2 * (DEVICES + 1)];
        let mut heard = 0;
        let polled = self.driver.poll(self.now, |event| {
            if let Some(place) = events.get_mut(heard) {
                *place = Some(event);
            }
            heard += 1;
        });
        polled.map_err(|_| "a fault")?;
        if heard > events.len() {
            return Err("too much news");
        }
        for event in events.into_iter().flatten() {
            self.hear(event);
        }
        self.look()
    }

    /// Makes up a range, mostly a good one.
    fn range(&mut self) -> Buffer {
        let devices = self.guard.borrow().devices;
        let pages = devices.length / PAGE;
        let length = self
            .dice
            .one_of([1, 1, 2, 7, 512, 513, 600, 1 << 16, 1 << 18, (1 << 18) + 9])
            .min(pages / 2);
        // Large ranges often begin where a block of 1 GiB does, by other bits of the dice than those that chose the length.
        let unit = match self.dice.next() >> 20 & 3 {
            0 if length >= 1 << 18 => 1 << 18,
            1 | 0 => 512,
            _ => 1,
        };
        let start = unit * self.dice.below((pages - length) / unit + 1);
        let mut range = Buffer {
            address: devices.address + PAGE * start,
            length: PAGE * length,
        };
        if self.dice.rarely(20) {
            match self.dice.below(5) {
                0 => range.address += 512,
                1 => range.length = 0,
                2 => range.length -= 1,
                3 => range.address = devices.address - PAGE,
                _ => range.length = devices.length + devices.address - range.address + PAGE,
            }
        }
        range
    }

    /// Hands over a request.
    fn submit(&mut self) -> Result<(), &'static str> {
        let stream = match self.dice.below(12) {
            0 => 1 << self.guard.borrow().settings.depth,
            _ => self.dice.below(6) as u32,
        };
        let ready = self.driver.ready();
        let (job, good) = if self.dice.rarely(3) {
            let good = self.driver.opened(stream);
            (Job::Cut { stream }, good)
        } else {
            let (rings, buffers) = (self.range(), self.range());
            let guard = self.guard.borrow();
            let whole = |r: &Buffer| {
                let offset = r.address.checked_sub(guard.devices.address);
                r.address.is_multiple_of(PAGE)
                    && r.length.is_multiple_of(PAGE)
                    && r.length != 0
                    && offset.is_some_and(|offset| offset + r.length <= guard.devices.length)
            };
            let lent = guard.lent.iter().flatten();
            let free = lent.clone().all(|l| {
                l.stream != stream
                    && !l
                        .ranges
                        .iter()
                        .any(|r| meet(r, &rings) || meet(r, &buffers))
            });
            let good = whole(&rings)
                && whole(&buffers)
                && !meet(&rings, &buffers)
                && free
                && lent.count() < guard.settings.devices
                && stream >> guard.settings.depth == 0;
            let job = Job::Lend {
                stream,
                rings,
                buffers,
            };
            (job, good)
        };
        // Nobody calls a driver that has nothing to do, so its last call can be longer ago than the limit.
        if ready && self.dice.rarely(4) {
            self.now += 2 * self.guard.borrow().settings.limit;
        }
        let submitted = self.driver.submit(self.now, job, |_| {});
        match submitted.map_err(|_| "a fault while submitting")? {
            Submitted::Accepted(ticket) => {
                if !ready || !good {
                    return Err("a request was taken that cannot be");
                }
                if self.last.is_some_and(|last| ticket.0 <= last) {
                    return Err("a ticket was given out twice");
                }
                self.last = Some(ticket.0);
                self.accepted += 1;
                match job {
                    Job::Lend {
                        stream,
                        rings,
                        buffers,
                    } => {
                        let guard = &mut *self.guard.borrow_mut();
                        let free = guard.lent.iter_mut().find(|l| l.is_none());
                        *free.ok_or("more devices than places")? = Some(Lent {
                            ticket,
                            stream,
                            ranges: [rings, buffers],
                            finished: false,
                        });
                    }
                    Job::Cut { stream } => self.cut = Some((ticket, stream, self.now)),
                }
            }
            Submitted::Refused if good && ready => return Err("a good request was refused"),
            Submitted::Refused => self.refused += 1,
        }
        self.look()
    }
}

/// What all lives together have shown.
#[derive(Default)]
struct Seen {
    counts: Counts,
    accepted: usize,
    refused: usize,
    ends: [usize; 2],
    most_steps: usize,
}

/// Shuts the SMMU, whatever firmware left.
fn close(guard: &RefCell<Guard>) -> Result<(), &'static str> {
    for _ in 0..3000 {
        if shut(&mut Watched(guard)).map_err(|_| "a fault while shutting")? {
            let guard = &mut *guard.borrow_mut();
            let off = !guard.translates() && guard.control == 0 && guard.interrupts == 0;
            guard.check(off, "it is not shut");
            return guard.wrong.map_or(Ok(()), Err);
        }
        guard.borrow_mut().go_on();
    }
    Err("the SMMU was never shut")
}

/// One life of a driver.
fn life(seed: u64, memory: &mut Memory, seen: &mut Seen) -> Result<(), &'static str> {
    let mut dice = Dice(!seed);
    // A good SMMU, or one with faults.
    let good = seed.is_multiple_of(4);
    let manners = Manners {
        lies: if good { 0 } else { dice.one_of([0, 3, 30]) },
        slow: dice.one_of([1, 1, 5]),
        stalls: if good { 0 } else { dice.one_of([0, 3, 10]) },
        hurries: dice.one_of([1, 1, 10]),
    };
    // What it says of itself is true, or it would be refused.
    let honest = Manners { lies: 0, ..manners };
    let guard = RefCell::new(Guard::new(seed, honest));
    close(&guard)?;
    guard.borrow_mut().ours = true;
    let (devices, bits, settings) = {
        let g = guard.borrow();
        (g.devices, g.bits, g.settings)
    };
    let driver = Driver::new(memory, Watched(&guard), devices, bits, settings);
    let driver = driver.map_err(|_| "an SMMU was refused")?;
    guard.borrow_mut().manners = manners;
    guard.borrow_mut().steps = 0;
    let mut caller = Caller {
        driver,
        guard: &guard,
        dice,
        now: 0,
        last: None,
        cut: None,
        accepted: 0,
        refused: 0,
        ends: [0; 2],
        most_steps: 0,
        wrong: None,
    };
    for _ in 0..TURNS {
        if caller.driver.ready() || caller.dice.rarely(50) {
            caller.submit()?;
        }
        // The pieces of a table are many, so a turn is a few calls.
        for _ in 0..4 {
            caller.turn()?;
        }
    }
    if good && caller.ends[1] != 0 {
        return Err("a good SMMU failed");
    }
    // From now on it is as it should be, and the driver has to find that out.
    {
        let g = &mut *guard.borrow_mut();
        g.manners = Manners {
            slow: 1,
            ..Manners::default()
        };
    }
    let mut turns = 0;
    while !caller.driver.ready() {
        caller.turn()?;
        turns += 1;
        if turns > 10_000 {
            return Err("the driver did not start again");
        }
    }
    // A caller that has enough shuts it. What was lent stays lent: requests can still be under way.
    close(&guard)?;
    let counts = guard.borrow().seen;
    seen.counts.lies += counts.lies;
    seen.counts.stalls += counts.stalls;
    seen.counts.flushes += counts.flushes;
    seen.counts.reached += counts.reached;
    seen.counts.late += counts.late;
    seen.counts.kept_out += counts.kept_out;
    for (sum, more) in seen.counts.sizes.iter_mut().zip(counts.sizes) {
        *sum += more;
    }
    seen.accepted += caller.accepted;
    seen.refused += caller.refused;
    for (sum, more) in seen.ends.iter_mut().zip(caller.ends) {
        *sum += more;
    }
    seen.most_steps = seen.most_steps.max(caller.most_steps);
    Ok(())
}

/// An SMMU that says other things of itself, or wishes that cannot be, are refused, with the reason.
fn judges(memory: &mut Memory) -> Result<(), Failure> {
    type Change = fn(&mut Guard, &mut u64);
    let cases: [(Change, Option<Refusal>); 17] = [
        (|_, _| {}, None),
        // It has the first stage only.
        (|g, _| g.abilities[0] = 0x41a, Some(Refusal::Abilities)),
        (
            |g, _| g.abilities[1] = 1 << 21 | 16,
            Some(Refusal::Abilities),
        ),
        (|g, _| g.abilities[2] = 0x64, Some(Refusal::Abilities)),
        (|g, _| g.abilities = [u32::MAX; 3], Some(Refusal::Abilities)),
        (|g, _| g.abilities = [0; 3], Some(Refusal::Abilities)),
        (|g, _| g.abilities[1] = 19 << 21 | 7, Some(Refusal::Streams)),
        (|g, _| g.settings.depth = 21, Some(Refusal::Streams)),
        (|g, _| g.settings.devices = 0, Some(Refusal::Devices)),
        (|g, _| g.settings.devices = 17, Some(Refusal::Devices)),
        (|g, _| g.abilities[0] = 0x40b, Some(Refusal::Caches)),
        (|_, bits| *bits = 44, Some(Refusal::Reach)),
        (|g, _| g.abilities[2] = 0x71, Some(Refusal::Reach)),
        (|g, _| *g.at(BYPASS) = 0, Some(Refusal::Open)),
        (|g, _| g.control = 1, Some(Refusal::Open)),
        (|g, _| g.devices.address = g.base, Some(Refusal::Memory)),
        (|g, _| g.base += PAGE, Some(Refusal::Room)),
    ];
    for (i, (change, refusal)) in cases.into_iter().enumerate() {
        let mut guard = Guard::new(0, Manners::default());
        let top = 1 << 39;
        (guard.bits, guard.base, guard.line) = (40, top + 0x40_0000, 0);
        guard.devices.address = top + 0x1000_0000;
        guard.settings = Settings {
            depth: 8,
            devices: 3,
            limit: 1000,
            cached: true,
        };
        let guard = RefCell::new(guard);
        close(&guard).map_err(|what| Failure(what, i))?;
        let mut bits = 40;
        change(&mut guard.borrow_mut(), &mut bits);
        let (devices, settings) = {
            let g = guard.borrow();
            (g.devices, g.settings)
        };
        let found = match Driver::new(memory, Watched(&guard), devices, bits, settings) {
            Ok(_) => None,
            Err(Refused::Judged(refusal)) => Some(refusal),
            Err(Refused::Fault(_)) => return Err(Failure("a fault while judging", i)),
        };
        ensure(found == refusal, "another verdict", i)?;
    }
    Ok(())
}

/// Runs many lives.
pub(crate) fn check() -> Result<(), Failure> {
    let mut memory = [0; odo_drive_smmu::ROOM];
    judges(&mut memory)?;
    let mut seen = Seen::default();
    for seed in 0..LIVES {
        life(seed, &mut memory, &mut seen).map_err(|what| Failure(what, seed as usize))?;
    }
    // A life in which nothing happens would show nothing.
    let enough = [
        (seen.accepted, 5),
        (seen.refused, 20),
        (seen.ends[0], 2),
        (seen.counts.lies, 5),
        (seen.counts.stalls, 1),
        (seen.counts.flushes, 10),
        (seen.counts.reached, 1000),
        (seen.counts.late, 2),
        (seen.counts.kept_out, 1000),
        (seen.counts.sizes[0], 50),
        (seen.counts.sizes[1], 50),
        (seen.counts.sizes[2], 50),
    ];
    for (i, (found, each)) in enough.into_iter().enumerate() {
        ensure(found as u64 >= each * LIVES, "too little happened", i)?;
    }
    ensure(seen.ends[1] != 0, "nothing ever failed", 0)?;
    ensure(
        seen.most_steps <= 20,
        "a call does too much",
        seen.most_steps,
    )
}
