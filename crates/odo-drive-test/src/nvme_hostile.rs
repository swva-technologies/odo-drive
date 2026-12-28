// SPDX-License-Identifier: MIT
//! Runs the whole NVMe driver with controllers that lie, forget, stall and fail.
//!
//! The stand-in follows only what the driver told it, by the rules of `OdoDrive.Hardware.Nvme`: it reads the commands and the
//! lists of pages from the memory that they share, whenever it likes. It checks that this leads to memory which is the
//! driver's and lent, and to the blocks that the caller asked for. What it answers is another matter: that can be anything.
//! The caller here keeps its own account of requests and buffers.

use core::cell::RefCell;

use odo_drive_core::{Buffer, Fault, Lines, Machine};
use odo_drive_nvme::{
    rings_length, Driver, Event, Format, Job, Memory, Refusal, Refused, Settings, Submitted,
    Ticket, PLAIN,
};

use crate::dice::Dice;
use crate::vectors::{ensure, Failure};

/// A page.
const PAGE: u64 = 4096;
/// The words of the memory for rings: six pages, and lists for 600 pages of buffers.
const WORDS: usize = 9 * 1024;
/// The most entries of a queue.
const ENTRIES: usize = 64;
/// Entries of the admin queues.
const ADMIN: usize = 16;

/// Registers.
const CONTROL: u32 = 0x14;
const STATUS: u32 = 0x1c;
const SIZES: u32 = 0x24;
const QUEUE: [u32; 2] = [0x28, 0x2c];
const DONE: [u32; 2] = [0x30, 0x34];
const DOORBELLS: u32 = 0x1000;

/// How the controller behaves.
#[derive(Clone, Copy, Debug, Default)]
struct Manners {
    /// Once in so many answers, it says anything. 0 stands for never.
    lies: u64,
    /// Once in so many times, an interrupt is lost.
    forgets: u64,
    /// Once in so many commands, it never answers.
    stalls: u64,
    /// Once in so many commands, it says that the command failed.
    errs: u64,
    /// Once in so many turns, it breaks down.
    breaks: u64,
    /// Once in so many accesses of the driver, it goes on in the meantime.
    hurries: u64,
}

/// What was seen.
#[derive(Clone, Copy, Debug, Default)]
struct Counts {
    /// Flushes, writes and reads that were done.
    done: [usize; 3],
    /// Those with a list of pages.
    listed: usize,
    lies: usize,
    starts: usize,
    /// Answers in another order than the requests.
    turned: usize,
}

/// A command that the controller has.
#[derive(Clone, Copy, Debug)]
struct Command {
    address: u64,
    words: [u32; 16],
    /// It gets no answer.
    stalled: bool,
    /// Which one it is.
    number: u64,
}

/// A pair of queues, as the controller knows it.
#[derive(Clone, Copy, Debug, Default)]
struct Pair {
    queue: u64,
    done: u64,
    size: usize,
    /// Doorbells.
    tail: usize,
    head: usize,
    /// How far it has written its answers, and the bit in them.
    at: usize,
    phase: bool,
}

/// What a caller asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Wish {
    kind: u32,
    first: u64,
    blocks: u64,
    start: u64,
}

/// A controller, its disk and the memory that it reaches.
struct Controller {
    dice: Dice,
    manners: Manners,
    base: u64,
    data: u64,
    pages: u64,
    bits: u64,
    lines: Lines,
    settings: Settings,
    /// The distance of its doorbells, the most that it moves, both as it says them, and how long it may take to get ready.
    stride: u32,
    most: u32,
    patience: u32,
    /// The disk: how many blocks, their size as an exponent, the bytes beside them, and the number of that format.
    blocks: u64,
    shift: u32,
    beside: u32,
    format: u32,
    memory: [u32; WORDS],
    control: u32,
    sizes: u32,
    queue: [u32; 2],
    done: [u32; 2],
    ready: bool,
    broken: bool,
    /// 1: told to stop. 2: it has shown that it stands still.
    halt: u8,
    pairs: [Pair; 2],
    commands: [[Option<Command>; ENTRIES]; 2],
    given: u64,
    /// The bit in each answer that the driver saw last, and what the look that is under way has said so far.
    seen_bits: [[bool; ENTRIES]; 2],
    look: Option<(usize, usize, u32)>,
    /// There is a new answer.
    raised: bool,
    asked: Option<Wish>,
    cleaned: Option<Buffer>,
    refreshed: Option<Buffer>,
    seen: Counts,
    steps: usize,
    wrong: Option<&'static str>,
}

impl Controller {
    fn new(seed: u64, manners: Manners) -> Self {
        let mut dice = Dice(seed);
        let bits = dice.one_of([32, 40, 64]);
        let top = if bits == 32 { 0 } else { 1 << (bits - 1) };
        let shift = 9 + dice.below(4) as u32;
        let settings = Settings {
            block: 1 << shift,
            depth: dice.one_of([16, 32, 48, 64]),
            limit: dice.one_of([20_000, 100_000]),
        };
        Self {
            manners,
            base: top + 0x40_0000,
            data: top + 0x80_0000,
            pages: dice.one_of([2, 8, 300, 600]),
            bits,
            lines: Lines {
                rings: dice.one_of([0, 64]),
                buffers: dice.one_of([0, 64, 128, 256]),
            },
            settings,
            stride: dice.one_of([0, 0, 1, 4]) as u32,
            most: dice.one_of([0, 1, 3, 5, 9]) as u32,
            patience: dice.below(3) as u32,
            blocks: dice.one_of([4000, 1 << 24, 0x3_0000_0001]),
            shift,
            beside: 0,
            format: dice.below(16) as u32,
            memory: [0xffff_ffff; WORDS],
            control: 0,
            // Queues that nobody has set lead anywhere.
            sizes: 0,
            queue: [0xdead_b000; 2],
            done: [0xdead_b000; 2],
            ready: false,
            broken: false,
            halt: 2,
            pairs: [Pair::default(); 2],
            commands: [[None; ENTRIES]; 2],
            given: 0,
            seen_bits: [[false; ENTRIES]; 2],
            look: None,
            raised: false,
            asked: None,
            cleaned: None,
            refreshed: None,
            seen: Counts::default(),
            steps: 0,
            wrong: None,
            dice,
        }
    }

    fn blame(&mut self, what: &'static str) {
        self.wrong = self.wrong.or(Some(what));
    }

    fn check(&mut self, holds: bool, what: &'static str) {
        if !holds {
            self.blame(what);
        }
    }

    /// Whether it may touch memory.
    fn runs(&self) -> bool {
        self.halt != 2
    }

    fn rings_length(&self) -> u64 {
        rings_length((self.pages * PAGE) as usize) as u64
    }

    /// The number of the word at an address in the memory for rings.
    fn place(&self, address: u64) -> Option<usize> {
        let offset = address.checked_sub(self.base)?;
        let inside = offset < self.rings_length() && offset.is_multiple_of(4);
        inside.then_some((offset / 4) as usize)
    }

    /// The controller reads a word of the memory for rings.
    fn word(&mut self, address: u64) -> u32 {
        let found = self
            .place(address)
            .and_then(|i| self.memory.get(i).copied());
        if found.is_none() {
            self.blame("the controller reads outside of the memory for rings");
        }
        found.unwrap_or(0)
    }

    /// It writes one.
    fn write(&mut self, address: u64, word: u32) {
        match self.place(address) {
            Some(i) => self.memory[i] = word,
            None => self.blame("the controller writes outside of the memory for rings"),
        }
    }

    /// Whether this is a moment for something that happens once in so many times.
    fn strikes(&mut self, often: u64) -> bool {
        often != 0 && self.dice.rarely(often)
    }

    /// The command that an entry of a queue holds.
    fn entry(&mut self, address: u64) -> [u32; 16] {
        core::array::from_fn(|i| self.word(address + 4 * i as u64))
    }

    /// The driver moved the end of a queue: all entries up to it are commands now.
    fn take(&mut self, which: usize, tail: u32) {
        let pair = self.pairs[which];
        if tail as usize >= pair.size {
            self.blame("a doorbell points outside of its queue");
            return;
        }
        let mut at = pair.tail;
        while at != tail as usize {
            let address = pair.queue + 64 * at as u64;
            let words = self.entry(address);
            let key = (words[0] >> 16) as usize;
            let free = self.commands[which].get(key).is_some_and(Option::is_none);
            self.check(free, "two commands have one number, or it is too high");
            if which == 1 {
                self.asks(&words);
            }
            let stalled = self.strikes(self.manners.stalls);
            if let Some(place) = self.commands[which].get_mut(key) {
                *place = Some(Command {
                    address,
                    words,
                    stalled,
                    number: self.given,
                });
            }
            self.given += 1;
            at = (at + 1) % pair.size;
        }
        self.pairs[which].tail = at;
    }

    /// A command is what the caller asked for, no more and no less.
    fn asks(&mut self, words: &[u32; 16]) {
        let wish = self.asked.take();
        let kind = words[0] & 0xffff;
        let blocks = if kind == 0 {
            0
        } else {
            u64::from(words[12]) + 1
        };
        let found = Wish {
            kind,
            first: wide(words[10], words[11]),
            blocks,
            start: wide(words[6], words[7]),
        };
        self.check(wish == Some(found), "a command that nobody asked for");
        let rest = [words[2], words[3], words[4], words[5]];
        let plain = rest == [0; 4] && words[13..] == [0; 3] && words[1] == 1;
        self.check(plain, "a command says too much");
        let length = blocks << self.shift;
        let cleaned = self.cleaned.take().is_some_and(|b| {
            let from = found.start.checked_sub(b.address);
            from.is_some_and(|from| from + length <= b.length)
        });
        let care = kind == 0 || cleaned;
        self.check(care, "a buffer was handed over that was not cleaned");
    }

    /// Goes through the pages of a command that moves data, by its two addresses.
    fn moves(&mut self, words: &[u32; 16]) {
        let start = wide(words[6], words[7]);
        let second = wide(words[8], words[9]);
        let length = (u64::from(words[12] & 0xffff) + 1) << self.shift;
        let inside = start
            .checked_sub(self.data)
            .is_some_and(|from| from + length <= self.pages * PAGE);
        self.check(inside, "a command names bytes outside of its memory");
        let mut left = length.saturating_sub(PAGE - start % PAGE);
        // One buffer is one range, so each page is the one after the last.
        let mut page = start - start % PAGE + PAGE;
        if left == 0 {
            return;
        }
        if left <= PAGE {
            self.check(second == page, "the second address is another page");
            return;
        }
        self.seen.listed += 1;
        let mut at = second;
        while left != 0 {
            // The last place of a page would lead to another list.
            self.check(at % PAGE != PAGE - 8, "a list goes on in another page");
            let found = wide(self.word(at), self.word(at + 4));
            self.check(found == page, "a list has another page");
            page += PAGE;
            at += 8;
            left = left.saturating_sub(PAGE);
        }
    }

    /// Does an admin command.
    fn obeys(&mut self, words: &[u32; 16]) {
        let address = wide(words[6], words[7]);
        let aligned = address.is_multiple_of(PAGE);
        self.check(aligned, "an admin command names no page");
        let entries = (words[10] >> 16) as usize + 1;
        let one = words[10] & 0xffff == 1 && words[11] & 1 != 0;
        match (words[0] & 0xffff, words[10]) {
            (6, 1) => {
                self.write(address + PAGE - 4, 0);
                self.write(address + 76, 0xab00_0044 | self.most << 8);
            }
            (6, 0) => {
                self.check(words[1] == 1, "another disk");
                self.write(address + PAGE - 4, 0);
                self.write(address, self.blocks as u32);
                self.write(address + 4, (self.blocks >> 32) as u32);
                self.write(address + 24, self.format << 16 | 0x0f00);
                for i in 0..16 {
                    let other = 0x0009_0008;
                    self.write(address + 128 + 4 * i, other);
                }
                let format = self.shift << 16 | self.beside;
                self.write(address + 128 + 4 * u64::from(self.format), format);
            }
            (9, 7) => {}
            (5, _) => {
                self.check(one && words[11] == 3, "another queue for answers");
                self.pairs[1].done = address;
                self.pairs[1].size = entries;
            }
            (1, _) => {
                let same = self.pairs[1].size == entries && self.pairs[1].done != 0;
                self.check(one && same && words[11] == 0x1_0001, "another queue");
                self.pairs[1].queue = address;
                self.pairs[1].phase = true;
                self.check(
                    self.settings.depth == entries as u64,
                    "a queue of another size",
                );
            }
            _ => self.blame("an admin command that nobody needs"),
        }
    }

    /// The controller does something of its own, if it can.
    fn go_on(&mut self) {
        if self.strikes(self.manners.breaks) {
            self.broken = true;
        }
        if !self.runs() || !self.ready || self.broken {
            return;
        }
        let which = self.dice.below(2) as usize;
        let open = |c: &&Command| !c.stalled;
        let count = self.commands[which].iter().flatten().filter(open).count();
        if count == 0 {
            return;
        }
        let pick = self.dice.below(count as u64) as usize;
        let all = self.commands[which].iter().flatten();
        let first = all.clone().filter(open).map(|c| c.number).min();
        let Some(command) = all.filter(open).nth(pick).copied() else {
            return;
        };
        // It may read the command again at any time until it answers.
        let now = self.entry(command.address);
        self.check(now == command.words, "a command was changed under way");
        let failed = which == 1 && self.strikes(self.manners.errs);
        if which == 0 {
            self.obeys(&command.words);
        } else {
            let kind = (command.words[0] & 0xff) as usize;
            if kind != 0 {
                self.moves(&command.words);
            }
            self.seen.done[kind.min(2)] += 1;
            self.seen.turned += usize::from(Some(command.number) != first);
        }
        self.answer(which, command.words[0] >> 16, failed);
    }

    /// Writes an answer.
    fn answer(&mut self, which: usize, key: u32, failed: bool) {
        let pair = self.pairs[which];
        let after = (pair.at + 1) % pair.size;
        self.check(after != pair.head, "there is no room for an answer");
        let address = pair.done + 16 * pair.at as u64;
        let status = if failed { 0x281 << 17 } else { 0 };
        self.write(address, 0);
        self.write(address + 4, 0);
        self.write(address + 8, (which as u32) << 16 | pair.tail as u32);
        let last = key | u32::from(pair.phase) << 16 | status;
        self.write(address + 12, last);
        self.pairs[which].at = after;
        self.pairs[which].phase = pair.phase != (after == 0);
        self.commands[which][key as usize] = None;
        if which == 1 && !self.strikes(self.manners.forgets) {
            self.raised = true;
        }
    }

    /// Some answers are lies.
    fn say(&mut self, truth: u32) -> u32 {
        if !self.strikes(self.manners.lies) {
            return truth;
        }
        self.seen.lies += 1;
        match self.dice.below(4) {
            0 => u32::MAX,
            1 => 0,
            2 => truth ^ 1 << self.dice.below(32),
            _ => self.dice.next() as u32,
        }
    }

    /// It has shown that it stands still.
    fn stands(&mut self) {
        self.halt = 2;
        self.ready = false;
        self.broken = false;
        self.raised = false;
        self.commands = [[None; ENTRIES]; 2];
        self.pairs = [Pair::default(); 2];
    }

    /// The driver lets the controller run, or stops it.
    fn controls(&mut self, value: u32) {
        self.control = value;
        if value & 1 == 0 {
            self.halt = 1;
            return;
        }
        self.check(
            self.halt == 2,
            "the controller was started before it stood still",
        );
        self.check(value == 0x46_0001, "the controller runs in another way");
        self.halt = 0;
        self.seen.starts += 1;
        self.pairs[0] = Pair {
            queue: wide(self.queue[0], self.queue[1]),
            done: wide(self.done[0], self.done[1]),
            size: (self.sizes & 0xfff) as usize + 1,
            phase: true,
            ..Pair::default()
        };
        let sized = self.sizes == 0xf_000f && self.pairs[0].size == ADMIN;
        self.check(sized, "admin queues of another size");
        // Answers that are left from before would look new.
        for i in 0..ADMIN as u64 {
            let left = self.word(self.pairs[0].done + 16 * i + 12);
            self.check(left == 0, "an old answer was left");
        }
    }

    /// Which entry of a queue for answers has the word at this address, and which word it is.
    fn answered(&self, address: u64) -> Option<(usize, usize, u64)> {
        [ADMIN, self.settings.depth as usize]
            .into_iter()
            .enumerate()
            .find_map(|(which, size)| {
                let from = address.checked_sub(self.base + PAGE * (2 * which as u64 + 1))?;
                (from < 16 * size as u64).then_some((which, (from / 16) as usize, from % 16))
            })
    }

    /// The driver was told this word of an answer. If it is a new one, the controller has nothing more to do with the
    /// command that it names, also if that was a lie.
    fn told(&mut self, address: u64, said: u32) {
        let Some((which, i, word)) = self.answered(address) else {
            return;
        };
        if word == 12 {
            let bit = said >> 16 & 1 != 0;
            let new = core::mem::replace(&mut self.seen_bits[which][i], bit) != bit;
            self.look = new.then_some((which, i, said & 0xffff));
        } else if word == 8 && said >> 16 == which as u32 {
            if let Some((_, _, key)) = self.look.take_if(|look| (look.0, look.1) == (which, i)) {
                if let Some(command) = self.commands[which].get_mut(key as usize) {
                    *command = None;
                }
            }
        }
    }
}

/// Two halves.
fn wide(low: u32, high: u32) -> u64 {
    u64::from(high) << 32 | u64::from(low)
}

/// The controller, as the driver's machine.
struct Watched<'a>(&'a RefCell<Controller>);

impl Machine for Watched<'_> {
    fn rings(&self) -> Buffer {
        let controller = self.0.borrow();
        Buffer {
            address: controller.base,
            length: controller.rings_length(),
        }
    }
    fn buffers(&self, number: usize) -> Option<Buffer> {
        let controller = self.0.borrow();
        (number == 0).then_some(Buffer {
            address: controller.data,
            length: controller.pages * PAGE,
        })
    }
    fn lines(&self) -> Lines {
        self.0.borrow().lines
    }

    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        let c = &mut *self.0.borrow_mut();
        c.steps += 1;
        if c.runs() && matches!(register, SIZES | 0x28..=0x34) {
            c.blame("a register was written while the controller runs");
        }
        match register {
            CONTROL => c.controls(value),
            SIZES => c.sizes = value,
            0x28 | 0x2c => c.queue[usize::from(register == QUEUE[1])] = value,
            0x30 | 0x34 => c.done[usize::from(register == DONE[1])] = value,
            DOORBELLS.. => {
                let far = 4 << c.stride;
                let bell = (register - DOORBELLS) / far;
                let there = (register - DOORBELLS).is_multiple_of(far) && bell < 4;
                let ready = c.halt == 0 && c.ready;
                c.check(there && ready, "a doorbell that is not there");
                let which = (bell / 2 % 2) as usize;
                if !ready {
                } else if bell.is_multiple_of(2) {
                    c.take(which, value);
                } else {
                    let inside = (value as usize) < c.pairs[which].size;
                    c.check(inside, "a doorbell points outside of its queue");
                    let new = value as usize != c.pairs[which].head;
                    c.check(new, "a doorbell was written with what it has");
                    c.pairs[which].head = value as usize;
                }
            }
            _ => c.blame("a register that is not there was written"),
        }
        Ok(())
    }

    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        let c = &mut *self.0.borrow_mut();
        c.steps += 1;
        if c.strikes(c.manners.hurries) {
            c.go_on();
        }
        match register {
            0x00 => return Ok(c.patience << 24 | 1 << 16 | (c.settings.depth as u32 - 1)),
            0x04 => return Ok(1 << 5 | c.stride),
            STATUS => {}
            _ => c.blame("a register that is not there was read"),
        }
        if c.halt == 1 && c.dice.rarely(2) {
            c.ready = false;
        } else if c.halt == 0 && !c.broken && c.dice.rarely(2) {
            c.ready = true;
        }
        let truth = u32::from(c.ready) | u32::from(c.broken) << 1;
        let said = c.say(truth);
        if c.halt == 1 && said & 1 == 0 {
            c.stands();
        } else if c.halt == 0 && said & 1 != 0 {
            c.ready = true;
        }
        Ok(said)
    }

    fn board(&mut self, _: u32, _: u32) -> Result<(), Fault> {
        self.0
            .borrow_mut()
            .blame("this board has no registers of its own");
        Ok(())
    }

    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        let c = &mut *self.0.borrow_mut();
        c.steps += 1;
        let place = c.place(address).ok_or(Fault::Address(address))?;
        if c.runs() {
            // Only the entries of the two queues that the controller does not have.
            let entry = address - address % 64;
            let mut all = c.commands.iter().flatten().flatten();
            let taken = all.any(|command| command.address == entry);
            let page = (address - c.base) / PAGE;
            let queue = page == 0 || page == 2;
            c.check(
                queue && !taken,
                "memory was written that the controller has",
            );
        }
        c.memory[place] = word;
        if let Some((which, i, 12)) = c.answered(address) {
            c.seen_bits[which][i] = word >> 16 & 1 != 0;
        }
        Ok(())
    }

    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        let c = &mut *self.0.borrow_mut();
        c.steps += 1;
        if c.strikes(c.manners.hurries) {
            c.go_on();
        }
        let place = c.place(address).ok_or(Fault::Address(address))?;
        let said = c.say(c.memory[place]);
        c.told(address, said);
        Ok(said)
    }

    fn writes_first(&mut self) {}
    fn reads_first(&mut self) {}

    fn clean_descriptor(&mut self, _: Buffer) -> Result<(), Fault> {
        Ok(())
    }
    fn refresh_descriptor(&mut self, _: Buffer) -> Result<(), Fault> {
        Ok(())
    }
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        let c = &mut *self.0.borrow_mut();
        let line = c.lines.buffers.max(1);
        let whole = buffer.address.is_multiple_of(line) && buffer.length.is_multiple_of(line);
        c.check(whole, "a part of a cache line was cleaned");
        c.cleaned = Some(buffer);
        Ok(())
    }
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.0.borrow_mut().refreshed = Some(buffer);
        Ok(())
    }
}

/// A request that the caller knows of.
#[derive(Clone, Copy, Debug)]
struct Open {
    ticket: Ticket,
    buffer: Buffer,
    /// Its place in the queue.
    key: usize,
    reads: bool,
    since: u64,
    finished: bool,
    /// Data came in.
    came: bool,
}

/// The caller's own account.
struct Caller<'a> {
    controller: &'a RefCell<Controller>,
    open: [Option<Open>; ENTRIES],
    /// Requests that ended well and badly.
    ends: [usize; 2],
    /// The highest ticket.
    last: Option<u64>,
    /// How long a request took at most.
    slowest: u64,
    now: u64,
    wrong: Option<&'static str>,
}

impl Caller<'_> {
    fn hear(&mut self, event: Event) {
        let (ticket, end) = match event {
            Event::Finished(ticket, end) => (ticket, Some(end)),
            Event::Returned(ticket) => (ticket, None),
        };
        let found = self
            .open
            .iter_mut()
            .find(|open| open.is_some_and(|open| open.ticket == ticket));
        let Some(place) = found else {
            self.wrong = Some("news of a request that is not open");
            return;
        };
        let Some(open) = place else { return };
        let mut controller = self.controller.borrow_mut();
        if let Some(end) = end {
            if core::mem::replace(&mut open.finished, true) {
                self.wrong = Some("a request ended twice");
            }
            self.ends[usize::from(end.is_err())] += 1;
            if let Ok(length) = end {
                open.came = open.reads;
                if length != open.buffer.length {
                    self.wrong = Some("another number of bytes was moved");
                }
            }
            self.slowest = self.slowest.max(self.now - open.since);
            return;
        }
        if !open.finished {
            self.wrong = Some("a buffer came back before its request ended");
        }
        // The caller may look at the data at once, so the cache has to be refreshed before.
        if open.came && controller.refreshed.take() != Some(open.buffer) {
            self.wrong = Some("data came back before its buffer was refreshed");
        }
        // The controller must have said that it is done with this one, or that it has stopped.
        if controller.commands[1][open.key].is_some() {
            self.wrong = Some("a buffer came back while the controller has it");
        }
        *place = None;
    }

    /// Whether no request has a part of this buffer.
    fn is_free(&self, buffer: Buffer) -> bool {
        !self.open.iter().flatten().any(|open| {
            let (a, b) = (open.buffer, buffer);
            let apart = a.address.saturating_add(a.length) <= b.address
                || b.address.saturating_add(b.length) <= a.address;
            !apart && a.length != 0 && b.length != 0
        })
    }

    /// Whether no request has this place in the queue.
    fn has_room(&self, key: usize) -> bool {
        !self.open.iter().flatten().any(|open| open.key == key)
    }
}

/// What was seen in all lives.
#[derive(Default)]
struct Seen {
    counts: Counts,
    ends: [usize; 2],
    refused: usize,
    most_steps: usize,
    most_open: usize,
    /// Lives that ended because the disk seemed to have another format.
    unfit: usize,
}

/// How many lives there are. The emulated processor is slower.
const LIVES: u64 = if cfg!(target_os = "none") { 40 } else { 200 };
/// The most accesses in one call of the driver, with room to spare.
const MOST_STEPS: usize = 1_000;

/// A driver at work.
struct Disk<'a> {
    driver: Driver<'a, Watched<'a>>,
    caller: Caller<'a>,
    dice: Dice,
    /// How many requests come at a time, less than this.
    burst: u64,
    refused: usize,
    most_steps: usize,
    most_open: usize,
}

impl Disk<'_> {
    /// Looks whether anything went wrong in the last call.
    fn look(&mut self) -> Result<(), &'static str> {
        let mut controller = self.caller.controller.borrow_mut();
        self.most_steps = self.most_steps.max(controller.steps);
        controller.steps = 0;
        controller.wrong.or(self.caller.wrong).map_or(Ok(()), Err)
    }

    fn poll(&mut self) -> Result<(), &'static str> {
        let now = self.caller.now;
        let caller = &mut self.caller;
        self.driver
            .poll(now, |event| caller.hear(event))
            .map_err(|_| "a fault")?;
        self.look()
    }

    /// Makes up a request, mostly one that makes sense.
    fn wish(&mut self) -> Job {
        let (size, data, all) = {
            let c = self.caller.controller.borrow();
            (c.settings.block, c.data, c.pages * PAGE)
        };
        if self.dice.rarely(12) {
            return Job::Flush;
        }
        let there = self.driver.blocks().unwrap_or(0);
        let most = self.driver.most().unwrap_or(PAGE).min(all);
        let bad = self.dice.rarely(8);
        let mut blocks = match self.dice.below(self.burst) {
            0 => 1 + self.dice.below(most / size),
            1 => (1 + self.dice.below(4 * PAGE / size)).min(most / size),
            _ => 1,
        };
        if bad {
            blocks = self.dice.one_of([blocks, 0, 2049, most / size + 1]);
        }
        let mut length = blocks * size;
        let spare = all.saturating_sub(length) / 512;
        let mut start = data + 512 * self.dice.below(spare + 1);
        let mut first = self.dice.below(there.saturating_sub(blocks) + 1);
        if bad {
            match self.dice.below(6) {
                0 => first = there.saturating_sub(blocks).wrapping_add(1),
                1 => first = u64::MAX,
                2 => start = data + all - length.min(all) + 512,
                3 => start += 256,
                4 => length = length.wrapping_sub(512),
                _ => start = data - 512,
            }
        }
        let buffer = Buffer {
            address: start,
            length,
        };
        if self.dice.rarely(2) {
            Job::Read {
                first,
                blocks,
                buffer,
            }
        } else {
            Job::Write {
                first,
                blocks,
                buffer,
            }
        }
    }

    /// Whether a request makes sense for the disk as it is now.
    fn is_right(&self, job: Job) -> bool {
        let (first, blocks, buffer) = match job {
            Job::Flush => return true,
            Job::Read {
                first,
                blocks,
                buffer,
            }
            | Job::Write {
                first,
                blocks,
                buffer,
            } => (first, blocks, buffer),
        };
        let c = self.caller.controller.borrow();
        let there = self.driver.blocks().unwrap_or(0);
        let Buffer { address, length } = buffer;
        (1..=2048).contains(&blocks)
            && length == blocks * c.settings.block
            && length <= self.driver.most().unwrap_or(0)
            && first <= there
            && blocks <= there - first
            && address.is_multiple_of(512)
            && address >= c.data
            && address - c.data + length <= c.pages * PAGE
    }

    /// Hands over a request, and knows what has to become of it.
    fn submit(&mut self) -> Result<(), &'static str> {
        // Sometimes the caller has not called for a while. Then it cannot know whether there is room.
        let late = self.dice.rarely(4);
        if late {
            let wake = self.driver.wake().unwrap_or(0);
            let now = self.caller.now;
            self.caller.now = now
                .saturating_add(self.dice.below(1_000_000))
                .min(wake.max(now));
        } else {
            self.poll()?;
        }
        let job = self.wish();
        let good = self.is_right(job);
        let nothing = Buffer {
            address: 0,
            length: 0,
        };
        let (kind, first, blocks, buffer) = match job {
            Job::Flush => (0, 0, 0, nothing),
            Job::Write {
                first,
                blocks,
                buffer,
            } => (1, first, blocks, buffer),
            Job::Read {
                first,
                blocks,
                buffer,
            } => (2, first, blocks, buffer),
        };
        let next = {
            let mut c = self.caller.controller.borrow_mut();
            c.asked = Some(Wish {
                kind,
                first,
                blocks,
                start: buffer.address,
            });
            c.pairs[1].tail
        };
        let depth = self.caller.controller.borrow().settings.depth as usize;
        let ready = self.driver.blocks().is_some()
            && self.caller.has_room(next)
            && self.caller.has_room((next + 1) % depth)
            && self.caller.is_free(buffer);
        let now = self.caller.now;
        let caller = &mut self.caller;
        let submitted = self
            .driver
            .submit(now, job, |event| caller.hear(event))
            .map_err(|_| "a fault")?;
        let taken = self.caller.controller.borrow_mut().asked.take().is_none();
        match submitted {
            Submitted::Accepted(ticket) => {
                // The driver may have got ready only in this call.
                let good = self.is_right(job);
                if !taken || !good || !late && !ready || !self.caller.is_free(buffer) {
                    return Err("a request was taken that cannot be");
                }
                if self.caller.last.is_some_and(|last| ticket.0 <= last) {
                    return Err("a ticket was given out twice");
                }
                self.caller.last = Some(ticket.0);
                let tail = self.caller.controller.borrow().pairs[1].tail;
                let open = Open {
                    ticket,
                    buffer,
                    key: (tail + depth - 1) % depth,
                    reads: kind == 2,
                    since: now,
                    finished: false,
                    came: false,
                };
                let free = self.caller.open.iter_mut().find(|open| open.is_none());
                *free.ok_or("more requests than places")? = Some(open);
            }
            Submitted::Refused if good && ready && !late => {
                return Err("a good request was refused");
            }
            Submitted::Refused if taken => return Err("a refused request was made"),
            Submitted::Refused => self.refused += 1,
        }
        let open = self.caller.open.iter().flatten().count();
        self.most_open = self.most_open.max(open);
        self.look()
    }

    /// Waits for a reason to call the driver, and calls it.
    fn turn(&mut self) -> Result<(), &'static str> {
        let wake = self.driver.wake().unwrap_or(0);
        for _ in 0..self.dice.below(2 * self.burst) {
            self.caller.controller.borrow_mut().go_on();
        }
        let raised = core::mem::take(&mut self.caller.controller.borrow_mut().raised);
        self.caller.now = if raised {
            self.caller
                .now
                .saturating_add(self.dice.below(40))
                .min(wake.max(self.caller.now))
        } else {
            wake.max(self.caller.now)
        };
        self.poll()
    }
}

/// One life of a driver.
fn life(seed: u64, memory: &mut Memory, seen: &mut Seen) -> Result<(), &'static str> {
    let mut dice = Dice(!seed);
    // A good controller, or one with faults.
    let good = seed.is_multiple_of(4);
    let manners = if good {
        Manners {
            forgets: 20,
            hurries: dice.one_of([1, 50]),
            ..Manners::default()
        }
    } else {
        Manners {
            lies: dice.one_of([0, 30, 300, 1000]),
            forgets: dice.one_of([0, 4]),
            stalls: dice.one_of([0, 50, 200]),
            errs: dice.one_of([0, 5]),
            breaks: dice.one_of([0, 500, 5000]),
            hurries: dice.one_of([0, 1, 10, 50]),
        }
    };
    let controller = RefCell::new(Controller::new(seed, manners));
    if good {
        // It answers in time, whatever the caller does meanwhile.
        controller.borrow_mut().settings.limit = 1_000_000_000;
    }
    let (bits, settings) = {
        let c = controller.borrow();
        (c.bits, c.settings)
    };
    let driver = Driver::new(memory, Watched(&controller), &PLAIN, bits, settings);
    let driver = driver.map_err(|_| "a controller was refused")?;
    let caller = Caller {
        controller: &controller,
        open: [None; ENTRIES],
        ends: [0; 2],
        last: None,
        slowest: 0,
        now: 0,
        wrong: None,
    };
    let mut disk = Disk {
        driver,
        caller,
        burst: dice.one_of([3, 3, 40]),
        dice,
        refused: 0,
        most_steps: 0,
        most_open: 0,
    };
    // The lists of pages take their time.
    while controller.borrow().halt == 2 {
        disk.turn()?;
    }
    for _ in 0..500 {
        for _ in 0..disk.dice.below(disk.burst) {
            disk.submit()?;
        }
        disk.turn()?;
        let c = controller.borrow();
        if disk.driver.blocks().is_some_and(|b| b != c.blocks) && c.seen.lies == 0 {
            return Err("the disk has another size");
        }
    }
    if good && disk.caller.ends[1] != 0 {
        return Err("a good controller failed");
    }
    if disk.caller.slowest > settings.limit {
        return Err("a request took too long");
    }
    let unfit = disk.driver.unfit().is_some();
    if unfit {
        // The driver has given up, and the controller was told to stop.
        let c = controller.borrow();
        let quiet = c.halt != 0 && disk.driver.wake() == Some(u64::MAX);
        if !quiet || c.seen.lies == 0 || disk.caller.open.iter().flatten().count() != 0 {
            return Err("a good disk is unfit, or the driver goes on");
        }
    } else {
        // From now on it is as it should be, and the driver has to find that out.
        {
            let c = &mut *controller.borrow_mut();
            c.manners = Manners::default();
            for command in c.commands.iter_mut().flatten().flatten() {
                command.stalled = false;
            }
        }
        let end = disk.caller.now + 5_000_000;
        while disk.caller.now < end {
            disk.turn()?;
        }
        if disk.driver.blocks().is_none() {
            return Err("the driver did not start again");
        }
        if disk.caller.open.iter().flatten().count() != 0 {
            return Err("a request never ended");
        }
    }
    let counts = controller.borrow().seen;
    for (sum, more) in seen.counts.done.iter_mut().zip(counts.done) {
        *sum += more;
    }
    for (sum, more) in seen.ends.iter_mut().zip(disk.caller.ends) {
        *sum += more;
    }
    seen.counts.listed += counts.listed;
    seen.counts.turned += counts.turned;
    seen.counts.lies += counts.lies;
    seen.counts.starts += counts.starts;
    seen.unfit += usize::from(unfit);
    seen.refused += disk.refused;
    seen.most_steps = seen.most_steps.max(disk.most_steps);
    seen.most_open = seen.most_open.max(disk.most_open);
    Ok(())
}

/// A controller that says other things of itself, or wishes that cannot be, are refused, with the reason.
fn judges(memory: &mut Memory) -> Result<(), Failure> {
    type Change = fn(&mut Controller, &mut u64);
    let cases: [(Change, Option<Refusal>); 10] = [
        (|_, _| {}, None),
        // Its smallest page is larger, by bits 16 to 19.
        (|c, _| c.stride = 1 << 16, Some(Refusal::Commands)),
        (|c, _| c.settings.depth = 128, Some(Refusal::Depth)),
        (|c, _| c.settings.depth = 20, Some(Refusal::Depth)),
        (|c, _| c.settings.block = 520, Some(Refusal::Blocks)),
        (|c, _| c.settings.block = 8192, Some(Refusal::Blocks)),
        (|_, reach| *reach = 36, Some(Refusal::Reach)),
        (|c, _| c.data = c.base, Some(Refusal::Memory)),
        (|c, _| c.lines.rings = 512, Some(Refusal::Memory)),
        (|c, _| c.data += 2048, Some(Refusal::Room)),
    ];
    for (i, (change, refusal)) in cases.into_iter().enumerate() {
        let mut controller = Controller::new(0, Manners::default());
        let mut reach = 64;
        (controller.base, controller.data) = (0x40_0000, 0x80_0000);
        controller.lines = Lines {
            rings: 0,
            buffers: 0,
        };
        change(&mut controller, &mut reach);
        let settings = controller.settings;
        let controller = RefCell::new(controller);
        let board = odo_drive_nvme::Board { reach };
        let found = match Driver::new(memory, Watched(&controller), &board, 40, settings) {
            Ok(_) => None,
            Err(Refused::Judged(refusal)) => Some(refusal),
            Err(Refused::Fault(_)) => return Err(Failure("a fault while judging", i)),
        };
        ensure(found == refusal, "another verdict", i)?;
    }
    Ok(())
}

/// A disk with other blocks than the caller said, or with bytes beside them, is not used, and the caller hears why.
fn formats(memory: &mut Memory) -> Result<(), Failure> {
    for (i, (shift, beside, format, block)) in [
        (9, 0, 3, 512),
        (12, 8, 0, 4096),
        // The number of the format says that it is none of the first sixteen.
        (12, 0, 0x20, 0),
        (200, 0, 1, 0),
    ]
    .into_iter()
    .enumerate()
    {
        let mut controller = Controller::new(0, Manners::default());
        (controller.shift, controller.beside) = (shift, beside);
        controller.format = format;
        controller.settings.block = 4096;
        let (bits, settings) = (controller.bits, controller.settings);
        let controller = RefCell::new(controller);
        let driver = Driver::new(memory, Watched(&controller), &PLAIN, bits, settings);
        let mut driver = driver.map_err(|_| Failure("a controller was refused", i))?;
        let mut now = 0;
        while driver.unfit().is_none() {
            ensure(
                now < 60_000_000 && driver.blocks().is_none(),
                "a disk was used that cannot be",
                i,
            )?;
            now = driver.wake().unwrap_or(u64::MAX);
            let polled = driver.poll(now, |_| {});
            polled.map_err(|_| Failure("a fault", i))?;
            controller.borrow_mut().go_on();
        }
        let found = Some(Format {
            block,
            beside: beside.into(),
        });
        ensure(driver.unfit() == found, "another format", i)?;
        let controller = controller.borrow();
        ensure(controller.halt == 1, "the controller goes on", i)?;
        ensure(
            controller.wrong.is_none(),
            controller.wrong.unwrap_or(""),
            i,
        )?;
    }
    Ok(())
}

/// A request that gets no answer ends when its time is over, which counts from when it was handed over, and not before.
fn overdue(memory: &mut Memory) -> Result<(), Failure> {
    let controller = Controller::new(0, Manners::default());
    let (bits, settings) = (controller.bits, controller.settings);
    let controller = RefCell::new(controller);
    let driver = Driver::new(memory, Watched(&controller), &PLAIN, bits, settings);
    let mut driver = driver.map_err(|_| Failure("a controller was refused", 0))?;
    let fault = |_| Failure("a fault", 0);
    let mut now = 0;
    while driver.blocks().is_none() {
        ensure(now < 60_000_000, "the disk is not ready", 0)?;
        now = driver.wake().unwrap_or(u64::MAX);
        driver.poll(now, |_| {}).map_err(fault)?;
        controller.borrow_mut().go_on();
    }
    // From here on the controller does nothing.
    let handed = now + settings.limit / 2;
    let submitted = driver.submit(handed, Job::Flush, |_| {}).map_err(fault)?;
    ensure(
        submitted != Submitted::Refused,
        "a good request was refused",
        0,
    )?;
    let end = handed + settings.limit;
    ensure(driver.wake() == Some(end), "a wrong time to be called", 0)?;
    for (now, over) in [(end - 1, false), (end, true)] {
        let mut ended = false;
        let polled = driver.poll(now, |event| {
            ended |= matches!(event, Event::Finished(_, Err(_)));
        });
        polled.map_err(fault)?;
        ensure(ended == over, "a request's time was counted wrongly", 0)?;
    }
    Ok(())
}

/// Runs many lives.
pub(crate) fn check() -> Result<(), Failure> {
    let mut memory = [0; odo_drive_nvme::ROOM];
    judges(&mut memory)?;
    formats(&mut memory)?;
    overdue(&mut memory)?;
    let mut seen = Seen::default();
    for seed in 0..LIVES {
        life(seed, &mut memory, &mut seen).map_err(|what| Failure(what, seed as usize))?;
    }
    // A life in which nothing happens would show nothing.
    let enough = [
        (seen.counts.done[0], 5),
        (seen.counts.done[1], 50),
        (seen.counts.done[2], 50),
        (seen.counts.listed, 20),
        (seen.counts.turned, 20),
        (seen.counts.lies, 5),
        (seen.counts.starts, 2),
        (seen.ends[0], 100),
        (seen.ends[1], 5),
        (seen.refused, 20),
    ];
    for (i, (found, each)) in enough.into_iter().enumerate() {
        ensure(found as u64 >= each * LIVES, "too little happened", i)?;
    }
    ensure(seen.unfit != 0, "too little happened", 10)?;
    ensure(seen.most_open >= 15, "too few requests at a time", 0)?;
    ensure(seen.most_steps <= MOST_STEPS, "a call does too much", 0)
}
