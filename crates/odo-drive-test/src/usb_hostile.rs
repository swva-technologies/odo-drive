// SPDX-License-Identifier: MIT
//! The whole USB driver against controllers and devices that lie, stall and go away.
//!
//! [`Controller`] stands in for registers and shared memory. It goes from the registers to the rings, from there to
//! contexts and buffers by itself, as `OdoDrive/Hardware/Xhci/Spec.lean` says, and compares every address with the memory
//! that the driver was given. Behind it are the devices of [`World`], and a user.
//!
//! In half of the lives the controller does what the standard says. Then a good device has to be heard as it is,
//! whatever the others do. In the other lives the controller says things that are not so. Then only what the driver
//! tells it and what the caller hears are held to the rules.

use core::cell::RefCell;

use odo_drive_core::{Buffer, Fault, Lines, Machine};
use odo_drive_usb::{
    data_length, data_length_with_disks, rings_length, Act, Board, Button, Chip, Disk, DiskNews,
    Driver, Event, Failure as Why, Job, Limits, Memory, Refusal, Refused, Submitted,
};

use crate::dice::Dice;
use crate::usb_stick::{word, Stick, LARGEST, PLACES};
use crate::usb_world::{Kind, World, FIRST_KEYS};
use crate::vectors::{ensure, Failure};

/// The most devices that the driver may have here.
const MOST: usize = 12;
/// How many scratchpad pages the controller wants at most.
const PADS: usize = 2;
const PAGE: usize = 4096;
const RINGS: usize = rings_length(MOST, PADS, PAGE);
/// How long the memory for buffers is with disks. This program keeps only what can be used of it: the small buffers, and the first
/// bytes of the large ones.
const LONG: usize = data_length_with_disks(MOST);
const LARGE: usize = LONG / (MOST + 1);
const DATA: usize = data_length(MOST) + MOST * LARGEST;
/// How many disks the driver can use at once, if any.
const DISKS: usize = 2;
/// Ports of the controller that are used.
const PORTS: usize = 3;

const COMMAND: u32 = 0x1_0000;
const STATUS: u32 = 0x1_0004;
const COMMANDS: u32 = 0x1_0018;
const ARRAY: u32 = 0x1_0030;
const CONFIGURE: u32 = 0x1_0038;
const PORT: u32 = 0x1_0400;
const MANAGEMENT: u32 = 0x2_0020;
const SEGMENTS: u32 = 0x2_0028;
const TABLE: u32 = 0x2_0030;
const DEQUEUE: u32 = 0x2_0038;
const DOORBELL: u32 = 0x3_0000;

/// How many entries after the one that it needs a controller may read, beyond any link or end. Those that do so read 4.
const AHEAD: u64 = 256;
/// What is wrong if the controller finds a ring or a context elsewhere, and if it finds a buffer elsewhere.
const LED: &str = "the controller was led to other memory";
const SENT: &str = "the controller was sent to other memory";

/// How many events the driver's ring has.
const EVENTS: u64 = 32;

/// A transfer that the driver asked for.
#[derive(Clone, Copy)]
struct Transfer {
    setup: u64,
    /// Where its data go, how many bytes there may be, and the entry that says so.
    data: Option<(u64, u32, u64)>,
    /// Its last entry.
    end: u64,
    /// All of its entries.
    entries: Buffer,
    /// The data were sent.
    sent: bool,
}

/// An endpoint, as the controller knows it.
#[derive(Clone, Copy, Default)]
struct Lane {
    /// Its number for the doorbell, or 0.
    number: u32,
    next: u64,
    cycle: u32,
    transfer: Option<Transfer>,
    /// It was told to stop, and no doorbell rang since.
    stopped: bool,
}

/// A slot of the controller.
#[derive(Clone, Copy, Default)]
struct Slot {
    on: bool,
    /// Which device it is for: its place, and its number.
    node: Option<(usize, u64)>,
    lanes: [Lane; 3],
}

/// What the driver did with the part of a buffer that belongs to an endpoint.
#[derive(Clone, Copy, Default)]
struct Share {
    /// The controller may write it.
    lent: bool,
    /// The entry of a ring that names it.
    entry: u64,
    cleaned: bool,
    refreshed: bool,
    /// Its words that were read since.
    taken: u128,
}

/// The stand-in.
pub(crate) struct Controller {
    dice: Dice,
    pub(crate) world: World,
    /// It says things that are not so.
    lying: bool,
    /// It is not there for so many reads.
    gone: u32,
    /// What it does otherwise than it says.
    pub(crate) chip: Chip,
    base: u64,
    line: u64,
    context: u64,
    pads: usize,
    rings: [u32; RINGS / 4],
    data: [u32; DATA / 4],
    /// There are large buffers.
    large: bool,
    running: bool,
    commands: [u32; 2],
    array: [u32; 2],
    slots_used: u32,
    segments: u32,
    table: [u32; 2],
    /// Whether it reads the table with the low half of its address, as a DWC3 does, with the high half, or when it
    /// begins to run. And where the table was then.
    reads: u64,
    latched: u64,
    dequeue: [u32; 2],
    ports: [u32; PORTS],
    /// Ports with news that no event has told yet.
    news: u32,
    /// The next command: its address and cycle bit, and whether there is one to look at.
    command: (u64, u32, bool),
    /// It was told to stop the ring of commands, and has not said yet that the ring stands still.
    stopping: bool,
    slots: [Slot; MOST + 1],
    shares: [Share; 4 * (MOST + 1)],
    /// The next event and its cycle bit.
    event: (u64, u32),
    /// The words of an event that the driver is reading, the last one first.
    reading: [u32; 4],
    /// The cycle bit of an event that is new to the driver, and how many of them it has read.
    lap: (u32, u64),
    pub(crate) interrupt: bool,
    steps: usize,
    seen: Counts,
    wrong: Option<&'static str>,
}

/// What happened.
#[derive(Default, Clone, Copy)]
struct Counts {
    commands: usize,
    transfers: usize,
    lies: usize,
    aborted: usize,
    bulk: usize,
}

const fn wide(words: [u32; 2]) -> u64 {
    words[0] as u64 | (words[1] as u64) << 32
}

impl Controller {
    pub(crate) fn new(seed: u64, each: usize, large: bool) -> Self {
        let mut dice = Dice(seed);
        let base = dice.one_of([0, 0x10_0000_0000]);
        Self {
            world: World::new(each, if seed % 2 == 1 { DISKS + 1 } else { DISKS }),
            lying: seed % 2 == 1,
            gone: 0,
            chip: match (seed / 6 % 3, base) {
                (0, _) => Chip::STANDARD,
                (1, 0) => Chip::SHORT,
                (_, 0) => Chip::UPD72020X,
                (_, _) => Chip {
                    reach: 37,
                    ..Chip::STANDARD
                },
            },
            base,
            line: dice.one_of([0, 64]),
            context: dice.one_of([32, 64]),
            pads: dice.below(PADS as u64 + 1) as usize,
            rings: [0xdead_beef; RINGS / 4],
            data: [0; DATA / 4],
            large,
            running: false,
            commands: [0; 2],
            array: [0; 2],
            slots_used: 0,
            segments: 0,
            table: [0; 2],
            reads: seed / 2 % 3,
            latched: 0,
            dequeue: [0; 2],
            ports: [0x2a0; PORTS],
            news: 0,
            command: (0, 0, false),
            stopping: false,
            slots: [Slot::default(); MOST + 1],
            shares: [Share::default(); 4 * (MOST + 1)],
            event: (0, 0),
            reading: [0; 4],
            lap: (1, 0),
            interrupt: false,
            steps: 0,
            seen: Counts::default(),
            wrong: None,
            dice,
        }
    }

    fn blame(&mut self, holds: bool, what: &'static str) {
        if !holds && self.wrong.is_none() {
            self.wrong = Some(what);
        }
    }

    fn memory(&self) -> Buffer {
        Buffer {
            address: self.base + 0x1_0000,
            length: RINGS as u64,
        }
    }

    fn buffer(&self) -> Buffer {
        Buffer {
            address: self.base + 0x8_0000,
            length: if self.large { LONG } else { data_length(MOST) } as u64,
        }
    }

    /// Where the controller goes with an address: it loses the bits that it cannot use.
    fn reached(&self, address: u64) -> u64 {
        address & (u64::MAX >> (64 - self.chip.reach))
    }

    /// Where two registers lead. A chip that keeps upper halves takes the new one or an old one, which is zero here
    /// because the caller keeps duty C12.
    fn aimed(&mut self, [low, high]: [u32; 2]) -> u64 {
        let old = self.chip.keeps && self.dice.rarely(2);
        wide([low, if old { 0 } else { high }])
    }

    /// The controller reads on after an entry of a ring that it was led to.
    fn ahead(&mut self, entry: u64) {
        let memory = self.memory();
        let end = self.reached(entry) + 16 * (1 + AHEAD);
        self.blame(end <= memory.address + memory.length, LED);
    }

    /// The word at an address that the controller was led to.
    fn word(&mut self, address: u64) -> u32 {
        let address = self.reached(address);
        let place = address.checked_sub(self.memory().address);
        let word = place.and_then(|p| self.rings.get(usize::try_from(p / 4).ok()?).copied());
        self.blame(word.is_some() && address.is_multiple_of(4), LED);
        word.unwrap_or(0)
    }

    fn pair(&mut self, address: u64) -> u64 {
        wide([self.word(address), self.word(address.wrapping_add(4))])
    }

    /// The controller writes its own words into a part of the memory for rings, which has to be there.
    fn scribble(&mut self, from: u64, length: u64) {
        let from = self.reached(from);
        let memory = self.memory();
        let inside = memory.address <= from && from + length <= memory.address + memory.length;
        self.blame(inside, LED);
        if inside {
            let from = ((from - memory.address) / 4) as usize;
            for word in &mut self.rings[from..from + length as usize / 4] {
                *word = self.dice.next() as u32;
            }
        }
    }

    /// The memory of a slot's context.
    fn device(&mut self, slot: usize) -> u64 {
        let array = self.aimed(self.array);
        self.pair(array + 8 * slot as u64)
    }

    /// The address of its table was written. This controller reads it with this half, unless the table has no segment.
    fn named(&mut self, half: u64) {
        if self.reads == half && self.segments != 0 {
            self.latched = self.aimed(self.table);
            let start = self.pair(self.latched);
            self.word(self.latched + 8);
            self.word(start);
        }
    }

    /// The controller begins to run, and looks at what it was given.
    fn begin(&mut self) {
        self.running = true;
        self.slots = [Slot::default(); MOST + 1];
        self.command = (
            self.aimed(self.commands) & !0x3f,
            self.commands[0] & 1,
            false,
        );
        self.blame(self.segments == 1, "another number of segments");
        if self.reads == 2 {
            self.latched = self.aimed(self.table);
        }
        let start = self.pair(self.latched);
        let length = self.word(self.latched + 8);
        let same = u64::from(length) == EVENTS && wide(self.dequeue) & !0xf == start;
        self.blame(same, "another ring of events");
        self.word(start);
        self.word(start + 16 * EVENTS - 4);
        (self.event, self.lap) = ((start, 1), (1, 0));
        if self.pads != 0 {
            let array = self.aimed(self.array);
            let list = self.pair(array);
            for pad in 0..self.pads as u64 {
                let page = self.pair(list + 8 * pad);
                self.blame(page.is_multiple_of(PAGE as u64), "a page begins nowhere");
                self.scribble(page, PAGE as u64);
            }
        }
        // What is there is told anew.
        for port in 0..PORTS {
            self.plugged(port);
        }
    }

    /// Everything ends at once.
    fn stop(&mut self) {
        (self.running, self.stopping) = (false, false);
        self.slots = [Slot::default(); MOST + 1];
        self.shares.iter_mut().for_each(|s| s.lent = false);
    }

    /// A device appeared at a port, or went away.
    pub(crate) fn plugged(&mut self, port: usize) {
        let there = u32::from(self.world.there(port));
        self.ports[port] = self.ports[port] & 0xfe_0200 | 0x2_00a0 | there;
        self.news |= 1 << port;
    }

    /// The place of the next event and of the one after it, if there is room.
    fn room(&mut self) -> Option<(u64, u64)> {
        if self.wrong.is_some() {
            return None;
        }
        let start = wide(self.dequeue) & !0x1ff;
        let start = if self.running {
            self.pair(self.latched)
        } else {
            start
        };
        let turn = (self.event.0 - start) / 16;
        let next = start + 16 * ((turn + 1) % EVENTS);
        let room = self.running && next != wide(self.dequeue) & !0xf;
        room.then_some((turn, next))
    }

    /// Writes an event, if there is room.
    fn tell(&mut self, words: [u32; 3]) -> bool {
        let Some((turn, next)) = self.room() else {
            return false;
        };
        let place = ((self.event.0 - self.memory().address) / 4) as usize;
        let last = words[2] | self.event.1;
        self.rings[place..place + 4].copy_from_slice(&[words[0], words[1], 0, last]);
        self.event = (next, self.event.1 ^ u32::from(turn + 1 == EVENTS));
        self.interrupt = true;
        true
    }

    /// The same with the third word, which has a code.
    fn say(&mut self, entry: u64, code: u32, left: u32, last: u32) -> bool {
        let at = self.event.0;
        if !self.tell([entry as u32, (entry >> 32) as u32, last]) {
            return false;
        }
        let place = ((at - self.memory().address) / 4) as usize;
        self.rings[place + 2] = code << 24 | left;
        true
    }

    /// The driver has read a whole event. What that says is over is over: assumption A3 of
    /// `docs/THREAT_MODEL.md`.
    fn over(&mut self, words: [u32; 4]) {
        let [low, high, state, last] = words;
        // One from the time before says nothing.
        if last & 1 != self.lap.0 {
            return;
        }
        self.lap.1 += 1;
        self.lap.0 ^= u32::from(self.lap.1.is_multiple_of(EVENTS));
        let entry = wide([low, high]) & !0xf;
        let code = state >> 24;
        match last >> 10 & 0x3f {
            32 if last & 4 == 0 && !matches!(code, 14 | 15 | 26..=28) => {
                let named = self.shares.iter_mut().filter(|s| s.entry == entry);
                named.for_each(|s| s.lent = false);
            }
            33 if code == 1 => {
                let inside = entry.wrapping_sub(self.memory().address) < RINGS as u64;
                let command = if inside { self.word(entry + 12) } else { 0 };
                if command >> 10 & 0x3f == 10 {
                    self.close((command >> 24) as usize);
                }
            }
            _ => {}
        }
    }

    /// A slot was given back.
    fn close(&mut self, slot: usize) {
        if let Some(it) = self.slots.get_mut(slot) {
            *it = Slot::default();
            self.shares[4 * slot..4 * slot + 4]
                .iter_mut()
                .for_each(|s| s.lent = false);
        }
    }

    /// Which endpoint's part of the buffers an address is in: four times the slot, plus its place there.
    fn key(&self, address: u64) -> Option<usize> {
        let place = address.checked_sub(self.buffer().address)?;
        if place >= LARGE as u64 {
            let slot = usize::try_from(place / LARGE as u64).ok()?;
            return (slot <= MOST).then_some(4 * slot + 3);
        }
        let part = match place % 1024 {
            0..512 => 0,
            512..768 => 1,
            _ => 2,
        };
        let key = usize::try_from(place / 1024 * 4 + part).ok()?;
        (key < self.shares.len()).then_some(key)
    }

    /// The controller goes on with everything that it can go on with. So it does more than one thing at once, and
    /// between any two reads of the driver.
    pub(crate) fn go_on(&mut self) {
        if !self.running {
            return;
        }
        if self.lying && self.dice.rarely(60) {
            self.lie();
        }
        if self.news != 0 {
            let port = self.news.trailing_zeros();
            if self.tell([(port + 1) << 24, 0, 34 << 10]) {
                self.news &= self.news - 1;
            }
        }
        if self.stopping && self.dice.rarely(3) {
            // Command Ring Stopped, with the entry at which it would go on.
            self.stopping = !self.say(self.command.0, 24, 0, 33 << 10);
        }
        if self.command.2 && !self.dice.rarely(3) {
            self.commanded();
        }
        for slot in 1..=MOST {
            for lane in 0..3 {
                let Lane {
                    transfer, stopped, ..
                } = self.slots[slot].lanes[lane];
                if transfer.is_some() && !stopped && self.dice.rarely(2) {
                    self.transferred(slot, lane);
                }
            }
        }
    }

    /// The controller tells something that is not so.
    fn lie(&mut self) {
        self.seen.lies += 1;
        let slot = 1 + self.dice.below(MOST as u64) as usize;
        let lane = self.dice.below(3) as usize;
        let code = self.dice.one_of([0, 1, 1, 1, 6, 13, 24, 25, 26]) as u32;
        let left = self.dice.one_of([0, 0, 1, 0xff_ffff]) as u32;
        match self.dice.below(8) {
            0..4 => {
                let transfer = self.slots[slot].lanes[lane].transfer;
                let entry = match transfer {
                    Some(it) if self.dice.rarely(2) => it.data.map_or(it.end, |d| d.2),
                    Some(it) => it.end,
                    // The entry of an earlier one.
                    None => self.slots[slot].lanes[lane].next.wrapping_sub(16),
                };
                self.say(entry, code, left, 32 << 10);
            }
            4 => {
                let entry = wide(self.commands) & !0x3f;
                self.say(entry, code, left, 33 << 10 | (slot as u32) << 24);
            }
            5 => {
                let words = [0; 3].map(|_: u32| self.dice.next() as u32 & !1);
                self.tell(words);
            }
            6 => {
                let port = self.dice.below(PORTS as u64) as usize;
                self.ports[port] = self.dice.next() as u32;
                self.news |= 1 << port;
            }
            _ => self.gone = self.dice.one_of([1, 2, 10, 50]) as u32,
        }
    }

    /// The next command, if there is one.
    fn commanded(&mut self) {
        let (at, cycle, _) = self.command;
        self.ahead(at);
        let last = self.word(at + 12);
        if last & 1 != cycle {
            self.command.2 = false;
            return;
        }
        let input = self.pair(at) & !0xf;
        let slot = (last >> 24) as usize;
        let known = (1..=MOST).contains(&slot) && self.slots[slot].on;
        let mut answer = (1, slot);
        match last >> 10 & 0x3f {
            // A link.
            6 => {
                self.command = (input, cycle ^ (last >> 1 & 1), true);
                return;
            }
            9 => match (1..=self.slots_used.min(MOST as u32) as usize).find(|&s| !self.slots[s].on)
            {
                Some(slot) => {
                    self.slots[slot].on = true;
                    answer.1 = slot;
                }
                None => answer.0 = 9,
            },
            10 if known => {
                let mut lanes = self.slots[slot].lanes.iter();
                let works = lanes.any(|lane| lane.transfer.is_some() && !lane.stopped);
                self.blame(
                    !works,
                    "a slot was given back while an endpoint was at work",
                );
            }
            15 if known => answer.0 = self.halted(slot, last >> 16 & 0x1f),
            11 if known => match self.addressed(slot, input) {
                Some(code) => answer.0 = code,
                // The device does not answer, and the command stays open.
                None => return,
            },
            12 | 13 if known => self.configured(slot, input, last >> 10 & 0x3f == 12),
            // It names a slot that is not in use.
            10..=13 | 15 => answer.0 = 11,
            _ => self.blame(false, "an unknown command"),
        }
        if self.lying && self.dice.rarely(30) {
            answer.1 = self.dice.below(40) as usize;
        }
        if self.say(at, answer.0, 0, 33 << 10 | (answer.1 as u32) << 24) {
            self.seen.commands += 1;
            self.command.0 = at + 16;
            if last >> 10 & 0x3f == 10 {
                // Whether the driver may take the buffers back rests on the event. That it stops is true.
                self.slots[slot] = Slot::default();
            }
        } else if last >> 10 & 0x3f == 9 {
            self.slots[answer.1.min(MOST)].on = false;
        }
    }

    /// An endpoint has to stop. What it was doing stays open, and an event says how far it is.
    fn halted(&mut self, slot: usize, number: u32) -> u32 {
        let mut lanes = self.slots[slot].lanes.iter_mut();
        let Some(lane) = lanes.find(|lane| lane.number == number && number != 0) else {
            // There is no such endpoint.
            return 12;
        };
        if core::mem::replace(&mut lane.stopped, true) {
            return 19;
        }
        if let Some(transfer) = lane.transfer {
            let last = 32 << 10 | (slot as u32) << 24 | number << 16;
            self.say(transfer.end, 26, 0, last);
        }
        1
    }

    /// The ring that an endpoint's context names.
    fn ring(&mut self, context: u64, number: u32) -> Lane {
        let next = self.pair(context + 8);
        self.word(next & !0xf);
        self.ahead(next & !0xf);
        Lane {
            number,
            next: next & !0xf,
            cycle: next as u32 & 1,
            transfer: None,
            stopped: false,
        }
    }

    /// The device in a slot gets an address.
    fn addressed(&mut self, slot: usize, input: u64) -> Option<u32> {
        let size = self.context;
        let flags = self.word(input + 4);
        self.blame(flags & 3 == 3, "a context is missing");
        let route = self.word(input + size) & 0xf_ffff;
        let port = (self.word(input + size + 4) >> 16 & 0xff) as usize;
        let lane = self.ring(input + 2 * size, 1);
        let device = self.device(slot);
        let port = port.wrapping_sub(1);
        self.blame(port < PORTS, "a port that is not served");
        self.scribble(device, 32 * size);
        let Some(place) = self.world.find(port, route) else {
            return Some(4);
        };
        let node = self.world.nodes[place]?;
        if node.kind == Kind::Silent {
            return None;
        }
        self.slots[slot].node = Some((place, node.serial));
        self.slots[slot].lanes[0] = lane;
        Some(1)
    }

    /// The controller learns more about a device.
    fn configured(&mut self, slot: usize, input: u64, all: bool) {
        let size = self.context;
        let flags = self.word(input + 4);
        for number in (2..32).filter(|n| all && flags >> n & 1 != 0) {
            let lane = self.ring(input + (u64::from(number) + 1) * size, number);
            // The driver has two of them at most, and uses the rings in order.
            let part = (lane.next % 4096 - 3072) / 64;
            match self.slots[slot].lanes.get_mut(part as usize) {
                Some(into) if part != 0 => *into = lane,
                _ => self.blame(false, "another ring"),
            }
        }
        let device = self.device(slot);
        self.scribble(device, 32 * size);
    }

    /// A doorbell rang: the entries of an endpoint are read.
    fn rang(&mut self, slot: usize, number: u32) {
        let lanes = self.slots[slot].lanes;
        let Some(lane) = lanes.iter().position(|l| l.number == number && number != 0) else {
            return;
        };
        let Lane {
            mut next,
            mut cycle,
            transfer,
            ..
        } = lanes[lane];
        if transfer.is_some() {
            // Only a controller that lies has the driver think that it was over.
            self.blame(self.lying, "a second transfer at the same endpoint");
        }
        let mut found = Transfer {
            setup: 0,
            data: None,
            end: 0,
            entries: Buffer {
                address: next,
                length: 0,
            },
            sent: false,
        };
        for _ in 0..8 {
            self.ahead(next);
            let last = self.word(next + 12);
            if last & 1 != cycle {
                return;
            }
            let pointer = self.pair(next);
            let size = self.word(next + 8);
            let kind = last >> 10 & 0x3f;
            match kind {
                6 => {
                    (next, cycle) = (pointer & !0xf, cycle ^ (last >> 1 & 1));
                    if found.setup == 0 {
                        found.entries.address = next;
                    }
                    continue;
                }
                2 => {
                    self.blame(last & 0x40 != 0 && size == 8, "a setup without its bytes");
                    found.setup = pointer;
                }
                1 | 3 => {
                    self.blame(last & 0x40 == 0, "data inside of an entry");
                    found.data = Some((pointer, size & 0x1_ffff, next));
                    self.lent(pointer, u64::from(size & 0x1_ffff), next);
                }
                4 => {}
                _ => self.blame(false, "an unknown entry"),
            }
            found.end = next;
            next += 16;
            if kind == 1 || kind == 4 {
                found.entries.length = next.saturating_sub(found.entries.address);
                self.seen.transfers += 1;
                let into = &mut self.slots[slot].lanes[lane];
                (into.next, into.cycle, into.transfer) = (next, cycle, Some(found));
                into.stopped = false;
                return;
            }
        }
        self.blame(false, "a transfer without an end");
    }

    /// The driver lends a buffer to the controller.
    fn lent(&mut self, address: u64, length: u64, entry: u64) {
        let address = self.reached(address);
        let memory = self.buffer();
        let end = address.checked_add(length);
        let inside = memory.address <= address
            && end.is_some_and(|end| end <= memory.address + memory.length);
        self.blame(inside && length != 0, SENT);
        let Some(key) = self.key(address) else {
            return;
        };
        self.blame(
            self.key(address + length - 1) == Some(key),
            "a buffer reaches into another",
        );
        let share = self.shares[key];
        self.blame(!share.lent, "a buffer was lent twice");
        self.blame(share.cleaned || self.line == 0, "a buffer was not cleaned");
        self.shares[key] = Share {
            lent: true,
            entry,
            ..Share::default()
        };
    }

    /// A transfer goes on.
    fn transferred(&mut self, slot: usize, lane: usize) {
        let Slot { node, lanes, .. } = self.slots[slot];
        let Some(mut transfer) = lanes[lane].transfer else {
            return;
        };
        let node = node
            .filter(|&(place, serial)| self.world.nodes[place].is_some_and(|n| n.serial == serial));
        let last = 32 << 10 | (slot as u32) << 24 | lanes[lane].number << 16;
        let mut bytes = [0; 512];
        let answer = match node {
            // It is not there any more.
            None => Some(Err(4)),
            Some(_) if transfer.sent => Some(Ok(0)),
            Some((place, _)) if lane == 0 => self
                .world
                .control(place, transfer.setup, &mut bytes, &mut self.dice)
                .map(|a| a.map_err(|()| 6)),
            Some((place, _)) if self.world.stick(place).is_some() => {
                self.bulk(place, slot, lane);
                return;
            }
            Some((place, _)) => self
                .world
                .news(place, lane, &mut bytes, &mut self.dice)
                .map(|a| a.map_err(|()| 6)),
        };
        let told = match (answer, transfer.data) {
            (None, _) => return,
            (Some(Ok(count)), Some((address, length, entry))) if !transfer.sent => {
                let count = count.min(length as usize);
                self.fill(address, &bytes[..count]);
                let left = length - count as u32;
                transfer.sent = true;
                let code = if left == 0 { 1 } else { 13 };
                if self.say(entry, code, left, last) {
                    // A control transfer has one more event.
                    let more = (lane == 0).then_some(transfer);
                    self.slots[slot].lanes[lane].transfer = more;
                }
                return;
            }
            (Some(Err(code)), Some((_, length, entry))) if !transfer.sent => {
                self.say(entry, code, length, last)
            }
            (Some(Err(code)), _) => self.say(transfer.end, code, 0, last),
            (Some(Ok(_)), _) => self.say(transfer.end, 1, 0, last),
        };
        if told {
            self.slots[slot].lanes[lane].transfer = None;
        }
    }

    /// Data move to a disk, or from it.
    fn bulk(&mut self, place: usize, slot: usize, lane: usize) {
        let Lane {
            number, transfer, ..
        } = self.slots[slot].lanes[lane];
        let Some((address, length, entry)) = transfer.and_then(|t| t.data) else {
            self.blame(false, "a transfer in bulk without data");
            return;
        };
        let from = self.reached(address).wrapping_sub(self.buffer().address);
        if self.room().is_none() {
            return;
        }
        let Some(stick) = self.world.stick(place) else {
            return;
        };
        let (from, count, data) = (from as usize, length as usize, &mut self.data);
        // An odd number is an endpoint that sends.
        let answer = if number % 2 == 1 {
            let put = |at, byte| store(data, from + at, byte);
            stick.sends(count, put, &mut self.dice)
        } else {
            stick.takes(count, |at| load(data, from + at), &mut self.dice)
        };
        let Some(answer) = answer else { return };
        let (code, left) = match answer {
            Err(()) => (6, length),
            Ok(moved) if moved < count => (13, length - moved as u32),
            Ok(_) => (1, 0),
        };
        let last = 32 << 10 | (slot as u32) << 24 | number << 16;
        self.seen.bulk += 1;
        self.say(entry, code, left, last);
        self.slots[slot].lanes[lane].transfer = None;
    }

    /// The controller writes to a buffer.
    fn fill(&mut self, address: u64, bytes: &[u8]) {
        let from = (address - self.buffer().address) as usize;
        for (i, &byte) in bytes.iter().enumerate() {
            store(&mut self.data, from + i, byte);
        }
    }

    /// What a register holds.
    fn held(&mut self, register: u32) -> u32 {
        match register {
            0x4 => (MOST as u32) | 1 << 8 | (PORTS as u32) << 24,
            0x8 => (self.pads as u32) << 27,
            0x10 => 1 | u32::from(self.context == 64) << 2,
            COMMAND => u32::from(self.running),
            STATUS => u32::from(!self.running) | u32::from(self.interrupt) << 3,
            0x1_0008 => 1,
            PORT..0x1_0800 => {
                let port = (register - PORT) as usize / 16;
                self.blame(port < PORTS, "a port that is not served");
                self.ports.get(port).copied().unwrap_or(0)
            }
            _ => {
                self.blame(false, "a register that is not there");
                0
            }
        }
    }
}

/// Where a byte of the memory for buffers is in this program's copy, if it is there.
const fn kept(place: usize) -> usize {
    let (slot, at) = (place / LARGE, place % LARGE);
    if slot == 0 {
        place
    } else if at < LARGEST {
        data_length(MOST) + (slot - 1) * LARGEST + at
    } else {
        usize::MAX
    }
}

fn store(data: &mut [u32], place: usize, byte: u8) {
    let place = kept(place);
    let shift = 8 * (place % 4);
    if let Some(word) = data.get_mut(place / 4) {
        *word = *word & !(0xff << shift) | u32::from(byte) << shift;
    }
}

fn load(data: &[u32], place: usize) -> u8 {
    let place = kept(place);
    let word = data.get(place / 4).copied().unwrap_or(0);
    word.to_le_bytes()[place % 4]
}

impl Machine for Controller {
    fn rings(&self) -> Buffer {
        self.memory()
    }

    fn buffers(&self, number: usize) -> Option<Buffer> {
        (number == 0).then(|| self.buffer())
    }

    fn lines(&self) -> Lines {
        Lines {
            rings: self.line,
            buffers: self.line,
        }
    }

    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.steps += 1;
        match register {
            COMMAND if value & 2 != 0 => {
                self.blame(!self.running, "a reset while it runs");
                self.stop();
                (self.segments, self.interrupt) = (0, false);
                (self.table, self.latched) = ([0; 2], 0);
            }
            COMMAND if value & 1 == 0 => self.stop(),
            COMMAND => {
                if !self.running {
                    self.begin();
                }
            }
            STATUS => self.interrupt &= value & 8 == 0,
            // The driver stops the command that is open.
            COMMANDS if value & 4 != 0 => {
                if self.running && self.command.2 {
                    // Command Aborted. The ring still runs until it says otherwise.
                    self.say(self.command.0, 25, 0, 33 << 10);
                    (self.command.0, self.command.2) = (self.command.0 + 16, false);
                    self.seen.aborted += 1;
                }
                self.stopping = self.running;
            }
            COMMANDS => {
                // It would not hear where the ring goes on. If it lied about that, the driver cannot know.
                self.blame(
                    !self.stopping || self.lying,
                    "a ring that is moved while it runs",
                );
                self.commands[0] = value;
            }
            // It takes no address while the ring runs.
            0x1_001c if self.stopping => {}
            0x1_001c => {
                self.commands[1] = value;
                self.command = (
                    self.aimed(self.commands) & !0x3f,
                    self.commands[0] & 1,
                    false,
                );
            }
            ARRAY => self.array[0] = value,
            0x1_0034 => self.array[1] = value,
            CONFIGURE => {
                self.blame(value as usize <= MOST, "more slots than there are");
                self.slots_used = value;
            }
            PORT..0x1_0800 => {
                let port = (register - PORT) as usize / 16;
                self.blame(port < PORTS, "a port that is not served");
                if let Some(status) = self.ports.get_mut(port) {
                    *status &= !(value & 0xfe_0000);
                    if value & 0x10 != 0 && *status & 1 != 0 {
                        // Its speed is 480 Mbit/s, and it can be used.
                        *status |= 0x20_0c02;
                        self.news |= 1 << port;
                        if let Some(place) = self.world.find(port, 0) {
                            self.world.reset(place);
                        }
                    }
                }
            }
            MANAGEMENT => {}
            SEGMENTS => self.segments = value,
            TABLE => {
                self.table[0] = value;
                self.named(0);
            }
            0x2_0034 => {
                self.table[1] = value;
                self.named(1);
            }
            DEQUEUE => self.dequeue[0] = value,
            0x2_003c => self.dequeue[1] = value,
            DOORBELL => {
                self.blame(self.running, "a doorbell of a controller that stands still");
                self.command.2 = true;
            }
            0x3_0004.. => {
                self.blame(self.running, "a doorbell of a controller that stands still");
                let slot = (register - DOORBELL) as usize / 4;
                self.blame(slot <= MOST, "a slot that is not there");
                self.rang(slot.min(MOST), value);
            }
            _ => self.blame(false, "a register that is not there"),
        }
        Ok(())
    }

    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.steps += 1;
        // What it says of itself is true here, and is read once before all.
        let first = register < COMMAND || register == 0x1_0008;
        if !first && self.dice.rarely(4) {
            self.go_on();
        }
        let mut value = self.held(register);
        if !first && self.gone != 0 {
            self.gone -= 1;
            value = u32::MAX;
        } else if !first && self.lying && self.dice.rarely(500) {
            value = self.dice.next() as u32;
        }
        // When it says that it stands still, and was told to, it is done with all: assumption A3.
        if register == STATUS && value & 1 != 0 && !self.running {
            self.stop();
        }
        Ok(value)
    }

    fn board(&mut self, _: u32, _: u32) -> Result<(), Fault> {
        self.blame(false, "a register of a board that has none");
        Ok(())
    }

    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.steps += 1;
        let place = address.wrapping_sub(self.memory().address) / 4;
        let into = self.rings.get_mut(place as usize);
        let inside = into.is_some() && address.is_multiple_of(4);
        if let Some(into) = into {
            *into = word;
        }
        self.blame(inside, "a descriptor outside of its memory");
        let at = |b: Buffer| b.address <= address && address < b.address + b.length;
        // A transfer that the controller has said to be over can be there still, if it lied.
        let mut lanes = self.slots.iter().flat_map(|slot| &slot.lanes);
        let under = lanes.any(|lane| lane.transfer.is_some_and(|t| at(t.entries)));
        self.blame(
            !under || self.lying,
            "an entry changed under the controller",
        );
        Ok(())
    }

    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        self.steps += 1;
        if self.dice.rarely(10) {
            self.go_on();
        }
        let place = address.wrapping_sub(self.memory().address) / 4;
        let word = self.rings.get(place as usize).copied();
        self.blame(word.is_some(), "a descriptor outside of its memory");
        let mut word = word.unwrap_or(0);
        if self.gone != 0 {
            self.gone -= 1;
            word = u32::MAX;
        }
        let i = (address / 4 % 4) as usize;
        self.reading[i] = word;
        // The last word of an event is read first, and the one with the code after the others.
        if i == 2 {
            self.over(self.reading);
        }
        Ok(word)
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
        self.steps += 1;
        match self.key(buffer.address) {
            Some(key) => {
                self.blame(
                    !self.shares[key].lent,
                    "a buffer was cleaned while it was lent",
                );
                self.shares[key].cleaned = true;
            }
            None => self.blame(false, "another buffer was cleaned"),
        }
        Ok(())
    }

    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.steps += 1;
        match self.key(buffer.address) {
            Some(key) => {
                self.blame(!self.shares[key].lent, "a buffer was refreshed too early");
                self.shares[key].refreshed = true;
            }
            None => self.blame(false, "another buffer was refreshed"),
        }
        Ok(())
    }

    fn take(&mut self, address: u64) -> Result<u32, Fault> {
        self.steps += 1;
        let place = address.wrapping_sub(self.buffer().address) / 4;
        self.blame(
            place < LARGE as u64 / 4,
            "the driver read a caller's buffer",
        );
        let (Some(key), Some(&word)) = (self.key(address), self.data.get(place as usize)) else {
            self.blame(false, "a word outside of the buffers");
            return Ok(0);
        };
        let share = &mut self.shares[key];
        let bit = 1 << (place % 128);
        let (lent, refreshed, twice) = (share.lent, share.refreshed, share.taken & bit != 0);
        share.taken |= bit;
        self.blame(!lent, "a buffer was read while the device may write it");
        self.blame(
            refreshed || self.line == 0,
            "a buffer was read from the cache",
        );
        self.blame(!twice, "a word was read twice");
        Ok(word)
    }

    fn fill(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.steps += 1;
        let place = address.wrapping_sub(self.buffer().address) as usize;
        let key = self.key(address).filter(|_| place < LARGE);
        let Some(key) = key else {
            self.blame(false, "a word written outside of the small buffers");
            return Ok(());
        };
        let share = &mut self.shares[key];
        share.cleaned = false;
        let lent = share.lent;
        self.blame(!lent, "a buffer was written while the device may use it");
        if let Some(into) = self.data.get_mut(place / 4) {
            *into = word;
        }
        Ok(())
    }
}

/// The driver's end of the controller. The user's is the same, where devices are plugged in.
pub(crate) struct Watched<'a>(pub(crate) &'a RefCell<Controller>);

impl Machine for Watched<'_> {
    fn rings(&self) -> Buffer {
        self.0.borrow().rings()
    }
    fn buffers(&self, number: usize) -> Option<Buffer> {
        self.0.borrow().buffers(number)
    }
    fn lines(&self) -> Lines {
        self.0.borrow().lines()
    }
    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.0.borrow_mut().write(register, value)
    }
    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.0.borrow_mut().read(register)
    }
    fn board(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.0.borrow_mut().board(register, value)
    }
    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.0.borrow_mut().put(address, word)
    }
    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        self.0.borrow_mut().get(address)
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
        self.0.borrow_mut().clean(buffer)
    }
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.0.borrow_mut().refresh(buffer)
    }
    fn take(&mut self, address: u64) -> Result<u32, Fault> {
        self.0.borrow_mut().take(address)
    }
    fn fill(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        Machine::fill(&mut *self.0.borrow_mut(), address, word)
    }
}

/// What the caller heard of one device.
#[derive(Clone, Copy, Default)]
struct Heard {
    device: u64,
    /// The keys that are down.
    keys: [u8; 14],
    buttons: u8,
}

/// A disk that the caller can use.
#[derive(Clone, Copy)]
struct Known {
    device: u64,
    block: u64,
    blocks: u64,
    buffer: Buffer,
    /// What it was asked to do, and the number that its first block gets.
    open: Option<(Job, u32)>,
    /// How that ended.
    ended: Option<(Job, u32, Result<(), Why>)>,
    /// It was given up, and is still to be heard as not ready.
    lost: bool,
    /// The numbers of the blocks, as far as they are known.
    kept: [Option<u32>; PLACES],
}

/// What the caller heard.
struct Caller {
    disks: [Option<Known>; DISKS],
    /// Those that cannot be used any more since the last look at them.
    past: [Option<Known>; DISKS],
    devices: [Heard; 2 * MOST],
    acts: usize,
    /// The device that is the first keyboard, which never goes away.
    first: Option<u64>,
    lied_to: bool,
    wrong: Option<&'static str>,
}

impl Caller {
    /// The place for a device: its own, or one of a device that holds nothing.
    fn hear(&mut self, event: Event) {
        if let Act::Disk(news) = event.act {
            if !self.disk(event.device, news) {
                self.wrong = Some("a disk said what it must not say now");
            }
            return;
        }
        self.acts += 1;
        let same = self.devices.iter().position(|d| d.device == event.device);
        let empty = |d: &Heard| d.keys == [0; 14] && d.buttons == 0;
        let place = same.or_else(|| self.devices.iter().position(empty));
        let Some(place) = place else {
            self.wrong = Some("too many devices hold something");
            return;
        };
        if same.is_none() {
            self.devices[place] = Heard {
                device: event.device,
                ..Heard::default()
            };
        }
        if matches!(event.act, Act::KeyDown(key) if FIRST_KEYS.contains(&key)) {
            let first = *self.first.get_or_insert(event.device);
            if first != event.device && !self.lied_to {
                self.wrong = Some("a good device was started again");
            }
        }
        let device = &mut self.devices[place];
        let button = |button| match button {
            Button::Left => 1,
            Button::Right => 2,
            Button::Middle => 4,
        };
        let right = match event.act {
            Act::KeyDown(key) => {
                let free = device.keys.iter().position(|&k| k == 0);
                let new = key > 3 && !device.keys.contains(&key);
                free.map(|free| device.keys[free] = key).is_some() && new
            }
            Act::KeyUp(key) => {
                let down = device.keys.iter().position(|&k| k == key && key != 0);
                down.map(|down| device.keys[down] = 0).is_some()
            }
            Act::ButtonDown(b) => {
                let new = device.buttons & button(b) == 0;
                device.buttons |= button(b);
                new
            }
            Act::ButtonUp(b) => {
                let down = device.buttons & button(b) != 0;
                device.buttons &= !button(b);
                down
            }
            Act::Moved(x, y) => (x, y) != (0, 0),
            Act::Disk(_) => true,
        };
        if !right {
            self.wrong = Some("something went down twice, or up without being down");
        }
    }

    /// A disk has something to say. The answer is whether it may say that now.
    fn disk(&mut self, device: u64, news: DiskNews) -> bool {
        let same = |d: &Option<Known>| d.is_some_and(|d| d.device == device);
        let mine = self.disks.iter_mut().find(|d| same(d));
        match (news, mine) {
            (
                DiskNews::Ready {
                    block,
                    blocks,
                    buffer,
                },
                None,
            ) => {
                let known = Known {
                    device,
                    block,
                    blocks,
                    buffer,
                    open: None,
                    ended: None,
                    lost: false,
                    kept: [None; PLACES],
                };
                let free = self.disks.iter_mut().find(|d| d.is_none());
                free.map(|free| *free = Some(known)).is_some()
                    && matches!(block, 512 | 1024 | 2048 | 4096)
                    && buffer.length == LARGE as u64
            }
            (DiskNews::Done | DiskNews::Failed(_), Some(Some(known))) => {
                let how = match news {
                    DiskNews::Failed(why) => Err(why),
                    _ => Ok(()),
                };
                let open = known.open.take();
                known.lost = how == Err(Why::Lost);
                known.ended = open.map(|(job, number)| (job, number, how));
                open.is_some()
            }
            (DiskNews::NotReady, Some(known)) => {
                let gone = known.take();
                if let Some(free) = self.past.iter_mut().find(|d| d.is_none()) {
                    *free = gone;
                }
                gone.is_some_and(|known| known.open.is_none())
            }
            _ => false,
        }
    }

    /// Whether some device holds exactly these keys and buttons, and which.
    fn holds(&self, keys: [u8; 8], buttons: u8) -> Option<u64> {
        let special = (0..8).filter(|i| keys[0] >> i & 1 != 0).map(|i| 224 + i);
        let all = || {
            special
                .clone()
                .chain(keys[2..].iter().copied().filter(|&k| k != 0))
        };
        let found = self.devices.iter().find(|d| {
            d.buttons == buttons
                && all().all(|k| d.keys.contains(&k))
                && d.keys.iter().filter(|&&k| k != 0).count() == all().count()
        });
        found.map(|d| d.device)
    }
}

/// What was seen in all lives.
#[derive(Default)]
struct Seen {
    counts: Counts,
    acts: usize,
    /// Good devices that were compared at the end.
    good: usize,
    /// Requests of good disks that were done, those that failed, and good disks that could be used at the end.
    done: usize,
    failed: usize,
    disks: usize,
    most_steps: usize,
}

/// How many lives there are. The emulated processor is slower.
const LIVES: u64 = if cfg!(target_os = "none") { 30 } else { 100 };
/// The most accesses, copies and questions in one call of the driver, with room to spare.
const MOST_STEPS: usize = 20_000;

/// How long a device may take.
pub(crate) const LIMITS: Limits = Limits {
    answer: 1_000_000,
    device: 5_000_000,
    disk: 1_000_000,
};

/// One life of a driver. `lied` is a chip that the driver takes for a standard one.
fn life(
    seed: u64,
    lied: Option<Chip>,
    memory: &mut Memory,
    seen: &mut Seen,
) -> Result<(), Failure> {
    let at = seed as usize;
    let mut dice = Dice(!seed);
    let each = dice.one_of([1, 2, 4, 4]) as usize;
    let large = dice.rarely(2);
    let controller = RefCell::new(Controller::new(seed, each, large));
    let mut places = [[0; 80]; DISKS];
    let places: &mut [Disk] = if large { &mut places } else { &mut [] };
    let bits = if controller.borrow().base == 0 {
        32
    } else {
        37
    };
    let chip = match lied {
        Some(chip) => {
            controller.borrow_mut().chip = chip;
            Chip::STANDARD
        }
        None => controller.borrow().chip,
    };
    let driver = Driver::new(
        memory,
        places,
        Watched(&controller),
        chip,
        &Board {
            ports: &[1, 2, 3],
            devices: each as u8,
        },
        bits,
        LIMITS,
    );
    let mut driver = driver.map_err(|_| Failure("a controller was refused", at))?;
    let lying = controller.borrow().lying;
    let mut caller = Caller {
        disks: [None; DISKS],
        past: [None; DISKS],
        devices: [Heard::default(); 2 * MOST],
        acts: 0,
        first: None,
        lied_to: lying,
        wrong: None,
    };
    let mut now = 0;
    // The user is busy, then waits, then takes everything out and waits again.
    for (turns, act, end) in [(1500, true, 0), (4000, false, 1), (2500, false, 2)] {
        if end == 2 {
            let mut controller = controller.borrow_mut();
            let empty = controller.world.clear();
            for port in (0..PORTS).filter(|port| empty >> port & 1 != 0) {
                controller.plugged(port);
            }
        }
        for turn in 0..turns {
            if act && dice.rarely(10) {
                let mut controller = controller.borrow_mut();
                if let Some(port) = controller.world.act(&mut dice, PORTS) {
                    controller.plugged(port);
                }
            }
            if dice.rarely(10) {
                asks(&mut driver, &controller, &mut caller, &mut dice)
                    .map_err(|what| Failure(what, at))?;
            }
            let mut machine = controller.borrow_mut();
            let busy = machine.interrupt;
            machine.go_on();
            drop(machine);
            let wake = driver.wake();
            if wake.is_some_and(|wake| wake <= now) || busy {
                let hear = |event: Event| caller.hear(event);
                driver.poll(now, hear).map_err(|_| Failure("a fault", at))?;
                let mut machine = controller.borrow_mut();
                seen.most_steps = seen.most_steps.max(machine.steps);
                machine.steps = 0;
                if let Some(what) = machine.wrong.or(caller.wrong) {
                    return Err(Failure(what, at));
                }
                for disk in caller.disks.iter_mut().chain(&mut caller.past).flatten() {
                    ended(&machine, disk, seen).map_err(|what| Failure(what, at))?;
                }
                caller.past = [None; DISKS];
            } else if turn % 8 == 7 {
                // Nothing has happened for a while, so the time comes that the driver named.
                now = wake.unwrap_or(now + 1000).min(now + 200_000);
            } else {
                now = (now + dice.below(500)).min(wake.unwrap_or(u64::MAX));
            }
        }
        if end != 0 && !lying {
            let world = &controller.borrow().world;
            compare(world, &caller, (end == 2, large), seen).map_err(|what| Failure(what, at))?;
        }
    }
    let counts = controller.borrow().seen;
    seen.counts.commands += counts.commands;
    seen.counts.transfers += counts.transfers;
    seen.counts.lies += counts.lies;
    seen.counts.aborted += counts.aborted;
    seen.counts.bulk += counts.bulk;
    seen.acts += caller.acts;
    Ok(())
}

/// The good disk that says that it has so many blocks.
fn stick(world: &World, disk: &Known) -> Option<(usize, Stick)> {
    let mut sticks = world.nodes.iter().enumerate().filter_map(|(at, node)| {
        let node = node.filter(|n| n.kind == Kind::Disk)?;
        Some((at, node.stick?))
    });
    sticks.find(|(_, s)| s.blocks == disk.blocks)
}

/// The caller asks one of its disks for something.
fn asks(
    driver: &mut Driver<'_, Watched<'_>>,
    controller: &RefCell<Controller>,
    caller: &mut Caller,
    dice: &mut Dice,
) -> Result<(), &'static str> {
    // It is not done with what it has to say.
    if driver.wake() == Some(0) {
        return Ok(());
    }
    let place = dice.below(DISKS as u64) as usize;
    let Some(disk) = &mut caller.disks[place] else {
        return Ok(());
    };
    let most = LARGEST as u64 / disk.block;
    let half = PLACES as u64 / 2;
    let blocks = 1 + dice.below(most.min(half));
    let first = dice.below(half - blocks + 1);
    let first = if dice.rarely(2) && disk.blocks >= half {
        disk.blocks - half + first
    } else {
        first
    };
    let job = match dice.below(5) {
        0 | 1 => Job::Read { first, blocks },
        2 | 3 => Job::Write { first, blocks },
        _ => Job::Flush,
    };
    let outside = first
        .checked_add(blocks)
        .is_none_or(|end| end > disk.blocks);
    // Requests that must be refused: beyond the end, of no blocks, of too many, and a second one.
    let (job, wrong) = match dice.below(20) {
        0 => {
            let first = disk.blocks - blocks.min(disk.blocks) + 1;
            (Job::Write { first, blocks }, true)
        }
        1 => (Job::Read { first, blocks: 0 }, true),
        2 => {
            let blocks = LARGE as u64 / disk.block + 1;
            (Job::Read { first: 0, blocks }, true)
        }
        _ => (job, job != Job::Flush && outside),
    };
    let number = dice.next() as u32;
    let refused = disk.open.is_some() || disk.lost || wrong;
    if let (Job::Write { blocks, .. }, false) = (job, refused) {
        let mut controller = controller.borrow_mut();
        let from = (disk.buffer.address - controller.buffer().address) as usize;
        for at in 0..(blocks * disk.block) as usize {
            let number = number.wrapping_add((at / disk.block as usize) as u32);
            let word = word(number, at % disk.block as usize / 4);
            store(&mut controller.data, from + at, word.to_le_bytes()[at % 4]);
        }
        let share = controller.key(disk.buffer.address).map(|key| {
            let share = &mut controller.shares[key];
            share.cleaned = false;
            share.lent
        });
        controller.blame(
            share == Some(false),
            "a caller got a buffer back that was lent",
        );
    }
    let answer = driver.submit(disk.device, job).map_err(|_| "a fault")?;
    if (answer == Submitted::Refused) != refused {
        return Err("a request was not judged right");
    }
    if !refused {
        disk.open = Some((job, number));
    }
    Ok(())
}

/// If a request has ended, its buffer is the caller's again. A good disk has done what it says.
fn ended(controller: &Controller, disk: &mut Known, seen: &mut Seen) -> Result<(), &'static str> {
    let Some((job, number, how)) = disk.ended.take() else {
        return Ok(());
    };
    let key = controller.key(disk.buffer.address);
    let share = key.map(|key| controller.shares[key]);
    if share.is_none_or(|share| share.lent) {
        return Err("a request ended while its buffer was lent");
    }
    let Some((at, stick)) = stick(&controller.world, disk).filter(|_| !controller.lying) else {
        return Ok(());
    };
    match how {
        Ok(()) => seen.done += 1,
        Err(_) => seen.failed += 1,
    }
    let from = (disk.buffer.address - controller.buffer().address) as usize;
    let block = disk.block as usize;
    match (job, how) {
        (Job::Read { first, blocks }, Ok(())) => {
            if controller.line != 0 && share.is_some_and(|share| !share.refreshed) {
                return Err("a buffer was given to the caller without a refresh");
            }
            for i in 0..blocks {
                let from = from + i as usize * block;
                let byte = |at| load(&controller.data, from + at);
                let found = u32::from_le_bytes([0, 1, 2, 3].map(byte));
                let whole =
                    (0..block).all(|at| word(found, at / 4).to_le_bytes()[at % 4] == byte(at));
                let kept = stick.place(first + i).and_then(|p| disk.kept.get_mut(p));
                let kept = kept.ok_or("a block that nobody asked for")?;
                if !whole || kept.is_some_and(|kept| kept != found) {
                    return Err("a disk was read wrong");
                }
                *kept = Some(found);
            }
        }
        (Job::Write { first, blocks }, _) => {
            for i in 0..blocks {
                let kept = stick.place(first + i).and_then(|p| disk.kept.get_mut(p));
                let number = number.wrapping_add(i as u32);
                *kept.ok_or("a block that nobody asked for")? = how.ok().map(|()| number);
            }
        }
        _ => {}
    }
    // It fails only what it was asked before the news that its medium was changed.
    let there = controller.world.nodes[at].is_some_and(|n| controller.world.good(n.root));
    match how {
        Ok(()) | Err(Why::Said { key: 6, .. }) => Ok(()),
        Err(Why::Lost) if !there => Ok(()),
        Err(_) => Err("a good disk failed"),
    }
}

/// Every good device is heard as it is, whatever the others do, unless one that lies hangs from the same port of the
/// controller. When everything but the first keyboard is gone, nothing else is held.
fn compare(
    world: &World,
    caller: &Caller,
    (alone, large): (bool, bool),
    seen: &mut Seen,
) -> Result<(), &'static str> {
    for node in world.nodes.iter().flatten() {
        if (node.keys == [0; 8] && node.buttons == 0) || !world.good(node.root) {
            continue;
        }
        caller
            .holds(node.keys, node.buttons)
            .ok_or("a good device is not heard as it is")?;
        seen.good += 1;
    }
    for node in world.nodes.iter().flatten().filter(|_| large) {
        let Some(stick) = node.stick.filter(|_| world.good(node.root)) else {
            continue;
        };
        let mut disks = caller.disks.iter().flatten();
        if !disks.any(|d| d.blocks == stick.blocks && d.block == stick.block) {
            return Err("a good disk cannot be used");
        }
        seen.disks += 1;
    }
    if alone && caller.disks.iter().any(Option::is_some) {
        return Err("a disk is gone, and the caller has not heard it");
    }
    let holding = caller
        .devices
        .iter()
        .filter(|d| d.keys != [0; 14] || d.buttons != 0);
    if alone && holding.count() > 1 {
        return Err("a device is gone, and something is still down");
    }
    Ok(())
}

/// The chip, the ports, how many devices each may have, how many bits an address has, and why that is refused.
type Case<'a> = (Chip, &'a [u8], u8, u64, Option<Refusal>);

/// A controller that says other things of itself, or wishes that cannot be, are refused, with the reason.
fn judges(memory: &mut Memory) -> Result<(), Failure> {
    let mut controller = Controller::new(0, 1, false);
    (controller.base, controller.pads, controller.line) = (0, 0, 0);
    let controller = RefCell::new(controller);
    let many = [1; 33];
    let any = Chip::STANDARD;
    let cases: [Case; 17] = [
        (any, &[1, 2, 3], 4, 32, None),
        (any, &[], 4, 32, Some(Refusal::Ports)),
        (any, &[1, 4], 4, 32, Some(Refusal::Ports)),
        (any, &[2, 1], 4, 32, Some(Refusal::Ports)),
        (any, &many, 1, 32, Some(Refusal::Ports)),
        (any, &[1], 0, 32, Some(Refusal::Devices)),
        (any, &[1, 2], 7, 32, Some(Refusal::Devices)),
        (any, &[1], 1, 31, Some(Refusal::Memory)),
        (any, &[1], 1, 65, Some(Refusal::Reach)),
        (
            Chip { reach: 100, ..any },
            &[1],
            1,
            65,
            Some(Refusal::Memory),
        ),
        (Chip::VL805, &[1], 1, 36, None),
        (Chip::VL805, &[1], 1, 37, Some(Refusal::Reach)),
        (Chip::SHORT, &[1], 1, 32, None),
        (Chip::SHORT, &[1], 1, 33, Some(Refusal::Reach)),
        (Chip::UPD72020X, &[1], 1, 32, None),
        (Chip::UPD72020X, &[1], 1, 33, Some(Refusal::Reach)),
        (any, &[1], 1, 64, None),
    ];
    for (i, (chip, ports, each, bits, refusal)) in cases.into_iter().enumerate() {
        let answer = Driver::new(
            memory,
            &mut [],
            Watched(&controller),
            chip,
            &Board {
                ports,
                devices: each,
            },
            bits,
            LIMITS,
        );
        let found = match answer {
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
    let mut memory = Memory::EMPTY;
    judges(&mut memory)?;
    let mut seen = Seen::default();
    for seed in 0..LIVES {
        life(seed, None, &mut memory, &mut seen)?;
    }
    // The stand-in tells apart a driver that takes such a chip for a standard one, when addresses are long.
    for (i, chip) in [Chip::SHORT, Chip::VL805, Chip::UPD72020X]
        .into_iter()
        .enumerate()
    {
        let caught = (0..10).any(|seed| {
            let answer = life(seed, Some(chip), &mut memory, &mut Seen::default());
            matches!(answer, Err(Failure(what, _)) if what == LED || what == SENT)
        });
        ensure(caught, "a chip with false claims was not noticed", i)?;
    }
    // A life in which nothing happens would show nothing.
    let enough = [
        (seen.counts.commands, 30),
        (seen.counts.transfers, 50),
        (seen.counts.lies, 5),
        (seen.counts.aborted, 1),
        (seen.acts, 20),
        (seen.good, 1),
        (seen.counts.bulk, 50),
        (seen.done, 5),
    ];
    for (i, (found, each)) in enough.into_iter().enumerate() {
        ensure(found as u64 >= each * LIVES / 2, "too little happened", i)?;
    }
    // The emulated processor sees too few lives for these.
    let some = cfg!(target_os = "none") || seen.failed > 0 && seen.disks > 0;
    ensure(some, "no disk was compared", 0)?;
    ensure(seen.most_steps <= MOST_STEPS, "a call does too much", 0)
}
