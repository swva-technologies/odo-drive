// SPDX-License-Identifier: MIT
//! Runs the whole Ethernet driver with controllers that lie, forget, stall and lose their link.
//!
//! The stand-in follows only what the driver told it, by the rules of `OdoDrive.Hardware.Gem`, and checks at every
//! step that this leads to memory which is the driver's and lent. What it answers is another matter: that can be
//! anything. The caller here keeps its own account of requests and buffers.

use core::cell::RefCell;

use odo_drive_core::{Buffer, Fault, Lines, Machine};
use odo_drive_net::{
    Board, Driver, Event, Fix, Job, Memory, Refusal, Refused, Settings, Submitted, Ticket,
};

use crate::dice::Dice;
use crate::vectors::{ensure, Failure};

/// The most descriptors, of all kinds, and the most shares of the memory for buffers.
const ENTRIES: usize = 48;
const SHARES: usize = 12;

/// Registers.
const CONTROL: u32 = 0x00;
const CONFIGURATION: u32 = 0x04;
const STATUS: u32 = 0x08;
const PINS: u32 = 0x0c;
const DMA: u32 = 0x10;
const TRANSMIT_STATUS: u32 = 0x14;
const RECEIVE_STATUS: u32 = 0x20;
const INTERRUPTS: u32 = 0x24;
const ENABLE: u32 = 0x28;
const MANAGEMENT: u32 = 0x34;

/// The two directions.
const IN: usize = 0;
const OUT: usize = 1;

/// The board part of these tests.
const BOARD: Board = Board {
    chip: 9,
    clock: 100,
    pins: 1,
    fixes: &[Fix {
        register: 0x18,
        ask: 0x7007,
        keep: 0xff0f,
        set: 0x8100,
    }],
};
/// What the register that is fixed holds, and what it has to hold then.
const UNFIXED: u16 = 0x1234;
const FIXED: u16 = (UNFIXED & 0xff0f) | 0x8100;

/// How the controller behaves.
#[derive(Clone, Copy, Debug, Default)]
struct Manners {
    /// Once in so many answers, it says anything. 0 stands for never.
    lies: u64,
    /// Once in so many times, it misses that it has something to send.
    forgets: u64,
    /// Once in so many turns, the link goes.
    loses: u64,
    /// Once in so many frames, it does not go on until it is started again.
    stalls: u64,
}

/// What was seen.
#[derive(Clone, Copy, Debug, Default)]
struct Counts {
    frames: [usize; 2],
    lies: usize,
    starts: usize,
    links: usize,
}

/// A descriptor as the driver told it, and what a read finds.
#[derive(Clone, Copy, Debug, Default)]
struct Entry {
    told: [u32; 4],
    found: [u32; 4],
    /// The driver has read that the controller is done with it.
    done: bool,
}

/// A controller, its link chip and the memory that it reaches.
struct Controller {
    dice: Dice,
    manners: Manners,
    base: u64,
    data: u64,
    wide: bool,
    queues: u32,
    ahead: usize,
    clears: bool,
    lines: Lines,
    settings: Settings,
    rings_length: u64,
    data_length: u64,
    entries: [Entry; ENTRIES],
    control: u32,
    configuration: u32,
    dma: u32,
    /// The addresses of the rings, and the upper half of each direction.
    rings: [[u32; 8]; 2],
    highs: [u32; 2],
    enabled: bool,
    interrupts: u32,
    /// Whether it looks for frames to send.
    sending: bool,
    /// Why it does nothing more until it is started again.
    stalled: bool,
    /// Where it is in both rings.
    next: [u64; 2],
    /// The link chip: whether there is a link, whether there was none in between, its answer and one register.
    link: bool,
    lost: bool,
    reply: u16,
    fixed: u16,
    /// Whether the driver has read that nothing is under way to the link chip.
    idle: bool,
    /// 1: told to stop. 2: it said that it was told so. 3: and that nothing goes out any more.
    halt: u8,
    /// Which shares belong to a request, by the account of the caller.
    lent: [bool; SHARES],
    cleaned: Option<Buffer>,
    refreshed: Option<Buffer>,
    seen: Counts,
    steps: usize,
    wrong: Option<&'static str>,
}

impl Controller {
    fn new(seed: u64, manners: Manners) -> Self {
        let mut dice = Dice(seed);
        let wide = !dice.rarely(3);
        let base = if wide { 0x12_3400_0000 } else { 0x0040_0000 };
        let settings = Settings {
            receives: dice.one_of([1, 2, 4, 8]) as u16,
            sends: dice.one_of([1, 2, 5, 8]) as u16,
            buffer: dice.one_of([1536, 2048, 1600]) as u16,
            limit: dice.one_of([20_000, 100_000]),
        };
        let ahead = dice.one_of([0, 2, 8]) as usize;
        let shares = dice.one_of([3, 8, SHARES as u64]);
        let lines = Lines {
            rings: if wide { dice.one_of([0, 16]) } else { 0 },
            buffers: dice.one_of([0, 64, 128, 256]),
        };
        let size = if wide { 16 } else { 8 };
        let count = u64::from(settings.receives + settings.sends) + 2 + ahead as u64;
        Self {
            manners,
            base,
            data: base + 0x20_0000,
            wide,
            queues: dice.one_of([1, 2, 4, 8]) as u32,
            ahead,
            clears: dice.rarely(2),
            lines: Lines {
                buffers: if settings.buffer == 1600 {
                    64
                } else {
                    lines.buffers
                },
                ..lines
            },
            settings,
            rings_length: size * count,
            data_length: shares * u64::from(settings.buffer),
            entries: [Entry::default(); ENTRIES],
            control: 0,
            configuration: 0,
            // Rings that nobody has set lead anywhere.
            dma: 0,
            rings: [[0xdead_beec; 8]; 2],
            highs: [0; 2],
            enabled: false,
            interrupts: 0,
            sending: false,
            stalled: false,
            next: [0; 2],
            link: true,
            lost: true,
            reply: 0,
            fixed: UNFIXED,
            idle: false,
            halt: 0,
            lent: [false; SHARES],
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

    /// The bytes of a descriptor.
    fn size(&self) -> u64 {
        if self.wide {
            16
        } else {
            8
        }
    }

    fn runs(&self) -> bool {
        self.control & 0xc != 0
    }

    /// Where the ring of a queue begins.
    fn ring(&self, way: usize, queue: usize) -> u64 {
        let high = if self.wide { self.highs[way] } else { 0 };
        u64::from(high) << 32 | u64::from(self.rings[way][queue] & !3)
    }

    /// The number of the descriptor at an address. The controller also reads those ahead.
    fn entry(&mut self, address: u64) -> Option<usize> {
        let size = self.size();
        let offset = address.checked_sub(self.base);
        let found = offset.filter(|&offset| {
            offset + size * (1 + self.ahead as u64) <= self.rings_length
                && offset.is_multiple_of(size)
        });
        if found.is_none() {
            self.blame("the controller reads outside of the memory for rings");
        }
        found.map(|offset| (offset / size) as usize)
    }

    /// Whether the driver told that a descriptor is the controller's, and the controller has not said that it is done.
    fn owns(&self, way: usize, i: usize) -> bool {
        let entry = &self.entries[i];
        !entry.done
            && if way == IN {
                entry.told[0] & 1 == 0
            } else {
                entry.told[1] >> 31 == 0
            }
    }

    /// The share that a descriptor of the controller's leads to, all of it checked.
    fn buffer(&mut self, way: usize, i: usize) -> Option<usize> {
        let [first, second, high, _] = self.entries[i].told;
        let high = if self.wide { u64::from(high) << 32 } else { 0 };
        let size = u64::from(self.dma >> 16 & 0xff) * 64;
        let (address, length) = if way == IN {
            (high | u64::from(first & !3), size)
        } else {
            (high | u64::from(first), u64::from(second & 0x3fff))
        };
        let share = u64::from(self.settings.buffer);
        let offset = address.wrapping_sub(self.data);
        let inside = offset < self.data_length && length <= self.data_length - offset;
        if !inside || offset % share + length > share || size != share {
            self.blame("the controller goes outside of the memory for buffers");
            return None;
        }
        Some((offset / share) as usize)
    }

    /// Checks all that the controller may touch now, by what it was told.
    fn follow(&mut self) {
        let long = self.dma >> 30 & 1 != 0;
        let plain = self.dma >> 28 & 3 == 0;
        self.check(long == self.wide && plain, "descriptors of another size");
        for way in [IN, OUT] {
            for queue in 0..self.queues as usize {
                let start = self.ring(way, queue);
                let mut address = start;
                for step in 0.. {
                    let Some(i) = self.entry(address) else { break };
                    if self.owns(way, i) {
                        self.check(queue == 0, "a queue that nobody uses has a buffer");
                        let share = self.buffer(way, i);
                        let lent = share.is_some_and(|share| self.lent[share]);
                        self.check(lent, "the controller has a buffer that is not lent");
                    }
                    let last = if way == IN {
                        self.entries[i].told[0] >> 1 & 1
                    } else {
                        self.entries[i].told[1] >> 30 & 1
                    };
                    if last != 0 {
                        break;
                    }
                    if step == ENTRIES {
                        self.blame("a ring has no end");
                        break;
                    }
                    address += self.size();
                }
            }
        }
    }

    /// Whether this is a moment for something that happens once in so many times.
    fn strikes(&mut self, often: u64) -> bool {
        often != 0 && self.dice.rarely(often)
    }

    /// The controller does something of its own, if it can.
    fn go_on(&mut self) {
        if self.strikes(self.manners.loses) {
            self.link = !self.link;
            self.lost |= !self.link;
        }
        if !self.runs() || self.stalled || !self.link {
            return;
        }
        let way = self.dice.below(2) as usize;
        if self.control >> (2 + way) & 1 == 0 || way == OUT && !self.sending {
            return;
        }
        let Some(i) = self.entry(self.next[way]) else {
            return;
        };
        if !self.owns(way, i) {
            self.sending &= way == IN;
            return;
        }
        if self.strikes(self.manners.stalls) {
            self.stalled = true;
            return;
        }
        let (last, first) = (
            self.entries[i].told[1] >> 30 & 1,
            self.entries[i].told[0] >> 1 & 1,
        );
        let bit = if way == IN { 1 } else { 1 << 31 };
        // This was done before, and the driver has not looked yet.
        if self.entries[i].found[way] & bit != 0 {
            return;
        }
        if way == IN {
            let length = 60 + self.dice.below(1455) as u32;
            self.entries[i].found[1] = 0xc000 | length;
        }
        self.entries[i].found[way] |= bit;
        self.interrupts |= if way == IN { 1 << 1 } else { 1 << 7 };
        self.seen.frames[way] += 1;
        self.next[way] = if (if way == IN { first } else { last }) != 0 {
            self.ring(way, 0)
        } else {
            self.next[way] + self.size()
        };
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

    /// The driver lets the controller run, or stops it.
    fn controls(&mut self, value: u32) {
        let before = self.runs();
        self.control = value & !0x200;
        if self.runs() {
            self.halt = 0;
            if !before {
                self.seen.starts += 1;
                self.stalled = false;
                self.next = [self.ring(IN, 0), self.ring(OUT, 0)];
                let honest = self.seen.lies == 0;
                self.check(
                    self.fixed == FIXED || !honest,
                    "the link chip was not set as the board needs it",
                );
                self.check(
                    self.configuration >> 1 & 1 != 0 || !honest,
                    "only one side can send",
                );
            }
            if value & 0x200 != 0 && !self.strikes(self.manners.forgets) {
                self.sending = true;
            }
            self.follow();
        } else {
            self.halt = 1;
        }
    }

    /// One word to or from the link chip.
    fn chip(&mut self, value: u32) {
        self.check(self.idle, "a word to the link chip before it was idle");
        self.idle = false;
        let register = value >> 18 & 0x1f;
        let well = value >> 23 & 0x1f == BOARD.chip.into() && value & 0x0003_0000 == 0x0002_0000;
        self.check(well, "a word to no link chip");
        match (value >> 28, register) {
            (6, 1) => {
                let now = self.link && !self.lost;
                self.lost = !self.link;
                self.reply = if now { 0x796d } else { 0x7949 };
            }
            (6, 4) => self.reply = 0x01e1,
            (6, 5) => self.reply = 0xcde1,
            (6, 9) => self.reply = 0x0300,
            (6, 10) => self.reply = 0x7c00,
            (6, 0x18) => self.reply = self.fixed,
            (5, 0x18) if value & 0xffff != 0x7007 => self.fixed = value as u16,
            (5, 0x18) => {}
            _ => self.blame("a register of the link chip that nobody needs"),
        }
    }
}

/// The controller, as the driver's machine.
struct Watched<'a>(&'a RefCell<Controller>);

impl Machine for Watched<'_> {
    fn rings(&self) -> Buffer {
        let controller = self.0.borrow();
        Buffer {
            address: controller.base,
            length: controller.rings_length,
        }
    }
    fn buffers(&self, number: usize) -> Option<Buffer> {
        let controller = self.0.borrow();
        (number == 0).then_some(Buffer {
            address: controller.data,
            length: controller.data_length,
        })
    }
    fn lines(&self) -> Lines {
        self.0.borrow().lines
    }

    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        let c = &mut *self.0.borrow_mut();
        c.steps += 1;
        if c.runs() && !matches!(register, CONTROL | 0x2c | ENABLE | INTERRUPTS | MANAGEMENT) {
            c.blame("a register was written while the controller runs");
        }
        match register {
            CONTROL => c.controls(value),
            CONFIGURATION => c.configuration = value,
            PINS | TRANSMIT_STATUS | RECEIVE_STATUS => {}
            DMA => c.dma = value,
            INTERRUPTS => c.interrupts &= !value,
            ENABLE => c.enabled = value != 0,
            0x2c => c.enabled = false,
            MANAGEMENT => c.chip(value),
            0x18 => c.rings[IN][0] = value,
            0x1c => c.rings[OUT][0] = value,
            0x480..=0x498 => c.rings[IN][(register as usize - 0x480) / 4 + 1] = value,
            0x440..=0x458 => c.rings[OUT][(register as usize - 0x440) / 4 + 1] = value,
            0x4d4 => c.highs[IN] = value,
            0x4c8 => c.highs[OUT] = value,
            0x620..=0x638 => {}
            _ => c.blame("a register that is not there was written"),
        }
        Ok(())
    }

    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        let c = &mut *self.0.borrow_mut();
        c.steps += 1;
        c.go_on();
        let truth = match register {
            0x294 => {
                return Ok(((1 << c.queues) - 2) | (u32::from(c.wide) << 23));
            }
            0x280 => return Ok(1 << 9 | 2 << 25 | u32::from(c.clears) << 23),
            0x2a4 => {
                let power = c.ahead.checked_ilog2().unwrap_or(0);
                return Ok(power << 8 | power << 12);
            }
            CONTROL => c.control,
            STATUS => u32::from(!c.dice.rarely(4)) << 2,
            TRANSMIT_STATUS => {
                let goes = c.sending && !c.stalled && c.dice.rarely(3);
                c.sending = goes;
                u32::from(goes) << 3
            }
            INTERRUPTS => {
                let raised = c.interrupts;
                if c.clears {
                    c.interrupts = 0;
                }
                raised
            }
            MANAGEMENT => c.reply.into(),
            _ => {
                c.blame("a register that is not there was read");
                0
            }
        };
        let said = c.say(truth);
        match register {
            STATUS => c.idle = said >> 2 & 1 != 0,
            CONTROL if c.halt == 1 && said == c.control => c.halt = 2,
            TRANSMIT_STATUS if c.halt == 2 && said >> 3 & 1 == 0 => {
                c.halt = 3;
                c.sending = false;
            }
            _ => {}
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
        let size = c.size();
        let offset = address.wrapping_sub(c.base);
        if offset >= c.rings_length || !offset.is_multiple_of(4) {
            return Err(Fault::Address(address));
        }
        let (i, place) = ((offset / size) as usize, (offset % size) as usize / 4);
        let receives = i < c.settings.receives.into();
        let way = usize::from(!receives);
        if c.runs() {
            let taken = c.owns(way, i);
            c.check(!taken, "a descriptor was written that the controller has");
        }
        c.entries[i].told[place] = word;
        c.entries[i].found[place] = word;
        // The word that hands it over is the last.
        if c.runs() && place == way {
            c.entries[i].done = false;
            let handed = c.owns(way, i);
            c.check(handed, "a descriptor was written for nothing");
            if let Some(share) = c.buffer(way, i) {
                let taken = core::mem::replace(&mut c.lent[share], true);
                c.check(!taken, "two requests have one buffer");
                let [low, second, ..] = c.entries[i].told;
                let length = if receives {
                    u32::from(c.settings.buffer)
                } else {
                    second & 0x3fff
                };
                let cleaned = c.cleaned.take().is_some_and(|b| {
                    let from = (u64::from(low & !3)).checked_sub(b.address & 0xffff_ffff);
                    from.is_some_and(|from| from + u64::from(length) <= b.length)
                });
                c.check(cleaned, "a buffer was handed over that was not cleaned");
                let whole = !receives || second == 0;
                let framed = receives || second & 0x3fff_c000 & !(1 << 30) == 1 << 15;
                c.check(whole && framed, "a descriptor says too much");
            }
        } else if !c.runs() {
            c.entries[i].done = false;
        }
        Ok(())
    }

    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        let c = &mut *self.0.borrow_mut();
        c.steps += 1;
        c.go_on();
        let size = c.size();
        let offset = address.wrapping_sub(c.base);
        if offset >= c.rings_length || !offset.is_multiple_of(4) {
            return Err(Fault::Address(address));
        }
        let (i, place) = ((offset / size) as usize, (offset % size) as usize / 4);
        let said = c.say(c.entries[i].found[place]);
        let way = usize::from(i >= c.settings.receives.into());
        let bit = if way == IN { 1 } else { 1 << 31 };
        if place == way && said & bit != 0 && c.owns(way, i) {
            c.entries[i].done = true;
        }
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
    share: usize,
    /// The length of a frame that is sent.
    sends: Option<u64>,
    since: u64,
    finished: bool,
    /// A frame came in.
    came: bool,
}

/// The caller's own account.
struct Caller<'a> {
    controller: &'a RefCell<Controller>,
    open: [Option<Open>; SHARES],
    /// Requests that ended well and badly.
    ends: [usize; 2],
    /// The highest ticket.
    last: Option<u64>,
    /// How long a frame took to be sent at most.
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
                open.came = open.sends.is_none();
                let right = match open.sends {
                    Some(sent) => length == sent,
                    None => (14..=controller.settings.buffer.into()).contains(&length),
                };
                if !right {
                    self.wrong = Some("a frame has another length");
                }
            }
            if open.sends.is_some() {
                self.slowest = self.slowest.max(self.now - open.since);
            }
            return;
        }
        if !open.finished {
            self.wrong = Some("a buffer came back before its request ended");
        }
        // The controller must have said that it is done with this one, or that it has stopped.
        let share = open.share;
        let size = u64::from(controller.settings.buffer);
        let address = controller.data + size * share as u64;
        // The caller may look at a frame at once, so the cache has to be refreshed before.
        let whole = Buffer {
            address,
            length: size,
        };
        if open.came && controller.refreshed.take() != Some(whole) {
            self.wrong = Some("a frame came back before its buffer was refreshed");
        }
        let receives = usize::from(controller.settings.receives);
        let all = receives + usize::from(controller.settings.sends);
        let still = controller.halt != 3
            && (0..all).any(|i| {
                let way = usize::from(i >= receives);
                let first = controller.entries[i].told[0];
                controller.owns(way, i)
                    && (u64::from(first & !3)).wrapping_sub(address & 0xffff_ffff) < size
            });
        if still {
            self.wrong = Some("a buffer came back while the controller has it");
        }
        controller.lent[share] = false;
        *place = None;
    }

    fn is_free(&self, share: usize) -> bool {
        !self.open.iter().flatten().any(|open| open.share == share)
    }

    /// How many requests of this kind are open.
    fn count(&self, sends: bool) -> usize {
        let open = self.open.iter().flatten();
        open.filter(|open| open.sends.is_some() == sends).count()
    }
}

/// What was seen in all lives.
#[derive(Default)]
struct Seen {
    counts: Counts,
    ends: [usize; 2],
    refused: usize,
    most_steps: usize,
}

/// How many lives there are. The emulated processor is slower.
const LIVES: u64 = if cfg!(target_os = "none") { 40 } else { 200 };
/// The most accesses in one call of the driver, with room to spare.
const MOST_STEPS: usize = 2_000;

/// A driver at work.
struct Port<'a> {
    driver: Driver<'a, Watched<'a>>,
    caller: Caller<'a>,
    dice: Dice,
    refused: usize,
    most_steps: usize,
}

impl Port<'_> {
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

    /// Hands over a request, mostly one that makes sense, and knows what has to become of it.
    fn submit(&mut self) -> Result<(), &'static str> {
        // Sometimes the caller has not called for a while. Then it cannot know whether there is room.
        let late = self.dice.rarely(4);
        if late {
            let wake = self.driver.wake().unwrap_or(0);
            let now = self.caller.now;
            self.caller.now = (now + self.dice.below(1_000_000)).min(wake.max(now));
        } else {
            self.poll()?;
        }
        let (settings, data, all) = {
            let c = self.caller.controller.borrow();
            (c.settings, c.data, c.data_length)
        };
        let size = u64::from(settings.buffer);
        let mut share = self.dice.below(all / size) as usize;
        let start = data + size * share as u64;
        let sends = self.dice.rarely(2);
        let bad = self.dice.rarely(8);
        let (job, right) = if sends {
            let (skip, length) = if bad {
                (
                    self.dice.one_of([0, size - 20, size]),
                    self.dice.one_of([13, 1515, 1514, u64::MAX]),
                )
            } else {
                (self.dice.below(5), 14 + self.dice.below(1501))
            };
            let right = (14..=1514).contains(&length) && skip % size + length <= size;
            // The whole size further on is the next share, if there is one.
            share += usize::from(skip == size);
            let address = start + skip;
            (Job::Send(Buffer { address, length }), right)
        } else {
            let (address, length) = if bad {
                (
                    start + self.dice.one_of([0, 64, 1 << 33]),
                    size - self.dice.one_of([64, 1]),
                )
            } else {
                (start, size)
            };
            (Job::Receive(Buffer { address, length }), !bad)
        };
        let ring = usize::from(if sends {
            settings.sends
        } else {
            settings.receives
        });
        let room = self.caller.count(sends) < ring;
        let there = size * (share as u64 + 1) <= all;
        let good = right && there;
        let ready = room && self.caller.is_free(share) && self.driver.link().is_some();
        let now = self.caller.now;
        let caller = &mut self.caller;
        let submitted = self
            .driver
            .submit(now, job, |event| caller.hear(event))
            .map_err(|_| "a fault")?;
        match submitted {
            Submitted::Accepted(ticket) => {
                if !good || !late && !ready || !self.caller.is_free(share) {
                    return Err("a request was taken that cannot be");
                }
                if self.caller.last.is_some_and(|last| ticket.0 <= last) {
                    return Err("a ticket was given out twice");
                }
                self.caller.last = Some(ticket.0);
                let open = Open {
                    ticket,
                    share,
                    sends: match job {
                        Job::Send(frame) => Some(frame.length),
                        Job::Receive(_) => None,
                    },
                    since: now,
                    finished: false,
                    came: false,
                };
                let free = self.caller.open.iter_mut().find(|open| open.is_none());
                *free.ok_or("more requests than buffers")? = Some(open);
            }
            Submitted::Refused if good && ready && !late => {
                return Err("a good request was refused");
            }
            Submitted::Refused => self.refused += 1,
        }
        self.look()
    }

    /// Waits for a reason to call the driver, and calls it.
    fn turn(&mut self) -> Result<(), &'static str> {
        let wake = self.driver.wake().unwrap_or(0);
        let mut raised = false;
        for _ in 0..self.dice.below(6) {
            let mut controller = self.caller.controller.borrow_mut();
            controller.go_on();
            raised |= controller.enabled && controller.interrupts != 0;
        }
        self.caller.now = if raised {
            (self.caller.now + self.dice.below(40)).min(wake.max(self.caller.now))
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
            forgets: 3,
            ..Manners::default()
        }
    } else {
        Manners {
            lies: dice.one_of([0, 10, 50, 300]),
            forgets: dice.one_of([0, 2]),
            loses: dice.one_of([0, 100, 2000]),
            stalls: dice.one_of([0, 20, 100]),
        }
    };
    let controller = RefCell::new(Controller::new(seed, manners));
    let bits = if controller.borrow().wide { 40 } else { 32 };
    let settings = controller.borrow().settings;
    let driver = Driver::new(memory, Watched(&controller), &BOARD, bits, settings);
    let driver = driver.map_err(|_| "a controller was refused")?;
    let caller = Caller {
        controller: &controller,
        open: [None; SHARES],
        ends: [0; 2],
        last: None,
        slowest: 0,
        now: 0,
        wrong: None,
    };
    let mut port = Port {
        driver,
        caller,
        dice,
        refused: 0,
        most_steps: 0,
    };
    for _ in 0..800 {
        if port.dice.rarely(2) {
            port.submit()?;
        }
        let before = port.driver.link().is_some();
        port.turn()?;
        let after = port.driver.link().is_some();
        controller.borrow_mut().seen.links += usize::from(after && !before);
        if before && !after && controller.borrow().halt == 0 {
            return Err("there is no link, and the controller goes on");
        }
    }
    if good && port.caller.ends[1] != 0 {
        return Err("a good controller failed");
    }
    if port.caller.slowest > settings.limit + 1000 {
        return Err("sending took too long");
    }
    // From now on it is as it should be, and the driver has to find that out.
    {
        let c = &mut *controller.borrow_mut();
        c.manners = Manners::default();
        (c.link, c.stalled) = (true, false);
    }
    let end = port.caller.now + 5_000_000;
    while port.caller.now < end {
        port.turn()?;
    }
    if port.driver.link().is_none() {
        return Err("the driver did not start again");
    }
    if port.caller.count(true) != 0 {
        return Err("a frame was never sent");
    }
    let counts = controller.borrow().seen;
    for way in [IN, OUT] {
        seen.counts.frames[way] += counts.frames[way];
        seen.ends[way] += port.caller.ends[way];
    }
    seen.counts.lies += counts.lies;
    seen.counts.starts += counts.starts;
    seen.counts.links += counts.links;
    seen.refused += port.refused;
    seen.most_steps = seen.most_steps.max(port.most_steps);
    Ok(())
}

/// A controller that says other things of itself, or wishes that cannot be, are refused, with the reason.
fn judges(memory: &mut Memory) -> Result<(), Failure> {
    type Change = fn(&mut Controller, &mut Board, &mut u64);
    let cases: [(Change, Option<Refusal>); 12] = [
        (|_, _, _| {}, None),
        (|c, _, _| c.queues = 9, Some(Refusal::Queues)),
        (|_, _, bits| *bits = 40, Some(Refusal::Reach)),
        (|c, _, _| c.settings.receives = 0, Some(Refusal::Sizes)),
        (|c, _, _| c.settings.sends = 257, Some(Refusal::Sizes)),
        (|c, _, _| c.settings.buffer = 1500, Some(Refusal::Sizes)),
        (|_, b, _| b.chip = 32, Some(Refusal::Board)),
        (|_, b, _| b.clock = 0, Some(Refusal::Board)),
        (|c, _, _| c.lines.rings = 64, Some(Refusal::Memory)),
        (|c, _, _| c.data = c.base, Some(Refusal::Memory)),
        (|c, _, _| c.rings_length -= 1, Some(Refusal::Room)),
        (|c, _, _| c.data_length = 1000, Some(Refusal::Room)),
    ];
    for (i, (change, refusal)) in cases.into_iter().enumerate() {
        let mut controller = Controller::new(0, Manners::default());
        (controller.wide, controller.base, controller.data) = (false, 0x10_0000, 0x20_0000);
        (controller.lines.rings, controller.lines.buffers) = (0, 0);
        controller.ahead = 0;
        let settings = &mut controller.settings;
        (settings.receives, settings.sends, settings.buffer) = (4, 4, 1536);
        (controller.rings_length, controller.data_length) = (80, 6000);
        let (mut board, mut bits) = (BOARD, 32);
        change(&mut controller, &mut board, &mut bits);
        let settings = controller.settings;
        let controller = RefCell::new(controller);
        let found = match Driver::new(memory, Watched(&controller), &board, bits, settings) {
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
    let mut memory = [0; odo_drive_net::ROOM];
    judges(&mut memory)?;
    let mut seen = Seen::default();
    for seed in 0..LIVES {
        life(seed, &mut memory, &mut seen).map_err(|what| Failure(what, seed as usize))?;
    }
    // A life in which nothing happens would show nothing.
    let enough = [
        (seen.counts.frames[IN], 50),
        (seen.counts.frames[OUT], 50),
        (seen.counts.lies, 5),
        (seen.counts.starts, 3),
        (seen.counts.links, 2),
        (seen.ends[0], 100),
        (seen.ends[1], 5),
        (seen.refused, 20),
    ];
    for (i, (found, each)) in enough.into_iter().enumerate() {
        ensure(found as u64 >= each * LIVES, "too little happened", i)?;
    }
    ensure(seen.most_steps <= MOST_STEPS, "a call does too much", 0)
}
