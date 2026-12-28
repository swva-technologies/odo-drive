// SPDX-License-Identifier: MIT
//! The whole SD card driver against controllers and cards that lie, stall and go away.
//!
//! [`Controller`] stands in for registers and shared memory. It plays a card that works, breaks off at some
//! point, and answers with nonsense, silence or the ones of a device that is gone. At each command that moves
//! blocks it walks the table by itself, as `OdoDrive/Hardware/Sdhci/Spec.lean` says, and compares every address with
//! what the caller lent. [`hears`] checks what the caller was promised.

use core::cell::RefCell;

use odo_drive_core::{Buffer, Fault, Layout, Lines, Machine, Width};
use odo_drive_sd::{
    Board, Driver, Heard, Job, Memory, Refusal, Refused, Sdhci, Slot, Submitted, Supply, Ticket,
    MOST_BUFFERS, PLAIN, ROOM,
};

use crate::dice::Dice;
use crate::vectors::{ensure, Failure};

/// How a controller answers.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Manner {
    /// As a card that works.
    Good,
    /// So most of the time, and with a random number otherwise.
    Odd,
    /// With random numbers.
    Wild,
    /// With zeros: nothing ever happens.
    Silent,
    /// With ones: it is not there.
    Gone,
}

/// How many bytes the memory for descriptors has: enough for 128 long ones.
const TABLE: u64 = 12 * MOST_BUFFERS as u64;
/// What is wrong if the controller finds a table or a buffer elsewhere.
const ASTRAY: &str = "the controller was sent to other memory";
/// How many blocks the card has.
const BLOCKS: u64 = 4096 * 1024;

/// What the caller asked for: where on the card, and which buffers.
#[derive(Clone, Copy)]
struct Asked {
    write: bool,
    first: u64,
    blocks: u64,
    buffers: [Buffer; MOST_BUFFERS],
    count: usize,
}

impl Asked {
    fn buffers(&self) -> &[Buffer] {
        self.buffers.get(..self.count).unwrap_or_default()
    }
}

/// The stand-in.
struct Controller {
    dice: Dice,
    manner: Manner,
    /// After so many reads it changes its manner.
    until: u64,
    long: bool,
    /// How many bits of an address it uses. It says that it takes all 64.
    reach: u32,
    line: u64,
    /// Where all its memory begins.
    base: u64,
    table: [u32; TABLE as usize / 4],
    /// What the registers hold that say where to go.
    registers: [u32; 0x60 / 4],
    /// Whether time was let pass since the last write to them.
    paused: bool,
    /// How many microseconds passed in this way since the last look.
    waited: u32,
    /// Whether it was told to reset itself, and did not say yet that it has.
    resetting: bool,
    /// The interrupt status, and the number of the last command.
    status: u32,
    index: u32,
    /// Words of the data port that were read.
    port: u32,
    /// What the controller says of its modes at 1.8 volts, its clock in MHz, and whether the slot can be switched.
    modes: u32,
    clock: u32,
    slot: Slot,
    /// What the slot gives the card.
    supply: Supply,
    /// The fastest speed of the card by its number, and how many blocks it takes to tune the controller.
    fastest: u32,
    blocks: u32,
    tuned: u32,
    /// The request that is being handed over or is open.
    asked: Option<Asked>,
    /// Whether it may still touch the buffers of that request.
    moving: bool,
    /// How many buffers were cleaned and refreshed for it.
    cleaned: usize,
    refreshed: usize,
    /// What the card last answered to a command that moves blocks or asks how it is.
    answered: u32,
    /// How many times it was asked for something since the last look.
    steps: usize,
    transfers: usize,
    /// How many of these were at 1.8 volts, and tuned.
    lowered: usize,
    /// The first thing that was wrong.
    wrong: Option<&'static str>,
}

/// Whether this is a register that the driver may use, by the layout of the real registers: a whole word, because some
/// controllers take nothing else.
fn fits(register: u32) -> bool {
    Sdhci
        .place(register)
        .is_some_and(|place| place.width == Width::Word && place.offset == register as usize)
        && register.is_multiple_of(4)
}

impl Controller {
    fn new(seed: u64) -> Self {
        let mut dice = Dice(seed);
        let long = dice.rarely(2);
        let base = if long { 0x10_0000_0000 } else { 0 };
        // In some lives the first range for buffers has such a line in it, 0x1100 bytes after its start.
        let base = base + dice.one_of([0, 0, STRETCH - 0x10_1100]);
        Self {
            manner: Manner::Good,
            until: dice.one_of([10, 100, 300, 1000, 100_000]),
            long,
            reach: match (seed % 2, long) {
                (0, _) => 64,
                (_, true) => 37,
                (_, false) => 32,
            },
            line: dice.one_of([0, 64]),
            base,
            table: [0; TABLE as usize / 4],
            registers: [0; 0x60 / 4],
            paused: true,
            waited: 0,
            resetting: false,
            status: 0,
            index: 0,
            port: 0,
            modes: dice.one_of([0, 5, 5, 7, 7, 7]) as u32,
            clock: 1 + dice.below(200) as u32,
            slot: if dice.rarely(6) {
                Slot::Fixed
            } else {
                Slot::Switched
            },
            supply: Supply::High,
            fastest: dice.one_of([1, 2, 3, 3]) as u32,
            blocks: dice.one_of([1, 1, 40, 41]) as u32,
            tuned: 0,
            asked: None,
            moving: false,
            cleaned: 0,
            refreshed: 0,
            answered: 0,
            steps: 0,
            transfers: 0,
            lowered: 0,
            wrong: None,
            dice,
        }
    }

    fn blame(&mut self, holds: bool, what: &'static str) {
        if !holds && self.wrong.is_none() {
            self.wrong = Some(what);
        }
    }

    /// The ranges for buffers.
    fn range(&self, number: usize) -> Buffer {
        Buffer {
            address: self.base + 0x10_0000 * (1 + 2 * number as u64),
            length: 0x10_0000,
        }
    }

    fn register(&self, register: u32) -> u32 {
        self.registers[register as usize / 4]
    }

    /// Host Control 2: at which level and speed the signals are.
    fn signals(&self) -> u32 {
        self.register(0x3c) >> 16
    }

    /// By how much the clock is divided, or `None` if the card has none.
    fn divisor(&self) -> Option<u32> {
        let clock = self.register(0x2c);
        let half = clock >> 8 & 0xff | (clock >> 6 & 3) << 8;
        (clock & 5 == 5).then_some(if half == 0 { 1 } else { 2 * half })
    }

    /// Whether the card's clock is above 400 kHz. If it is not, a write needs time.
    fn fast(&self) -> bool {
        self.divisor().is_some_and(|by| 10 * self.clock > 4 * by)
    }

    /// Whether every command finds the card with power, and both ends of the wires at one level and not too fast.
    fn supplied(&mut self) {
        let control = self.signals();
        let low = control >> 3 & 1 == 1;
        let right = match self.supply {
            Supply::Off => false,
            Supply::High => !low,
            Supply::Low => low,
        };
        self.blame(right, "a command at another level than the slot's");
        let most = match (low, control & 7, self.register(0x28) & 4) {
            (false, _, 0) | (true, 0, _) => 25,
            (false, ..) | (true, 1, _) => 50,
            (true, 2, _) => 100,
            // Only if it has SDR104.
            (true, 3, _) if self.modes & 2 != 0 => 208,
            _ => 0,
        };
        let within = self.divisor().is_some_and(|by| self.clock <= by * most);
        self.blame(within, "a clock that is off or too fast");
        let power = self.register(0x28) >> 8 & 0xf;
        self.blame(power == 0xf, "a command without power");
    }

    /// Where the controller goes with an address: it loses the bits that it cannot use.
    fn reached(&self, address: u64) -> u64 {
        address & (u64::MAX >> (64 - self.reach))
    }

    /// The word of the table at an address, if it is in the memory for descriptors.
    fn word(&self, address: u64) -> Option<u32> {
        let offset = address.checked_sub(self.rings().address)?;
        let place = usize::try_from(offset / 4).ok()?;
        self.table
            .get(place)
            .copied()
            .filter(|_| offset.is_multiple_of(4))
    }

    /// Goes through the table as the standard says, and returns how many bytes it names. `None` if an entry or
    /// a buffer is not where it may be.
    fn walk(&self) -> Option<u64> {
        let kind = self.register(0x28) >> 3 & 3;
        let long = kind == 3;
        let mut entry = u64::from(self.register(0x58));
        if long {
            entry |= u64::from(self.register(0x5c)) << 32;
        }
        // One that has only short addresses takes long entries for others.
        if kind < 2 || long && self.reach <= 32 {
            return None;
        }
        entry = self.reached(entry);
        let mut bytes = 0;
        loop {
            let word = self.word(entry)?;
            let mut address = u64::from(self.word(entry + 4)?);
            if long {
                address |= u64::from(self.word(entry + 8)?) << 32;
            }
            address = self.reached(address);
            let length = u64::from(match word >> 16 {
                0 => 0x1_0000,
                length => length,
            });
            // Valid, and one that moves data.
            if word & 1 == 0 || word >> 4 & 3 != 2 {
                return None;
            }
            if across(address, length) {
                return None;
            }
            let lent = self.asked.as_ref()?.buffers();
            lent.iter()
                .find(|b| b.address <= address && address + length <= b.address + b.length)?;
            bytes += length;
            if word & 2 != 0 {
                return Some(bytes);
            }
            entry += if long { 12 } else { 8 };
        }
    }

    /// A command that moves blocks by way of the table.
    fn transfer(&mut self) {
        let bytes = self.walk();
        let (size, blocks) = (self.register(0x04) & 0xffff, self.register(0x04) >> 16);
        let blocks = u64::from(blocks);
        self.blame(size == 512, "blocks of another size");
        self.blame(bytes.is_some(), ASTRAY);
        self.blame(
            bytes == Some(512 * blocks),
            "the table and the count differ",
        );
        if let Some(asked) = self.asked {
            let write = self.index == 25;
            self.blame(
                (self.register(0x08).into(), blocks, write)
                    == (asked.first, asked.blocks, asked.write),
                "other blocks than were asked for",
            );
            let owed = if self.line == 0 { 0 } else { asked.count };
            self.blame(self.cleaned == owed, "a buffer was not cleaned");
        }
        self.moving = true;
        self.transfers += 1;
        self.lowered += usize::from(self.signals() & 0x8a == 0x8a);
    }

    /// What a card that works says.
    fn good(&mut self, register: u32) -> u32 {
        match (register, self.index) {
            (0x2c, _) => self.register(0x2c) | 2,
            (0x30, _) => self.status,
            // After command 11 the card holds the lines low until its clock runs again.
            (0x24, 11) if self.register(0x2c) & 4 == 0 => 0x0f_0000,
            (0x24, _) => 0xff_0000,
            (0x3c, _) => self.register(0x3c),
            (0x20, _) => {
                self.port += 1;
                // All were fetched.
                if self.port == 16 {
                    self.status |= 2;
                }
                let wish = self.register(0x08) & 0xf;
                if self.port == 5 && wish <= self.fastest {
                    wish
                } else {
                    0
                }
            }
            (0x10, 8) => 0x1aa,
            // It takes 1.8 volts if it is asked.
            (0x10, 41) => 0xc0ff_8000 | self.register(0x08) & 1 << 24,
            (0x10, 3) => 0xaaaa_0000,
            (0x10, 13) => 0x900,
            // A card may say that it was led outside when it was stopped after its last block.
            (0x1c, 18 | 25)
                if self
                    .asked
                    .is_some_and(|asked| asked.first.wrapping_add(asked.blocks) == BLOCKS) =>
            {
                0x8000_0900
            }
            // Who it is.
            (_, 2) => 0x1b53_4d45,
            // 4 million blocks.
            (0x14, 9) => 4095 << 8,
            (0x1c, 9) => 0x40_0e00,
            _ => 0x900,
        }
    }
}

impl Machine for Controller {
    fn rings(&self) -> Buffer {
        Buffer {
            address: self.base + 0x1_0000,
            length: TABLE,
        }
    }

    fn buffers(&self, number: usize) -> Option<Buffer> {
        (number < 2).then(|| self.range(number))
    }

    fn lines(&self) -> Lines {
        Lines {
            rings: self.line,
            buffers: self.line,
        }
    }

    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.steps += 1;
        self.blame(
            fits(register),
            "a register that is not there, or not a whole word",
        );
        self.blame(
            self.fast() || self.paused,
            "a write that came too soon after another",
        );
        self.paused = false;
        match register {
            0x2c if value & 1 << 24 != 0 => {
                self.registers = [0; 0x60 / 4];
                self.status = 0;
                self.resetting = true;
            }
            0x30 => self.status &= !value,
            _ => self.registers[register as usize / 4] = value,
        }
        if register == 0x0c {
            self.supplied();
            self.index = value >> 24 & 0x3f;
            self.port = 0;
            let data = value & 1 << 21 != 0;
            if data && value & 1 != 0 {
                self.transfer();
            }
            if self.index == 19 {
                self.tuned += 1;
                if self.tuned >= self.blocks {
                    self.registers[0x3c / 4] = self.register(0x3c) & !0x40_0000 | 0x80_0000;
                }
            } else {
                self.tuned = 0;
            }
            // Complete, the data were moved, and there are some to fetch.
            let fetch = matches!(self.index, 6 | 19) && data;
            self.status |= if fetch { 0x21 } else { 3 };
        }
        Ok(())
    }

    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.steps += 1;
        self.blame(
            fits(register),
            "a register that is not there, or not a whole word",
        );
        self.until = self.until.saturating_sub(1);
        if self.until == 0 {
            self.manner = [
                Manner::Odd,
                Manner::Odd,
                Manner::Good,
                Manner::Wild,
                Manner::Silent,
                Manner::Gone,
            ][self.dice.below(6) as usize];
            self.until = match self.manner {
                Manner::Good | Manner::Odd => self.dice.one_of([100, 1000]),
                _ => self.dice.one_of([1, 10, 50]),
            };
        }
        // It says what it says of itself only once, and that is true here.
        let good = match register {
            0x40 => 0x112900b2 + (self.clock << 8),
            0x44 => self.modes,
            0xfc => 2 << 16,
            _ => self.good(register),
        };
        let word = self.dice.next() as u32;
        let value = match self.manner {
            _ if matches!(register, 0x40 | 0x44 | 0xfc) => good,
            Manner::Good => good,
            Manner::Odd if self.dice.below(20) != 0 => good,
            // One thing went wrong, or a word that means nothing.
            Manner::Odd if word & 1 == 0 => 0x900 | 1 << (12 + word % 20),
            Manner::Odd | Manner::Wild => word,
            Manner::Silent => 0,
            Manner::Gone => u32::MAX,
        };
        if matches!((register, self.index), (0x1c, 18 | 25) | (0x10, 13)) {
            self.answered = value;
        }
        // When it says so, it is done with the buffers: assumption A3 of `docs/THREAT_MODEL.md`.
        let reset = register == 0x2c && self.resetting && value & 1 << 24 == 0;
        if reset {
            self.resetting = false;
        }
        if reset || register == 0x30 && value & 2 != 0 {
            self.moving = false;
        }
        Ok(value)
    }

    fn pause(&mut self, microseconds: u32) -> Result<(), Fault> {
        // Four periods of 400 kHz.
        self.paused |= microseconds >= 10;
        self.waited += microseconds;
        Ok(())
    }

    fn board(&mut self, _: u32, _: u32) -> Result<(), Fault> {
        self.blame(false, "a register of a board that has none");
        Ok(())
    }

    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.steps += 1;
        self.blame(!self.moving, "the table changed under the controller");
        self.blame(
            self.word(address).is_some(),
            "a descriptor outside of its memory",
        );
        let place = address.wrapping_sub(self.rings().address) / 4;
        if let Some(place) = self.table.get_mut(place as usize) {
            *place = word;
        }
        Ok(())
    }

    fn get(&mut self, _: u64) -> Result<u32, Fault> {
        self.blame(false, "this driver has no descriptor to read");
        Ok(0)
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
        let lent = self.asked.as_ref().map_or(&[][..], Asked::buffers);
        let right = lent.get(self.cleaned) == Some(&buffer) && !self.moving;
        self.blame(right, "another buffer was cleaned");
        self.cleaned += 1;
        Ok(())
    }

    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.steps += 1;
        let lent = self.asked.as_ref().map_or(&[][..], Asked::buffers);
        let right = lent.get(self.refreshed) == Some(&buffer) && !self.moving;
        self.blame(right, "another buffer was refreshed, or too early");
        self.refreshed += 1;
        Ok(())
    }
}

/// The driver's end of the controller. The caller's is the same controller, where it says what it lends and looks
/// at what was done.
struct Watched<'a>(&'a RefCell<Controller>);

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
    fn pause(&mut self, microseconds: u32) -> Result<(), Fault> {
        self.0.borrow_mut().pause(microseconds)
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
    fn writes_first(&mut self) {
        self.0.borrow_mut().writes_first();
    }
    fn reads_first(&mut self) {
        self.0.borrow_mut().reads_first();
    }
    fn clean_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        self.0.borrow_mut().clean_descriptor(descriptor)
    }
    fn refresh_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        self.0.borrow_mut().refresh_descriptor(descriptor)
    }
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.0.borrow_mut().clean(buffer)
    }
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.0.borrow_mut().refresh(buffer)
    }
}

/// The bits of a card's answer that say that something went wrong, but the one for a place outside of the card.
const ERRORS: u32 = 0x64f8_0000;

/// How long a request may take, in microseconds. The first ones are shorter than some pauses of the driver, or
/// no multiple of them.
const LIMITS: [u64; 4] = [70, 1_250, 1_000_000, 1_000_000];

/// What was seen.
#[derive(Default)]
struct Seen {
    good: usize,
    /// Of those, how many the card led to its end and said so.
    to_end: usize,
    failed: usize,
    refused: usize,
    /// Buffers that came back after a failure.
    back: usize,
    transfers: usize,
    /// At 1.8 volts.
    lowered: usize,
    /// Cards that can be used at 3.3 volts, although all could do 1.8.
    fell: usize,
    most_steps: usize,
    /// How long the driver paused in one call at most, in microseconds.
    longest_wait: u32,
}

/// What a caller knows of its request.
#[derive(Clone, Copy)]
struct Open {
    ticket: Ticket,
    deadline: u64,
    bytes: u64,
    write: bool,
    /// It goes up to the last block of the card.
    to_end: bool,
    finished: bool,
}

/// Controllers by Synopsys take no entry that lies across a multiple of this.
const STRETCH: u64 = 128 << 20;

/// Whether these bytes lie across such a multiple.
fn across(address: u64, length: u64) -> bool {
    address % STRETCH + length > STRETCH
}

/// Makes a request, mostly one that can be done. Says whether it has to be refused, wherever it is on the card.
fn request(dice: &mut Dice, ranges: [Buffer; 2], line: u64) -> (Asked, bool) {
    let blocks = dice.one_of([1, 1, 8, 8, 64, 100, 128]);
    let mut asked = Asked {
        write: dice.rarely(2),
        first: dice.below(BLOCKS - 1000),
        blocks,
        buffers: [Buffer {
            address: 0,
            length: 0,
        }; MOST_BUFFERS],
        count: 0,
    };
    let piece = dice.one_of([512, 1024, 65536]);
    let mut left = 512 * blocks;
    while left != 0 {
        // By turns from both ranges.
        let number = asked.count;
        let range = ranges[number % 2];
        let length = left.min(piece);
        asked.buffers[number] = Buffer {
            address: range.address + piece * (number as u64 / 2),
            length,
        };
        asked.count += 1;
        left -= length;
    }
    let last = asked.count - 1;
    let bad = match dice.below(20) {
        0 => {
            asked.first = BLOCKS - blocks + 1;
            false
        }
        1 => {
            asked.first = u64::MAX - dice.below(200);
            false
        }
        2 => {
            asked.buffers[last].address = ranges[1].address + ranges[1].length - 256;
            true
        }
        3 => {
            asked.buffers[last].address += 4;
            true
        }
        4 => {
            asked.buffers[last].length += 8;
            true
        }
        5 => {
            asked.buffers[last].address = dice.next();
            true
        }
        6 => {
            asked.blocks = dice.one_of([0, 65536, 1 << 55, u64::MAX]);
            true
        }
        // Not made of whole lines, which matters only if there are any.
        7 => {
            asked.buffers[last].address += 8;
            line != 0
        }
        8 => {
            // The last block that there is.
            asked.first = BLOCKS - blocks;
            false
        }
        9 if last != 0 => {
            asked.buffers[last] = asked.buffers[0];
            true
        }
        _ => false,
    };
    let bad = bad || asked.buffers().iter().any(|b| across(b.address, b.length));
    (asked, bad)
}

/// One life of a driver, with a caller that keeps its duties. `told` is what the driver hears of the controller's
/// reach, if that is not the truth.
fn life(seed: u64, told: Option<u64>, memory: &mut Memory, seen: &mut Seen) -> Result<(), Failure> {
    let at = seed as usize;
    let mut dice = Dice(!seed);
    let limit = dice.one_of(LIMITS);
    let controller = RefCell::new(Controller::new(seed));
    if told.is_some() {
        controller.borrow_mut().reach = [32, 36][seed as usize % 2];
    }
    let (bits, line, ranges, slot, reach) = {
        let it = controller.borrow();
        let bits = if it.long { 37 } else { 32 };
        (
            bits,
            it.line,
            [it.range(0), it.range(1)],
            it.slot,
            u64::from(it.reach),
        )
    };
    let board = Board {
        reach: told.unwrap_or(reach),
        ..PLAIN
    };
    let mut driver = Driver::new(memory, Watched(&controller), &board, bits, limit, slot)
        .map_err(|_| Failure("a controller was refused", at))?;
    controller.borrow_mut().supply = driver.supply();
    let mut now = 0;
    let mut open: Option<Open> = None;
    // A write failed since the last flush.
    let mut lost = false;
    for _ in 0..2000 {
        let ready = driver.card();
        if ready.is_some() && (open.is_none() || dice.rarely(10)) {
            let flush = dice.rarely(6);
            let (asked, bad) = request(&mut dice, ranges, line);
            let blocks = ready.map_or(0, |card| card.blocks);
            // A card that lies about its size can be larger or smaller.
            let outside = asked.blocks > blocks || asked.first > blocks - asked.blocks;
            let mut machine = controller.borrow_mut();
            let before = (machine.asked, machine.cleaned, machine.refreshed);
            if open.is_none() {
                (machine.asked, machine.cleaned, machine.refreshed) = (Some(asked), 0, 0);
            }
            drop(machine);
            let buffers = asked.buffers();
            let job = match (flush, asked.write) {
                (true, _) => Job::Flush,
                (_, true) => Job::Write {
                    first: asked.first,
                    blocks: asked.blocks,
                    buffers,
                },
                (_, false) => Job::Read {
                    first: asked.first,
                    blocks: asked.blocks,
                    buffers,
                },
            };
            let answer = driver.submit(now, job);
            let answer = answer.map_err(|_| Failure("a fault while submitting", at))?;
            let mut machine = controller.borrow_mut();
            let supply = driver.supply();
            let cut = machine.supply == Supply::Off && supply != Supply::Off;
            ensure(!cut, "a cut that no caller sees", at)?;
            switch(&mut machine, supply).map_err(|what| Failure(what, at))?;
            drop(machine);
            match answer {
                Submitted::Accepted(ticket) => {
                    let right = open.is_none() && (flush || !outside && !bad);
                    ensure(right, "a request was taken that is wrong", at)?;
                    open = Some(Open {
                        ticket,
                        deadline: now + limit,
                        bytes: if flush { 0 } else { 512 * asked.blocks },
                        write: !flush && asked.write,
                        to_end: !flush && asked.first + asked.blocks == blocks,
                        finished: false,
                    });
                }
                Submitted::Refused => {
                    let right = open.is_some() || !flush && (bad || outside);
                    ensure(right, "a good request was refused", at)?;
                    seen.refused += 1;
                    let mut machine = controller.borrow_mut();
                    (machine.asked, machine.cleaned, machine.refreshed) = before;
                }
            }
        }
        now += dice.one_of([0, 1, 10, 50]);
        // An interrupt, or the time that the driver named.
        if let Some(wake) = driver.wake().filter(|_| dice.rarely(3)) {
            now = now.max(wake);
        }
        let heard = driver.poll(now);
        let heard = heard.map_err(|_| Failure("a fault", at))?;
        let mut machine = controller.borrow_mut();
        switch(&mut machine, driver.supply()).map_err(|what| Failure(what, at))?;
        let high = machine.supply == Supply::High && slot == Slot::Switched;
        seen.fell += usize::from(high && machine.modes != 0 && driver.card().is_some());
        hears(heard, now, &mut open, &mut lost, &machine, seen)
            .map_err(|what| Failure(what, at))?;
        let late = matches!((&open, driver.wake()), (Some(open), wake)
            if !open.finished && wake.is_none_or(|wake| wake > open.deadline));
        ensure(!late, "it asks to be called after a request's time", at)?;
        seen.most_steps = seen.most_steps.max(machine.steps);
        machine.steps = 0;
        seen.longest_wait = seen.longest_wait.max(machine.waited);
        machine.waited = 0;
        if let Some(what) = machine.wrong {
            return Err(Failure(what, at));
        }
    }
    seen.transfers += controller.borrow().transfers;
    seen.lowered += controller.borrow().lowered;
    Ok(())
}

/// The caller gives the slot what the driver says.
fn switch(machine: &mut Controller, supply: Supply) -> Result<(), &'static str> {
    if machine.supply == Supply::Low && supply == Supply::High {
        return Err("signals went back to 3.3 volts without a cut");
    }
    let able = machine.slot == Slot::Switched && machine.modes & 3 != 0;
    if !able && supply != Supply::High {
        return Err("a slot has to do what it or the controller cannot");
    }
    machine.supply = supply;
    Ok(())
}

/// Checks the news against the promises.
fn hears(
    heard: Heard,
    now: u64,
    open: &mut Option<Open>,
    lost: &mut bool,
    machine: &Controller,
    seen: &mut Seen,
) -> Result<(), &'static str> {
    if let Some((ticket, end)) = heard.finished {
        let open = open.as_mut().ok_or("the end of nothing")?;
        if open.ticket != ticket || open.finished {
            return Err("a request ended twice, or another one");
        }
        open.finished = true;
        if open.write {
            *lost |= end.is_err();
        } else if open.bytes == 0 {
            if *lost && end.is_ok() {
                return Err("a flush hides that a write failed");
            }
            // One that ends at once has told it. One that was given up has not.
            *lost &= heard.returned.is_none();
        }
        match end {
            Ok(bytes) => {
                if bytes != open.bytes || heard.returned != Some(ticket) {
                    return Err("a good end without all bytes or without the buffers");
                }
                // Bit 31 says that the card was led outside, which it may say after its last block.
                let outside = open.bytes != 0 && !open.to_end && machine.answered >> 31 != 0;
                if machine.answered & ERRORS != 0 || outside {
                    return Err("a good end although the card complained");
                }
                seen.good += 1;
                seen.to_end += usize::from(open.to_end && machine.answered >> 31 != 0);
            }
            Err(_) => seen.failed += 1,
        }
    }
    if let Some(ticket) = heard.returned {
        let one = open.take().ok_or("buffers came back for no request")?;
        if one.ticket != ticket || !one.finished {
            return Err("buffers of another request, or before its end");
        }
        if machine.moving {
            return Err("buffers came back while the device may write them");
        }
        let good = matches!(heard.finished, Some((_, Ok(_))));
        let owed = machine
            .asked
            .filter(|asked| good && one.bytes != 0 && !asked.write && machine.line != 0);
        if owed.is_some_and(|asked| asked.count != machine.refreshed) {
            return Err("a buffer was not refreshed");
        }
        seen.back += usize::from(!good);
    }
    match open {
        Some(open) if !open.finished && now >= open.deadline => {
            Err("a request is open after its time")
        }
        _ => Ok(()),
    }
}

/// A controller that says other things of itself is refused, with the reason.
fn judges(memory: &mut Memory) -> Result<(), Failure> {
    /// Says one thing of itself.
    struct Says(u32, u32, Buffer);
    impl Machine for Says {
        fn rings(&self) -> Buffer {
            self.2
        }
        fn buffers(&self, _: usize) -> Option<Buffer> {
            None
        }
        fn lines(&self) -> Lines {
            Lines {
                rings: 0,
                buffers: 0,
            }
        }
        fn read(&mut self, register: u32) -> Result<u32, Fault> {
            Ok(if register == 0x40 { self.0 } else { self.1 })
        }
        fn pause(&mut self, _: u32) -> Result<(), Fault> {
            Ok(())
        }
        fn write(&mut self, register: u32, _: u32) -> Result<(), Fault> {
            Err(Fault::Register(register))
        }
        fn board(&mut self, register: u32, _: u32) -> Result<(), Fault> {
            Err(Fault::Register(register))
        }
        fn put(&mut self, address: u64, _: u32) -> Result<(), Fault> {
            Err(Fault::Address(address))
        }
        fn get(&mut self, address: u64) -> Result<u32, Fault> {
            Err(Fault::Address(address))
        }
        fn writes_first(&mut self) {}
        fn reads_first(&mut self) {}
        fn clean_descriptor(&mut self, _: Buffer) -> Result<(), Fault> {
            Ok(())
        }
        fn refresh_descriptor(&mut self, _: Buffer) -> Result<(), Fault> {
            Ok(())
        }
        fn clean(&mut self, _: Buffer) -> Result<(), Fault> {
            Ok(())
        }
        fn refresh(&mut self, _: Buffer) -> Result<(), Fault> {
            Ok(())
        }
    }
    let table = |address, length| Buffer { address, length };
    let good = table(0x1000, 1536);
    let cases = [
        (0x112964b2, 2 << 16, good, 40, 64, None),
        (0x112964b2, 1 << 16, good, 40, 64, Some(Refusal::Version)),
        (
            0x112164b2,
            2 << 16,
            good,
            40,
            64,
            Some(Refusal::Descriptors),
        ),
        (0x102964b2, 2 << 16, good, 40, 64, Some(Refusal::Voltage)),
        (0x112900b2, 2 << 16, good, 40, 64, Some(Refusal::Clock)),
        (0x012964b2, 2 << 16, good, 40, 64, Some(Refusal::Reach)),
        (0x012964b2, 2 << 16, good, 32, 64, None),
        // It says that it takes long addresses, and the board knows better.
        (0x112964b2, 2 << 16, good, 40, 39, Some(Refusal::Reach)),
        (0x112964b2, 2 << 16, good, 40, 32, Some(Refusal::Reach)),
        (0x112964b2, 2 << 16, good, 33, 32, Some(Refusal::Reach)),
        (0x112964b2, 2 << 16, good, 32, 32, None),
        (0x112964b2, 2 << 16, good, 32, 31, Some(Refusal::Reach)),
        (0x112964b2, 2 << 16, good, 40, 40, None),
        (0x112964b2, 2 << 16, good, 65, 64, Some(Refusal::Reach)),
        (0x112964b2, 2 << 16, good, 65, 100, Some(Refusal::Memory)),
        (
            0x112964b2,
            2 << 16,
            table(1 << 40, 1536),
            40,
            64,
            Some(Refusal::Memory),
        ),
        (
            0x112964b2,
            2 << 16,
            table(0x1000, 11),
            40,
            64,
            Some(Refusal::Table),
        ),
        (
            0x112964b2,
            2 << 16,
            table(0x1004, 1536),
            40,
            64,
            Some(Refusal::Table),
        ),
        (0, 0, table(0, 0), 0, 64, Some(Refusal::Version)),
        (
            u32::MAX,
            u32::MAX,
            table(u64::MAX, u64::MAX),
            64,
            64,
            Some(Refusal::Memory),
        ),
    ];
    for (i, (says, version, rings, bits, reach, refusal)) in cases.into_iter().enumerate() {
        let answer = Driver::new(
            memory,
            Says(says, version, rings),
            &Board { reach, ..PLAIN },
            bits,
            LIMITS[3],
            Slot::Fixed,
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
    let mut memory = [0; ROOM];
    judges(&mut memory)?;
    let mut seen = Seen::default();
    for seed in 0..700 {
        life(seed, None, &mut memory, &mut seen)?;
    }
    // The stand-in tells apart a driver that does not know how far its controller reaches.
    let mut found = 0;
    for seed in 0..40 {
        let answer = life(seed, Some(64), &mut memory, &mut Seen::default());
        found += usize::from(matches!(answer, Err(Failure(what, _)) if what == ASTRAY));
    }
    ensure(
        found >= 5,
        "a chip with false claims was not noticed",
        found,
    )?;
    let enough = seen.good >= 1000
        && seen.failed >= 400
        && seen.refused >= 400
        && seen.back >= 400
        && seen.transfers >= 1000
        && seen.lowered >= 60
        && seen.fell >= 60
        && seen.to_end >= 20;
    ensure(enough, "too little happened", seen.good)?;
    // A table of 128 entries with 3 words each, and 128 buffers to clean and to refresh.
    ensure(seen.most_steps < 700, "a call was long", seen.most_steps)?;
    let waited = seen.longest_wait as usize;
    ensure(waited <= 100, "a call paused for long", waited)
}
