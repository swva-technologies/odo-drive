// SPDX-License-Identifier: MIT
//! Runs the whole driver of a serial port with one that lies, with a user who types faster than anyone reads, and with a caller who comes late.
//!
//! The stand-in has two queues and a line, and moves its characters as time goes by, as Arm's manual says. It knows nothing of the driver. The caller here calls only
//! when the stand-in interrupts, when the driver said that it wants to be called, or when there is something new to send. So bytes that wait for an interrupt that never
//! comes would show.

use core::cell::RefCell;

use odo_drive_serial::{Driver, Memory, Quality, Refusal, Refused, Wishes, CHUNK, ROOM};

use crate::dice::Dice;
use crate::lone::{Device, Lone};
use crate::vectors::{ensure, Failure};

/// How many lives there are, and how many bytes go in each direction.
const LIVES: u64 = 100;
const TEXT: usize = 400;
/// The most characters that firmware left in the queue.
const LEFT: usize = 16;

/// How the port, its user and the caller behave.
#[derive(Clone, Copy, Debug, Default)]
struct Manners {
    /// Once in so many reads, a register says anything. 0 stands for never.
    lies: u64,
    /// The most time that passes before the caller comes, in microseconds.
    late: u64,
    /// How many microseconds pass between two characters of the user at most.
    pace: u64,
}

/// A queue of characters.
#[derive(Clone, Copy, Debug)]
struct Queue {
    words: [u32; 32],
    first: usize,
    count: usize,
}

impl Queue {
    const EMPTY: Self = Self {
        words: [0; 32],
        first: 0,
        count: 0,
    };

    fn push(&mut self, word: u32) {
        self.words[(self.first + self.count) % 32] = word;
        self.count += 1;
    }

    fn pop(&mut self) -> Option<u32> {
        self.count = self.count.checked_sub(1)?;
        let word = self.words[self.first];
        self.first = (self.first + 1) % 32;
        Some(word)
    }
}

/// A byte of what the user types, and one of what the caller sends.
fn typed(i: usize) -> u8 {
    (i * 7 + i / 256) as u8
}
fn text(i: usize) -> u8 {
    (i * 13 + 5 + i / 256) as u8
}

/// The port, the line and the user behind it.
struct Port {
    dice: Dice,
    manners: Manners,
    depth: usize,
    clock: u64,
    now: u64,
    out: Queue,
    /// The character on its way out, and when it is there.
    under_way: Option<(u32, u64)>,
    come: Queue,
    /// When the next character is typed, when the last one came, and how many were typed.
    next: u64,
    last: u64,
    typed: usize,
    /// How many of them were lost, and whether the next one has to say so.
    dropped: usize,
    drops: bool,
    whole: u32,
    fraction: u32,
    shape: u32,
    control: u32,
    levels: u32,
    mask: u32,
    raw: u32,
    /// How many characters reached the other end, of firmware's and of the driver's.
    old: usize,
    arrived: usize,
    /// How many characters were taken from the queue, and what the last one was.
    taken: usize,
    given: u32,
    /// How many were written since the last call.
    written: usize,
    steps: usize,
    lied: usize,
    wrong: Option<&'static str>,
}

/// What firmware's characters look like, so that they are told apart.
const OLD: u32 = 0x1_0000;

impl Port {
    fn new(seed: u64, manners: Manners, depth: usize, clock: u64) -> Self {
        let mut dice = Dice(seed);
        let mut out = Queue::EMPTY;
        let runs = !dice.rarely(4);
        for _ in 0..dice.below(LEFT as u64 + 1) {
            out.push(OLD);
        }
        Self {
            manners,
            depth,
            clock,
            now: 1_000_000,
            out,
            under_way: None,
            come: Queue::EMPTY,
            next: 1_000_000,
            last: 0,
            typed: 0,
            dropped: 0,
            drops: false,
            whole: dice.one_of([5, 39, 312]) as u32,
            fraction: dice.below(64) as u32,
            shape: 0x70,
            control: if runs { 0x301 } else { 0 },
            levels: 0x12,
            mask: dice.below(0x800) as u32,
            raw: 0,
            old: 0,
            arrived: 0,
            taken: 0,
            given: 0,
            written: 0,
            steps: 0,
            lied: 0,
            wrong: None,
            dice,
        }
    }

    fn blame(&mut self, holds: bool, what: &'static str) {
        if !holds {
            self.wrong = self.wrong.or(Some(what));
        }
    }

    /// How long a character lasts, in microseconds: ten bits of 16 steps each.
    fn character(&self) -> u64 {
        let divisor = u64::from(64 * self.whole + self.fraction);
        (160 * divisor * 1_000_000).div_ceil(64 * self.clock)
    }

    /// The levels at which the queues interrupt.
    fn level(&self, bits: u32) -> usize {
        match bits & 7 {
            0 => self.depth / 8,
            1 => self.depth / 4,
            2 => self.depth / 2,
            3 => 3 * self.depth / 4,
            _ => 7 * self.depth / 8,
        }
    }

    /// Lets a microsecond pass.
    fn tick(&mut self) {
        self.now += 1;
        if let Some((word, _)) = self.under_way.filter(|&(_, end)| end <= self.now) {
            self.under_way = None;
            if word & OLD != 0 {
                self.old += 1;
            } else {
                // A port that lies loses some.
                let right = self.manners.lies != 0 || word == u32::from(text(self.arrived));
                self.blame(right, "another byte arrived than the caller sent");
                self.arrived += 1;
            }
        }
        let sends = self.control & 0x101 == 0x101;
        if sends && self.under_way.is_none() {
            if let Some(word) = self.out.pop() {
                self.under_way = Some((word, self.now + self.character()));
                if self.out.count == self.level(self.levels) {
                    self.raw |= 1 << 5;
                }
            }
        }
        // The user types only once the driver has set the port up. What came before that is for nobody.
        if self.control == 0xf01 && self.typed < TEXT && self.next <= self.now {
            let pause = self.dice.below(self.manners.pace + 1);
            self.next = self.now + self.character() + pause;
            self.last = self.now;
            if self.come.count == self.depth {
                self.dropped += 1;
                self.drops = true;
            } else {
                let lost = u32::from(core::mem::take(&mut self.drops));
                self.come.push(u32::from(typed(self.typed)) | lost << 11);
                if self.come.count >= self.level(self.levels >> 3) {
                    self.raw |= 1 << 4;
                }
            }
            self.typed += 1;
        }
        // 32 bits without a new one.
        if self.come.count != 0 && self.now == self.last + 16 * self.character() / 5 {
            self.raw |= 1 << 6;
        }
    }

    /// Whether it interrupts.
    fn interrupts(&self) -> bool {
        self.raw & self.mask != 0
    }

    /// Whether the driver may change the speed and the shape now.
    fn quiet(&mut self) {
        let quiet = self.control & 1 == 0 && self.under_way.is_none();
        self.blame(quiet, "the speed changed while a character was under way");
    }
}

impl Device for Port {
    fn read(&mut self, register: u32) -> u32 {
        self.steps += 1;
        let says = match register {
            0x00 => {
                let word = self.come.pop();
                self.blame(
                    word.is_some() || self.manners.lies != 0,
                    "a character was taken where there is none",
                );
                if self.come.count < self.level(self.levels >> 3) {
                    self.raw &= !(1 << 4);
                }
                if self.come.count == 0 {
                    self.raw &= !(1 << 6);
                }
                self.taken += 1;
                self.given = word.unwrap_or_default();
                self.given
            }
            0x18 => {
                u32::from(self.under_way.is_some() || self.out.count != 0) << 3
                    | u32::from(self.come.count == 0) << 4
                    | u32::from(self.out.count == self.depth) << 5
                    | u32::from(self.come.count == self.depth) << 6
                    | u32::from(self.out.count == 0) << 7
            }
            0x24 => self.whole,
            0x3c => self.raw,
            // It has the newest revision if its queues are long.
            0xfe0 => 0x11,
            0xfe4 => 0x10,
            0xfe8 => {
                if self.depth == 32 {
                    0x34
                } else {
                    0x14
                }
            }
            0xfec => 0,
            _ => {
                self.blame(false, "a register was read that says nothing");
                0
            }
        };
        if register < 0xfe0 && self.manners.lies != 0 && self.dice.rarely(self.manners.lies) {
            self.lied += 1;
            let lie = self.dice.next() as u32;
            if register == 0 {
                self.given = lie;
            }
            return lie;
        }
        says
    }

    fn write(&mut self, register: u32, value: u32) {
        self.steps += 1;
        match register {
            0x00 => {
                self.blame(value < 256, "that is no byte");
                self.blame(
                    self.control == 0xf01 && self.shape == 0x70,
                    "a byte was written to a port that is not set up",
                );
                self.written += 1;
                if self.out.count == self.depth {
                    // With lies, the driver cannot know.
                    self.blame(self.manners.lies != 0, "a byte was written to a full queue");
                    return;
                }
                self.out.push(value);
                if self.out.count > self.level(self.levels) {
                    self.raw &= !(1 << 5);
                }
            }
            0x24 => {
                self.quiet();
                self.whole = value;
            }
            0x28 => {
                self.quiet();
                self.fraction = value;
            }
            0x2c => {
                self.quiet();
                self.shape = value;
                if value & 0x10 == 0 {
                    self.out = Queue::EMPTY;
                    self.come = Queue::EMPTY;
                }
            }
            0x30 => self.control = value,
            0x34 => self.levels = value,
            0x38 => self.mask = value,
            0x44 => self.raw &= !value,
            0x48 => self.blame(value == 0, "the port was allowed to ask for memory"),
            _ => self.blame(
                false,
                "a register was written that the driver has no use for",
            ),
        }
    }
}

/// What was seen in all lives.
#[derive(Default)]
struct Seen {
    lied: usize,
    dropped: usize,
    /// How many calls came from an interrupt alone.
    interrupts: usize,
    /// How many characters of firmware's arrived.
    old: usize,
    most: usize,
}

/// One life of a port and its driver.
fn life(seed: u64, memory: &mut Memory, seen: &mut Seen) -> Result<(), &'static str> {
    let mut dice = Dice(seed ^ 0x5555);
    // The time in which half of the queue fills up is more than any but the last two of these.
    let manners = Manners {
        lies: [0, 0, 0, 5, 50][(seed % 5) as usize],
        late: [0, 200, 500, 300, 5_000][(seed % 5) as usize],
        pace: dice.one_of([0, 100, 2_000]),
    };
    let patient = manners.lies == 0 && manners.late <= 500;
    let depth = dice.one_of([16, 32]) as usize;
    let clock = dice.one_of([9_216_000, 24_000_000, 48_000_000]);
    let port = RefCell::new(Port::new(seed, manners, depth, clock));
    let wishes = Wishes {
        clock,
        speed: 115_200,
        identity: dice.rarely(2).then_some(if depth == 32 {
            0x0034_1011
        } else {
            0x0024_1011
        }),
    };
    let driver = Driver::new(memory, Lone(&port), wishes);
    let mut driver = driver.map_err(|_| "a good port was refused")?;
    // How many bytes the port has, how many the caller has at all, how many characters were heard, and how many of them the user typed.
    let (mut sent, mut has, mut heard) = (0, 0, 0);
    let (mut place, mut losses) = (0, 0);
    // Half of the callers have everything to say at once, when the user has been silent for long. Then nothing but the driver brings them back.
    let at_once = dice.rarely(2);
    let mut due = Some(0);
    // A port that lies has no end that is known.
    let end = if manners.lies == 0 {
        4_000_000
    } else {
        1_200_000
    };
    while port.borrow().now < end {
        let now = {
            let mut port = port.borrow_mut();
            port.tick();
            let wake = driver.wake().ok_or("no time to be called")?;
            if port.interrupts() || wake <= port.now {
                let come = port.now + port.dice.below(manners.late + 1);
                seen.interrupts += usize::from(due.is_none() && wake > port.now);
                due = due.or(Some(come));
            }
            // Now and then the caller has more to say.
            let speaks = if at_once {
                port.typed == TEXT && port.now > port.last + 20_000
            } else {
                port.dice.rarely(2_000)
            };
            if has < TEXT && speaks {
                has = if at_once {
                    TEXT
                } else {
                    (has + port.dice.below(100) as usize).min(TEXT)
                };
                due = Some(port.now);
            }
            port.now
        };
        if due.is_none_or(|due| due > now) {
            continue;
        }
        due = None;
        let mut chunk = [0; 100];
        let count = (has - sent).min(100);
        for (i, byte) in chunk[..count].iter_mut().enumerate() {
            *byte = text(sent + i);
        }
        {
            let mut port = port.borrow_mut();
            port.written = 0;
            port.steps = 0;
        }
        let mut wrong = None;
        let polled = driver.poll(now, &chunk[..count], |character| {
            let port = port.borrow();
            heard += 1;
            let told = port.given;
            let right = heard == port.taken
                && u32::from(character.byte) == told & 0xff
                && character.lost == (told >> 11 & 1 != 0);
            let quality = match character.quality {
                Quality::Good => told & 0x700 == 0,
                Quality::Damaged => told & 0x400 == 0 && told & 0x300 != 0,
                Quality::Break => told & 0x400 != 0,
            };
            if !right || !quality {
                wrong = Some("a character was heard that was not taken");
            }
            if manners.lies == 0 {
                losses += usize::from(character.lost);
                // What is lost was typed in between.
                while character.lost && place < TEXT && typed(place) != character.byte {
                    place += 1;
                }
                if typed(place) != character.byte {
                    wrong = Some("another character was heard than the user typed");
                }
                place += 1;
            }
        });
        let count = polled.map_err(|_| "a fault")?;
        let port = port.borrow();
        if let Some(wrong) = port.wrong.or(wrong) {
            return Err(wrong);
        }
        if port.written != count || count > CHUNK {
            return Err("the driver says that it sent something else");
        }
        if port.taken != heard {
            return Err("a character was taken and not heard");
        }
        seen.most = seen.most.max(port.steps);
        sent += count;
        let over = sent == TEXT && place == TEXT && port.arrived == TEXT;
        if manners.lies == 0 && over {
            break;
        }
    }
    // The last bytes arrive without the driver.
    for _ in 0..10_000 {
        port.borrow_mut().tick();
    }
    let port = port.borrow();
    if manners.lies == 0 {
        if sent != TEXT || port.arrived != TEXT {
            return Err("a byte waits for ever");
        }
        if heard + port.dropped != TEXT || (losses != 0) != (port.dropped != 0) {
            // The last ones can be lost without a later one that says so.
            if !port.drops {
                return Err("a character was lost, and nobody was told");
            }
        }
        if patient && port.dropped != 0 {
            return Err("a character was lost, though the caller came in time");
        }
        if !driver.ready() {
            return Err("the driver is not ready");
        }
    }
    seen.lied += port.lied;
    seen.dropped += port.dropped;
    seen.old += port.old;
    Ok(())
}

/// The judge refuses what is no port, and what has not the right speed.
fn judges(memory: &mut Memory) -> Result<(), Failure> {
    let port = RefCell::new(Port::new(1, Manners::default(), 32, 1));
    let good = Wishes {
        clock: 9_216_000,
        speed: 115_200,
        identity: None,
    };
    let cases = [
        (good, None),
        (Wishes { clock: 0, ..good }, Some(Refusal::Speed)),
        (Wishes { speed: 0, ..good }, Some(Refusal::Speed)),
        (
            Wishes {
                speed: 1_000_000,
                ..good
            },
            Some(Refusal::Speed),
        ),
        (
            Wishes {
                identity: Some(0x0004_1010),
                ..good
            },
            Some(Refusal::Identity),
        ),
    ];
    for (i, (wishes, refusal)) in cases.into_iter().enumerate() {
        let judged = Driver::new(memory, Lone(&port), wishes).err();
        let right = judged == refusal.map(Refused::Judged);
        ensure(right, "the judge of a serial port was wrong", i)?;
    }
    let wrong = port.borrow().wrong;
    ensure(wrong.is_none(), "the judge wrote", 0)
}

/// Runs all lives.
pub(crate) fn check() -> Result<(), Failure> {
    let mut memory = [0; ROOM];
    judges(&mut memory)?;
    let mut seen = Seen::default();
    for seed in 0..LIVES {
        life(seed, &mut memory, &mut seen).map_err(|what| Failure(what, seed as usize))?;
    }
    // A life in which nothing happens would show nothing.
    let enough = [
        (seen.lied, 1000),
        (seen.dropped, 100),
        (seen.interrupts, 1000),
        (seen.old, 100),
    ];
    for (i, (found, wanted)) in enough.into_iter().enumerate() {
        ensure(found >= wanted, "too little happened", i)?;
    }
    // Each of 64 characters takes two reads. Beside them there are few.
    ensure(
        seen.most <= 2 * 64 + CHUNK + 5,
        "a call does too much",
        seen.most,
    )
}
