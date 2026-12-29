// SPDX-License-Identifier: MIT
//! Runs the whole driver of a random number generator with one that lies, fails its own tests, says the same word again and again, and stops.
//!
//! Each word of the stand-in says how many came before it, for whoever knows how it was made. So it shows whether a word is given twice, out of order, too
//! early, or although it came from a chip that failed.

use core::cell::RefCell;

use odo_drive_random::{Drawn, Driver, Memory, MOST, ROOM};

use crate::dice::Dice;
use crate::lone::{Device, Lone};
use crate::vectors::{ensure, Failure};

/// How many lives there are, and how many calls each has.
const LIVES: u64 = 200;
const CALLS: usize = 1500;

/// How the chip behaves. Each says once in how many times something happens, and 0 stands for never.
#[derive(Clone, Copy, Debug, Default)]
struct Manners {
    /// A register says anything.
    lies: u64,
    /// The tests find something.
    fails: u64,
    /// A word comes again.
    repeats: u64,
    /// The chip stops until it is started anew.
    stops: u64,
}

/// The word with this number.
fn word(number: u32) -> u32 {
    number.wrapping_mul(0x9e37_79b1) ^ 0x5bd1_e995
}

/// The chip.
struct Chip {
    dice: Dice,
    manners: Manners,
    now: u64,
    control: u32,
    /// The two resets.
    held: [u32; 2],
    wasted: u32,
    status: u32,
    /// Bits made since the start, and words in the queue.
    made: u64,
    queue: u32,
    stopped: bool,
    /// The number of the next word that is taken, and that of the first one since the last start.
    next: u32,
    first: u32,
    /// The last word that was taken came once more, or was a lie.
    odd: bool,
    /// The chip was heard to fail, and was not started since.
    failed: bool,
    steps: usize,
    seen: [usize; 4],
    wrong: Option<&'static str>,
}

impl Chip {
    fn blame(&mut self, holds: bool, what: &'static str) {
        if !holds {
            self.wrong = self.wrong.or(Some(what));
        }
    }

    fn strikes(&mut self, often: u64) -> bool {
        often != 0 && self.dice.rarely(often)
    }

    /// Lets time pass. It is faster than a real one, so that the first bits, which are thrown away, are over soon.
    fn pass(&mut self, to: u64) {
        let time = to - self.now;
        self.now = to;
        if self.control & 1 == 0 || self.stopped || self.status & 1 << 31 != 0 {
            return;
        }
        let before = self.made.saturating_sub(self.wasted.into()) / 32;
        self.made += 16 * time;
        let after = self.made.saturating_sub(self.wasted.into()) / 32;
        self.queue = self.queue.saturating_add((after - before) as u32).min(16);
        if self.strikes(self.manners.stops) {
            self.stopped = true;
            self.seen[0] += 1;
        }
        if self.strikes(self.manners.fails) {
            self.status |= self.dice.one_of([1 << 5, 1 << 31]) as u32;
            self.seen[1] += 1;
        }
    }
}

impl Device for Chip {
    fn read(&mut self, register: u32) -> u32 {
        self.steps += 1;
        let says = match register {
            0x00 => self.control,
            0x04 => self.held[0],
            0x08 => self.held[1],
            0x0c => self.made.min(u32::MAX.into()) as u32,
            0x18 => self.status,
            0x20 => {
                self.blame(
                    self.queue != 0 || self.manners.lies != 0,
                    "a word was taken where there is none",
                );
                self.queue = self.queue.saturating_sub(1);
                self.next += 1;
                self.odd = self.next - 1 > self.first && self.strikes(self.manners.repeats);
                self.seen[2] += usize::from(self.odd);
                word(self.next - 1 - u32::from(self.odd))
            }
            0x24 => self.queue | 0x100,
            _ => {
                self.blame(false, "a register was read that says nothing");
                0
            }
        };
        let lies = register != 0x20 && self.strikes(self.manners.lies);
        self.seen[3] += usize::from(lies);
        let says = if lies { self.dice.next() as u32 } else { says };
        self.failed |= register == 0x18 && says & (1 << 31 | 1 << 5) != 0;
        says
    }

    fn write(&mut self, register: u32, value: u32) {
        self.steps += 1;
        match register {
            0x00 => {
                self.control = value;
                if value & 1 != 0 {
                    self.blame(self.held == [0; 2], "it was started in its reset");
                    self.blame(self.wasted == 0x4_0000, "its first bits are not wasted");
                    self.blame(self.queue == 0, "old words are in the queue");
                    self.first = self.next;
                    self.failed = false;
                }
            }
            0x04 | 0x08 => {
                self.held[(register / 8) as usize] = value & 1;
                if value & 1 != 0 {
                    (self.made, self.queue, self.wasted) = (0, 0, 0);
                    (self.status, self.stopped) = (0, false);
                }
            }
            0x10 => self.wasted = value,
            0x18 => self.status &= !value,
            0x1c => self.blame(value == 0, "an interrupt was turned on"),
            _ => self.blame(
                false,
                "a register was written that the driver has no use for",
            ),
        }
    }
}

/// One life. The answer is how many words were given, and how often the chip was said to have failed.
fn life(seed: u64, memory: &mut Memory, seen: &mut [usize; 4]) -> Result<[usize; 2], &'static str> {
    let mut dice = Dice(seed ^ 0x5555);
    let once = |often| [0, often, 4 * often];
    let manners = Manners {
        lies: once(300)[(seed % 3) as usize],
        fails: once(100)[(seed / 3 % 3) as usize],
        repeats: once(40)[(seed / 9 % 3) as usize],
        stops: once(100)[(seed / 27 % 3) as usize],
    };
    let good = seed.is_multiple_of(81);
    let chip = RefCell::new(Chip {
        dice: Dice(seed),
        manners,
        now: 5,
        // Firmware left it at work, or not.
        control: dice.below(2) as u32 + 0x6000,
        held: [0; 2],
        wasted: 0,
        status: 0,
        made: 100,
        queue: dice.below(17) as u32,
        stopped: false,
        next: 0,
        first: 0,
        odd: false,
        failed: false,
        steps: 0,
        seen: [0; 4],
        wrong: None,
    });
    let mut driver = Driver::new(memory, Lone(&chip));
    // The number of the first word that was not given yet.
    let mut fresh = 0;
    let mut last = [0; MOST + 4];
    let mut given = 0;
    let mut found = [0; 2];
    for _ in 0..CALLS {
        let wake = driver.wake().ok_or("no time to be called")?;
        let now = {
            let mut chip = chip.borrow_mut();
            chip.steps = 0;
            let early = dice.below(300);
            let now = if dice.rarely(3) {
                chip.now + early
            } else {
                wake
            };
            let now = now.max(chip.now);
            chip.pass(now);
            now
        };
        let room = dice.one_of([0, 1, 5, 16, 20]) as usize;
        let mut out = [0; MOST + 4];
        let drawn = driver.draw(now, &mut out[..room]).map_err(|_| "a fault")?;
        let chip = chip.borrow();
        if let Some(wrong) = chip.wrong {
            return Err(wrong);
        }
        if chip.steps > 20 + 9 {
            return Err("a call does too much");
        }
        match drawn {
            Drawn::Words(count) => {
                if out[count..].iter().any(|&word| word != 0) {
                    return Err("something was written beside the words");
                }
                if count != 0 && chip.failed {
                    return Err("a chip that failed was believed");
                }
                for &one in &out[..count] {
                    // The first 32 are thrown away, and the last one is held back.
                    fresh = fresh.max(chip.first + 32);
                    while fresh + 1 < chip.next && word(fresh) != one {
                        fresh += 1;
                    }
                    if fresh + 1 >= chip.next {
                        return Err("a word was given twice, too early, or was never drawn");
                    }
                    fresh += 1;
                }
                if count != 0 {
                    (last, given) = (out, count);
                }
                found[0] += count;
            }
            Drawn::Failed => found[1] += 1,
        }
        let wake = driver.wake().ok_or("no time to be called")?;
        if wake > now + 1_000_000 {
            return Err("the driver gives up");
        }
    }
    for (sum, more) in seen.iter_mut().zip(chip.borrow().seen) {
        *sum += more;
    }
    if good && (found[1] != 0 || found[0] < 1000) {
        return Err("a good chip gives too little");
    }
    let kept = |word: &u32| memory.contains(&u64::from(*word));
    if last[..given].iter().any(kept) {
        return Err("the driver keeps what it gave");
    }
    Ok(found)
}

/// Runs all lives.
pub(crate) fn check() -> Result<(), Failure> {
    let mut memory = [0; ROOM];
    let (mut seen, mut found) = ([0; 4], [0; 2]);
    for seed in 0..LIVES {
        let one = life(seed, &mut memory, &mut seen);
        let one = one.map_err(|what| Failure(what, seed as usize))?;
        for (sum, more) in found.iter_mut().zip(one) {
            *sum += more;
        }
    }
    // A life in which nothing happens would show nothing.
    for (i, times) in seen.into_iter().enumerate() {
        ensure(times >= 100, "too little happened", i)?;
    }
    ensure(
        found[0] >= 100_000 && found[1] >= 500,
        "too few words or failures",
        found[0],
    )
}
