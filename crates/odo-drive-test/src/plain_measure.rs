// SPDX-License-Identifier: MIT
//! Counts the instructions of the cores for a serial port and for a random number generator beside the same written in Rust.
//!
//! Both versions have to leave the same words, or nothing is counted. The ones in Rust are for this alone: nothing else may use them. They do not
//! do what the drivers do at their start and after failures.

use core::fmt::Write;
use core::hint::black_box;

use odo_drive_random::cores as random;
use odo_drive_serial::cores as serial;

use crate::vectors::{ensure, Failure};

/// A core may take at most so many times as many instructions as the same written in Rust: this over 2.
const BUDGET: u64 = 3;

/// Where the lists begin.
const SERIAL_LIST: usize = 96;
const RANDOM_LIST: usize = 56;

/// Writes actions into a list, and says where it is.
struct List<'a, const ROOM: usize> {
    memory: &'a mut [u64; ROOM],
    start: usize,
    end: usize,
}

impl<'a, const ROOM: usize> List<'a, ROOM> {
    fn new(memory: &'a mut [u64; ROOM], start: usize) -> Self {
        Self {
            memory,
            start,
            end: start,
        }
    }

    fn push(&mut self, words: &[u64]) -> Option<()> {
        let end = self.end + words.len();
        self.memory.get_mut(self.end..end)?.copy_from_slice(words);
        self.end = end;
        Some(())
    }

    fn write(&mut self, register: u64, value: u64) -> Option<()> {
        self.push(&[1 | register << 32, value, 0])
    }

    fn read(&mut self, register: u64) -> Option<()> {
        self.push(&[2 | register << 32, 0, 0])
    }

    fn done(self) -> Option<()> {
        self.memory[0] = self.start as u64;
        self.memory[1] = self.end as u64;
        Some(())
    }
}

/// The end of a call of a serial port's driver, with room for so many characters.
fn finish(m: &mut serial::Memory, room: u64) -> Option<()> {
    let count = m[24];
    let sent = room.min(count);
    let waits = m[23] == 1 || sent < count;
    let changes = waits != (m[19] == 1);
    m[17] = 0;
    m[19] = waits.into();
    if waits {
        m[22] = m[22].min(m[21] + m[13]);
    }
    (m[69], m[70]) = (1, sent);
    let mut list = List::new(m, SERIAL_LIST);
    for i in 0..sent as usize {
        let byte = list.memory.get(32 + i)? & 0xff;
        list.write(0x00, byte)?;
    }
    if changes {
        list.write(0x38, if waits { 0x70 } else { 0x50 })?;
    }
    list.done()
}

/// A step of a serial port's driver that runs.
#[inline(never)]
fn serial_step(m: &mut serial::Memory) -> Option<()> {
    let time = 1 << 62;
    let fits = m[8] <= 32
        && m[9] < 1 << 16
        && m[10] < 64
        && m[11] < time
        && m[12] < time
        && m[13] < time
        && m[21] < 1 << 63
        && m[24] <= 32;
    if !fits {
        return None;
    }
    let value = m[65];
    m[69] = 0;
    if m[64] == 0 {
        if value >= 1 << 63 || m[16] != 3 {
            return None;
        }
        (m[17], m[20], m[21]) = (2, 64, value);
        let mut list = List::new(m, SERIAL_LIST);
        list.write(0x44, 0x7d0)?;
        list.read(0x18)?;
        return list.done();
    }
    let ask = |m: &mut serial::Memory, asking, register| {
        m[17] = asking;
        let mut list = List::new(m, SERIAL_LIST);
        list.read(register)?;
        list.done()
    };
    match m[17] {
        2 => {
            let empty = value & 1 << 4 != 0;
            if !empty && m[20] != 0 {
                m[20] -= 1;
                return ask(m, 3, 0x00);
            }
            m[22] = if empty { u64::MAX } else { m[21] };
            if m[24] == 0 {
                finish(m, 0)
            } else if value & 1 << 7 != 0 {
                finish(m, m[8])
            } else {
                ask(m, 4, 0x3c)
            }
        }
        3 => {
            let quality = if value & 1 << 10 != 0 {
                2
            } else {
                u64::from(value & 0x300 != 0)
            };
            (m[69], m[70], m[71], m[72]) = (2, value & 0xff, quality, value >> 11 & 1);
            ask(m, 2, 0x18)
        }
        4 => finish(
            m,
            if value & 1 << 5 != 0 {
                m[8] - m[8] / 8
            } else {
                0
            },
        ),
        _ => None,
    }
}

/// A step of a random number generator's driver that runs, for a chip that is well.
#[inline(never)]
fn random_step(m: &mut random::Memory) -> Option<()> {
    let small = (1 << 32) - 1;
    let fits = m[10] < small
        && m[11] < small
        && m[12] < small
        && m[17] < 1 << 63
        && m[19] < 1 << 63
        && m[24] <= 16
        && (m[9] != 7 || m[20] < 16 - m[24]);
    if !fits {
        return None;
    }
    let value = m[29];
    m[31] = 0;
    let ask = |m: &mut random::Memory, asking, register| {
        m[9] = asking;
        let mut list = List::new(m, RANDOM_LIST);
        list.read(register)?;
        list.done()
    };
    if m[28] == 0 {
        if value >= 1 << 63 || m[8] != 1 {
            return None;
        }
        m[19] = value;
        return ask(m, 4, 0x18);
    }
    match m[9] {
        4 if value & (1 << 5 | 1 << 31) == 0 && m[13] == 1 => ask(m, 6, 0x24),
        6 => {
            let (there, room) = (value & 0xff, m[23]);
            if there == 0 || room == 0 {
                return None;
            }
            let count = there.min(16).min(room);
            (m[20], m[21], m[24]) = (count - 1, (count < there).into(), 0);
            ask(m, 7, 0x20)
        }
        7 => {
            if m[15] == 1 {
                if m[16] == value {
                    return None;
                }
                if m[14] == 0 {
                    let count = m[24];
                    *m.get_mut(32 + count as usize)? = m[16];
                    m[24] = count + 1;
                } else {
                    m[14] -= 1;
                }
            }
            (m[15], m[16]) = (1, value);
            if m[20] == 0 {
                m[17] = m[19];
                ask(m, 8, 0x18)
            } else {
                m[20] -= 1;
                ask(m, 7, 0x20)
            }
        }
        8 if value & (1 << 5 | 1 << 31) == 0 => {
            m[22] = if m[21] == 1 { m[19] } else { m[19] + 500 };
            (m[31], m[48]) = (1, m[24]);
            (m[9], m[24]) = (0, 0);
            List::new(m, RANDOM_LIST).done()
        }
        _ => None,
    }
}

/// One step by both, and what each took.
fn step<const ROOM: usize>(
    [lean, rust]: [&mut [u64; ROOM]; 2],
    retired: fn() -> u64,
    core: fn(&mut [u64; ROOM]),
    version: fn(&mut [u64; ROOM]) -> Option<()>,
) -> Result<[u64; 2], Failure> {
    let start = retired();
    core(black_box(lean));
    let one = retired() - start;
    let start = retired();
    let done = version(black_box(rust));
    let other = retired() - start;
    ensure(done.is_some(), "the version in Rust has no answer", 0)?;
    Ok([one, other])
}

/// What a whole call takes: the answers to all that the core asks for.
struct Call<const ROOM: usize> {
    /// Where the driver is told something, where it says that it answered, and where its list begins.
    told: usize,
    answered: usize,
    list: usize,
    core: fn(&mut [u64; ROOM]),
    version: fn(&mut [u64; ROOM]) -> Option<()>,
}

impl<const ROOM: usize> Call<ROOM> {
    /// Runs it with these answers. The answer is how many instructions both took.
    fn run(
        &self,
        memory: &mut [u64; ROOM],
        now: u64,
        answers: impl Iterator<Item = u64>,
        retired: fn() -> u64,
    ) -> Result<[u64; 2], Failure> {
        let mut rust = *memory;
        let mut sum = [0; 2];
        let told = core::iter::once([0, now]).chain(answers.map(|value| [1, value]));
        for (at, told) in told.enumerate() {
            for memory in [&mut *memory, &mut rust] {
                memory[self.told..self.told + 2].copy_from_slice(&told);
            }
            let one = step([&mut *memory, &mut rust], retired, self.core, self.version)?;
            for (sum, more) in sum.iter_mut().zip(one) {
                *sum += more;
            }
            let end = memory[1] as usize;
            // Words of news that say nothing now can differ, and old actions.
            let same = memory[self.answered] == 1
                && memory[..2] == rust[..2]
                && memory[8..self.told] == rust[8..self.told]
                && memory[self.answered + 1] == rust[self.answered + 1]
                && memory.get(self.list..end) == rust.get(self.list..end);
            ensure(same, "the two versions differ", at)?;
        }
        Ok(sum)
    }
}

/// Checks that both versions do the same, and says how many instructions each took.
pub(crate) fn measure(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let _ = writeln!(
        out,
        "instructions in the cores for a serial port and for random numbers, compiled from Lean / written in Rust"
    );
    let mut say = |what: &str, [lean, rust]: [u64; 2]| {
        let _ = writeln!(out, "{what}: {lean} / {rust}");
        let counted = rust != 0 || cfg!(not(target_os = "none"));
        ensure(counted && 2 * lean <= BUDGET * rust, "over budget", 0)
    };
    let port = Call {
        told: 64,
        answered: 68,
        list: SERIAL_LIST,
        core: serial::step,
        version: serial_step,
    };
    let mut memory = [0; serial::ROOM];
    memory[8..14].copy_from_slice(&[32, 5, 0, 5_000, 120, 3_000]);
    memory[16] = 3;
    // Nothing comes, and the queue for sending is empty.
    let calm = || core::iter::once(1 << 4 | 1 << 7);
    say("a call with nothing to do", {
        port.run(&mut memory, 10, calm(), retired)?
    })?;
    memory[24] = 32;
    for (i, byte) in memory[32..64].iter_mut().enumerate() {
        *byte = 32 + i as u64;
    }
    say("32 bytes sent", port.run(&mut memory, 20, calm(), retired)?)?;
    memory[24] = 0;
    let typed = (0..32).map(|i| if i % 2 == 0 { 1 << 7 } else { 60 + i });
    say("16 characters heard", {
        port.run(&mut memory, 30, typed.chain(calm()), retired)?
    })?;
    let chip = Call {
        told: 28,
        answered: 30,
        list: RANDOM_LIST,
        core: random::step,
        version: random_step,
    };
    let mut memory = [0; random::ROOM];
    // It is up and warm, its first words are thrown away, and it holds one back.
    for (place, word) in [(8, 1), (10, 0x6000), (13, 1), (15, 1), (16, 7), (23, 16)] {
        memory[place] = word;
    }
    let words = [0, 16].into_iter().chain(100..116).chain([0]);
    say("16 random words", {
        chip.run(&mut memory, 10, words, retired)?
    })
}
