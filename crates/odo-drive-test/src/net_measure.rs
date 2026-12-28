// SPDX-License-Identifier: MIT
//! Counts the instructions for a frame: of the Ethernet driver's core beside the same written in Rust, and of the
//! whole driver beside the bare accesses that it makes.
//!
//! Both versions have to leave the same words, or nothing is counted.

#![allow(unsafe_code)]

use core::fmt::Write;
use core::hint::black_box;
use core::ptr::NonNull;

use odo_drive_core::{Buffer, Fault, Machine};
use odo_drive_net::cores::{self, Memory};
use odo_drive_net::{Board, Driver, Event, Gem, Job, Settings, Submitted, ROOM};

use crate::constant::{constant, Constant, Parts, BUFFERS, RINGS};
use crate::net_written as written;
use crate::vectors::{ensure, Failure};

/// A core may take at most so many times as many instructions as the same written in Rust: this over 2.
const BUDGET: u64 = 3;

/// How many requests of each kind there can be, and the size of a buffer.
const EACH: u64 = 4;
const SIZE: u64 = 1536;

/// The memory of a driver whose controller runs, with descriptors of 16 bytes or of 8.
fn ready(wide: bool) -> Memory {
    let mut memory = [0; ROOM];
    for (place, word) in [
        (8, RINGS),
        (9, 0x1000),
        (12, if wide { 40 } else { 32 }),
        (19, 1),
        (21, 100),
        (23, EACH),
        (24, EACH),
        (25, SIZE),
        (27, 1_000_000),
        (28, BUFFERS),
        (29, 8 * SIZE),
        // What the controller says of itself.
        (64, u64::from(wide) << 23),
        (65, 0),
        (66, 0),
    ] {
        memory[place] = word;
    }
    cores::judge(&mut memory);
    (memory[30], memory[34]) = (4, 1_000_000);
    memory
}

/// Whether two memories have the same state, news, list, requests and marks.
fn same(one: &Memory, other: &Memory) -> bool {
    let end = one[1] as usize;
    one[0..2] == other[0..2]
        && one[30..47] == other[30..47]
        && one[57] == other[57]
        && (one[57] == 0 || one[58..60] == other[58..60])
        && one.get(96..end) == other.get(96..end)
        && one[160..] == other[160..]
}

/// Both versions side by side, and what they took.
struct Versions {
    lean: Memory,
    rust: Memory,
    spent: [u64; 2],
    retired: fn() -> u64,
}

impl Versions {
    /// One call by both.
    fn call(
        &mut self,
        call: [u64; 5],
        rust: impl FnOnce(&mut Memory) -> Option<()>,
    ) -> Result<(), Failure> {
        self.lean[64..69].copy_from_slice(&call);
        let start = (self.retired)();
        cores::step(black_box(&mut self.lean));
        self.spent[0] += (self.retired)() - start;
        let start = (self.retired)();
        let done = rust(black_box(&mut self.rust));
        self.spent[1] += (self.retired)() - start;
        let good = done.is_some() && self.lean[56] == 1 && same(&self.lean, &self.rust);
        ensure(good, "the two versions differ", call[0] as usize)
    }

    /// Hands over a request.
    fn submit(&mut self, sends: bool, share: u64) -> Result<(), Failure> {
        let start = BUFFERS + SIZE * share;
        if sends {
            self.call([4, start, 1514, 0, 0], |m| written::send(m, start, 1514))
        } else {
            self.call([3, start, SIZE, 0, 0], |m| written::receive(m, start, SIZE))
        }
    }

    /// The controller is done with one request of this kind, and with no other.
    fn over(&mut self, sends: bool, at: u64, wide: bool) -> Result<(), Failure> {
        self.call([0, 7, 0, 0, 0], |m| written::time(m, 7))?;
        self.call([1, 0x24, 2, 0, 0], |m| written::interrupts(m, 2))?;
        let size = if wide { 16 } else { 8 };
        let ring = |sends: bool, at: u64| RINGS + size * (at + u64::from(sends) * EACH);
        let mut hear = |sends: bool, at: u64, words: [u64; 2]| {
            let (address, first) = (ring(sends, at), u64::from(sends));
            self.call([2, address, first, words[0], words[1]], |m| {
                written::descriptor(m, address, first, words)
            })
        };
        if sends {
            hear(true, at, [0, 1 << 31])?;
            hear(true, at + 1, [0, 0])?;
            hear(false, 0, [0, 0])
        } else {
            hear(false, at, [1, 0xc000 | 1514])?;
            hear(false, at + 1, [0, 0])
        }
    }

    /// What was spent since the last time.
    fn spent(&mut self) -> [u64; 2] {
        core::mem::take(&mut self.spent)
    }
}

/// Checks that both versions do the same, and says how many instructions each took.
pub(crate) fn measure(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let _ = writeln!(
        out,
        "instructions for each frame in the Ethernet driver's core, compiled from Lean / written in Rust"
    );
    for (wide, what) in [(true, "long"), (false, "short")] {
        let memory = ready(wide);
        let mut versions = Versions {
            lean: memory,
            rust: memory,
            spent: [0; 2],
            retired,
        };
        for share in 0..EACH {
            versions.submit(false, share)?;
        }
        let mut receive = versions.spent().map(|spent| spent / EACH);
        versions.over(false, 0, wide)?;
        let received = versions.spent();
        for share in EACH..2 * EACH {
            versions.submit(true, share)?;
        }
        let mut send = versions.spent().map(|spent| spent / EACH);
        // The oldest request to receive is the second one now.
        versions.lean[43] = 0;
        versions.rust[43] = 0;
        versions.over(true, 0, wide)?;
        let sent = versions.spent();
        for (what_for, taken, over) in [
            ("a frame that comes in", &mut receive, received),
            ("a frame that is sent", &mut send, sent),
        ] {
            let _ = writeln!(
                out,
                "{what_for}, {what} addresses: {} / {} to take the request, {} / {} until it is over",
                taken[0], taken[1], over[0], over[1]
            );
            let right = |[lean, rust]: [u64; 2]| 2 * lean <= BUDGET * rust;
            ensure(right(*taken) && right(over), "over budget", 0)?;
        }
    }
    whole(out, retired)
}

/// What the registers always say. One word answers every question to the link chip: that there is a link, that
/// both sides have agreed, and that they can do 1000 Mbit/s.
const ANSWERS: [(u32, u32); 5] = [
    (0x00, 0x10),
    (0x08, 4),
    (0x34, 0xb24),
    // Bit 23: long addresses. Bit 23: an interrupt is over once it is read.
    (0x294, 1 << 23),
    (0x280, 1 << 23),
];

/// How many frames come at once.
const BURSTS: [u64; 2] = [1, EACH];

/// Frames that come in, by the whole driver, and the accesses alone.
fn whole(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let mut parts = Parts::default();
    let start = NonNull::from(&mut parts);
    // SAFETY: `parts` lives to the end of this function and is used only through the two machines, one after
    // the other, and by `change` between their calls.
    let (one, other) = unsafe { (Parts::buffers(start), Parts::buffers(start)) };
    let (Some(one), Some(other)) = (one, other) else {
        return Err(Failure("no region", 0));
    };
    let no = Failure("the driver did not go on", 0);
    let mut memory = [0; ROOM];
    // SAFETY: as above.
    let machine = unsafe { constant(start, &one, [Gem; 2], &ANSWERS, 1536) }.ok_or(no)?;
    let board = Board {
        chip: 1,
        clock: 100,
        pins: 1,
        fixes: &[],
    };
    let settings = Settings {
        receives: EACH as u16,
        sends: EACH as u16,
        buffer: SIZE as u16,
        limit: 1_000_000,
    };
    let mut driver = Driver::new(&mut memory, machine, &board, 40, settings).map_err(|_| no)?;
    let mut now = 0;
    while driver.link().is_none() {
        driver.poll(now, |_| {}).map_err(|_| no)?;
        ensure(now < 1_000_000, no.0, 1)?;
        now += 1000;
    }
    let share = |i: u64| Buffer {
        address: BUFFERS + SIZE * i,
        length: SIZE,
    };
    let mut spent = [0; 2];
    for (spent, burst) in spent.iter_mut().zip(BURSTS) {
        // All of them again from the first descriptor on: the last round ended there.
        for round in 0..EACH / burst {
            let before = retired();
            for i in 0..burst {
                let job = Job::Receive(black_box(share(round * burst + i)));
                let submitted = driver.submit(now, job, |_| {}).map_err(|_| no)?;
                ensure(submitted != Submitted::Refused, no.0, 2)?;
            }
            *spent += retired() - before;
            for i in 0..burst {
                let word = 4 * (round * burst + i) as usize;
                // SAFETY: no call is under way.
                unsafe {
                    let last = if word == 4 * EACH as usize - 4 { 3 } else { 1 };
                    Parts::change(start, word + 1, 0xc000 | 1514);
                    Parts::change(start, word, last);
                }
            }
            let mut came = 0;
            let before = retired();
            let done = driver.poll(now, |event| {
                came += u64::from(matches!(event, Event::Finished(_, Ok(1514))));
            });
            *spent += retired() - before;
            ensure(done.is_ok() && came == burst, no.0, 3)?;
        }
        *spent /= EACH;
    }
    // SAFETY: as above, and the driver is not used any more.
    let mut machine = unsafe { constant(start, &other, [Gem; 2], &ANSWERS, 1536) }.ok_or(no)?;
    let mut bare = [0; 2];
    for (bare, burst) in bare.iter_mut().zip(BURSTS) {
        let before = retired();
        let done = accesses(black_box(&mut machine), burst);
        *bare = (retired() - before) / burst;
        ensure(done.is_ok(), no.0, 4)?;
    }
    let counted = bare != [0; 2] || cfg!(not(target_os = "none"));
    ensure(counted, "nothing was counted", 0)?;
    for (i, burst) in BURSTS.into_iter().enumerate() {
        let _ = writeln!(
            out,
            "a frame that comes in, {burst} at once, by the whole driver / the bare accesses: {} / {}",
            spent[i], bare[i]
        );
    }
    Ok(())
}

/// What so many frames that come in do to the device, with the places checked, and without a driver.
#[inline(never)]
fn accesses(machine: &mut Constant<'_, Gem>, burst: u64) -> Result<(), Fault> {
    for i in 0..burst {
        let at = RINGS + 16 * i;
        machine.put(at + 4, 0)?;
        machine.put(at + 8, 0)?;
        machine.put(at + 12, 0)?;
        machine.writes_first();
        machine.put(at, (BUFFERS + SIZE * i) as u32)?;
        machine.writes_first();
        machine.write(0, 0x1c)?;
    }
    black_box(machine.read(0x24)?);
    machine.reads_first();
    for i in 0..burst {
        let at = RINGS + 16 * i;
        black_box(machine.get(at)?);
        machine.reads_first();
        black_box(machine.get(at + 4)?);
        machine.reads_first();
    }
    Ok(())
}
