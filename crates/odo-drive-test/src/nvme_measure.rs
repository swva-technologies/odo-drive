// SPDX-License-Identifier: MIT
//! Counts the instructions for a request: of the NVMe driver's core beside the same written in Rust, and of the whole driver
//! beside the bare accesses that it makes.
//!
//! Both versions have to leave the same words, or nothing is counted.

#![allow(unsafe_code)]

use core::fmt::Write;
use core::hint::black_box;
use core::ptr::NonNull;

use odo_drive_core::{Buffer, Fault, Machine};
use odo_drive_nvme::cores::{self, Memory};
use odo_drive_nvme::{
    rings_length, Driver, Event, Job, Nvme, Settings, Submitted, Ticket, PLAIN, ROOM,
};

use crate::constant::{constant, Constant, Parts, BUFFERS, RINGS};
use crate::nvme_written as written;
use crate::vectors::{ensure, Failure};

/// A core may take at most so many times as many instructions as the same written in Rust: this over 2.
const BUDGET: u64 = 3;

/// A page, and how many the memory for buffers has when the core is measured.
const PAGE: u64 = 4096;
const PAGES: u64 = 1024;

/// The memory of a driver whose controller runs, with a queue of so many places.
fn ready(depth: u64) -> Memory {
    let mut memory = [0; ROOM];
    for (place, word) in [
        (8, RINGS),
        (9, 10 * PAGE),
        (12, 40),
        (13, 64),
        (15, 9),
        (16, depth),
        (19, 1_000_000),
        (20, BUFFERS),
        (21, PAGES * PAGE),
        // What the controller says of itself.
        (64, 1023),
        (65, 1 << 5),
    ] {
        memory[place] = word;
    }
    cores::judge(&mut memory);
    for (place, word) in [
        (30, 6),
        (33, 1_000_000),
        (34, u64::MAX),
        (36, 1),
        (39, 1 << 20),
        (40, 1 << 30),
    ] {
        memory[place] = word;
    }
    memory
}

/// Whether two memories have the same state, news, list and places.
fn same(one: &Memory, other: &Memory) -> bool {
    let end = one[1] as usize;
    one[0..2] == other[0..2]
        && one[30..44] == other[30..44]
        && one[57] == other[57]
        && (one[57] == 0 || one[58..60] == other[58..60])
        && one.get(96..end) == other.get(96..end)
        && one[128..] == other[128..]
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
        call: &[u64],
        rust: impl FnOnce(&mut Memory) -> Option<()>,
    ) -> Result<(), Failure> {
        self.lean[64..76].fill(0);
        self.lean[64..64 + call.len()].copy_from_slice(call);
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
    fn submit(&mut self, reads: bool, words: [u64; 4]) -> Result<(), Failure> {
        let [a, b, c, d] = words;
        let kind = if reads { 3 } else { 4 };
        self.call(&[kind, a, b, c, d], |m| written::submit(m, reads, words))
    }

    /// The controller has answered the request at this place, which is the next answer, and no other.
    fn over(&mut self, at: u64) -> Result<(), Failure> {
        self.call(&[0, 7], |m| written::time(m, 7))?;
        let mut hear = |i: u64, words: [u64; 4]| {
            let address = RINGS + 3 * PAGE + 16 * i;
            let [a, b, c, d] = words;
            self.call(&[2, address, 3, 4, a, b, c, d], |m| {
                written::answer(m, address, words)
            })
        };
        hear(at, [0, 0, 1 << 16, at | 1 << 16])?;
        hear(at + 1, [0, 0, 0, 0])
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
        "instructions for each request in the NVMe driver's core, compiled from Lean / written in Rust"
    );
    for depth in [16, 64] {
        let memory = ready(depth);
        let mut versions = Versions {
            lean: memory,
            rust: memory,
            spent: [0; 2],
            retired,
        };
        for (at, (reads, blocks, what)) in [
            (true, 8, "4 KiB read"),
            (false, 8, "4 KiB written"),
            (true, 2048, "1 MiB read"),
        ]
        .into_iter()
        .enumerate()
        {
            versions.submit(reads, [12345, blocks, BUFFERS + 512, 512 * blocks])?;
            let taken = versions.spent();
            versions.over(at as u64)?;
            let over = versions.spent();
            let _ = writeln!(
                out,
                "{what}, a queue of {depth}: {} / {} to take the request, {} / {} until it is over",
                taken[0], taken[1], over[0], over[1]
            );
            let right = |[lean, rust]: [u64; 2]| 2 * lean <= BUDGET * rust;
            ensure(right(taken) && right(over), "over budget", 0)?;
        }
    }
    whole(out, retired)
}

/// What the registers say at the start: queues of up to 1024 entries, commands for reading and writing, and nothing of
/// the state.
const ANSWERS: [(u32, u32); 3] = [(0x00, 1023), (0x04, 1 << 5), (STATUS, 0)];
const STATUS: u32 = 0x1c;

/// How many requests are made at once.
const BURSTS: [u64; 2] = [1, 4];
/// How many there are of each burst.
const EACH: u64 = 4;
/// How many bytes the memory for rings has.
const LENGTH: usize = rings_length(EACH as usize * PAGE as usize);

/// Answers as a controller does.
///
/// # Safety
///
/// As for [`Parts::change`].
unsafe fn answer(parts: NonNull<Parts>, page: usize, i: usize, words: [u32; 4]) {
    for (j, word) in words.into_iter().enumerate() {
        Parts::change(parts, 1024 * page + 4 * i + j, word);
    }
}

/// Pages that are read, by the whole driver, and the accesses alone.
fn whole(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let mut parts = Parts::default();
    let start = NonNull::from(&mut parts);
    // SAFETY: `parts` lives to the end of this function and is used only through the two machines, one after
    // the other, and by `change` and `say` between their calls.
    let (one, other) = unsafe { (Parts::buffers(start), Parts::buffers(start)) };
    let (Some(one), Some(other)) = (one, other) else {
        return Err(Failure("no region", 0));
    };
    let no = Failure("the driver did not go on", 0);
    let mut memory = [0; ROOM];
    // SAFETY: as above.
    let machine = unsafe { constant(start, &one, [Nvme; 2], &ANSWERS, LENGTH) }.ok_or(no)?;
    let settings = Settings {
        block: 512,
        depth: 16,
        limit: 1_000_000,
    };
    let before = retired();
    let mut driver = Driver::new(&mut memory, machine, &PLAIN, 40, settings).map_err(|_| no)?;
    let judged = retired() - before;
    let _ = writeln!(
        out,
        "to judge the NVMe controller, with its accesses: {judged}"
    );
    let mut now = 0;
    while driver.blocks().is_none() {
        now = driver.wake().ok_or(no)?.max(now);
        ensure(now < 1_000_000, no.0, 1)?;
        driver.poll(now, |_| {}).map_err(|_| no)?;
        // SAFETY: no call is under way.
        unsafe {
            // It is ready once it may run, and has answered everything at once.
            if Parts::written(start, 0x14) & 1 != 0 {
                Parts::say(start, STATUS, 1);
                for i in 0..5 {
                    answer(start, 1, i as usize, [0, 0, 0, i | 1 << 16]);
                }
                for (page, word, value) in [(4, 19, 0), (5, 0, 1 << 20), (5, 1, 0), (5, 6, 0)] {
                    Parts::change(start, 1024 * page + word, value);
                }
                Parts::change(start, 1024 * 5 + 32, 9 << 16);
            }
        }
    }
    let mut spent = [0; 2];
    let mut at = 0;
    for (spent, burst) in spent.iter_mut().zip(BURSTS) {
        for _ in 0..EACH / burst {
            let before = retired();
            for i in 0..burst {
                let job = Job::Read {
                    first: 8 * i,
                    blocks: 8,
                    buffer: black_box(Buffer {
                        address: BUFFERS + PAGE * i,
                        length: PAGE,
                    }),
                };
                let submitted = driver.submit(now, job, |_| {}).map_err(|_| no)?;
                ensure(submitted == Submitted::Accepted(Ticket(at + i)), no.0, 2)?;
            }
            *spent += retired() - before;
            for i in at..at + burst {
                // SAFETY: no call is under way.
                unsafe { answer(start, 3, i as usize, [0, 0, 1 << 16, i as u32 | 1 << 16]) };
            }
            at += burst;
            let mut came = 0;
            let before = retired();
            let done = driver.poll(now, |event| {
                came += u64::from(matches!(event, Event::Finished(_, Ok(PAGE))));
            });
            *spent += retired() - before;
            ensure(done.is_ok() && came == burst, no.0, 3)?;
        }
        *spent /= EACH;
    }
    // SAFETY: as above, and the driver is not used any more.
    let mut machine = unsafe { constant(start, &other, [Nvme; 2], &ANSWERS, LENGTH) }.ok_or(no)?;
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
            "4 KiB read, {burst} at once, by the whole driver / the bare accesses: {} / {}",
            spent[i], bare[i]
        );
    }
    Ok(())
}

/// What so many requests do to the device, with the places checked, and without a driver.
#[inline(never)]
fn accesses(machine: &mut Constant<'_, Nvme>, burst: u64) -> Result<(), Fault> {
    for i in 0..burst {
        let at = RINGS + 2 * PAGE + 64 * i;
        for j in 1..16 {
            machine.put(at + 4 * j, j as u32)?;
        }
        machine.writes_first();
        machine.put(at, 2)?;
        machine.writes_first();
        machine.write(0x1008, i as u32 + 1)?;
    }
    // One answer more, which is not there.
    for i in 0..=burst {
        let at = RINGS + 3 * PAGE + 16 * i;
        black_box(machine.get(at + 12)?);
        machine.reads_first();
        for j in 0..3 {
            black_box(machine.get(at + 4 * j)?);
        }
        machine.reads_first();
    }
    machine.writes_first();
    machine.write(0x100c, burst as u32)
}
