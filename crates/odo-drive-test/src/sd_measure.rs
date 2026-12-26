// SPDX-License-Identifier: MIT
//! Counts the instructions of a request to the SD card driver: of its core beside the same written in Rust, and
//! of the whole driver beside the bare accesses that it makes.
//!
//! Both versions have to leave the same words, or nothing is counted.

#![allow(unsafe_code)]

use core::fmt::Write;
use core::hint::black_box;
use core::ptr::NonNull;

use odo_drive_core::{
    BoardRegisters, Buffer, Device, Fault, Lines, Machine, NoRegisters, Region, Registers, Same,
};
use odo_drive_sd::cores::{self, Call, Memory};
use odo_drive_sd::{Driver, Job, Sdhci, Submitted, PLAIN, ROOM};

use crate::sd_written;
use crate::vectors::{ensure, Failure};

/// A core may take at most so many times as many instructions as the same written in Rust: this over 2.
const BUDGET: u64 = 4;

/// Requests that are measured: a name, how many buffers and how many blocks for each.
const REQUESTS: [(&str, usize, u64); 4] = [
    ("4 KiB in 1 buffer", 1, 8),
    ("64 KiB in 1 buffer", 1, 128),
    ("64 KiB in 16 buffers", 16, 8),
    ("64 KiB in 128 buffers", 128, 1),
];

/// The memory of a driver that is ready, with descriptors that have long addresses.
fn ready(line: u64) -> Memory {
    let mut memory = [0; ROOM];
    for (place, word) in [
        (8, 2),
        (9, line),
        (10, line),
        (11, 40),
        (14, 1_000_000),
        (48, 0x1129_64b2),
        (49, 2),
        (64, 0x1000),
        (65, 1536),
        (66, 0x10_0000),
        (67, 0x10_0000),
        (68, 0x20_0000),
        (69, 0x10_0000),
    ] {
        memory[place] = word;
    }
    cores::judge(&mut memory);
    // The card has 32 GiB.
    for (place, word) in [(18, 15), (21, u64::MAX), (28, 0xffff << 8), (29, 0x40_0e00)] {
        memory[place] = word;
    }
    memory
}

/// Whether two memories have the same state, loan, news and list.
fn same(one: &Memory, other: &Memory) -> bool {
    let end = one[1] as usize;
    one[18..44] == other[18..44]
        && one[1] == other[1]
        && one[128..384] == other[128..384]
        && one.get(640..end) == other.get(640..end)
}

/// One request by both versions. The counts are those of the core and of the Rust version, first to take it and
/// then until it is over.
fn versions(
    kind: u64,
    count: usize,
    each: u64,
    line: u64,
    retired: fn() -> u64,
) -> Result<[[u64; 2]; 2], Failure> {
    let mut lean = ready(line);
    for i in 0..count {
        // From the last range that is looked at, so that both are.
        lean[384 + 2 * i] = 0x20_0000 + 512 * each * i as u64;
        lean[385 + 2 * i] = 512 * each;
    }
    let mut rust = lean;
    let blocks = each * count as u64;
    let start = retired();
    let ask = Call::Ask {
        what: kind + 1,
        first: 77,
        blocks,
        buffers: count as u64,
        now: 5,
    };
    cores::step(black_box(&mut lean), ask);
    let taken = [retired() - start, {
        let start = retired();
        let answer = sd_written::submit(black_box(&mut rust), kind, 77, blocks, count, 5);
        let spent = retired() - start;
        ensure(answer.is_some(), "a request was not taken", count)?;
        spent
    }];
    ensure(same(&lean, &rust), "the two versions differ", count)?;
    let mut over = [0; 2];
    let start = retired();
    cores::step(black_box(&mut lean), Call::Time { now: 6 });
    over[0] += retired() - start;
    let start = retired();
    let mut good = sd_written::time(black_box(&mut rust), 6).is_some();
    over[1] += retired() - start;
    good &= same(&lean, &rust);
    // A write also looks whether the card is still at work.
    let answers = [(0x30, 3), (0x24, 0x1f_0000), (0x1c, 0x900)];
    for (register, value) in answers.into_iter().filter(|a| kind == 2 || a.0 != 0x24) {
        let start = retired();
        cores::step(black_box(&mut lean), Call::Register { register, value });
        over[0] += retired() - start;
        let start = retired();
        good &= sd_written::hear(black_box(&mut rust), register, value).is_some();
        over[1] += retired() - start;
        good &= same(&lean, &rust);
    }
    ensure(good && lean[41] == 4, "the two versions differ", count)?;
    Ok([taken, over])
}

/// Checks that both versions do the same, and says how many instructions each took.
pub(crate) fn measure(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let _ = writeln!(
        out,
        "instructions for each request to the SD card driver's core, compiled from Lean / written in Rust"
    );
    for (line, care) in [(0, ""), (64, ", with care for the cache")] {
        for (kind, what) in [(1, "read"), (2, "write")] {
            for (name, count, each) in REQUESTS {
                let [taken, over] = versions(kind, count, each, line, retired)?;
                let _ = writeln!(
                    out,
                    "{what} {name}{care}: {} / {} to take it, {} / {} until it is over",
                    taken[0], taken[1], over[0], over[1]
                );
                let right = |[lean, rust]: [u64; 2]| 2 * lean <= BUDGET * rust;
                ensure(right(taken) && right(over), "over budget", count)?;
            }
        }
    }
    whole(out, retired)
}

/// Registers in ordinary memory. What is written goes to one window, and what is read comes from another, which
/// says what a card says that works.
struct Constant<'a> {
    device: Device<'a, Sdhci, NoRegisters, Same, Same>,
    reads: Registers<Sdhci>,
}

impl Machine for Constant<'_> {
    fn rings(&self) -> Buffer {
        self.device.rings()
    }
    fn buffers(&self, number: usize) -> Option<Buffer> {
        self.device.buffers(number)
    }
    fn lines(&self) -> Lines {
        self.device.lines()
    }
    #[inline]
    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.device.write(register, value)
    }
    #[inline]
    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.reads.read(register)
    }
    fn board(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.device.board(register, value)
    }
    #[inline]
    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.device.put(address, word)
    }
    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        self.device.get(address)
    }
    #[inline]
    fn writes_first(&mut self) {
        self.device.writes_first();
    }
    #[inline]
    fn reads_first(&mut self) {
        self.device.reads_first();
    }
    fn clean_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        self.device.clean_descriptor(descriptor)
    }
    fn refresh_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        self.device.refresh_descriptor(descriptor)
    }
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.device.clean(buffer)
    }
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.device.refresh(buffer)
    }
}

/// Four parts of ordinary memory: the two windows, the table and the buffers.
#[repr(C, align(64))]
struct Parts([[u32; 1024]; 4]);

/// The parts as a machine.
///
/// # Safety
///
/// Nothing else uses the parts while the machine lives.
unsafe fn constant<'a>(parts: NonNull<Parts>, buffers: &'a mut [Region]) -> Option<Constant<'a>> {
    let at = |part: usize| parts.cast::<[u32; 1024]>().add(part).cast::<u8>();
    // The answers. One word answers every question that a card is asked at this register while it starts.
    for (register, value) in [
        (0x10, 0xc000_01aa),
        (0x14, 0xffff << 8),
        (0x1c, 0x40_0e00),
        (0x20, 1),
        (0x24, 0x1f_0000),
        (0x2c, 2),
        (0x30, 0x23),
        (0x40, 0x1129_64b2),
        (0xfc, 2 << 16),
    ] {
        at(0).cast::<u32>().add(register / 4).write(value);
    }
    if let Some(buffer) = buffers.first_mut() {
        *buffer = Region::new(at(3), 0x10_0000, 4096)?;
    }
    Some(Constant {
        device: Device {
            registers: Registers::new(at(1), 0x100, Sdhci),
            board: BoardRegisters::none(),
            descriptors: Region::new(at(2), 0x1000, 1536)?,
            rings: Same,
            buffers,
            data: Same,
        },
        reads: Registers::new(at(0), 0x100, Sdhci),
    })
}

/// A whole read of 4 KiB by the driver, and the accesses alone.
fn whole(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let mut parts = Parts([[0; 1024]; 4]);
    let start = NonNull::from(&mut parts);
    // SAFETY: `parts` lives to the end of this function and is used only through the two machines, one after
    // the other. The region in `buffers` is replaced before it is used.
    let (mut one, mut other) = unsafe {
        let place = |part: usize| start.cast::<[u32; 1024]>().add(part).cast::<u8>();
        (
            [Region::new(place(3), 0, 4).ok_or(Failure("no region", 0))?],
            [Region::new(place(3), 0, 4).ok_or(Failure("no region", 0))?],
        )
    };
    let no = Failure("the driver did not go on", 0);
    let buffer = [Buffer {
        address: 0x10_0000,
        length: 4096,
    }];
    let mut memory = [0; ROOM];
    // SAFETY: as above.
    let machine = unsafe { constant(start, &mut one) }.ok_or(no)?;
    let mut driver = Driver::new(&mut memory, machine, &PLAIN, 40, 1_000_000).map_err(|_| no)?;
    let mut now = 0;
    while driver.card().is_none() {
        let heard = driver.poll(now).map_err(|_| no)?;
        ensure(heard.finished.is_none() && now < 1_000_000, no.0, 1)?;
        now += 10_000;
    }
    // From here on the card says that all is well, where it said how large it is.
    // SAFETY: `parts` lives, and the driver reads this word only in a call.
    unsafe { start.cast::<u32>().add(0x1c / 4).write_volatile(0x900) };
    let before = retired();
    let job = Job::Read {
        first: 77,
        blocks: 8,
        buffers: black_box(&buffer),
    };
    let submitted = driver.submit(now, job).map_err(|_| no)?;
    let heard = driver.poll(now + 1).map_err(|_| no)?;
    let spent = retired() - before;
    let good = submitted != Submitted::Refused && matches!(heard.finished, Some((_, Ok(4096))));
    ensure(good, no.0, 2)?;
    // SAFETY: as above, and the driver is not used any more.
    let mut machine = unsafe { constant(start, &mut other) }.ok_or(no)?;
    let before = retired();
    let done = accesses(black_box(&mut machine));
    let bare = retired() - before;
    ensure(done.is_ok(), no.0, 3)?;
    let counted = bare != 0 || cfg!(not(target_os = "none"));
    ensure(counted, "nothing was counted", 0)?;
    let _ = writeln!(
        out,
        "a read of 4 KiB in 1 buffer by the whole driver / the bare accesses: {spent} / {bare}"
    );
    Ok(())
}

/// What a read of 8 blocks does to the device, with its places checked, and without a driver.
#[inline(never)]
fn accesses(machine: &mut impl Machine) -> Result<(), Fault> {
    machine.put(0x1004, 0x10_0000)?;
    machine.put(0x1008, 0)?;
    machine.writes_first();
    machine.put(0x1000, 0x1000_0023)?;
    for (register, value) in [
        (0x58, 0x1000),
        (0x5c, 0),
        (0x06, 8),
        (0x08, 77),
        (0x0c, 0x37),
        (0x0e, 0x123a),
    ] {
        machine.writes_first();
        machine.write(register, value)?;
    }
    for register in [0x30, 0x1c] {
        black_box(machine.read(register)?);
        machine.reads_first();
    }
    machine.writes_first();
    machine.write(0x30, 0x33)
}
