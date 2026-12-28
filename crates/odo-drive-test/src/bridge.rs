// SPDX-License-Identifier: MIT
//! The windows of a bridge: the linked core against the specification, the crate around it, and its instruction count beside
//! the same written in Rust.

use core::fmt::Write;
use core::hint::black_box;

use odo_drive_bridge::cores::{self, Memory, ROOM};
use odo_drive_bridge::{Refused, Windows};
use odo_drive_core::{Buffer, Fault, Lines, Machine};

use crate::vectors::{ensure, Failure, Vectors};

/// Words of the core, by the table in `OdoDrive.Bridge.Windows.Spec`.
const CALL: usize = 168;
const ANSWER: usize = 174;
/// Where a list begins.
const LIST: usize = 8;
/// How far the main memory is above its own addresses on the bus.
const ABOVE: u64 = 1 << 36;
/// How many windows there are.
const WINDOWS: u64 = 10;
/// A core may take at most so many times as many instructions as the same written in Rust: this over 2.
const BUDGET: u64 = 3;

/// Replays every vector on the core and on the version in Rust, and says how many there were.
pub(crate) fn replay() -> Result<usize, Failure> {
    let mut vectors = Vectors::bridge();
    let mut opened = 0;
    while let Some(first) = vectors.first()? {
        let at = vectors.agreed;
        // What was there before does not matter.
        let mut memory: Memory = [at as u64; ROOM];
        memory[CALL] = first;
        for word in &mut memory[CALL + 1..CALL + 5] {
            *word = vectors.next()?;
        }
        let mut other = memory;
        cores::plan(&mut memory);
        written(&mut other);
        let answer = vectors.next()?;
        opened += usize::from(answer == 1);
        let mut list = [0; 160];
        let list = vectors.fill(&mut list)?;
        for memory in [&memory, &other] {
            let end = LIST + list.len();
            let same = memory[ANSWER] == answer
                && memory[..2] == [LIST as u64, end as u64]
                && memory.get(LIST..end) == Some(&*list);
            ensure(same, "other windows", at)?;
        }
        vectors.agreed += 1;
    }
    let both = opened >= 500 && vectors.agreed - opened >= 500;
    ensure(both, "there are too few vectors", opened)?;
    face()?;
    Ok(vectors.agreed)
}

/// Where the registers of a window are: those of the bus and those of the main memory.
const fn registers(n: u64) -> (u64, u64) {
    if n < 3 {
        (0x402c + 8 * n, 0x40ac + 8 * n)
    } else {
        (0x40bc + 8 * n, 0x40f4 + 8 * n)
    }
}

/// The same as the core, written in Rust. Only the tests use it.
fn written(memory: &mut Memory) {
    let &[a, b, c, d, above] = &memory[CALL..CALL + 5] else {
        return;
    };
    let mut end = LIST;
    for n in 0..WINDOWS {
        write(memory, &mut end, registers(n).0, 0);
    }
    let shut = end;
    let mut n = 0;
    let good = above % (1 << 36) == 0
        && [(a, b), (c, d)].into_iter().all(|(start, length)| {
            start % 4096 == 0 && length % 4096 == 0 && length <= u64::MAX - start && above <= start
        })
        && cut(memory, &mut end, &mut n, a, a + b, above)
        && cut(memory, &mut end, &mut n, c, c + d, above);
    if !good {
        end = shut;
    }
    memory[end..end + 3].copy_from_slice(&[2 | 0x402c << 32, 0, 0]);
    memory[0] = LIST as u64;
    memory[1] = end as u64 + 3;
    memory[ANSWER] = good.into();
}

/// Lists a write to a register.
fn write(memory: &mut Memory, end: &mut usize, register: u64, value: u64) {
    memory[*end..*end + 3].copy_from_slice(&[1 | register << 32, value, 0]);
    *end += 3;
}

/// Opens windows for a range. `false` if there are too few.
fn cut(
    memory: &mut Memory,
    end: &mut usize,
    n: &mut u64,
    mut a: u64,
    mut b: u64,
    above: u64,
) -> bool {
    for shift in 12..=36 {
        let size = 1 << shift;
        for left in [true, false] {
            if a >= b || (if left { a } else { b }) & size == 0 {
                continue;
            }
            if *n == WINDOWS {
                return false;
            }
            let start = if left { a } else { b - size };
            if left {
                a += size;
            } else {
                b -= size;
            }
            let (bus, main) = registers(*n);
            let code = if shift <= 15 { shift + 16 } else { shift - 15 };
            for (register, value) in [
                (bus + 4, start >> 32),
                (main + 4, (start - above) >> 32),
                (main, (start - above) & 0xffff_ffff | 1),
                (bus, start & 0xffff_ffff | code),
            ] {
                write(memory, end, register, value);
            }
            *n += 1;
        }
    }
    a >= b
}

/// A bridge that remembers its registers. After `left` accesses it is gone.
struct Bridge {
    held: [u32; 0x120],
    left: usize,
    /// Whether something was written since the last read.
    waiting: bool,
}

impl Bridge {
    /// Its registers hold anything at first.
    const fn new() -> Self {
        Self {
            held: [0xffff_fff5; 0x120],
            left: usize::MAX,
            waiting: false,
        }
    }

    /// Where a register is kept.
    fn at(&mut self, register: u32) -> Result<&mut u32, Fault> {
        let fault = Fault::Register(register);
        self.left = self.left.checked_sub(1).ok_or(fault)?;
        let place = register.checked_sub(0x4000).ok_or(fault)? / 4;
        self.held.get_mut(place as usize).ok_or(fault)
    }

    /// Where an address of the bus leads to in the main memory, by the registers.
    fn leads(&self, bus: u64) -> Option<u64> {
        let held = |register: u64| u64::from(self.held[(register as usize - 0x4000) / 4]);
        (0..WINDOWS).find_map(|n| {
            let (from, to) = registers(n);
            let size = match held(from) & 31 {
                0 => return None,
                code @ 28.. => 1 << (code - 16),
                code => 1_u64 << (code + 15),
            };
            let start = (held(from) | held(from + 4) << 32) & !(size - 1);
            let main = (held(to) | held(to + 4) << 32) & !4095;
            (bus & !(size - 1) == start).then(|| main + bus % size)
        })
    }
}

impl Machine for &mut Bridge {
    fn rings(&self) -> Buffer {
        Buffer {
            address: 0,
            length: 0,
        }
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
    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        *self.at(register)? = value;
        self.waiting = true;
        Ok(())
    }
    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.waiting = false;
        self.at(register).copied()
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
    fn clean_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(descriptor.address))
    }
    fn refresh_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(descriptor.address))
    }
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(buffer.address))
    }
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(buffer.address))
    }
}

/// The crate around the core: what it opens, that it shuts, and what it says.
fn face() -> Result<(), Failure> {
    let buffer = |address, length| Buffer {
        address: ABOVE + address,
        length,
    };
    let (rings, data) = (buffer(0x10_8000, 0x8000), buffer(0x20_0000, 0x18_0000));
    let reached = |bridge: &Bridge| {
        // Each page around both ranges, at its first and last byte.
        (0..0x400_u64).all(|page| {
            [0, 4095].into_iter().all(|byte| {
                let main = page * 4096 + byte;
                let inside = (0x10_8000..0x11_0000).contains(&main)
                    || (0x20_0000..0x38_0000).contains(&main);
                bridge.leads(ABOVE + main) == inside.then_some(main)
            })
        })
    };
    let nothing =
        |bridge: &Bridge| (0..0x400_u64).all(|i| bridge.leads(ABOVE + i * 4096).is_none());
    let fault = Failure("the bridge was not used rightly", 0);
    let mut bridge = Bridge::new();
    Windows::shut(&mut bridge, ABOVE).map_err(|_| fault)?;
    ensure(
        nothing(&bridge) && !bridge.waiting,
        "a window was not shut",
        0,
    )?;
    let open = |bridge: &mut Bridge, rings, data| {
        let mut windows = Windows::shut(bridge, ABOVE).map_err(Refused::Fault)?;
        windows.open(rings, data)
    };
    let opened = open(&mut bridge, rings, data);
    ensure(opened.is_ok(), "the windows were refused", 0)?;
    ensure(
        reached(&bridge) && !bridge.waiting,
        "a device reaches something else",
        0,
    )?;
    // What cannot be opened leaves nothing open.
    let crooked = buffer(0x20_0800, 0x1000);
    let refused = open(&mut bridge, rings, crooked);
    ensure(refused == Err(Refused::Windows), "it was not refused", 0)?;
    ensure(nothing(&bridge), "a window was left open", 0)?;
    // Then it is opened and shut by the same one.
    let mut windows = Windows::shut(&mut bridge, ABOVE).map_err(|_| fault)?;
    windows.open(rings, data).map_err(|_| fault)?;
    windows.close().map_err(|_| fault)?;
    ensure(nothing(&bridge), "a window was left open", 1)?;
    // A bridge that goes away is no bridge that was opened.
    for left in 0..11 + 11 + 3 * 4 {
        bridge.left = left;
        let gone = open(&mut bridge, rings, data);
        ensure(
            matches!(gone, Err(Refused::Fault(_))),
            "a fault was not told",
            left,
        )?;
    }
    Ok(())
}

/// Counts the instructions of the core beside the same in Rust.
pub(crate) fn measure(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let _ = writeln!(
        out,
        "instructions to plan the windows of a bridge, compiled from Lean / written in Rust"
    );
    for (what, call) in [
        ("shut", [ABOVE, 0, ABOVE, 0]),
        (
            "32 KiB and 1.5 MiB",
            [ABOVE + 0x10_8000, 0x8000, ABOVE + 0x20_0000, 0x18_0000],
        ),
    ] {
        let mut memory: Memory = [0; ROOM];
        memory[CALL..CALL + 4].copy_from_slice(&call);
        memory[CALL + 4] = ABOVE;
        let mut other = memory;
        let start = retired();
        cores::plan(black_box(&mut memory));
        let lean = retired() - start;
        let start = retired();
        written(black_box(&mut other));
        let rust = retired() - start;
        let _ = writeln!(out, "{what}: {lean} / {rust}");
        ensure(memory[..2] == other[..2], "the two versions differ", 0)?;
        let counted = rust != 0 || cfg!(not(target_os = "none"));
        ensure(counted && 2 * lean <= BUDGET * rust, "over budget", 0)?;
    }
    Ok(())
}
