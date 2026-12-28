// SPDX-License-Identifier: MIT
//! Counts the instructions of the core for an SMMU beside the same written in Rust: to lend a device its memory, all of its tables included, and to
//! cut it off.
//!
//! Both versions have to leave the same words, or nothing is counted. The one in Rust is for this alone: nothing else may use it. It does not
//! do what the driver does at its start and after failures.

use core::fmt::Write;
use core::hint::black_box;

use odo_drive_smmu::cores::{self, Memory, ROOM};

use crate::vectors::{ensure, Failure};

/// A core may take at most so many times as many instructions as the same written in Rust: this over 2.
const BUDGET: u64 = 3;

/// Where the list and the places of the devices begin.
const LIST: usize = 96;
const SLOTS: usize = 128;
/// The memory for the tables, and for devices.
const TABLES: u64 = 0x4_0000;
const DEVICES: u64 = 0x4000_0000;
/// A device's stream and its memory: 32 KiB and 1.5 MiB, as an NVMe disk has.
const LENT: [u64; 5] = [
    8,
    DEVICES + 0x10_8000,
    0x8000,
    DEVICES + 0x20_0000,
    0x18_0000,
];

/// The driver of an SMMU that runs. All places but one are taken.
fn ready(devices: u64) -> Memory {
    let mut memory = [0; ROOM];
    for (place, word) in [
        (8, TABLES),
        (9, 4096 * (1 + 9 * devices + 1)),
        (12, 39),
        (15, 6),
        (16, devices),
        (18, 10_000),
        (20, DEVICES),
        (21, 0x4000_0000),
        // What the SMMU says of itself, shut.
        (64, 0x9),
        (65, 19 << 21 | 16),
        (66, 0x15),
        (69, 1 << 20),
    ] {
        memory[place] = word;
    }
    cores::judge(&mut memory);
    memory[30] = 4;
    memory[33] = u64::MAX;
    memory[34] = u64::MAX;
    memory[37] = devices;
    for (i, slot) in memory[SLOTS..].chunks_exact_mut(8).enumerate() {
        let i = i as u64;
        if i + 1 < devices {
            let at = DEVICES + 0x100_0000 * (i + 1);
            slot.copy_from_slice(&[i + 1, 20 + i, 2, at, 4096, at + 8192, 4096, 0]);
        }
    }
    memory
}

/// Whether two ranges share something.
fn meet(a: u64, la: u64, b: u64, lb: u64) -> bool {
    if a <= b {
        b - a < la
    } else {
        a - b < lb
    }
}

/// So long after a time.
fn later(memory: &Memory, wait: u64) -> u64 {
    memory[32].saturating_add(wait)
}

/// Writes actions into the list.
struct List<'a> {
    memory: &'a mut Memory,
    end: usize,
}

impl<'a> List<'a> {
    fn new(memory: &'a mut Memory) -> Self {
        Self { memory, end: LIST }
    }

    fn push(&mut self, words: &[u64]) -> Option<()> {
        let end = self.end + words.len();
        let room = self.memory.get_mut(self.end..end.min(SLOTS))?;
        room.copy_from_slice(words);
        self.end = end;
        Some(())
    }

    /// The SMMU has to forget what it read.
    fn flush(&mut self) -> Option<()> {
        let bell = 4 - self.memory[35];
        self.memory[35] = bell;
        self.memory[33] = later(self.memory, 10);
        self.memory[34] = later(self.memory, self.memory[18]);
        self.push(&[1 | 0x98 << 32, bell, 0])
    }

    fn done(self) -> Option<()> {
        self.memory[0] = LIST as u64;
        self.memory[1] = self.end as u64;
        Some(())
    }
}

/// The places of the devices.
fn slots(memory: &Memory) -> impl Iterator<Item = &[u64]> {
    memory[SLOTS..].chunks_exact(8).take(memory[16] as usize)
}

/// Whether the words can be those of a driver. The core looks at that on every call too, because it has to be right on any words.
fn fits(memory: &Memory) -> bool {
    let place = SLOTS + 8 * memory[36].min(16) as usize;
    let Some(&[_, stream, _, a, la, c, lc, _]) = memory[place..].first_chunk() else {
        return false;
    };
    let large = 1 << 44;
    let drawn = a <= large && c <= large && (1..=large).contains(&la) && (1..=large).contains(&lc);
    memory[8] <= 1 << 43
        && memory[8].is_multiple_of(4096)
        && (32..=43).contains(&memory[12])
        && (6..=20).contains(&memory[15])
        && (1..=16).contains(&memory[16])
        && memory[20] <= 1 << 43
        && memory[21] <= 1 << 43
        && memory[31] <= (1 << 20) + 1
        && memory[35] <= 4
        && memory[36] <= 16
        && memory[37] <= 1 << 55
        && stream < 1 << 20
        && (memory[30] != 5 || drawn)
}

/// Whether a request can be made with this stream.
fn takes(memory: &Memory, stream: u64) -> bool {
    memory[30] == 4 && memory[37] < 1 << 55 && stream < 1 << memory[15]
}

/// Takes a request to lend memory.
#[inline(never)]
fn lend(memory: &mut Memory, [stream, a, la, b, lb]: [u64; 5]) -> Option<()> {
    let (data, size) = (memory[20], memory[21]);
    let whole = |start: u64, length: u64| {
        start.is_multiple_of(4096)
            && length.is_multiple_of(4096)
            && length != 0
            && start >= data
            && length <= size
            && start - data <= size - length
    };
    if !takes(memory, stream) || !whole(a, la) || !whole(b, lb) || meet(a, la, b, lb) {
        return None;
    }
    let mut free = None;
    for (key, slot) in slots(memory).enumerate() {
        let &[mark, other, _, x, lx, y, ly, _] = slot else {
            return None;
        };
        if mark <= memory[38] {
            free = free.or(Some(key));
        } else if other == stream
            || meet(x, lx, a, la)
            || meet(y, ly, a, la)
            || meet(x, lx, b, lb)
            || meet(y, ly, b, lb)
        {
            return None;
        }
    }
    let key = free?;
    let serial = memory[37];
    let slot = memory.get_mut(SLOTS + 8 * key..SLOTS + 8 * key + 7)?;
    slot.copy_from_slice(&[serial + 1, stream, 0, a, la, b, lb]);
    (memory[30], memory[31], memory[33], memory[34]) = (5, 0, memory[32], u64::MAX);
    (memory[36], memory[37]) = (key as u64, serial + 1);
    (memory[57], memory[58], memory[59]) = (1, serial, 0);
    List::new(memory).done()
}

/// Where the tables of a device are: the first one, and the others.
fn tables(memory: &Memory, key: u64) -> (u64, u64, u64) {
    let roots = 1 << memory[12].saturating_sub(39);
    let start = memory[8] + (64 << memory[15]);
    let others = start + 4096 * (roots * memory[16] + 8 * key);
    (roots, start + 4096 * roots * key, others)
}

/// Writes the next piece of a device's tables, or its entry after the last one.
#[inline(never)]
fn draw(memory: &mut Memory) -> Option<()> {
    let (key, n) = (memory[36], memory[31]);
    let &[_, stream, _, a, la, c, lc, _] = memory.get(SLOTS + 8 * key as usize..)?.first_chunk()?;
    let (roots, first, others) = tables(memory, key);
    if n >= 64 * roots + 512 {
        let reach = [32, 36, 40, 42, 44].iter().position(|&r| r == memory[13]);
        let kind = 64 - memory[12] + 0x40 + 0x1_0000 * reach.unwrap_or(5) as u64 + 0x8_0000;
        let kind = kind + if memory[17] == 1 { 0x3500 } else { 0 };
        let entry = memory[8] + 64 * stream;
        memory[30] = 6;
        let mut list = List::new(memory);
        list.push(&[3 | 16 << 32, entry, 0, 12, 0, 0, 0, key + 1, kind])?;
        list.push(&[first & 0xffff_ffff, first >> 32, 0, 0, 0, 0, 0, 0, 0, 0])?;
        list.flush()?;
        return list.done();
    }
    let ends = [a, a + la - 1, c, c + lc - 1];
    let (at, next, shift, start) = if n < 64 * roots {
        (first + 64 * n, others, 30, n << 33)
    } else {
        let n = n - 64 * roots;
        let end = *ends.get(n as usize / 64 % 4)?;
        let (next, shift) = if n < 256 {
            (others + 0x4000, 21)
        } else {
            (0, 12)
        };
        let around = end >> (shift + 9) << (shift + 9);
        let start = around + ((n % 64) << (shift + 3));
        (others + 64 * n, next, shift, start)
    };
    (memory[31], memory[33], memory[34]) = (n + 1, memory[32], u64::MAX);
    let mut list = List::new(memory);
    list.push(&[3 | 16 << 32, at, 0])?;
    for i in 0..8 {
        let p = start + (i << shift);
        let last = p + (1 << shift) - 1;
        let covered = a <= p && last <= ends[1] || c <= p && last <= ends[3];
        let word = if covered {
            p + if shift == 12 { 0x7ff } else { 0x7fd }
        } else if shift == 12 {
            0
        } else {
            let hit = ends.iter().position(|end| end >> shift == p >> shift);
            hit.map_or(0, |i| next + 4096 * i as u64 + 3)
        };
        list.push(&[word & 0xffff_ffff, word >> 32])?;
    }
    list.done()
}

/// Takes a request to cut a device off.
#[inline(never)]
fn cut(memory: &mut Memory, stream: u64) -> Option<()> {
    if !takes(memory, stream) {
        return None;
    }
    let found = slots(memory).position(|slot| slot[0] > memory[38] && slot[1] == stream);
    let key = found.filter(|&key| memory.get(SLOTS + 8 * key + 2) == Some(&2))?;
    let (serial, last) = (memory[37], SLOTS + 8 * memory[16] as usize);
    let slot = memory.get_mut(last..last + 7)?;
    slot.copy_from_slice(&[serial + 1, stream, 0, 0, 0, 0, 0]);
    *memory.get_mut(SLOTS + 8 * key + 2)? = 1;
    (memory[30], memory[36], memory[37]) = (8, key as u64, serial + 1);
    (memory[57], memory[58], memory[59]) = (1, serial, 0);
    let entry = memory[8] + 64 * stream;
    let mut list = List::new(memory);
    list.push(&[3 | 1 << 32, entry, 0, 12])?;
    list.flush()?;
    list.done()
}

/// Whether two memories have the same state, news, list and places.
fn same(one: &Memory, other: &Memory) -> bool {
    let end = one[1] as usize;
    one[0..2] == other[0..2]
        && one[30..39] == other[30..39]
        && one[57] == other[57]
        && (one[57] == 0 || one[58..60] == other[58..60])
        && one.get(LIST..end) == other.get(LIST..end)
        && one[SLOTS..] == other[SLOTS..]
}

/// One call by both, and what each took.
fn call(
    [lean, rust]: [&mut Memory; 2],
    call: [u64; 6],
    retired: fn() -> u64,
    version: impl FnOnce(&mut Memory) -> Option<()>,
) -> Result<[u64; 2], Failure> {
    lean[64..70].copy_from_slice(&call);
    let start = retired();
    cores::step(black_box(lean));
    let one = retired() - start;
    // The core has said that there is no news.
    rust[57] = 0;
    let start = retired();
    let rust = black_box(rust);
    let done = if fits(rust) { version(rust) } else { None };
    let other = retired() - start;
    let good = done.is_some() && lean[56] == 1 && same(lean, rust);
    ensure(good, "the two versions differ", call[0] as usize)?;
    Ok([one, other])
}

/// Checks that both versions do the same, and says how many instructions each took.
pub(crate) fn measure(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let _ = writeln!(
        out,
        "instructions in the core for an SMMU, compiled from Lean / written in Rust"
    );
    for devices in [1, 16] {
        let mut lean = ready(devices);
        let mut rust = lean;
        let [stream, a, la, b, lb] = LENT;
        let lent = call(
            [&mut lean, &mut rust],
            [2, stream, a, la, b, lb],
            retired,
            |m| lend(m, LENT),
        )?;
        let (mut drawn, mut calls) = ([0; 2], 0_u64);
        while lean[30] == 5 {
            let one = call([&mut lean, &mut rust], [0; 6], retired, draw)?;
            for (sum, more) in drawn.iter_mut().zip(one) {
                *sum += more;
            }
            calls += 1;
        }
        // The SMMU did what it was told, and the device had its memory.
        for memory in [&mut lean, &mut rust] {
            memory[30] = 4;
            let slot = SLOTS + 8 * memory[36] as usize;
            memory[slot + 2] = 2;
        }
        let off = call(
            [&mut lean, &mut rust],
            [3, stream, 0, 0, 0, 0],
            retired,
            |m| cut(m, stream),
        )?;
        let _ = writeln!(
            out,
            "one of {devices}: {} / {} to take its memory, {} / {} for its tables in {calls} calls, {} / {} to cut it off",
            lent[0], lent[1], drawn[0], drawn[1], off[0], off[1]
        );
        for [lean, rust] in [lent, drawn, off] {
            let counted = rust != 0 || cfg!(not(target_os = "none"));
            ensure(counted && 2 * lean <= BUDGET * rust, "over budget", 0)?;
        }
    }
    Ok(())
}
