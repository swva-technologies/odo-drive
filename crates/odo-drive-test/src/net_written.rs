// SPDX-License-Identifier: MIT
//! What the Ethernet driver does for frames while the controller runs, written directly in Rust, only to compare its
//! instruction counts with those of the core. Nothing else may use it.
//!
//! It works on the same words and has to leave the same ones, which `net_measure` checks. The start, the link and
//! failures are left out: they answer `None`.
//! What is measured is called and not inlined, as the core is.

use odo_drive_net::cores::Memory;

/// Where the list, the requests and the marks begin.
const LIST: usize = 96;
const SLOTS: usize = 160;
const MARKS: usize = 2208;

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

    fn write(&mut self, register: u64, value: u64) -> Option<()> {
        self.push(&[1 | register << 32, value, 0])
    }

    fn read(&mut self, register: u64) -> Option<()> {
        self.push(&[2 | register << 32, 0, 0])
    }

    /// Stores a descriptor, one of its first two words last.
    fn store(&mut self, i: u64, last: u64, words: [u64; 4]) -> Option<()> {
        let count = if self.memory[13] == 1 { 4 } else { 2 };
        let address = place(self.memory, i);
        self.push(&[3 | last << 8 | (count as u64) << 32, address, 0])?;
        self.push(&words[..count])
    }

    fn done(self) -> Option<()> {
        self.memory[0] = LIST as u64;
        self.memory[1] = self.end as u64;
        Some(())
    }
}

/// Where a descriptor is.
fn place(memory: &Memory, i: u64) -> u64 {
    memory[8] + if memory[13] == 1 { 16 } else { 8 } * i
}

/// The next place in a ring.
fn round(i: u64, size: u64) -> u64 {
    if i < size {
        i
    } else {
        i - size
    }
}

/// The share in which a range lies, if nobody has it.
fn free(memory: &Memory, start: u64, length: u64) -> Option<usize> {
    let size = memory[25];
    let offset = start.checked_sub(memory[28])?;
    let share = offset / size;
    let good = share < memory[26] && offset % size + length <= size;
    let mark = *memory.get(MARKS + share as usize)?;
    (good && mark <= memory[42]).then_some(share as usize)
}

/// A ticket for a request with this number.
fn lend(memory: &mut Memory, key: u64, share: usize, length: u64, due: u64) -> Option<()> {
    let ticket = memory[41];
    let at = SLOTS + 4 * key as usize;
    let slot = memory.get_mut(at..at + 4)?;
    slot.copy_from_slice(&[ticket, share as u64, length, due]);
    *memory.get_mut(MARKS + share)? = ticket + 1;
    memory[41] = ticket + 1;
    (memory[57], memory[58], memory[59]) = (1, ticket, 0);
    Some(())
}

/// Takes a buffer for a frame that comes in.
#[inline(never)]
pub(crate) fn receive(memory: &mut Memory, start: u64, length: u64) -> Option<()> {
    let (count, size) = (memory[44], memory[23]);
    let share = free(memory, start, length)?;
    if memory[30] != 4 || memory[41] >= 1 << 55 || count >= size || length != memory[25] {
        return None;
    }
    let i = round(memory[43] + count, size);
    lend(memory, i, share, 0, 0)?;
    memory[44] = count + 1;
    let last = if i + 1 == size { 2 } else { 0 };
    let mut list = List::new(memory);
    list.push(&[6, start, length])?;
    list.store(i, 0, [start & 0xffff_ffff | last, 0, start >> 32, 0])?;
    list.write(0, 0x1c)?;
    list.done()
}

/// Takes a frame to send.
#[inline(never)]
pub(crate) fn send(memory: &mut Memory, start: u64, length: u64) -> Option<()> {
    let (count, size) = (memory[46], memory[24]);
    if memory[30] != 4 || memory[41] >= 1 << 55 || count >= size || !(14..=1514).contains(&length) {
        return None;
    }
    let share = free(memory, start, length)?;
    let i = round(memory[45] + count, size);
    let due = memory[32].saturating_add(memory[27]);
    lend(memory, 256 + i, share, length, due)?;
    memory[46] = count + 1;
    memory[33] = memory[33].min(memory[32].saturating_add(1000));
    let last = if i + 1 == size { 1 << 30 } else { 0 };
    let i = memory[23] + i;
    // A line of the cache divides 256.
    let unit = memory[11].max(64);
    let mut list = List::new(memory);
    list.push(&[
        6,
        start & !(unit - 1),
        ((start & (unit - 1)) + length + unit - 1) & !(unit - 1),
    ])?;
    list.store(
        i,
        1,
        [start & 0xffff_ffff, 0x8000 | length | last, start >> 32, 0],
    )?;
    list.write(0, 0x21c)?;
    list.done()
}

/// Hears the time, before any limit.
#[inline(never)]
pub(crate) fn time(memory: &mut Memory, now: u64) -> Option<()> {
    let now = memory[32].max(now);
    let due = SLOTS + 4 * (256 + memory[45] as usize) + 3;
    if memory[30] != 4 || memory[46] != 0 && *memory.get(due)? <= now {
        return None;
    }
    memory[32] = now;
    memory[33] = now.saturating_add(1000);
    memory[57] = 0;
    let mut list = List::new(memory);
    list.read(0x24)?;
    list.done()
}

/// Goes on with the oldest request to receive, and if `sends`, with the oldest to send before that.
fn next(mut list: List<'_>, sends: bool) -> Option<()> {
    let sending = list.memory[46];
    let look = if sends && sending != 0 {
        Some((list.memory[23] + list.memory[45], 1))
    } else if list.memory[44] != 0 {
        Some((list.memory[43], 0))
    } else {
        None
    };
    let Some((i, first)) = look else {
        return rest(list);
    };
    let address = place(list.memory, i);
    list.push(&[4 | first << 8 | 2 << 32, address, 0])?;
    list.done()
}

/// Nothing more to look at.
fn rest(mut list: List<'_>) -> Option<()> {
    let (now, look, sending) = (list.memory[32], list.memory[34], list.memory[46]);
    list.memory[33] = if sending == 0 {
        look
    } else {
        look.min(now.saturating_add(1000))
    };
    if sending != 0 {
        list.write(0, 0x21c)?;
    }
    if look <= now {
        list.read(8)?;
    }
    list.done()
}

/// Hears why there was an interrupt.
#[inline(never)]
pub(crate) fn interrupts(memory: &mut Memory, value: u64) -> Option<()> {
    if memory[30] != 4 || value & 0x870 != 0 {
        return None;
    }
    memory[57] = 0;
    let clears = memory[16] == 1;
    let mut list = List::new(memory);
    if !clears {
        list.write(0x24, value & 0xffff_ffff)?;
    }
    next(list, true)
}

/// Hears two words of a descriptor.
#[inline(never)]
pub(crate) fn descriptor(
    memory: &mut Memory,
    address: u64,
    first: u64,
    words: [u64; 2],
) -> Option<()> {
    if memory[30] != 4 {
        return None;
    }
    memory[57] = 0;
    let sends = first == 1;
    let (oldest, count, size) = if sends { (45, 46, 24) } else { (43, 44, 23) };
    let i = memory[oldest];
    let (before, key) = if sends { (memory[23], 256 + i) } else { (0, i) };
    if memory[count] == 0 || address != place(memory, before + i) {
        return None;
    }
    let over = if sends {
        words[1] >> 31 & 1 != 0
    } else {
        words[0] & 1 != 0
    };
    if !over {
        let list = List::new(memory);
        return if sends { next(list, false) } else { rest(list) };
    }
    if sends && words[1] >> 26 & 15 != 0 {
        return None;
    }
    let at = SLOTS + 4 * key as usize;
    let &[ticket, share, length, _] = memory.get(at..at + 4)? else {
        return None;
    };
    *memory.get_mut(MARKS + share as usize)? = 0;
    memory[oldest] = round(i + 1, memory[size]);
    memory[count] -= 1;
    if sends {
        (memory[57], memory[58], memory[59]) = (6, ticket, length);
        return next(List::new(memory), true);
    }
    let buffer = memory[25];
    let came = words[1] & 0x1fff;
    let good = words[1] >> 14 & 3 == 3 && (14..=buffer).contains(&came);
    let news = if good { (6, came) } else { (5, 0) };
    (memory[57], memory[58], memory[59]) = (news.0, ticket, news.1);
    let start = memory[28] + buffer * share;
    let mut list = List::new(memory);
    list.push(&[7, start, buffer])?;
    next(list, false)
}
