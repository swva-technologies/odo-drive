// SPDX-License-Identifier: MIT
//! What the NVMe driver does for requests while the controller runs, written directly in Rust, only to compare its
//! instruction counts with those of the core. Nothing else may use it.
//!
//! It works on the same words and has to leave the same ones, which `nvme_measure` checks. The start and failures of the whole
//! controller are left out: they answer `None`.
//! What is measured is called and not inlined, as the core is.

use odo_drive_nvme::cores::Memory;

/// Where the list and the places of the queue begin.
const LIST: usize = 96;
const SLOTS: usize = 128;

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

    /// Rings a doorbell of the queue for requests: 2 for its end, 3 for how far the answers were read.
    fn ring(&mut self, bell: u64, value: u64) -> Option<()> {
        let register = 0x1000 + bell * (4 << self.memory[14]);
        self.push(&[1 | register << 32, value, 0])
    }

    /// Looks at the next answer.
    fn look(&mut self) -> Option<()> {
        let address = self.memory[8] + 12288 + 16 * self.memory[35];
        self.push(&[4 | 3 << 8 | 4 << 32, address, 0])
    }

    fn done(self) -> Option<()> {
        self.memory[0] = LIST as u64;
        self.memory[1] = self.end as u64;
        Some(())
    }
}

/// The place after this one.
fn after(memory: &Memory, i: u64) -> u64 {
    if i + 1 == memory[16] {
        0
    } else {
        i + 1
    }
}

/// Whether a request has this place.
fn taken(memory: &Memory, i: u64) -> bool {
    let mark = memory.get(SLOTS + 8 * i as usize);
    mark.is_none_or(|&mark| mark > memory[43])
}

/// Whether none of the requests has a part of this buffer.
fn free(memory: &Memory, start: u64, length: u64) -> bool {
    let slots = memory[SLOTS..].chunks_exact(8).take(memory[16] as usize);
    slots.into_iter().all(|slot| {
        let &[mark, at, long, ..] = slot else {
            return false;
        };
        let meets = if at <= start {
            start - at < long
        } else {
            at - start < length
        };
        mark <= memory[43] || !meets
    })
}

/// The second address of a buffer.
fn second(memory: &Memory, start: u64, length: u64) -> u64 {
    let first = 4096 - start % 4096;
    let next = (start - memory[20]) / 4096 + 1;
    if length <= first {
        0
    } else if length <= first + 4096 {
        start + first
    } else {
        memory[8] + 24576 + 4096 * (next / 256) + 8 * (next % 256)
    }
}

/// Takes a request to read or to write, by its first block, how many there are, and its buffer.
#[inline(never)]
pub(crate) fn submit(
    memory: &mut Memory,
    reads: bool,
    [first, count, start, length]: [u64; 4],
) -> Option<()> {
    let (tail, serial) = (memory[38], memory[42]);
    let next = after(memory, tail);
    if memory[30] != 6 || serial >= 1 << 55 || taken(memory, tail) || taken(memory, next) {
        return None;
    }
    let all = 4096 * memory[17];
    let there = memory[40];
    let good = (1..=2048).contains(&count)
        && length == count << memory[15]
        && length <= memory[39]
        && count <= there
        && first <= there - count
        && start >= memory[20]
        && start.is_multiple_of(512)
        && length <= all
        && start - memory[20] <= all - length;
    if !good || !free(memory, start, length) {
        return None;
    }
    let due = memory[32].saturating_add(memory[19]);
    let at = SLOTS + 8 * tail as usize;
    let slot = memory.get_mut(at..at + 5)?;
    slot.copy_from_slice(&[serial + 1, start, length, due, reads.into()]);
    memory[38] = next;
    memory[42] = serial + 1;
    memory[34] = memory[34].min(due);
    (memory[57], memory[58], memory[59]) = (1, serial, 0);
    let second = second(memory, start, length);
    let address = memory[8] + 8192 + 64 * tail;
    let half = |a: u64| [a & 0xffff_ffff, a >> 32];
    let ([a, b], [c, d], [e, f]) = (half(start), half(second), half(first));
    let mut list = List::new(memory);
    list.push(&[6, start, length])?;
    list.push(&[3 | 16 << 32, address, 0])?;
    let kind = 1 + u64::from(reads);
    list.push(&[kind | tail << 16, 1, 0, 0, 0, 0, a, b, c, d, e, f])?;
    list.push(&[count - 1, 0, 0, 0])?;
    list.ring(2, next)?;
    list.done()
}

/// Hears the time, before any limit and before the controller has to be looked at.
#[inline(never)]
pub(crate) fn time(memory: &mut Memory, now: u64) -> Option<()> {
    let now = memory[32].max(now);
    if memory[30] != 6 || memory[34] <= now || memory[33] <= now {
        return None;
    }
    memory[32] = now;
    memory[57] = 0;
    let mut list = List::new(memory);
    list.look()?;
    list.done()
}

/// Hears an answer of the controller.
#[inline(never)]
pub(crate) fn answer(memory: &mut Memory, address: u64, words: [u64; 4]) -> Option<()> {
    let head = memory[35];
    if memory[30] != 6 || address != memory[8] + 12288 + 16 * head {
        return None;
    }
    memory[57] = 0;
    let [_, _, from, last] = words;
    if last >> 16 & 1 != memory[36] {
        let owed = core::mem::take(&mut memory[37]);
        let mut list = List::new(memory);
        if owed == 1 {
            list.ring(3, head)?;
        }
        return list.done();
    }
    let key = last & 0xffff;
    if from >> 16 & 0xffff != 1 || key >= memory[16] || !taken(memory, key) {
        return None;
    }
    let at = SLOTS + 8 * key as usize;
    let &[mark, start, length, _, reads] = memory.get(at..at + 5)? else {
        return None;
    };
    *memory.get_mut(at)? = 0;
    let next = after(memory, head);
    if next == 0 {
        memory[36] = 1 - memory[36];
    }
    (memory[35], memory[37]) = (next, 1);
    let news = if last >> 17 & 0x7ff == 0 {
        (6, length)
    } else {
        (5, 0)
    };
    (memory[57], memory[58], memory[59]) = (news.0, mark - 1, news.1);
    let mut list = List::new(memory);
    if reads == 1 {
        list.push(&[7, start, length])?;
    }
    list.look()?;
    list.done()
}
