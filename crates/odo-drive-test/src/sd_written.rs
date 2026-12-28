// SPDX-License-Identifier: MIT
//! What the SD card driver does for a request that moves blocks, written directly in Rust, only to compare its
//! instruction counts with those of the core. Nothing else may use it.
//!
//! It works on the same words and has to leave the same ones, which `sd_measure` checks. The start of a
//! card, a flush and failures are left out: they answer `None`.
//! What is measured is called and not inlined, as the core is.

use odo_drive_sd::cores::Memory;

/// Adds a time, but not beyond the last.
fn later(time: u64, wait: u64) -> u64 {
    time.saturating_add(wait)
}

/// Writes actions into the list.
struct List<'a> {
    left: &'a mut [u64],
    end: usize,
}

impl<'a> List<'a> {
    fn new(memory: &'a mut Memory) -> (&'a mut [u64], Self) {
        let (state, left) = memory.split_at_mut(640);
        (state, Self { left, end: 0 })
    }

    fn push(&mut self, words: [u64; 3]) -> Option<()> {
        let end = self.end + 3;
        self.left.get_mut(self.end..end)?.copy_from_slice(&words);
        self.end = end;
        Some(())
    }

    fn write(&mut self, register: u64, value: u64) -> Option<()> {
        self.push([1 | register << 32, value, 0])
    }

    fn read(&mut self, register: u64) -> Option<()> {
        self.push([2 | register << 32, 0, 0])
    }

    /// An action for each buffer.
    fn care(&mut self, kind: u64, buffers: &[u64]) -> Option<()> {
        let mut buffers = buffers.chunks_exact(2);
        buffers.try_for_each(|b| self.push([kind, b[0], b[1]]))
    }

    fn done(self, state: &mut [u64]) {
        state[0] = 640;
        state[1] = 640 + self.end as u64;
    }
}

/// Whether the buffers can be used together, and have so many bytes.
fn usable(state: &[u64], buffers: &[u64], bytes: u64) -> Option<bool> {
    let line = state[10];
    let ranges = state.get(66..66 + 2 * state[8] as usize)?;
    let mut sum = 0;
    for (i, b) in buffers.chunks_exact(2).enumerate() {
        let (start, length) = (b[0], b[1]);
        let whole = line == 0 || start.is_multiple_of(line) && length.is_multiple_of(line);
        let whole = whole && start % (128 << 20) + length <= 128 << 20;
        let good = (1..=65536).contains(&length) && start % 8 == 0 && length % 8 == 0 && whole;
        let mut ranges = ranges.chunks_exact(2);
        let inside = ranges
            .any(|r| start >= r[0] && start - r[0] <= r[1] && length <= r[1] - (start - r[0]));
        let mut before = buffers.get(..2 * i)?.chunks_exact(2);
        let apart = before.all(|o| {
            if start <= o[0] {
                length <= o[0] - start
            } else {
                o[1] <= start - o[0]
            }
        });
        if !(good && inside && apart) {
            return Some(false);
        }
        sum += length;
    }
    Some(sum == bytes)
}

/// Takes a request that moves blocks: `kind` is 1 to read and 2 to write.
#[inline(never)]
pub(crate) fn submit(
    memory: &mut Memory,
    kind: u64,
    first: u64,
    blocks: u64,
    count: usize,
    now: u64,
) -> Option<()> {
    let (state, mut list) = List::new(memory);
    let (state, asked) = state.split_at_mut(384);
    let buffers = asked.get(..2 * count)?;
    let capacity = (state[28] / 256 % (1 << 22) + 1) * 1024;
    let fits = (1..=65535).contains(&blocks) && blocks <= capacity && first <= capacity - blocks;
    let ready = state[18] == 15 && state[23] != u64::MAX && state[29] >> 22 & 3 == 1;
    let few = count as u64 <= state[13];
    if !(ready && fits && few && usable(state, buffers, 512 * blocks)?) {
        return None;
    }
    let ticket = state[23];
    state[19] = state[19].max(now);
    state[20] = later(state[19], state[14]);
    state[21] = state[20];
    state[23] = ticket + 1;
    (state[18], state[33], state[34], state[35]) = (16, kind, first, blocks);
    (state[36], state[40], state[41], state[42]) = (count as u64, 1, 1, ticket);
    state
        .get_mut(128..128 + 2 * count)?
        .copy_from_slice(buffers);

    let long = state[12] == 1;
    let words = count * if long { 3 } else { 2 };
    list.push([3 | (words as u64) << 32, state[64], 0])?;
    let table = list.left.get_mut(3..3 + words)?;
    let entries = table.chunks_exact_mut(if long { 3 } else { 2 });
    for (i, (entry, b)) in entries.zip(buffers.chunks_exact(2)).enumerate() {
        let last = if i + 1 == count { 0x23 } else { 0x21 };
        entry[0] = last | (b[1] & 0xffff) << 16;
        entry[1] = b[0] & 0xffff_ffff;
        if let Some(high) = entry.get_mut(2) {
            *high = b[0] >> 32;
        }
    }
    list.end = 3 + words;
    if state[10] != 0 {
        list.care(6, buffers)?;
    }
    let command = if kind == 1 { 0x123a_0037 } else { 0x193a_0027 };
    list.write(0x58, state[64] & 0xffff_ffff)?;
    list.write(0x5c, state[64] >> 32)?;
    list.write(0x04, 512 | blocks << 16)?;
    list.write(0x08, first)?;
    list.write(0x0c, command)?;
    list.done(state);
    Some(())
}

/// Hears the time while blocks move, before the limit.
#[inline(never)]
pub(crate) fn time(memory: &mut Memory, now: u64) -> Option<()> {
    let (state, mut list) = List::new(memory);
    state[19] = state[19].max(now);
    if state[18] != 16 || state[20] <= state[19] {
        return None;
    }
    (state[40], state[41]) = (1, 0);
    list.read(0x30)?;
    list.done(state);
    Some(())
}

/// Whether the request that is open goes up to the last block of the card.
fn to_end(state: &[u64]) -> bool {
    let capacity = (state[28] / 256 % (1 << 22) + 1) * 1024;
    state[29] >> 22 & 3 == 1 && state[34].checked_add(state[35]) == Some(capacity)
}

/// Hears a register while blocks move.
#[inline(never)]
pub(crate) fn hear(memory: &mut Memory, register: u64, value: u64) -> Option<()> {
    let (state, mut list) = List::new(memory);
    (state[40], state[41]) = (1, 0);
    match (state[18], register) {
        (16, 0x30) if value & 0x8002 == 2 => {
            let write = state[33] == 2;
            state[18] = if write { 17 } else { 18 };
            list.read(if write { 0x24 } else { 0x1c })?;
        }
        (17, 0x24) if value & 0x10_0000 != 0 => {
            (state[18], state[21]) = (18, state[20]);
            list.read(0x1c)?;
        }
        (18, 0x1c) if value & 0x64f8_0000 == 0 && (value >> 31 == 0 || to_end(state)) => {
            list.write(0x30, 0x33)?;
            if state[33] == 1 && state[10] != 0 {
                let buffers = state.get(128..128 + 2 * state[36] as usize)?;
                list.care(7, buffers)?;
            }
            if state[33] == 2 {
                state[30] = state[30].clamp(1, 2);
            }
            (state[18], state[33], state[21]) = (15, 0, u64::MAX);
            (state[41], state[42], state[43]) = (4, state[23] - 1, 512 * state[35]);
        }
        _ => return None,
    }
    list.done(state);
    Some(())
}
