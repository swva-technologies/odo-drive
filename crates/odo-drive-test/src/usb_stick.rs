// SPDX-License-Identifier: MIT
//! A USB disk for `usb_world`: one that does what the standards say, and one that does not.
//!
//! It knows the bulk-only transport and the SCSI commands from their standards, and not from the driver. Of each block it keeps one
//! number, from which all of its words follow. So a small disk stands in for a large one.

use crate::dice::Dice;

/// How many of its blocks can be written: the first eight and the last eight.
pub(crate) const PLACES: usize = 16;
/// The most bytes that one request of the caller moves here.
pub(crate) const LARGEST: usize = 8192;

/// What it does next.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Step {
    /// It waits for a command.
    Command,
    /// It takes data, or sends it.
    Data { sends: bool },
    /// It says how it went.
    Answer,
}

/// A disk.
#[derive(Clone, Copy)]
pub(crate) struct Stick {
    /// It breaks the rules now and then.
    wild: bool,
    /// How large a block is, and how many there are.
    pub(crate) block: u64,
    pub(crate) blocks: u64,
    /// The numbers of the blocks that can be written.
    kept: [u32; PLACES],
    step: Step,
    /// The number of the command, how much data it has, and whether it went well.
    tag: u32,
    length: u32,
    well: bool,
    code: [u8; 16],
    /// Why the last command failed: the key, and the code.
    why: (u8, u8),
    /// It wants to say that its medium was changed, or that it was switched on.
    news: Option<u8>,
}

/// The word at a place of a block with this number.
pub(crate) const fn word(number: u32, place: usize) -> u32 {
    number ^ (place as u32).wrapping_mul(0x0101_0101)
}

/// A number of some bytes, the highest first.
fn number(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0, |n, &b| n << 8 | u64::from(b))
}

impl Stick {
    /// `serial` is the number of the device. One that keeps the rules has a size that tells it from all others.
    pub(crate) fn new(serial: u64, wild: bool) -> Self {
        let block = if serial.is_multiple_of(2) { 512 } else { 4096 };
        let blocks = if serial.is_multiple_of(3) {
            1 << 33
        } else {
            1000
        } + serial;
        Self {
            wild,
            block,
            blocks: if wild { 500 } else { blocks },
            kept: [0; PLACES],
            step: Step::Command,
            tag: 0,
            length: 0,
            well: true,
            code: [0; 16],
            why: (0, 0),
            news: Some(0x29),
        }
    }

    /// Where the number of a block is, if it can be written.
    pub(crate) fn place(&self, block: u64) -> Option<usize> {
        let half = PLACES as u64 / 2;
        let from_end = self.blocks.checked_sub(block + 1)?;
        if block < half {
            Some(block as usize)
        } else {
            (from_end < half).then(|| (half + from_end) as usize)
        }
    }

    /// The port was reset. What it holds stays.
    pub(crate) fn reset(&mut self) {
        self.step = Step::Command;
        self.news = Some(0x29);
    }

    /// Its medium was changed, unless a command is open.
    pub(crate) fn change(&mut self) {
        if self.step == Step::Command {
            self.news = Some(0x28);
            self.kept = [0; PLACES];
        }
    }

    /// The first block of a read or a write, and how many.
    fn range(&self) -> (u64, u64) {
        let c = &self.code;
        if c[0] & 0x80 == 0 {
            (number(&c[2..6]), number(&c[7..9]))
        } else {
            (number(&c[2..10]), number(&c[10..14]))
        }
    }

    /// It gets a command.
    fn command(&mut self, bytes: &[u8; 31]) -> Result<(), ()> {
        let low = |at: usize| u32::from_le_bytes([0, 1, 2, 3].map(|i| bytes[at + i]));
        if low(0) != 0x4342_5355 || bytes[13] != 0 || !(1..=16).contains(&bytes[14]) {
            return Err(());
        }
        (self.tag, self.length) = (low(4), low(8));
        self.code.copy_from_slice(&bytes[15..]);
        let sends = bytes[12] == 0x80;
        // Everything but Inquiry and Request Sense waits until its news were asked for.
        let asks = matches!(self.code[0], 0x03 | 0x12);
        self.well = asks || self.news.is_none();
        if let Some(code) = self.news.filter(|_| !asks) {
            (self.why, self.news) = ((6, code), None);
        }
        if matches!(self.code[0], 0x28 | 0x2a | 0x88 | 0x8a) {
            let (first, count) = self.range();
            let inside = first
                .checked_add(count)
                .is_some_and(|end| end <= self.blocks);
            if !inside || count * self.block != u64::from(self.length) {
                (self.well, self.why) = (false, (5, 0x21));
            }
        }
        self.step = if self.length == 0 {
            Step::Answer
        } else {
            Step::Data { sends }
        };
        Ok(())
    }

    /// The data that it sends for its command: how many bytes.
    fn data(&mut self, length: usize, mut put: impl FnMut(usize, u8)) -> usize {
        let mut some = [0; 32];
        let count = match self.code[0] {
            0x12 => 36,
            0x03 => {
                let (key, code) = core::mem::take(&mut self.why);
                (some[0], some[2], some[7], some[12]) = (0x70, key, 10, code);
                18
            }
            0x25 => {
                let last = u32::try_from(self.blocks - 1).unwrap_or(u32::MAX);
                some[..4].copy_from_slice(&last.to_be_bytes());
                some[4..8].copy_from_slice(&(self.block as u32).to_be_bytes());
                8
            }
            0x9e => {
                some[..8].copy_from_slice(&(self.blocks - 1).to_be_bytes());
                some[8..12].copy_from_slice(&(self.block as u32).to_be_bytes());
                32
            }
            0x28 | 0x88 => {
                let (first, _) = self.range();
                for at in 0..length {
                    let block = first + (at as u64) / self.block;
                    let number = self.place(block).map_or(0, |place| self.kept[place]);
                    let word = word(number, at % self.block as usize / 4);
                    put(at, word.to_le_bytes()[at % 4]);
                }
                return length;
            }
            _ => 0,
        };
        let count = count.min(length);
        for at in 0..count {
            put(at, some.get(at).copied().unwrap_or(0));
        }
        count
    }

    /// Bytes for it. It takes so many, refuses, or does not answer.
    pub(crate) fn takes(
        &mut self,
        length: usize,
        get: impl Fn(usize) -> u8,
        dice: &mut Dice,
    ) -> Option<Result<usize, ()>> {
        if self.wild && dice.rarely(15) {
            return dice.rarely(3).then(|| {
                Err(()).or_else(|()| {
                    if dice.rarely(2) {
                        Err(())
                    } else {
                        Ok(length / 2)
                    }
                })
            });
        }
        match self.step {
            Step::Command => {
                let bytes = core::array::from_fn(get);
                if length != 31 || self.command(&bytes).is_err() {
                    return Some(Err(()));
                }
            }
            Step::Data { sends: false } => {
                self.step = Step::Answer;
                if self.well {
                    let (first, count) = self.range();
                    for i in 0..count {
                        let from = (i * self.block) as usize;
                        let number = u32::from_le_bytes([0, 1, 2, 3].map(|b| get(from + b)));
                        let same = |at: usize| {
                            word(number, at / 4).to_le_bytes()[at % 4] == get(from + at)
                        };
                        // What does not fit together is kept as nothing that anybody wrote.
                        let number = if (0..self.block as usize).all(same) {
                            number
                        } else {
                            u32::MAX
                        };
                        if let Some(place) = self.place(first + i) {
                            self.kept[place] = number;
                        }
                    }
                }
            }
            _ => return Some(Err(())),
        }
        Some(Ok(length))
    }

    /// Bytes from it.
    pub(crate) fn sends(
        &mut self,
        length: usize,
        mut put: impl FnMut(usize, u8),
        dice: &mut Dice,
    ) -> Option<Result<usize, ()>> {
        if self.wild && dice.rarely(8) {
            // Nothing, a refusal, or anything at all.
            return match dice.below(6) {
                0 => None,
                1 => Some(Err(())),
                _ => {
                    let count = dice.one_of([0, 5, 8, 12, 13, 13, 13, 18, 36, 200]) as usize;
                    let count = count.min(length);
                    for at in 0..count {
                        let signature = [0x55, 0x53, 0x42, 0x53, self.tag as u8];
                        let byte = signature.get(at).copied().unwrap_or(0);
                        put(
                            at,
                            if dice.rarely(4) {
                                dice.next() as u8
                            } else {
                                byte
                            },
                        );
                    }
                    self.step = Step::Command;
                    Some(Ok(count))
                }
            };
        }
        match self.step {
            Step::Data { sends: true } => {
                self.step = Step::Answer;
                if !self.well {
                    // It has nothing to send, and says so with an empty packet.
                    return Some(Ok(0));
                }
                Some(Ok(self.data(length, put)))
            }
            Step::Answer => {
                self.step = Step::Command;
                let left = if self.well { 0 } else { self.length };
                let mut bytes = [0; 13];
                bytes[..4].copy_from_slice(b"USBS");
                bytes[4..8].copy_from_slice(&self.tag.to_le_bytes());
                bytes[8..12].copy_from_slice(&left.to_le_bytes());
                bytes[12] = u8::from(!self.well);
                let count = length.min(13);
                for (at, &byte) in bytes.iter().enumerate().take(count) {
                    put(at, byte);
                }
                Some(Ok(count))
            }
            _ => None,
        }
    }
}
