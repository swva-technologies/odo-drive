// SPDX-License-Identifier: MIT
//! The faces of the proved cores in `OdoDrive.Nvme.Driver.Impl` and `OdoDrive.Nvme.Judge.Impl`.
//!
//! `OdoDrive.Nvme.Driver.Refinement` and `OdoDrive.Nvme.Judge.Refinement` prove that each answers what its specification
//! says, on any content of its memory. What the words mean is in the table of `OdoDrive.Nvme.Driver.Spec`.

#![allow(unsafe_code)]

use crate::disk::{Event, Failed, Ticket};

/// The linked cores, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many words the cores work on: `OdoDrive.Nvme.room`.
pub const ROOM: usize = 640;

/// The memory of one driver. No device may reach it. What it holds before the start does not matter.
pub type Memory = [u64; ROOM];

/// Words of the core's memory, by the table in `OdoDrive.Nvme.Driver.Spec`.
pub(crate) mod word {
    use core::ops::Range;

    /// The memory for rings: a start and a length.
    pub(crate) const RINGS: Range<usize> = 8..10;
    pub(crate) const RING_LINE: usize = 10;
    pub(crate) const BUFFER_LINE: usize = 11;
    pub(crate) const ADDRESS_BITS: usize = 12;
    pub(crate) const REACH: usize = 13;
    /// The size of a block, as an exponent.
    pub(crate) const SHIFT: usize = 15;
    pub(crate) const DEPTH: usize = 16;
    pub(crate) const LIMIT: usize = 19;
    /// The memory for buffers.
    pub(crate) const DATA: Range<usize> = 20..22;
    pub(crate) const PHASE: usize = 30;
    pub(crate) const NOW: usize = 32;
    pub(crate) const REST: usize = 33;
    pub(crate) const DUE: usize = 34;
    pub(crate) const MOST: usize = 39;
    pub(crate) const BLOCKS: usize = 40;
    pub(crate) const FOUND: usize = 41;
    pub(crate) const ANSWERED: usize = 56;
    pub(crate) const NEWS: Range<usize> = 57..60;
    pub(crate) const REFUSAL: usize = 57;
    pub(crate) const CALL: Range<usize> = 64..76;
    /// What the two registers held, for the judge.
    pub(crate) const SAYS: Range<usize> = 64..66;
    /// The places of the queue, eight words each. The first one is one more than a ticket.
    pub(crate) const SLOTS: Range<usize> = 128..640;
}

/// The phase in which requests can be made: `OdoDrive.Nvme.running`.
pub(crate) const RUNNING: u64 = 6;
/// The phase in which the disk cannot be used: `OdoDrive.Nvme.unfit`.
pub(crate) const UNFIT: u64 = 7;

/// Judges a controller and its memory, and leaves its driver as it is at the start.
#[inline]
pub fn judge(memory: &mut Memory) {
    // SAFETY: the pointer is that of an array of the size that the core is proved for, and it is ours alone.
    // The core cannot leave it, whatever it holds, because each access takes a proof. It keeps no pointer.
    unsafe { linked::odo_drive_nvme_judge(memory.as_mut_ptr()) };
}

/// Lets the driver take the step that its memory asks for.
#[inline]
pub fn step(memory: &mut Memory) {
    // SAFETY: as in `judge`.
    unsafe { linked::odo_drive_nvme_step(memory.as_mut_ptr()) };
}

/// When the driver has to be called again: `OdoDrive.Nvme.wake`.
#[must_use]
pub fn wake(memory: &Memory) -> u64 {
    let rest = memory[word::REST];
    if memory[word::PHASE] == RUNNING {
        rest.min(memory[word::DUE])
    } else {
        rest
    }
}

/// Says what became of requests in one step: `OdoDrive.Nvme.newsOf`.
pub fn news(memory: &Memory, hear: &mut impl FnMut(Event)) {
    let &[kind, a, b] = &memory[word::NEWS] else {
        return;
    };
    let mut both = |ticket, end| {
        hear(Event::Finished(Ticket(ticket), end));
        hear(Event::Returned(Ticket(ticket)));
    };
    match kind {
        3 | 4 => {
            // Every request with a higher mark than `a`.
            let depth = usize::try_from(memory[word::DEPTH]).unwrap_or(usize::MAX);
            for slot in memory[word::SLOTS].chunks_exact(8).take(depth) {
                let Some(ticket) = slot[0].checked_sub(1).filter(|&ticket| ticket >= a) else {
                    continue;
                };
                hear(if kind == 3 {
                    Event::Finished(Ticket(ticket), Err(Failed))
                } else {
                    Event::Returned(Ticket(ticket))
                });
            }
        }
        5 => both(a, Err(Failed)),
        6 => both(a, Ok(b)),
        _ => {}
    }
}
