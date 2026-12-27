// SPDX-License-Identifier: MIT
//! The faces of the proved cores in `OdoDrive.Gem.Driver.Impl` and `OdoDrive.Gem.Judge.Impl`.
//!
//! `OdoDrive.Gem.Driver.Refinement` and `OdoDrive.Gem.Judge.Refinement` prove that each answers what its specification
//! says, on any content of its memory. What the words mean is in the table of `OdoDrive.Gem.Driver.Spec`.

#![allow(unsafe_code)]

use crate::port::{Event, Failed, Ticket};

/// The linked cores, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many words the cores work on: `OdoDrive.Gem.room`.
pub const ROOM: usize = 3232;

/// The memory of one driver. No device may reach it. What it holds before the start does not matter.
pub type Memory = [u64; ROOM];

/// Words of the core's memory, by the table in `OdoDrive.Gem.Driver.Spec`.
pub(crate) mod word {
    use core::ops::Range;

    /// The memory for rings: a start and a length.
    pub(crate) const RINGS: Range<usize> = 8..10;
    pub(crate) const RING_LINE: usize = 10;
    pub(crate) const BUFFER_LINE: usize = 11;
    pub(crate) const ADDRESS_BITS: usize = 12;
    pub(crate) const PINS: usize = 19;
    pub(crate) const CHIP: usize = 20;
    /// For the judge, the clock. It leaves how that is divided.
    pub(crate) const CLOCK: usize = 21;
    pub(crate) const FIXES: usize = 22;
    pub(crate) const RECEIVES: usize = 23;
    pub(crate) const SENDS: usize = 24;
    pub(crate) const BUFFER: usize = 25;
    pub(crate) const LIMIT: usize = 27;
    /// The memory for buffers.
    pub(crate) const DATA: Range<usize> = 28..30;
    pub(crate) const PHASE: usize = 30;
    pub(crate) const NOW: usize = 32;
    pub(crate) const REST: usize = 33;
    pub(crate) const MODE: usize = 40;
    /// The oldest request to receive, and the oldest to send.
    pub(crate) const OLDEST: [usize; 2] = [43, 45];
    pub(crate) const SENDING: usize = 46;
    pub(crate) const ANSWERED: usize = 56;
    pub(crate) const NEWS: Range<usize> = 57..60;
    pub(crate) const REFUSAL: usize = 57;
    pub(crate) const CALL: Range<usize> = 64..69;
    /// What three registers held, for the judge.
    pub(crate) const SAYS: Range<usize> = 64..67;
    pub(crate) const FIX: Range<usize> = 72..72 + 4 * crate::MOST_FIXES;
    /// The requests: those to receive, and then those to send, for 256 descriptors each.
    pub(crate) const SLOTS: [usize; 2] = [160, 160 + 4 * 256];
    /// When a frame has to be sent, among the four words of its request.
    pub(crate) const DUE: usize = 3;
}

/// The phase in which the controller runs: `OdoDrive.Gem.running`.
pub(crate) const RUNNING: u64 = 4;

/// Judges a controller and its memory, and leaves its driver as it is at the start.
#[inline]
pub fn judge(memory: &mut Memory) {
    // SAFETY: the pointer is that of an array of the size that the core is proved for, and it is ours alone.
    // The core cannot leave it, whatever it holds, because each access takes a proof. It keeps no pointer.
    unsafe { linked::odo_drive_gem_judge(memory.as_mut_ptr()) };
}

/// Lets the driver take the step that its memory asks for.
#[inline]
pub fn step(memory: &mut Memory) {
    // SAFETY: as in `judge`.
    unsafe { linked::odo_drive_gem_step(memory.as_mut_ptr()) };
}

/// The words of a request, by its ring and its descriptor: 0 is the ring for receiving.
fn slot(memory: &Memory, ring: usize, descriptor: u64) -> [u64; 4] {
    // The core keeps every descriptor's number below 256.
    let at = word::SLOTS[ring] + 4 * usize::from(descriptor.to_le_bytes()[0]);
    core::array::from_fn(|i| memory[at + i])
}

/// When the driver has to be called again: `OdoDrive.Gem.wake`.
#[must_use]
pub fn wake(memory: &Memory) -> u64 {
    let rest = memory[word::REST];
    if memory[word::PHASE] == RUNNING && memory[word::SENDING] != 0 {
        rest.min(slot(memory, 1, memory[word::OLDEST[1]])[word::DUE])
    } else {
        rest
    }
}

/// Says what became of requests in one step: `OdoDrive.Gem.newsOf`.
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
            // Every request that is open: so many to receive, and so many to send.
            let sizes = [memory[word::RECEIVES], memory[word::SENDS]];
            for (ring, count) in [a, b].into_iter().enumerate() {
                let oldest = memory[word::OLDEST[ring]];
                for i in 0..count.min(sizes[ring]) {
                    let place = oldest + i;
                    let around = if place < sizes[ring] { 0 } else { sizes[ring] };
                    let ticket = Ticket(slot(memory, ring, place - around)[0]);
                    hear(if kind == 3 {
                        Event::Finished(ticket, Err(Failed))
                    } else {
                        Event::Returned(ticket)
                    });
                }
            }
        }
        5 => both(a, Err(Failed)),
        6 => both(a, Ok(b)),
        _ => {}
    }
}
