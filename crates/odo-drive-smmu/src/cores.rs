// SPDX-License-Identifier: MIT
//! The faces of the proved cores in `OdoDrive.Smmu.Driver.Impl`, `OdoDrive.Smmu.Judge.Impl` and `OdoDrive.Smmu.Closing.Impl`.
//!
//! The `Refinement` beside each proves that it answers what its specification says, on any content of its memory. What the words
//! mean is in the table of `OdoDrive.Smmu.Driver.Spec`.

#![allow(unsafe_code)]

use crate::jobs::{Event, Failed, Ticket};

/// The linked cores, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many words the cores work on: `OdoDrive.Smmu.room`.
pub const ROOM: usize = 264;

/// The memory of one driver. No device may reach it. What it holds before the start does not matter.
pub type Memory = [u64; ROOM];

/// Words of the core's memory, by the table in `OdoDrive.Smmu.Driver.Spec`.
pub(crate) mod word {
    use core::ops::Range;

    /// The memory for rings: a start and a length.
    pub(crate) const RINGS: Range<usize> = 8..10;
    pub(crate) const RING_LINE: usize = 10;
    pub(crate) const ADDRESS_BITS: usize = 12;
    pub(crate) const DEPTH: usize = 15;
    pub(crate) const DEVICES: usize = 16;
    pub(crate) const CACHED: usize = 17;
    pub(crate) const LIMIT: usize = 18;
    /// The memory for devices.
    pub(crate) const DATA: Range<usize> = 20..22;
    pub(crate) const PHASE: usize = 30;
    pub(crate) const NOW: usize = 32;
    pub(crate) const REST: usize = 33;
    pub(crate) const DUE: usize = 34;
    pub(crate) const ANSWERED: usize = 56;
    pub(crate) const NEWS: Range<usize> = 57..60;
    pub(crate) const REFUSAL: usize = 57;
    pub(crate) const OPENED: usize = 60;
    pub(crate) const CALL: Range<usize> = 64..70;
    pub(crate) const STREAM: usize = 65;
    /// What the registers held, for the judge.
    pub(crate) const SAYS: Range<usize> = 64..72;
    /// The places of the devices and one more, eight words each. The first one is one more than a ticket.
    pub(crate) const SLOTS: Range<usize> = 128..264;
}

/// The phase in which requests can be made: `OdoDrive.Smmu.running`.
pub(crate) const RUNNING: u64 = 4;

/// Judges an SMMU and its memory, and leaves its driver as it is at the start.
#[inline]
pub fn judge(memory: &mut Memory) {
    // SAFETY: the pointer is that of an array of the size that the core is proved for, and it is ours alone.
    // The core cannot leave it, whatever it holds, because each access takes a proof. It keeps no pointer.
    unsafe { linked::odo_drive_smmu_judge(memory.as_mut_ptr()) };
}

/// Lets the driver take the step that its memory asks for.
#[inline]
pub fn step(memory: &mut Memory) {
    // SAFETY: as in `judge`.
    unsafe { linked::odo_drive_smmu_step(memory.as_mut_ptr()) };
}

/// Whether the device with this stream has its memory: `OdoDrive.Smmu.opened`.
#[inline]
pub fn opened(memory: &mut Memory, stream: u64) -> bool {
    memory[word::STREAM] = stream;
    // SAFETY: as in `judge`.
    unsafe { linked::odo_drive_smmu_opened(memory.as_mut_ptr()) };
    memory[word::OPENED] == 1
}

/// What has to happen next before an SMMU is shut: `OdoDrive.Smmu.Closing`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Closing {
    /// A value has to be written to a register.
    Write {
        /// Its number.
        register: u32,
        /// The value.
        value: u32,
    },
    /// The SMMU has not done yet what it was told.
    Wait,
    /// It is shut.
    Done,
}

/// Says what has to happen next, by what the registers of `OdoDrive.Smmu.closing` hold. The core always gives an answer.
#[inline]
#[must_use]
pub fn close(says: [u32; 5]) -> Option<Closing> {
    let [a, b, c, d, e] = says.map(u64::from);
    let mut memory = [a, b, c, d, e, 0, 0, 0];
    // SAFETY: as in `judge`. This core is proved for eight words.
    unsafe { linked::odo_drive_smmu_close(memory.as_mut_ptr()) };
    let [.., kind, register, value] = memory;
    Some(match kind {
        0 => Closing::Done,
        1 => Closing::Wait,
        2 => Closing::Write {
            register: register.try_into().ok()?,
            value: value.try_into().ok()?,
        },
        _ => return None,
    })
}

/// When the driver has to be called again: `OdoDrive.Smmu.wake`.
#[must_use]
pub fn wake(memory: &Memory) -> u64 {
    if memory[word::PHASE] == RUNNING {
        u64::MAX
    } else {
        memory[word::REST].min(memory[word::DUE])
    }
}

/// Says what became of requests in one step: `OdoDrive.Smmu.newsOf`.
pub fn news(memory: &Memory, hear: &mut impl FnMut(Event)) {
    let &[kind, a, b] = &memory[word::NEWS] else {
        return;
    };
    match kind {
        3 | 4 => {
            // Every request with a higher mark than `a`.
            let places = usize::try_from(memory[word::DEVICES]).unwrap_or(usize::MAX);
            let places = places.saturating_add(1);
            for slot in memory[word::SLOTS].chunks_exact(8).take(places) {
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
        5 => {
            for mark in [a, b] {
                let ticket = Ticket(mark.saturating_sub(1));
                hear(Event::Finished(ticket, Ok(())));
                hear(Event::Returned(ticket));
            }
        }
        _ => {}
    }
}
