// SPDX-License-Identifier: MIT
//! The faces of the proved cores in `OdoDrive.Pl011.Driver.Impl` and `OdoDrive.Pl011.Judge.Impl`.
//!
//! The `Refinement` beside each proves that it answers what its specification says, on any content of its memory. What the words
//! mean is in the table of `OdoDrive.Pl011.Driver.Spec`.

#![allow(unsafe_code)]

/// The linked cores, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many words the cores work on: `OdoDrive.Pl011.room`.
pub const ROOM: usize = 200;

/// The memory of one driver. What it holds before the start does not matter.
pub type Memory = [u64; ROOM];

/// Words of the core's memory, by the table in `OdoDrive.Pl011.Driver.Spec`.
pub(crate) mod word {
    use core::ops::Range;

    pub(crate) const PHASE: usize = 16;
    pub(crate) const WAKE: usize = 22;
    /// What is offered: whether there is more, how many bytes, and the bytes.
    pub(crate) const MORE: usize = 23;
    pub(crate) const COUNT: usize = 24;
    pub(crate) const BYTES: Range<usize> = 32..64;
    pub(crate) const TOLD: Range<usize> = 64..66;
    /// Whether the driver answered. The judge puts its refusal here.
    pub(crate) const ANSWERED: usize = 68;
    pub(crate) const NEWS: Range<usize> = 69..73;
    pub(crate) const CLOCK: usize = 80;
    pub(crate) const SPEED: usize = 81;
    /// Whether the caller knows what the port is, and what.
    pub(crate) const IDENTITY: Range<usize> = 82..84;
    /// What the registers held, for the judge.
    pub(crate) const SAYS: Range<usize> = 84..89;
}

/// The phase in which characters come and go: `OdoDrive.Pl011.running`.
pub(crate) const RUNNING: u64 = 3;

/// Judges a port, and leaves its driver as it is at the start.
#[inline]
pub fn judge(memory: &mut Memory) {
    // SAFETY: the pointer is that of an array of the size that the core is proved for, and it is ours alone.
    // The core cannot leave it, whatever it holds, because each access takes a proof. It keeps no pointer.
    unsafe { linked::odo_drive_pl011_judge(memory.as_mut_ptr()) };
}

/// Lets the driver take the step that its memory asks for.
#[inline]
pub fn step(memory: &mut Memory) {
    // SAFETY: as in `judge`.
    unsafe { linked::odo_drive_pl011_step(memory.as_mut_ptr()) };
}
