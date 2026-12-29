// SPDX-License-Identifier: MIT
//! The face of the proved core in `OdoDrive.Rng200.Driver.Impl`.
//!
//! The `Refinement` beside it proves that it answers what its specification says, on any content of its memory. What the words
//! mean is in the table of `OdoDrive.Rng200.Driver.Spec`.

#![allow(unsafe_code)]

/// The linked core, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many words the core works on: `OdoDrive.Rng200.room`.
pub const ROOM: usize = 88;

/// The memory of one driver. It holds words that are not given out yet, so nobody else may read it.
pub type Memory = [u64; ROOM];

/// Words of the core's memory, by the table in `OdoDrive.Rng200.Driver.Spec`.
pub(crate) mod word {
    use core::ops::Range;

    pub(crate) const WAKE: usize = 22;
    /// How many words the caller has room for.
    pub(crate) const WANTED: usize = 23;
    pub(crate) const TOLD: Range<usize> = 28..30;
    pub(crate) const ANSWERED: usize = 30;
    pub(crate) const NEWS: usize = 31;
    pub(crate) const GOT: Range<usize> = 32..48;
    /// How many of these are given.
    pub(crate) const GIVEN: usize = 48;
}

/// Lets the driver take the step that its memory asks for.
#[inline]
pub fn step(memory: &mut Memory) {
    // SAFETY: the pointer is that of an array of the size that the core is proved for, and it is ours alone.
    // The core cannot leave it, whatever it holds, because each access takes a proof. It keeps no pointer.
    unsafe { linked::odo_drive_rng200_step(memory.as_mut_ptr()) };
}
