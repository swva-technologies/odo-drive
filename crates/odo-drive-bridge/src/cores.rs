// SPDX-License-Identifier: MIT
//! The face of the proved core in `OdoDrive.Bridge.Windows.Impl`.
//!
//! `OdoDrive.Bridge.Windows.Refinement` proves that it answers what its specification says, on any content of its memory. What
//! the words mean is in the table of `OdoDrive.Bridge.Windows.Spec`.

#![allow(unsafe_code)]

/// The linked core, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many words the core works on.
pub const ROOM: usize = 176;

/// Its memory. No device may reach it. What it holds before a call does not matter, but for the words of the call.
pub type Memory = [u64; ROOM];

/// Words of the core's memory, by the table in `OdoDrive.Bridge.Windows.Spec`.
pub(crate) mod word {
    use core::ops::Range;

    /// The two ranges, each a start on the bus and a length, and how far the main memory is above its own addresses there.
    pub(crate) const CALL: Range<usize> = 168..173;
    pub(crate) const ANSWER: usize = 174;
}

/// Lists what has to be written so that a device reaches the two ranges that the memory names, and nothing else.
#[inline]
pub fn plan(memory: &mut Memory) {
    // SAFETY: the pointer is that of an array of the size that the core is proved for, and it is ours alone.
    // The core cannot leave it, whatever it holds, because each access takes a proof. It keeps no pointer.
    unsafe { linked::odo_drive_bridge_plan(memory.as_mut_ptr()) };
}
