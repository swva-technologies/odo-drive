// SPDX-License-Identifier: MIT
//! The faces of the proved cores in `OdoDrive.Gem.Driver.Impl` and `OdoDrive.Gem.Judge.Impl`.
//!
//! `OdoDrive.Gem.Driver.Refinement` and `OdoDrive.Gem.Judge.Refinement` prove that each answers what its specification
//! says, on any content of its memory. What the words mean is in the table of `OdoDrive.Gem.Driver.Spec`.

#![allow(unsafe_code)]

/// The linked cores, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many words the cores work on: `OdoDrive.Gem.room`.
pub const ROOM: usize = 3232;

/// The memory of one driver. No device may reach it. What it holds before the start does not matter.
pub type Memory = [u64; ROOM];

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
