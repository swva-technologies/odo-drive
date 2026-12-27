// SPDX-License-Identifier: MIT
//! The faces of the proved cores in `OdoDrive.Sdhci.Driver.Impl` and `OdoDrive.Sdhci.Judge.Impl`.
//!
//! `OdoDrive.Sdhci.Driver.Refinement.Calls` and `OdoDrive.Sdhci.Judge.Refinement` prove that each answers what the
//! specification says, on any content of its memory. What the words mean is in the table at the head of
//! `OdoDrive.Sdhci.Driver.Spec`.

#![allow(unsafe_code)]

/// The linked cores, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// How many words the cores work on: `OdoDrive.Sdhci.room`.
pub const ROOM: usize = 1432;

/// The memory of one driver. No device may reach it. What it holds before the start does not matter.
pub type Memory = [u64; ROOM];

/// What the driver is called for: `OdoDrive.Sdhci.Call`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Call {
    /// It is now this late, or there was an interrupt.
    Time {
        /// In microseconds.
        now: u64,
    },
    /// This register held this value.
    Register {
        /// Its number.
        register: u64,
        /// What it held.
        value: u64,
    },
    /// The caller wants something. The buffers of a request are in the memory.
    Ask {
        /// 2 to read, 3 to write and 4 to flush.
        what: u64,
        /// The first block.
        first: u64,
        /// How many blocks.
        blocks: u64,
        /// How many buffers.
        buffers: u64,
        /// The time, in microseconds.
        now: u64,
    },
}

/// Judges a controller and its memory, and leaves the driver as it is at the start.
#[inline]
pub fn judge(memory: &mut Memory) {
    // SAFETY: the pointer is that of an array of the size that the core is proved for, and it is ours alone.
    // The core cannot leave it, whatever it holds, because each access takes a proof. It keeps no pointer.
    unsafe { linked::odo_drive_sd_judge(memory.as_mut_ptr()) };
}

/// Lets the driver take one step.
#[inline]
pub fn step(memory: &mut Memory, call: Call) {
    let [what, a, b, count, now] = match call {
        Call::Time { now } => [0, 0, 0, 0, now],
        Call::Register { register, value } => [1, register, value, 0, 0],
        Call::Ask {
            what,
            first,
            blocks,
            buffers,
            now,
        } => [what, first, blocks, buffers, now],
    };
    // SAFETY: as in `judge`. Any numbers are allowed.
    unsafe { linked::odo_drive_sd_step(memory.as_mut_ptr(), what, a, b, count, now) };
}

/// Leaves how many blocks the card has in the memory.
#[inline]
pub fn blocks(memory: &mut Memory) {
    // SAFETY: as in `judge`.
    unsafe { linked::odo_drive_sd_blocks(memory.as_mut_ptr()) };
}

/// Leaves what the slot has to give the card in the memory.
#[inline]
pub fn supply(memory: &mut Memory) {
    // SAFETY: as in `judge`.
    unsafe { linked::odo_drive_sd_supply(memory.as_mut_ptr()) };
}
