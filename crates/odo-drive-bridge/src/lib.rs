// SPDX-License-Identifier: MIT
//! What a device behind a PCI Express bridge reaches.
//!
//! A device on PCI Express reads and writes memory by itself. A driver only tells it where. One that is hostile goes where it
//! likes, and only the bridge above it can stop that. [`Windows`] opens a bridge for the memory of one driver, no byte more, and
//! shuts it again. It is for the bridge of the BCM2712, the processor of the Raspberry Pi 5.
//!
//! What is written to the bridge is decided by the core of `OdoDrive.Bridge.Windows.Impl`, which is proved to keep
//! `OdoDrive.Bridge.Promise`: at every moment after the first ten writes, which shut everything, nothing but the memory of the driver is
//! reached. That the bridge then does what its registers say is assumption A10 of `docs/THREAT_MODEL.md`.
//!
//! This starts no bridge and no link. That, and what the caller owes, is in `docs/CALLER.md`.

#![no_std]

pub mod cores;
mod registers;

use odo_drive_core::{carry_out, Buffer, Fault, Machine};

use cores::{word, Memory, ROOM};

pub use registers::Bcm2712;

/// Why a device did not get its memory. All windows are shut then, unless there was a fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The windows cannot have both ranges and nothing else. A range has to be made of whole pages of 4 KiB, and lie in what the bus has
    /// of the main memory. A window has a power of two of bytes and begins at a multiple of that, and there are ten of them. A
    /// range that begins at a multiple of its length, which is a power of two, takes one.
    Windows,
    /// The machine did not do what it was asked. Reset the bridge.
    Fault(Fault),
}

/// The windows of one bridge.
pub struct Windows<M> {
    machine: M,
    above: u64,
}

impl<M: Machine> Windows<M> {
    /// Takes the registers of a bridge and shuts all of its windows, whatever they were before.
    ///
    /// `above` is how far the main memory is above its own addresses on the bus. It is a multiple of 64 GiB.
    pub fn shut(machine: M, above: u64) -> Result<Self, Fault> {
        let mut windows = Self { machine, above };
        windows.close()?;
        Ok(windows)
    }

    /// Opens the bridge for these two ranges, by their addresses on the bus, and shuts it for all others. They are what a driver's
    /// machine says of its memory: [`Machine::rings`] and [`Machine::buffers`].
    pub fn open(&mut self, rings: Buffer, buffers: Buffer) -> Result<(), Refused> {
        let both = [rings.address, rings.length, buffers.address, buffers.length];
        if self.plan(both).map_err(Refused::Fault)? {
            Ok(())
        } else {
            Err(Refused::Windows)
        }
    }

    /// Shuts all windows. When this returns, the bridge has heard of it, and a device behind it reaches no memory.
    pub fn close(&mut self) -> Result<(), Fault> {
        self.plan([self.above, 0, self.above, 0]).map(drop)
    }

    /// Lets the core list what to do, and does it.
    fn plan(&mut self, both: [u64; 4]) -> Result<bool, Fault> {
        let mut memory: Memory = [0; ROOM];
        let [a, b, c, d] = both;
        memory[word::CALL].copy_from_slice(&[a, b, c, d, self.above]);
        cores::plan(&mut memory);
        // What is read at the end only makes sure that all writes have arrived.
        let _ = carry_out(&mut memory, &mut self.machine)?;
        Ok(memory[word::ANSWER] == 1)
    }
}
