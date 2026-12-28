// SPDX-License-Identifier: MIT
//! The registers of an SMMU of version 3: the first page of them.

use odo_drive_core::{Layout, Place, Width};

/// Where the registers are that the driver uses: `OdoDrive.Hardware.Smmu.Spec` names them. A register's number is its distance from
/// the first. Each is used in words of 32 bits.
#[derive(Clone, Copy, Debug)]
pub struct Smmu;

/// How many bytes of the registers have to be mapped.
pub const REGISTERS_LENGTH: usize = 0x1000;

/// What the judge looks at: `OdoDrive.Smmu.capabilities`.
pub(crate) const CAPABILITIES: [u32; 8] = [0x00, 0x04, 0x14, 0x20, 0x24, 0x44, 0x50, 0x54];
/// What says whether an SMMU is shut: `OdoDrive.Smmu.closing`.
pub(crate) const CLOSING: [u32; 5] = [0x44, 0x20, 0x24, 0x50, 0x54];

impl Layout for Smmu {
    #[inline]
    fn place(&self, register: u32) -> Option<Place> {
        match register {
            // What it can do, what runs, how it reads its tables, what becomes of requests while it is off, and its interrupts.
            0x00 | 0x04 | 0x14 | 0x20 | 0x24 | 0x28 | 0x2c | 0x44 | 0x50 | 0x54 => {}
            // The table of streams, and the queue of orders.
            0x80 | 0x84 | 0x88 | 0x90 | 0x94 | 0x98 | 0x9c => {}
            _ => return None,
        }
        let offset = usize::try_from(register).ok()?;
        let width = Width::Word;
        Some(Place { offset, width })
    }
}
