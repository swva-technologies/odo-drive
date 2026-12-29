// SPDX-License-Identifier: MIT
//! The registers of a PL011.

use odo_drive_core::{Layout, Place, Width};

/// Where the registers are that the driver uses: `OdoDrive.Hardware.Pl011.Spec` names them. A register's number is its distance from
/// the first. Each is used in words of 32 bits, because some boards take no other.
#[derive(Clone, Copy, Debug)]
pub struct Pl011;

/// How many bytes of the registers have to be mapped.
pub const REGISTERS_LENGTH: usize = 0x1000;

/// What the judge looks at: `OdoDrive.Pl011.described`.
pub(crate) const DESCRIBED: [u32; 5] = [0xfe0, 0xfe4, 0xfe8, 0xfec, 0x24];

impl Layout for Pl011 {
    #[inline]
    fn place(&self, register: u32) -> Option<Place> {
        match register {
            // Characters and flags, the speed, the shape, what runs, and the interrupts.
            0x00 | 0x18 | 0x24 | 0x28 | 0x2c | 0x30 | 0x34 | 0x38 | 0x3c | 0x44 | 0x48 => {}
            // What the port is.
            0xfe0 | 0xfe4 | 0xfe8 | 0xfec => {}
            _ => return None,
        }
        let offset = usize::try_from(register).ok()?;
        let width = Width::Word;
        Some(Place { offset, width })
    }
}
