// SPDX-License-Identifier: MIT
//! The registers of an RNG200.

use odo_drive_core::{Layout, Place, Width};

/// Where the registers are that the driver uses: `OdoDrive.Hardware.Rng200.Spec` names them. A register's number is its distance from
/// the first. Each has 32 bits.
#[derive(Clone, Copy, Debug)]
pub struct Rng200;

/// How many bytes of the registers have to be mapped.
pub const REGISTERS_LENGTH: usize = 0x28;

impl Layout for Rng200 {
    #[inline]
    fn place(&self, register: u32) -> Option<Place> {
        match register {
            // What runs, the two resets, how much was made and thrown away, what the chip found, and its queue.
            0x00 | 0x04 | 0x08 | 0x0c | 0x10 | 0x18 | 0x1c | 0x20 | 0x24 => {}
            _ => return None,
        }
        let offset = usize::try_from(register).ok()?;
        let width = Width::Word;
        Some(Place { offset, width })
    }
}
