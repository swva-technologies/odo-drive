// SPDX-License-Identifier: MIT
//! The registers of a controller that follows the SDHCI standard.

use odo_drive_core::{Layout, Place, Width};

/// Where the registers are that the driver uses, by the SD Host Controller Simplified Specification, version
/// 3.00, chapter 2. A register's number is its distance from the first.
#[derive(Clone, Copy, Debug)]
pub struct Sdhci;

/// How many bytes the registers take.
pub const LENGTH: usize = 0x100;

/// What the controller can do.
pub(crate) const CAPABILITIES: u32 = 0x40;
/// The second half of that: the modes with signals at 1.8 volts.
pub(crate) const MODES: u32 = 0x44;
/// Which version of the standard it follows.
pub(crate) const VERSION: u32 = 0xfe;

impl Layout for Sdhci {
    #[inline]
    fn place(&self, register: u32) -> Option<Place> {
        let width = match register {
            // The host's own settings, power, the limit on waiting for data, and the reset.
            0x28 | 0x29 | 0x2e | 0x2f => Width::Byte,
            // Block size and count, transfer mode, command, clock, the status with what it shows, and the level
            // and speed of the signals.
            0x04 | 0x06 | 0x0c | 0x0e | 0x2c | 0x30 | 0x34 | 0x36 | 0x38 | 0x3a | 0x3e
            | VERSION => Width::Half,
            // Argument, response, data port, present state, capabilities, and the table's address.
            0x08 | 0x10 | 0x14 | 0x1c | 0x20 | 0x24 | CAPABILITIES | MODES | 0x58 | 0x5c => {
                Width::Word
            }
            _ => return None,
        };
        let offset = usize::try_from(register).ok()?;
        Some(Place { offset, width })
    }
}
