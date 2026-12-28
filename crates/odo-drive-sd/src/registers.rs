// SPDX-License-Identifier: MIT
//! The registers of a controller that follows the SDHCI standard.

use odo_drive_core::{Layout, Place, Width};

/// Where the registers are that the driver uses, by the SD Host Controller Simplified Specification, version
/// 3.00, chapter 2. A register's number is its distance from the first.
///
/// The standard's registers have 8 to 32 bits. The driver uses only the words of 32 bits that hold them, because some
/// controllers take no other access.
#[derive(Clone, Copy, Debug)]
pub struct Sdhci;

/// How many bytes the registers take.
pub const LENGTH: usize = 0x100;

/// What the controller can do.
pub(crate) const CAPABILITIES: u32 = 0x40;
/// The second half of that: the modes with signals at 1.8 volts.
pub(crate) const MODES: u32 = 0x44;
/// Which version of the standard it follows, in the upper half.
pub(crate) const VERSION: u32 = 0xfc;

impl Layout for Sdhci {
    #[inline]
    fn place(&self, register: u32) -> Option<Place> {
        match register {
            // Block size and count, argument, transfer mode and command, response, data port, and present state.
            0x04 | 0x08 | 0x0c | 0x10 | 0x14 | 0x1c | 0x20 | 0x24
            // The host's own settings and power, the clock with the limit on waiting and the reset, the status with what
            // it shows, and the level and speed of the signals.
            | 0x28 | 0x2c | 0x30 | 0x34 | 0x38 | 0x3c
            // What it can do, the table's address, and the version.
            | CAPABILITIES | MODES | 0x58 | 0x5c | VERSION => {
                let offset = usize::try_from(register).ok()?;
                Some(Place {
                    offset,
                    width: Width::Word,
                })
            }
            _ => None,
        }
    }
}
