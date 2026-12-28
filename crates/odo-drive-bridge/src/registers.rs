// SPDX-License-Identifier: MIT
//! The registers of Broadcom's PCI Express bridge that say what a device behind it reaches.

use odo_drive_core::{Layout, Place, Width};

/// Where the registers are that the windows need: `OdoDrive.Hardware.Bridge.Spec` names them. A register's number is its distance from the
/// first of the bridge's. There are no others here, so this cannot disturb the link.
#[derive(Clone, Copy, Debug)]
pub struct Bcm2712;

impl Layout for Bcm2712 {
    #[inline]
    fn place(&self, register: u32) -> Option<Place> {
        match register {
            // Where windows 1 to 3 and 4 to 10 begin on the bus, and the same in the main memory.
            0x402c..0x4044 | 0x40d4..0x410c | 0x40ac..0x40c4 | 0x410c..0x4144
                if register.is_multiple_of(4) => {}
            _ => return None,
        }
        let offset = usize::try_from(register).ok()?;
        let width = Width::Word;
        Some(Place { offset, width })
    }
}
