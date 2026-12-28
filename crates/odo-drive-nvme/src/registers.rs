// SPDX-License-Identifier: MIT
//! The registers of an NVM Express controller, which are the first memory range of its PCI function.

use odo_drive_core::{Layout, Place, Width};

/// Where the registers are that the driver uses: `OdoDrive.Hardware.Nvme.Spec` names them. A register's number is its distance
/// from the first. Each is used in words of 32 bits.
#[derive(Clone, Copy, Debug)]
pub struct Nvme;

/// Controller Capabilities, both halves.
pub(crate) const CAPABILITIES: [u32; 2] = [0x00, 0x04];

/// Where the doorbells begin.
const DOORBELLS: u32 = 0x1000;
/// The four that are used end before this, however far they are apart.
const END: u32 = DOORBELLS + (4 << 15) * 4;

/// How many bytes the registers take, by the high half of Controller Capabilities. Most controllers say 0 for the distance of
/// their doorbells, and need two pages. One that says more than the caller mapped is met with a fault, not with an access
/// outside.
#[must_use]
pub const fn registers_length(capabilities_high: u32) -> usize {
    0x1000 + 4 * (4 << (capabilities_high % 16))
}

impl Layout for Nvme {
    #[inline]
    fn place(&self, register: u32) -> Option<Place> {
        match register {
            // Capabilities, configuration, status, and the sizes and places of the two admin queues.
            0x00 | 0x04 | 0x14 | 0x1c | 0x24 | 0x28 | 0x2c | 0x30 | 0x34 => {}
            DOORBELLS..END if register.is_multiple_of(4) => {}
            _ => return None,
        }
        let offset = usize::try_from(register).ok()?;
        let width = Width::Word;
        Some(Place { offset, width })
    }
}
