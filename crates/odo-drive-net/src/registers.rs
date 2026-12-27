// SPDX-License-Identifier: MIT
//! The registers of a Cadence GEM.

use odo_drive_core::{Layout, Place, Width};

/// Where the registers are that the driver uses: `OdoDrive.Gem.Driver.Spec` and `OdoDrive.Hardware.Gem` name them. A
/// register's number is its distance from the first.
#[derive(Clone, Copy, Debug)]
pub struct Gem;

/// How many bytes the registers take.
pub const LENGTH: usize = 0x1000;

/// Which queues there are, and whether addresses can have 64 bits.
pub(crate) const DESIGN6: u32 = 0x294;
/// How interrupts are cleared, and how wide the way to memory is.
pub(crate) const DESIGN1: u32 = 0x280;
/// How far the controller reads ahead.
pub(crate) const DESIGN10: u32 = 0x2a4;

impl Layout for Gem {
    #[inline]
    fn place(&self, register: u32) -> Option<Place> {
        match register {
            // Control, configuration, status, the pins, memory, the status of sending, the two rings of the first
            // queue, the status of receiving, its interrupts with what turns them on and off, and the link chip.
            0x00 | 0x04 | 0x08 | 0x0c | 0x10 | 0x14 | 0x18 | 0x1c | 0x20 | 0x24 | 0x28 | 0x2c
            | 0x34
            // The upper half of the addresses of the rings for sending, and of those for receiving.
            | 0x4c8 | 0x4d4 | DESIGN1 | DESIGN6 | DESIGN10 => {}
            // For the queues 1 to 7: the ring for sending, that for receiving, and what turns interrupts off.
            0x440..=0x458 | 0x480..=0x498 | 0x620..=0x638 if register.is_multiple_of(4) => {}
            _ => return None,
        }
        let offset = usize::try_from(register).ok()?;
        let width = Width::Word;
        Some(Place { offset, width })
    }
}
