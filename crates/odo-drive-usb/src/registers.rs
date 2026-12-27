// SPDX-License-Identifier: MIT
//! The registers of a controller that follows the xHCI standard.

#![allow(unsafe_code)]

use core::ptr::NonNull;

use odo_drive_core::{Fault, Layout, Place, Registers, Width};

/// Where the parts of the registers are, by the eXtensible Host Controller Interface specification,
/// version 1.2, chapter 5. The controller says so itself, in the first part.
///
/// The upper half of a register's number is its part, and the lower half its distance from there: part 0 is
/// what the controller says of itself, 1 is for operation, 2 for its interrupters, and 3 are the doorbells.
#[derive(Clone, Copy, Debug)]
pub struct Xhci {
    parts: [u32; 4],
}

/// How long the first part is, and which version of the standard the controller follows.
const LENGTH: u32 = 0x0_0000;
/// How many devices, interrupters and ports there are.
pub(crate) const STRUCTURAL1: u32 = 0x0_0004;
/// How many scratchpad pages the controller wants.
pub(crate) const STRUCTURAL2: u32 = 0x0_0008;
/// How long its addresses and contexts are.
pub(crate) const CAPABILITIES1: u32 = 0x0_0010;
/// Where the doorbells are.
const DOORBELLS: u32 = 0x0_0014;
/// Where the registers of the interrupters are.
const RUNTIME: u32 = 0x0_0018;
/// The size of its pages.
pub(crate) const PAGE_SIZE: u32 = 0x1_0008;

/// The first part alone, which is where every controller has it.
struct First;

impl Layout for First {
    fn place(&self, register: u32) -> Option<Place> {
        matches!(register, LENGTH | DOORBELLS | RUNTIME).then_some(())?;
        let offset = usize::try_from(register).ok()?;
        let width = Width::Word;
        Some(Place { offset, width })
    }
}

/// Takes the registers of a controller, and reads once where their parts are.
///
/// # Safety
///
/// As for [`Registers::new`], with the `length` bytes from `start` on as the registers of a controller that
/// follows the xHCI standard. If it has others beside those, such as the global ones of a DWC3, they are not
/// among these bytes.
pub unsafe fn registers(start: NonNull<u8>, length: usize) -> Result<Registers<Xhci>, Fault> {
    // SAFETY: the caller promises it, and this value is gone before the next is made.
    let first = unsafe { Registers::new(start, length, First) };
    let parts = [
        0,
        first.read(LENGTH)? & 0xff,
        // The lowest bits of these two mean nothing yet.
        first.read(RUNTIME)? & !0x1f,
        first.read(DOORBELLS)? & !0x3,
    ];
    // SAFETY: the caller promises it.
    Ok(unsafe { Registers::new(start, length, Xhci { parts }) })
}

impl Layout for Xhci {
    #[inline]
    fn place(&self, register: u32) -> Option<Place> {
        let inside = register & 0xffff;
        match register >> 16 {
            0 => matches!(register, STRUCTURAL1 | STRUCTURAL2 | CAPABILITIES1),
            // Command, status, page size, the command ring, the array of contexts, how many slots are used,
            // and the status of each port.
            1 => {
                matches!(
                    inside,
                    0x00 | 0x04 | 0x08 | 0x18 | 0x1c | 0x30 | 0x34 | 0x38
                ) || (0x400..0x1400).contains(&inside) && inside.is_multiple_of(16)
            }
            // The first interrupter: management, the table of its ring and the place in it.
            2 => matches!(inside, 0x20 | 0x28 | 0x30 | 0x34 | 0x38 | 0x3c),
            // One for each slot.
            3 => inside < 0x400 && inside.is_multiple_of(4),
            _ => false,
        }
        .then_some(())?;
        let part = self.parts.get(usize::try_from(register >> 16).ok()?)?;
        let offset = usize::try_from(part.checked_add(inside)?).ok()?;
        let width = Width::Word;
        Some(Place { offset, width })
    }
}
