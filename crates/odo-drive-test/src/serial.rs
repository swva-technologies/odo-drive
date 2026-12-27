// SPDX-License-Identifier: MIT
//! The way to the outside on a real Raspberry Pi 5: its debug port, which the firmware has set up.

#![allow(unsafe_code)]

use core::arch::asm;
use core::ptr::with_exposed_provenance_mut;

/// Whether the machine is an emulated one.
pub(super) const EMULATED: bool = false;

/// The chip's UART10, a PL011: its data register, and its flags.
const DATA: usize = 0x10_7d00_1000;
const FLAGS: usize = DATA + 0x18;
/// The flag that there is no room for another byte.
const FULL: u32 = 1 << 5;

/// Prints a byte.
pub(super) fn print(byte: u8) {
    if byte == b'\n' {
        print(b'\r');
    }
    // SAFETY: these are the registers of a port that nobody else uses, and it reaches no memory.
    unsafe {
        while with_exposed_provenance_mut::<u32>(FLAGS).read_volatile() & FULL != 0 {}
        with_exposed_provenance_mut::<u32>(DATA).write_volatile(byte.into());
    }
}

/// The name of the machine: with the chip's own SD card controller, or with USB or Ethernet in the chip beside it.
pub(super) fn machine(_: &mut [u8; 256]) -> &str {
    if cfg!(feature = "usb") {
        "usb-rp1"
    } else if cfg!(feature = "net") {
        "net-rp1"
    } else {
        "raspi5b"
    }
}

/// Says how it ended, and stops for good.
pub(super) fn stop(code: u64) -> ! {
    let end = if code == 0 {
        "all is well\n"
    } else {
        "it failed\n"
    };
    end.bytes().for_each(print);
    loop {
        // SAFETY: waiting for an interrupt changes nothing, and none is turned on.
        unsafe { asm!("wfi", options(nomem, nostack, preserves_flags)) };
    }
}
