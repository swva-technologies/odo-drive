// SPDX-License-Identifier: MIT
//! The way to the outside on a real Raspberry Pi 5 or 4: a serial port that the firmware has set up.

#![allow(unsafe_code)]

use core::arch::asm;
use core::ptr::with_exposed_provenance_mut;

/// Whether the machine is an emulated one.
pub(super) const EMULATED: bool = false;

/// The data register of a PL011: UART10 of a Raspberry Pi 5, its debug port, and UART0 of a Raspberry Pi 4, on the pins 8
/// and 10 of its header.
const PI5: usize = 0x10_7d00_1000;
const PI4: usize = 0xfe20_1000;
/// How far the flags are from it.
const FLAGS: usize = 0x18;
/// The flag that there is no room for another byte.
const FULL: u32 = 1 << 5;

/// Whether this is a Raspberry Pi 4: its processor is a Cortex-A72, and that of a Raspberry Pi 5 a Cortex-A76.
fn pi4() -> bool {
    let processor: u64;
    // SAFETY: this register only names the processor.
    unsafe {
        asm!("mrs {}, midr_el1", out(reg) processor, options(nomem, nostack, preserves_flags));
    }
    processor >> 4 & 0xfff == 0xd08
}

/// Prints a byte.
pub(super) fn print(byte: u8) {
    if byte == b'\n' {
        print(b'\r');
    }
    let data = if pi4() { PI4 } else { PI5 };
    // SAFETY: these are the registers of a port that nobody else uses, and it reaches no memory.
    unsafe {
        while with_exposed_provenance_mut::<u32>(data + FLAGS).read_volatile() & FULL != 0 {}
        with_exposed_provenance_mut::<u32>(data).write_volatile(byte.into());
    }
}

/// The name of the machine: with the chip's own SD card controller, with USB or Ethernet in the chip beside it, or
/// with a disk in its connector. On a Raspberry Pi 4 only the first runs.
pub(super) fn machine(_: &mut [u8; 256]) -> &str {
    if pi4() {
        if cfg!(any(feature = "usb", feature = "net", feature = "nvme")) {
            ""
        } else {
            "raspi4b"
        }
    } else if cfg!(feature = "usb") {
        "usb-rp1"
    } else if cfg!(feature = "net") {
        "net-rp1"
    } else if cfg!(feature = "nvme") {
        "nvme-pi5"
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
