// SPDX-License-Identifier: MIT
//! The PCI Express connector of a Raspberry Pi 5, as far as a disk behind it needs it.
//!
//! This is what a caller does before it has a controller for the NVMe driver: duty C15 of `docs/CALLER.md`. The registers and
//! the order are from Linux's `pcie-brcmstb.c` and the board's device tree, `bcm2712.dtsi`; Broadcom has published neither.
//! Nothing here is part of a product.

#![allow(unsafe_code)]

use core::ptr::NonNull;

use odo_drive_bridge::{Bcm2712, Windows};
use odo_drive_core::{Alone, Registers};

use crate::sd_machine::{address, pause};
use crate::vectors::{ensure, Failure};

/// The bridge, the block that resets the chip's parts, and the one that tunes the wires.
const BRIDGE: usize = 0x10_0011_0000;
const RESETS: usize = 0x10_0150_4318;
const TUNING: usize = 0x10_0011_9500;

/// Where the processor finds the first registers behind the bridge, and at which address they are there.
pub(crate) const WINDOW: usize = 0x1b_8000_0000;
const THERE: u32 = 0x8000_0000;
/// How far the main memory is above its own addresses there: 64 GiB.
pub(crate) const ABOVE: u64 = 0x10_0000_0000;

fn read(at: usize) -> u32 {
    // SAFETY: `at` is one of the registers above, and reading them changes nothing.
    unsafe { address(at).cast::<u32>().read_volatile() }
}

fn write(at: usize, value: u32) {
    // SAFETY: `at` is one of the registers above, which nothing else uses. None of them opens a window to the main memory: only
    // `Windows` does.
    unsafe { address(at).cast::<u32>().write_volatile(value) }
}

/// Gives the bits of `mask` in a register of the bridge another value.
fn change(register: usize, mask: u32, value: u32) {
    write(
        BRIDGE + register,
        read(BRIDGE + register) & !mask | value & mask,
    );
}

/// Waits until this holds, and at most so many times 100 microseconds.
fn wait(times: usize, what: &'static str, holds: impl Fn() -> bool) -> Result<(), Failure> {
    for _ in 0..times {
        if holds() {
            return Ok(());
        }
        pause(100);
    }
    ensure(holds(), what, times)
}

/// A word of the configuration of the device behind the bridge.
fn device(offset: usize) -> usize {
    // Bus 1, device 0.
    write(BRIDGE + 0x9000, 1 << 20);
    BRIDGE + 0x8000 + offset
}

/// The windows of this bridge.
pub(crate) type Guard = Windows<Alone<Bcm2712>>;

/// Starts the bridge and turns on the device behind it. Its registers are at [`WINDOW`] then, for 1 MiB. It reaches no memory before the
/// guard is told which.
pub(crate) fn turn_on() -> Result<Guard, Failure> {
    // Reset 43 is that of the bridge. The device is in reset too.
    write(RESETS + 0x18, 1 << 11);
    pause(200);
    write(RESETS + 0x1c, 1 << 11);
    pause(200);
    change(0x4064, 1 << 2 | 1, 0);
    write(TUNING, read(TUNING) | 1);
    wait(10, "the wires were not tuned", || read(TUNING + 8) & 1 != 0)?;
    write(TUNING, read(TUNING) & !1);
    // The part that drives the wires gets power, and the clock runs always.
    change(0x4304, 1 << 27 | 1 << 21 | 1 << 1, 0);
    pause(200);
    // The device may use memory, in pieces of 512 bytes, and a device that is not there reads as ones.
    change(0x4008, 0x30_3480, 0x20_3480);
    // The device is still in reset, so it never finds a window open that was not opened for it. Its interrupt is the pin's, so there is
    // no window for messages either.
    let start: NonNull<u8> = address(BRIDGE);
    // SAFETY: these are the registers of this bridge, which nothing else uses while the guard lives but this file, and this file not those
    // of the windows. No device behind the bridge is at work.
    let registers = unsafe { Registers::new(start, 0x9310, Bcm2712) };
    let guard = Windows::shut(Alone(registers), ABOVE)
        .map_err(|_| Failure("the windows were not shut", 0))?;
    for (register, value) in [
        // The way there: 1 MiB, all numbers in units of that.
        (0x400c, THERE),
        (0x4010, 0),
        (0x4070, (0xb800 & 0xfff) << 20 | (0xb800 & 0xfff) << 4),
        (0x4080, 0x1b800 >> 12),
        (0x4084, 0x1b800 >> 12),
    ] {
        write(BRIDGE + register, value);
    }
    // One wire each way, and it is a bridge.
    change(0x04dc, 0x1f0, 1 << 4);
    change(0x1804, 1 << 3, 1 << 3);
    change(0x043c, 0xff_ffff, 0x06_0400);
    change(0x0188, 0xc, 0);
    // The part that drives the wires runs from a clock of 54 MHz.
    for (register, value) in [
        (0x1f, 0x1600),
        (0x16, 0x50b9),
        (0x17, 0xbda1),
        (0x18, 0x0094),
        (0x19, 0x97b4),
        (0x1b, 0x5030),
        (0x1c, 0x5030),
        (0x1e, 0x0007),
    ] {
        write(BRIDGE + 0x1100, register);
        let _ = read(BRIDGE + 0x1100);
        write(BRIDGE + 0x1104, 1 << 31 | value);
        wait(10, "the clock was not set", || {
            read(BRIDGE + 0x1104) >> 31 == 0
        })?;
    }
    pause(200);
    change(0x184c, 0xff, 0x12);
    // The device leaves its reset, and has time to find itself.
    change(0x4064, 1 << 2, 1 << 2);
    pause(100_000);
    wait(1000, "there is no device in the connector", || {
        read(BRIDGE + 0x4068) & 0x30 == 0x30
    })?;
    // Bus 1 is behind the bridge, and so are these addresses.
    write(BRIDGE + 0x18, 0x01_0100);
    write(BRIDGE + 0x20, THERE | THERE >> 16);
    write(BRIDGE + 0x04, 0x6);
    let kind = read(device(0x08)) >> 8;
    ensure(
        kind == 0x01_0802,
        "the device is no NVMe disk",
        kind as usize,
    )?;
    write(device(0x10), THERE);
    write(device(0x14), 0);
    write(device(0x04), 0x6);
    Ok(guard)
}
