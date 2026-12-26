// SPDX-License-Identifier: MIT
//! The way to the outside on an emulated machine: semihosting.

#![allow(unsafe_code)]

use core::arch::asm;

/// Whether the machine is an emulated one.
pub(super) const EMULATED: bool = true;

/// Prints a byte on the host's terminal.
pub(super) fn print(byte: u8) {
    /// `SYS_WRITEC`: print the byte at the given address.
    const WRITE_BYTE: u64 = 3;
    semihost(WRITE_BYTE, core::ptr::from_ref(&byte).cast());
}

/// The program's command line, which names the machine. It is empty if there is none.
pub(super) fn machine(line: &mut [u8; 256]) -> &str {
    /// `SYS_GET_CMDLINE`, whose argument is a place and its length. The host changes the length to that of
    /// the text.
    const GET: u64 = 0x15;
    let mut argument = [line.as_mut_ptr().expose_provenance() as u64, 256];
    let result: u64;
    // SAFETY: the host writes at most 256 bytes to `line`, and the two words of `argument`. Both are ours.
    unsafe {
        asm!(
            "hlt #0xf000",
            inout("x0") GET => result,
            in("x1") argument.as_mut_ptr(),
            options(nostack),
        );
    }
    let length = if result == 0 { argument[1] as usize } else { 0 };
    let text = line.get(..length).unwrap_or_default();
    core::str::from_utf8(text).unwrap_or_default()
}

/// Ends the run with an exit code.
pub(super) fn stop(code: u64) -> ! {
    /// `SYS_EXIT`, whose argument is a reason and a code.
    const EXIT: u64 = 0x18;
    /// `ADP_Stopped_ApplicationExit`.
    const FINISHED: u64 = 0x2_0026;
    let argument = [FINISHED, code];
    loop {
        semihost(EXIT, argument.as_ptr());
    }
}

/// Makes a semihosting call that only reads its argument.
fn semihost(operation: u64, argument: *const u64) {
    // SAFETY: both callers pass a pointer to live data of the size their
    // operation reads.
    unsafe {
        asm!(
            "hlt #0xf000",
            inout("x0") operation => _,
            in("x1") argument,
            options(nostack, readonly),
        );
    }
}
