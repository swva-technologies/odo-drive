// SPDX-License-Identifier: MIT
//! The barriers between memory and registers. Only this file and the registers may depend on the processor.

#![allow(unsafe_code)]

/// Every write to memory so far comes before any later write, to memory or to a register, as every
/// device sees it.
#[inline]
pub(crate) fn writes_first() {
    #[cfg(target_arch = "aarch64")]
    // SAFETY: a barrier changes neither memory nor registers. The compiler moves no access of memory
    // across it, because it is not said to leave memory alone.
    unsafe {
        core::arch::asm!("dmb oshst", options(nostack, preserves_flags));
    }
    // Other machines run only the tests, where the device is in the same program.
    #[cfg(not(target_arch = "aarch64"))]
    core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
}

/// Every read so far, of memory or of a register, comes before any later access.
#[inline]
pub(crate) fn reads_first() {
    #[cfg(target_arch = "aarch64")]
    // SAFETY: as in `writes_first`.
    unsafe {
        core::arch::asm!("dmb oshld", options(nostack, preserves_flags));
    }
    #[cfg(not(target_arch = "aarch64"))]
    core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
}
