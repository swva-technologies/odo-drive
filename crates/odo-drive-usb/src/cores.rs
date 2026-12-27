// SPDX-License-Identifier: MIT
//! The faces of the proved cores in `OdoDrive.Xhci` and `OdoDrive.Usb`.
//!
//! What the words mean is in the tables of `OdoDrive.Xhci.Driver.Spec` and `OdoDrive.Usb.Devices.Spec`. Each core
//! answers what its specification says on any content of its memory.

#![allow(unsafe_code)]

/// The linked cores, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// The words of the controller's driver: `OdoDrive.Xhci.room` of them.
pub type Controller = [u64; 880];
/// The words for the devices.
pub type Devices = [u64; 1056];

/// The memory of one driver. No device may reach it. What it holds before the start does not matter.
#[derive(Clone, Debug)]
pub struct Memory {
    /// For the controller.
    pub controller: Controller,
    /// For the devices.
    pub devices: Devices,
}

impl Memory {
    /// Empty memory.
    pub const EMPTY: Self = Self {
        controller: [0; 880],
        devices: [0; 1056],
    };
}

/// Judges a controller and its memory, and leaves its driver as it is at the start.
#[inline]
pub fn judge(memory: &mut Controller) {
    // SAFETY: the pointer is that of an array of the size that the core is proved for, and it is ours alone.
    // The core cannot leave it, whatever it holds, because each access takes a proof. It keeps no pointer.
    unsafe { linked::odo_drive_xhci_judge(memory.as_mut_ptr()) };
}

/// Lets the driver of the controller take the step that its memory asks for.
#[inline]
pub fn step(memory: &mut Controller) {
    // SAFETY: as in `judge`.
    unsafe { linked::odo_drive_xhci_step(memory.as_mut_ptr()) };
}

/// The same for the devices.
#[inline]
pub fn devices(memory: &mut Devices) {
    // SAFETY: as in `judge`.
    unsafe { linked::odo_drive_usb_step(memory.as_mut_ptr()) };
}
