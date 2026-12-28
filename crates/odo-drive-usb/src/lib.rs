// SPDX-License-Identifier: MIT
//! Keyboards, mice and disks, also behind hubs, on controllers that follow the xHCI standard.
//!
//! [`registers`] finds the parts of a controller's registers. [`Driver::new`] lets a proved core judge the
//! controller and the memory. After that the caller calls [`Driver::poll`] at each interrupt and at the time
//! that [`Driver::wake`] names, and gets the acts of whoever sits at the keyboards and mice.
//! If it gave a place for disks, it hears of them, too, and hands over requests with [`Driver::submit`].
//!
//! Each call returns soon: nothing here waits. Three proved cores decide:
//!
//! * `OdoDrive.Xhci.Driver.Impl` drives the controller. It is proved to keep `OdoDrive.Driver.Promise` and
//!   `OdoDrive.Xhci.Host.Promise`: among other things, no address or length goes to the controller that is not
//!   inside the memory of its [`Machine`].
//! * `OdoDrive.Usb.Devices.Impl` knows the devices. It gives work to the first and never tells the controller
//!   anything itself, so no fault in it could break that promise.
//! * `OdoDrive.Usb.Disk.Impl` talks to one disk, and gives work to the first in the same way. It is proved to keep
//!   `OdoDrive.Usb.Store.Promise`: among other things, a request is done only if the disk said so and all of its data moved.
//!
//! What the caller owes is in `docs/CALLER.md`.
//!
//! [`Machine`]: odo_drive_core::Machine

#![no_std]

mod board;
pub mod cores;
mod disk;
mod driver;
mod registers;

pub use board::{dwc3, Board, Chip};
pub use cores::{Disk, Memory};
pub use disk::{DiskNews, Failure, Job, Submitted, MOST};
pub use driver::{
    data_length, data_length_with_disks, rings_length, Act, Button, Driver, Event, Limits, Refusal,
    Refused, CALLS,
};
pub use registers::{registers, Xhci};
