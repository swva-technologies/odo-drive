// SPDX-License-Identifier: MIT
//! Disks on controllers that follow NVM Express over PCI Express.
//!
//! [`Driver::new`] lets a proved core judge the controller and the memory. After that the caller
//!
//! * calls [`Driver::poll`] at each interrupt and at the time that [`Driver::wake`] names;
//! * hands over requests with [`Driver::submit`], as many at a time as the queue has room for, and leaves the buffer of each
//!   alone until [`Event::Returned`] names it.
//!
//! Each call returns soon: nothing here waits. What the driver does is decided by the core of
//! `OdoDrive.Nvme.Driver.Impl`, which is proved to keep `OdoDrive.Driver.Promise` and
//! `OdoDrive.Nvme.Disk.Promise`: among other things, no address or length goes to the controller that is not inside
//! the memory of its [`Machine`], and none of its commands is about other blocks than those of a request.
//!
//! The caller finds the controller on its bus, turns it on there, and gives it its interrupt. It uses the disk with the
//! number 1, and all of it.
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

pub use board::{Board, NITRO, PLAIN};
pub use cores::{Memory, ROOM};
pub use disk::{Event, Failed, Format, Job, Submitted, Ticket};
pub use driver::{rings_length, Driver, Refusal, Refused, Settings, QUESTIONS};
pub use registers::{registers_length, Nvme};
