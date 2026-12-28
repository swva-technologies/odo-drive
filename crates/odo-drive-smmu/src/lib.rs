// SPDX-License-Identifier: MIT
//! What devices reach behind an Arm SMMU of version 3.
//!
//! A device reads and writes memory by itself. A driver only tells it where. One that is hostile goes where it likes, unless something
//! between it and the memory stops it. That is what an SMMU is for. This driver lends a device the memory of its own driver, so that it
//! reaches all of that and not a byte more, and cuts it off again.
//!
//! * [`shut`] makes sure that no device behind the SMMU reaches anything, whatever firmware left there.
//! * [`Driver::new`] lets a proved core judge the SMMU and the memory for its tables.
//! * [`Driver::poll`] goes on with what is under way, whenever [`Driver::wake`] says. The driver uses no interrupt.
//! * [`Driver::submit`] lends memory to a device or cuts a device off, one at a time.
//! * [`Driver::opened`] says whether a device has its memory. Only then may its own driver start it.
//!
//! Each call returns soon: nothing here waits. What the driver does is decided by the core of `OdoDrive.Smmu.Driver.Impl`, which is
//! proved to keep `OdoDrive.Driver.Promise` and `OdoDrive.Smmu.Guard.Promise`: a device reaches what was lent to it and is not back yet, each
//! address leads to itself, and once a device was cut off it reaches nothing.
//!
//! The caller finds the SMMU and knows which stream each device has. What it owes is in `docs/CALLER.md`.

#![no_std]

mod closing;
pub mod cores;
mod driver;
mod jobs;
mod registers;

pub use closing::shut;
pub use cores::{Memory, ROOM};
pub use driver::{rings_alignment, rings_length, Driver, Refusal, Refused, Settings, QUESTIONS};
pub use jobs::{Event, Failed, Job, Submitted, Ticket};
pub use registers::{Smmu, REGISTERS_LENGTH};
