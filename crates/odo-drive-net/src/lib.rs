// SPDX-License-Identifier: MIT
//! Ethernet on controllers of the Cadence GEM family.
//!
//! [`Driver::new`] lets a proved core judge the controller and the memory. After that the caller
//!
//! * calls [`Driver::poll`] at each interrupt and at the time that [`Driver::wake`] names;
//! * hands over buffers with [`Driver::submit`], to be filled or to be sent, and leaves each alone until
//!   [`Event::Returned`] names it.
//!
//! Each call returns soon: nothing here waits. What the driver does is decided by the core of
//! `OdoDrive.Gem.Driver.Impl`, which is proved to keep `OdoDrive.Driver.Promise` and
//! `OdoDrive.Gem.Port.Promise`: among other things, no address or length goes to the controller that is not inside
//! the memory of its [`Machine`], and no frame is reported that is longer than its buffer.
//!
//! Only [`Gem`], [`Board`] and the numbers of [`Settings`] know the family. What the caller does with a port
//! ([`Job`], [`Event`], [`Link`]) says nothing of it.
//!
//! What the caller owes is in `docs/CALLER.md`.
//!
//! [`Machine`]: odo_drive_core::Machine

#![no_std]

mod board;
pub mod cores;
mod driver;
mod port;
mod registers;

pub use board::{rp1, Board, Fix, MOST_FIXES};
pub use cores::{Memory, ROOM};
pub use driver::{rings_length, Driver, Refusal, Refused, Settings, QUESTIONS};
pub use port::{Event, Failed, Job, Link, Speed, Submitted, Ticket};
pub use registers::{Gem, LENGTH};
