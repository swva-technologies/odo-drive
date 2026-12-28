// SPDX-License-Identifier: MIT
//! SD cards on controllers that follow the SDHCI standard, version 3.00 or later, with ADMA2 descriptors.
//!
//! [`Driver::new`] lets a proved core judge the controller and the memory. After that the caller
//!
//! * calls [`Driver::poll`] at each interrupt and at the time that [`Driver::wake`] names;
//! * hands over one request at a time with [`Driver::submit`], and leaves its buffers alone until
//!   [`Heard::returned`] names it;
//! * after each call gives the slot what [`Driver::supply`] says, if it can: then a card may run with signals at
//!   1.8 volts, at up to 208 MHz. See [`Slot`].
//!
//! Each call returns soon. While a card starts, a call pauses for 10 microseconds after each of its few writes,
//! and apart from that nothing here waits. What the driver does is decided by the core of
//! `OdoDrive.Sdhci.Driver.Impl`, which is proved to keep `OdoDrive.Driver.Promise` and
//! `OdoDrive.Sdhci.Card.Promise`: among other things, no address or length goes to the controller that
//! is not inside the memory of its [`Machine`], and every request that was taken ends in time.
//!
//! What the caller owes is in `docs/CALLER.md`.
//!
//! [`Machine`]: odo_drive_core::Machine

#![no_std]

mod board;
pub mod cores;
mod driver;
mod registers;

pub use board::{bcm2711, bcm2712, Board, PLAIN};
pub use cores::{Memory, ROOM};
pub use driver::{
    Card, Driver, Failed, Heard, Job, Refusal, Refused, Slot, Submitted, Supply, Ticket,
    MOST_BUFFERS,
};
pub use registers::{Sdhci, LENGTH};
