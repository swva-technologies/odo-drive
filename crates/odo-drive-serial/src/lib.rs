// SPDX-License-Identifier: MIT
//! Serial ports of the kind PL011, as Arm designed it. Almost every 64-bit Arm board has one, for its console.
//!
//! * [`Driver::new`] lets a proved core judge the port, its clock and the speed that is wanted.
//! * [`Driver::poll`] does all the work: it takes in the characters that came and sends as many bytes as the port has room for. The caller calls it when the
//!   port interrupts and when [`Driver::wake`] says.
//!
//! Each call returns soon: nothing here waits. The port reaches no memory, and the driver never lets it ask a DMA controller for anything. What the driver does is
//! decided by the core of `OdoDrive.Pl011.Driver.Impl`, which is proved to keep `OdoDrive.Plain.Promise` and `OdoDrive.Pl011.Line.Promise`: no byte is
//! written to a full queue, the bytes that it says are sent are those that it sent, each character that came is told once with what the port says of it, and a port that
//! never stops talking ends no call late.
//!
//! What the caller owes is in `docs/CALLER.md`.

#![no_std]

pub mod cores;
mod driver;
mod registers;

pub use cores::{Memory, ROOM};
pub use driver::{Driver, Heard, Quality, Refusal, Refused, Wishes, CHUNK, QUESTIONS};
pub use registers::{Pl011, REGISTERS_LENGTH};
