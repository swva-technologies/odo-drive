// SPDX-License-Identifier: MIT
//! Random numbers from Broadcom's generator RNG200, which the Raspberry Pi 4 and 5 have, and other chips of Broadcom's.
//!
//! * [`Driver::new`] needs only the registers and memory for the core.
//! * [`Driver::draw`] gives as many random words as are there. The chip does not interrupt, so [`Driver::wake`] says when it is worth to ask again.
//!
//! Each call returns soon: nothing here waits. The chip reaches no memory. What the driver does is decided by the core of `OdoDrive.Rng200.Driver.Impl`,
//! which is proved to keep `OdoDrive.Plain.Promise` and `OdoDrive.Rng200.Source.Promise`: each word of the chip is given out at most once, and only after the chip said
//! that its own tests found nothing and no word was the same as the one before it. If either fails, everything since the last answer is thrown away and the
//! chip is started anew.
//!
//! **These words are the raw output of one chip that nobody outside can look into.** The caller mixes them with other sources, by a hash or a generator that is made for
//! that, before they become a key. What it owes is in `docs/CALLER.md`.

#![no_std]

pub mod cores;
mod driver;
mod registers;

pub use cores::{Memory, ROOM};
pub use driver::{Drawn, Driver, MOST, QUESTIONS};
pub use registers::{Rng200, REGISTERS_LENGTH};
