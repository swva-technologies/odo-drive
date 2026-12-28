// SPDX-License-Identifier: MIT
//! What every driver of odo-drive shares.
//!
//! A driver's core, written and proved in Lean, answers each call with a list of actions: register
//! writes, descriptors to store, and things to read. [`carry_out`] does what the list says, in
//! order, and adds nothing. So every address that a device is given comes out of a proved core.
//!
//! * [`next_action`] is the face of the proved core that reads a list back.
//! * [`Machine`] is what an action needs of a machine, in the smallest steps.
//! * [`Device`] is the real one: the registers of one controller, those of its board part, which are of
//!   another type, and the memory that the driver shares with the device.
//! * [`Alone`] is a device that shares no memory with the processor, such as a bridge.
//! * [`Cache`] is the one place that knows whether the device sees what the processor wrote.
//!
//! Nothing here waits, allocates or keeps a state of its own.

#![no_std]

#[cfg(target_endian = "big")]
compile_error!("odo-drive is for little-endian machines only");

mod actions;
mod barriers;
mod carry;
mod device;
mod machine;
mod registers;
mod shared;

pub use actions::{next_action, Action, Buffer, Malformed, Words};
pub use carry::{carry_out, Answer, Loaded, MOST_LOADED};
pub use device::{Alone, Device};
pub use machine::{Fault, Lines, Machine};
pub use registers::{BoardRegisters, Layout, NoRegisters, Place, Registers, Width};
pub use shared::{Cache, Region, Same};
