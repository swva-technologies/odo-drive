// SPDX-License-Identifier: MIT
//! What a caller does with an SMMU. The addresses are those of the main memory. A device uses the same.

use odo_drive_core::Buffer;

/// The number of a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ticket(pub u64);

/// What a caller can want of an SMMU. One thing goes on at a time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Job {
    /// Let a device reach these two ranges, for reading and writing, until it is cut off. The request ends then, and the memory comes back.
    Lend {
        /// The number that the SMMU knows the device by. It has nothing yet.
        stream: u32,
        /// The memory for rings of the device's own driver. It is whole pages of 4096 bytes, lies in the memory for devices, and shares
        /// nothing with what is lent already.
        rings: Buffer,
        /// Its memory for buffers. The same holds.
        buffers: Buffer,
    },
    /// Cut a device off.
    Cut {
        /// Its number.
        stream: u32,
    },
}

/// What became of a request that was handed over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Submitted {
    /// It is under way. What it lends belongs to the device until [`Event::Returned`] names it.
    Accepted(Ticket),
    /// It was not taken, and nothing was done: something else is under way, there is no place for one more device, the ranges are not as
    /// [`Job::Lend`] says, or a device to be cut off has nothing.
    Refused,
}

/// The SMMU did not answer in time, and was told to stop. No device can count on its memory any more, and none comes back yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed;

/// What happened to a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// It is over. Each request ends once: one that lends memory when its device was cut off, or with everything else in a failure.
    Finished(Ticket, Result<(), Failed>),
    /// The device reaches nothing of its memory any more. After a failure this comes later than the end: when the SMMU has
    /// stopped, and has shown that nothing is on its way any more. If it never does, it never comes (duty C9 of `docs/CALLER.md`).
    Returned(Ticket),
}
