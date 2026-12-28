// SPDX-License-Identifier: MIT
//! What a caller does with a disk. The addresses are those that the device uses.

use odo_drive_core::Buffer;

/// The number of a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ticket(pub u64);

/// What a caller can want of a disk. Requests that are open at the same time have no order. A request moves at most 1 MiB, or less
/// if the controller says so: see [`Driver::most`](crate::Driver::most).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Job {
    /// Move blocks from the disk to the buffer.
    Read {
        /// The first block.
        first: u64,
        /// How many, 1 to 2048.
        blocks: u64,
        /// Where to. See [`Job::Write`].
        buffer: Buffer,
    },
    /// Move blocks from the buffer to the disk.
    Write {
        /// The first block.
        first: u64,
        /// How many, 1 to 2048.
        blocks: u64,
        /// Where from. It is as long as the blocks, begins at a multiple of 512 bytes, lies in the memory for buffers, and shares
        /// nothing with the buffer of another request that is open or not returned.
        buffer: Buffer,
    },
    /// Store everything so that it outlasts a loss of power. This is about the writes that were finished before the flush was
    /// handed over.
    Flush,
}

/// What became of a request that was handed over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Submitted {
    /// It is under way. Its buffer belongs to the device until [`Event::Returned`] names it.
    Accepted(Ticket),
    /// It was not taken, and nothing was done: the disk is not ready, the queue is full, the blocks are not all on the
    /// disk, or the buffer is not as [`Job::Write`] says.
    Refused,
}

/// A request that failed. The disk may have done all of it, a part or nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed;

/// What happened to a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// It is over, with so many bytes moved. Each request ends once.
    Finished(Ticket, Result<u64, Failed>),
    /// The device is done with its buffer. After a failure of the whole controller this can come later than the end, or
    /// never if it does not even stop (duty C9 of `docs/CALLER.md`).
    Returned(Ticket),
}

/// How a disk keeps its blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Format {
    /// How many bytes a block has. 0 if the disk uses a format that is none of its first sixteen, or one with a size that no
    /// number of 64 bits can say.
    pub block: u64,
    /// How many other bytes the disk keeps with each block.
    pub beside: u64,
}
