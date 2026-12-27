// SPDX-License-Identifier: MIT
//! What a caller does with a network port. None of this names a family of controllers.

use odo_drive_core::Buffer;

/// The number of a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ticket(pub u64);

/// What a caller can want of a port. The addresses are those that the device uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Job {
    /// Put the next frame that comes in into this buffer. It is one whole share of the memory for buffers: it begins at
    /// a multiple of the size of a buffer from the start of that memory, and has that size.
    Receive(Buffer),
    /// Send this frame, of 14 to 1514 bytes and without its checksum. It lies inside of one share.
    Send(Buffer),
}

/// What became of a request that was handed over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Submitted {
    /// It is under way. Its buffer belongs to the device until [`Event::Returned`] names it.
    Accepted(Ticket),
    /// It was not taken, and nothing was done: there is no link, the ring is full, another request has the share, or the
    /// buffer is not as [`Job`] says.
    Refused,
}

/// A frame that was not sent, or a buffer that got no whole frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed;

/// What happened to a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// It is over, and the frame has this many bytes. Each request ends once.
    Finished(Ticket, Result<u64, Failed>),
    /// The device is done with its buffer. After a failure of the whole port this can come later than the end, or never if
    /// the controller does not even stop (duty C9 of `docs/CALLER.md`).
    Returned(Ticket),
}

/// How fast a link is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Speed {
    /// 10 Mbit/s.
    Ten,
    /// 100 Mbit/s.
    Hundred,
    /// 1000 Mbit/s.
    Thousand,
}

/// A link to the other side, over which frames can go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    /// Its speed.
    pub speed: Speed,
    /// Whether both sides can send at the same time.
    pub both_ways: bool,
}
