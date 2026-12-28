// SPDX-License-Identifier: MIT
//! What a caller and a USB disk have to say to each other.

use odo_drive_core::Buffer;

use crate::cores::Disk;

/// Words of the disks' core, by the table in `OdoDrive.Usb.Disk.Spec`.
pub(crate) mod word {
    use core::ops::Range;

    pub(crate) const ID: usize = 1;
    pub(crate) const SLOT: usize = 2;
    pub(crate) const SIZE: usize = 12;
    pub(crate) const BLOCKS: usize = 13;
    pub(crate) const LIMIT: usize = 22;
    pub(crate) const DATA: usize = 23;
    pub(crate) const NEWS: usize = 24;
    pub(crate) const DETAIL: usize = 25;
    pub(crate) const AGAIN: usize = 26;
    pub(crate) const VERDICT: usize = 27;
    pub(crate) const TAKEN: usize = 28;
    pub(crate) const WAKE: usize = 29;
    pub(crate) const ORDERED: usize = 30;
    pub(crate) const WRAPPED: usize = 31;
    /// A command, which goes into a buffer.
    pub(crate) const COMMAND: Range<usize> = 32..36;
    pub(crate) const CALL: Range<usize> = 40..45;
    /// What the disk sent, if that is short.
    pub(crate) const SENT: Range<usize> = 48..56;
    pub(crate) const ORDER: Range<usize> = 64..77;
    /// Of an order: the slot, the endpoint, where its buffer is and how long.
    pub(crate) const LANE: usize = 66;
    pub(crate) const PLACE: usize = 68;
    pub(crate) const LENGTH: usize = 69;
}

/// The longest transfer whose bytes the core has to see. Longer ones are the caller's.
pub(crate) const SHORT: u64 = 256;

/// How many bytes one request can move at most, whatever the disk.
pub const MOST: u64 = 65536;

/// What a caller can want of a USB disk. One request can be open at each disk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Job {
    /// Move blocks from the disk to its buffer.
    Read {
        /// The first block.
        first: u64,
        /// How many: at least 1, and at most 64 KiB of them.
        blocks: u64,
    },
    /// Move blocks from its buffer to the disk.
    Write {
        /// The first block.
        first: u64,
        /// How many. See [`Job::Read`].
        blocks: u64,
    },
    /// Store everything that was written so that it outlasts a loss of power.
    Flush,
}

impl Job {
    /// As the core's call has it.
    pub(crate) const fn words(self) -> [u64; 5] {
        match self {
            Self::Read { first, blocks } => [4, 1, first, blocks, 0],
            Self::Write { first, blocks } => [4, 2, first, blocks, 0],
            Self::Flush => [4, 3, 0, 0, 0],
        }
    }
}

/// What became of a request that was handed over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Submitted {
    /// It was taken. The disk's buffer belongs to the device until [`DiskNews::Done`] or [`DiskNews::Failed`]. The caller owes
    /// a call of [`Driver::poll`](crate::Driver::poll) at once: nothing goes to the disk before.
    Accepted,
    /// It was not taken, and nothing was done: there is no such disk, it is not ready, it has a request open, or the blocks are
    /// not all on it or too many.
    Refused,
}

/// Why a request failed. The disk may have done all of it, a part or nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The disk says that it could not do it. These are its words, as the SCSI standards list them.
    Said {
        /// What kind of failure it is: the sense key.
        key: u8,
        /// What exactly: the additional sense code.
        code: u8,
        /// More on that: its qualifier.
        qualifier: u8,
    },
    /// The disk said that all is well, but not all of the data moved.
    Short,
    /// The disk is gone, or was given up because it broke the rules or took too long.
    Lost,
}

/// What there is to say of a disk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiskNews {
    /// It can be used. This comes again when its medium was changed.
    Ready {
        /// How many bytes a block has: 512, 1024, 2048 or 4096.
        block: u64,
        /// How many blocks there are. The disk says so, and it may lie.
        blocks: u64,
        /// The buffer for all of its requests, by the device's addresses. A request uses it from the start on. The caller may use it
        /// when no request is open.
        buffer: Buffer,
    },
    /// The request is done.
    Done,
    /// The request failed.
    Failed(Failure),
    /// It cannot be used any more: it is gone or was given up, or its medium may be another one. No request is open. If it can be used again,
    /// that is said with [`DiskNews::Ready`].
    NotReady,
}

/// What the core says to the caller, if it says something: `OdoDrive.Usb.Disk.At.news`.
pub(crate) fn news(disk: &Disk) -> Option<DiskNews> {
    match disk[word::NEWS] {
        1 => Some(DiskNews::Ready {
            block: disk[word::SIZE],
            blocks: disk[word::BLOCKS],
            buffer: Buffer {
                address: disk[word::DATA] + MOST * disk[word::SLOT],
                length: MOST,
            },
        }),
        2 => Some(DiskNews::Done),
        3 => Some(DiskNews::Failed(why(disk[word::DETAIL]))),
        4 => Some(DiskNews::NotReady),
        _ => None,
    }
}

/// `OdoDrive.Usb.Disk.At.detail`.
fn why(detail: u64) -> Failure {
    let [key, code, qualifier, _, more, ..] = detail.to_le_bytes();
    match more {
        0 => Failure::Said {
            key,
            code,
            qualifier,
        },
        2 => Failure::Short,
        _ => Failure::Lost,
    }
}
