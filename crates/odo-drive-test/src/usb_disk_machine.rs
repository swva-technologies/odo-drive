// SPDX-License-Identifier: MIT
//! USB disks on the emulated machines of `usb_machine.rs`, which also has the caller's loop.
//!
//! `cargo xtask machines` makes the disks: the first 32 MiB and the last 512 KiB of their first 4 GiB hold their own numbers. This
//! program reads, writes, flushes and reads again. It asks for one disk to be taken out while a request is open, and to be put in again
//! behind a hub, if there is room for one. Then two disks work at the same time. At the end `cargo xtask` compares the disks with what had to
//! come of them.

use core::fmt::Write;

use odo_drive_core::{Buffer, Machine};
use odo_drive_usb::{
    data_length_with_disks, Act, Board, Disk, DiskNews, Event, Failure as Why, Job, Submitted, MOST,
};

use crate::nvme_machine::{fresh, written, Lender};
use crate::sd_machine::now;
use crate::usb_machine::{say, Bytes, Caller};
use crate::vectors::{ensure, Failure};

/// The most devices on any of these machines, when there are disks.
pub(crate) const DEVICES: usize = 16;

/// The memory for them.
#[repr(C, align(65536))]
pub(crate) struct Disks {
    /// The buffers.
    pub(crate) data: [u8; data_length_with_disks(DEVICES)],
    /// Two disks can be used at the same time.
    pub(crate) places: [Disk; 2],
}

impl Default for Disks {
    fn default() -> Self {
        Self {
            data: [0; data_length_with_disks(DEVICES)],
            places: [[0; 80]; 2],
        }
    }
}

/// How many bytes of a disk are used at its start: 4 GiB.
const USED: u64 = 4 << 30;
/// Where this program writes at first, in bytes of the disk, and how many. All are multiples of the largest block.
/// `xtask/src/usb_disks.rs` knows these places too.
const FIRST: [(u64, u64); 4] = [
    (0x5000, 0x1000),
    (0x9000, 0x3000),
    (0x2_1000, MOST),
    (USED - 0x1000, 0x1000),
];
/// Where it writes when the disk is behind a hub.
const BEHIND: [(u64, u64); 2] = [(0x4_0000, 0x1000), (0x10_3000, 0x8000)];
/// Where it writes on the other disk. The last place has a block number of more than 32 bits.
const OTHER: [(u64, u64); 3] = [
    (0x5000, 0x1000),
    (0x2_1000, MOST),
    ((1 << 41) + 0x3000, 0x2000),
];

/// How long anything here may take, in microseconds.
const LONG: u64 = 20_000_000;

/// A disk that can be used.
#[derive(Clone, Copy)]
struct Ready {
    device: u64,
    block: u64,
    blocks: u64,
    buffer: Buffer,
}

impl Ready {
    /// A request for the block that has this byte.
    fn job(self, reads: bool, (at, length): (u64, u64)) -> Job {
        let (first, blocks) = (at / self.block, length / self.block);
        if reads {
            Job::Read { first, blocks }
        } else {
            Job::Write { first, blocks }
        }
    }

    /// So much of its buffer.
    const fn part(self, length: u64) -> Buffer {
        Buffer {
            length,
            ..self.buffer
        }
    }
}

/// What happens on every machine. At the start there is a disk in one of the controller's own ports.
pub(crate) fn script<M: Machine>(
    caller: &mut Caller<'_, M>,
    (lender, bytes): (&Lender, Bytes<'_>),
    board: &Board<'_>,
    out: &mut impl Write,
) -> Result<(), Failure> {
    let disk = appears(caller, USED, out)?;
    for place in FIRST {
        changes(caller, disk, lender, bytes, place)?;
    }
    refuses(caller, disk)?;
    idle(caller, out)?;
    taken_out(caller, disk, out)?;

    let hub = board.devices > 1;
    say(
        out,
        if hub {
            "put the disk in behind a hub"
        } else {
            "put the disk back"
        },
    );
    let again = appears(caller, USED, out)?;
    ensure(
        again.device > disk.device,
        "two disks have the same number",
        0,
    )?;
    // What was written before it was taken out is there.
    for place in FIRST {
        reads(caller, again, lender, bytes, place, true)?;
    }
    for place in BEHIND {
        changes(caller, again, lender, bytes, place)?;
    }
    say(out, "put the other disk in");
    let other = appears(caller, 1 << 41, out)?;
    for place in OTHER {
        changes(caller, other, lender, bytes, place)?;
    }
    together(caller, [again, other], lender)?;
    say(out, "all is well");
    Ok(())
}

/// Waits for a disk that can be used, with at least so many bytes.
fn appears<M: Machine>(
    caller: &mut Caller<'_, M>,
    bytes: u64,
    out: &mut impl Write,
) -> Result<Ready, Failure> {
    let (since, calls) = (now(), caller.calls);
    let event = caller.event(LONG)?.ok_or(Failure("no disk came", 0))?;
    let Act::Disk(DiskNews::Ready {
        block,
        blocks,
        buffer,
    }) = event.act
    else {
        let _ = writeln!(out, "{event:?}");
        return Err(Failure("a disk is not ready", 0));
    };
    let _ = writeln!(
        out,
        "a disk with {blocks} blocks of {block} bytes, after {} calls and {} ms",
        caller.calls - calls,
        (now() - since) / 1000
    );
    ensure(blocks * block >= bytes, "the disk is too small", 0)?;
    ensure(buffer.length == MOST, "another buffer", 0)?;
    Ok(Ready {
        device: event.device,
        block,
        blocks,
        buffer,
    })
}

/// Hands over a request. `false` if it was refused.
fn hand<M: Machine>(caller: &mut Caller<'_, M>, device: u64, job: Job) -> Result<bool, Failure> {
    let submitted = caller.driver.submit(device, job);
    let submitted = submitted.map_err(|_| Failure("a fault while submitting", caller.calls))?;
    Ok(submitted == Submitted::Accepted)
}

/// Hands over a request and waits until it is done.
fn does<M: Machine>(caller: &mut Caller<'_, M>, device: u64, job: Job) -> Result<(), Failure> {
    ensure(
        hand(caller, device, job)?,
        "a request was refused",
        caller.calls,
    )?;
    let done = Event {
        device,
        act: Act::Disk(DiskNews::Done),
    };
    ensure(
        caller.event(LONG)? == Some(done),
        "a request was not done",
        caller.calls,
    )
}

/// Reads blocks and compares them.
fn reads<M: Machine>(
    caller: &mut Caller<'_, M>,
    disk: Ready,
    lender: &Lender,
    bytes: Bytes<'_>,
    (at, length): (u64, u64),
    changed: bool,
) -> Result<(), Failure> {
    lender.fill(disk.buffer, |_| 7);
    bytes.set([0; 2]);
    does(caller, disk.device, disk.job(true, (at, length)))?;
    let refreshed = bytes.get()[1] >= length as usize;
    ensure(refreshed, "a buffer was not refreshed", at as usize)?;
    let part = disk.part(length);
    // Beyond the numbered part the disk was empty.
    let numbered = at < 32 << 20 || (USED - (512 << 10)..USED).contains(&at);
    let right = if changed {
        lender.holds(part, written(at))
    } else if numbered {
        lender.holds(part, fresh(at))
    } else {
        lender.holds(part, |_| 0)
    };
    ensure(right, "other blocks were read", at as usize)?;
    // The rest of the buffer is as it was.
    let rest = Buffer {
        address: part.address + length,
        length: MOST - length,
    };
    ensure(
        lender.holds(rest, |_| 7),
        "more was read than asked",
        at as usize,
    )
}

/// Reads blocks, writes them, flushes, and reads them again.
fn changes<M: Machine>(
    caller: &mut Caller<'_, M>,
    disk: Ready,
    lender: &Lender,
    bytes: Bytes<'_>,
    place: (u64, u64),
) -> Result<(), Failure> {
    reads(caller, disk, lender, bytes, place, false)?;
    lender.fill(disk.part(place.1), written(place.0));
    bytes.set([0; 2]);
    does(caller, disk.device, disk.job(false, place))?;
    let cleaned = bytes.get()[0] >= place.1 as usize;
    ensure(cleaned, "a buffer was not cleaned", place.0 as usize)?;
    does(caller, disk.device, Job::Flush)?;
    reads(caller, disk, lender, bytes, place, true)
}

/// What must be refused, and that the driver goes on after it.
fn refuses<M: Machine>(caller: &mut Caller<'_, M>, disk: Ready) -> Result<(), Failure> {
    let wrong = [
        (disk.blocks, 1),
        (u64::MAX, 1),
        (0, 0),
        (0, MOST / disk.block + 1),
        (0, u64::MAX),
        (disk.blocks - 1, 2),
    ];
    for (i, (first, blocks)) in wrong.into_iter().enumerate() {
        for job in [Job::Read { first, blocks }, Job::Write { first, blocks }] {
            ensure(!hand(caller, disk.device, job)?, "it was not refused", i)?;
        }
    }
    let one = Job::Read {
        first: disk.blocks - 1,
        blocks: 1,
    };
    for device in [0, disk.device + 1] {
        ensure(!hand(caller, device, one)?, "no disk took it", 100)?;
    }
    // There is one buffer. No call lies between the two, in which the first could end.
    ensure(
        hand(caller, disk.device, one)?,
        "a request was refused",
        101,
    )?;
    ensure(!hand(caller, disk.device, one)?, "a second was taken", 101)?;
    let end = caller.event(LONG)?.map(|event| event.act);
    ensure(
        end == Some(Act::Disk(DiskNews::Done)),
        "the last block was not read",
        102,
    )
}

/// A disk that is not used is no reason to call.
fn idle<M: Machine>(caller: &mut Caller<'_, M>, out: &mut impl Write) -> Result<(), Failure> {
    let calls = caller.calls;
    ensure(
        caller.event(2_000_000)?.is_none(),
        "an idle disk has news",
        0,
    )?;
    let idle = caller.calls - calls;
    let _ = writeln!(out, "{idle} calls in 2 seconds in which nothing happened");
    // Those are the ones that `Caller::turn` makes without a reason.
    ensure(idle <= 4, "an idle driver wants to be called", idle)
}

/// The disk goes while it reads. The request ends, once, and nothing is taken for it any more.
fn taken_out<M: Machine>(
    caller: &mut Caller<'_, M>,
    disk: Ready,
    out: &mut impl Write,
) -> Result<(), Failure> {
    let job = disk.job(true, (0x100_0000, MOST));
    say(out, "take the disk out");
    let (since, mut done) = (now(), 0);
    loop {
        ensure(now() - since < LONG, "the disk is still there", done)?;
        ensure(
            hand(caller, disk.device, job)?,
            "a request was refused",
            done,
        )?;
        let end = caller.event(LONG)?.ok_or(Failure("no end", done))?;
        ensure(end.device == disk.device, "another disk", done)?;
        match end.act {
            Act::Disk(DiskNews::Done) => done += 1,
            Act::Disk(DiskNews::Failed(Why::Lost)) => break,
            // It went between two requests.
            _ => return Err(Failure("another end", done)),
        }
    }
    let _ = writeln!(out, "it was gone after {done} more requests");
    let gone = Event {
        device: disk.device,
        act: Act::Disk(DiskNews::NotReady),
    };
    ensure(caller.event(LONG)? == Some(gone), "it is not gone", 0)?;
    ensure(
        !hand(caller, disk.device, job)?,
        "a disk that is gone took a request",
        0,
    )?;
    ensure(caller.event(500_000)?.is_none(), "news of nobody", 0)
}

/// Both disks work at the same time.
fn together<M: Machine>(
    caller: &mut Caller<'_, M>,
    disks: [Ready; 2],
    lender: &Lender,
) -> Result<(), Failure> {
    const LENGTH: u64 = 0x8000;
    let place = |disk: usize, round: u64| 0x100_0000 + 0x10_0000 * disk as u64 + LENGTH * round;
    for round in 0..20 {
        for (i, disk) in disks.into_iter().enumerate() {
            lender.fill(disk.buffer, |_| 0);
            let job = disk.job(true, (place(i, round), LENGTH));
            ensure(hand(caller, disk.device, job)?, "a request was refused", i)?;
        }
        let ends = [caller.event(LONG)?, caller.event(LONG)?];
        for (i, disk) in disks.into_iter().enumerate() {
            let done = Event {
                device: disk.device,
                act: Act::Disk(DiskNews::Done),
            };
            ensure(ends.contains(&Some(done)), "a request was not done", i)?;
            ensure(
                lender.holds(disk.part(LENGTH), fresh(place(i, round))),
                "other blocks were read at the same time",
                i,
            )?;
        }
    }
    Ok(())
}
