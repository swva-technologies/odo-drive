// SPDX-License-Identifier: MIT
//! The whole NVMe driver on emulated machines, with a disk behind it.
//!
//! The same program runs on all of them. It gets the name of the machine from its command line, and only [`run`]
//! depends on it: the rest is what any caller does. Like a caller, it calls the driver only when
//! the controller raises its interrupt or when the time comes that the driver named.
//!
//! `cargo xtask machines` makes the disk: the first 32 MiB and the last 512 KiB of its first 4 GiB hold their own numbers. This
//! program reads, writes, flushes and reads again. At the end `cargo xtask` compares the whole disk with what had to come
//! of it.

#![allow(unsafe_code)]

use core::cell::Cell;
use core::fmt::Write;
use core::ptr::NonNull;

use odo_drive_core::{BoardRegisters, Buffer, Device, Machine, Region, Registers};
use odo_drive_nvme::{
    rings_length, Driver, Event, Failed, Job, Nvme, Settings, Submitted, Ticket, PLAIN, ROOM,
};

use crate::sd_machine::{address, now, pending, Counting};
use crate::vectors::{ensure, Failure};
use crate::{pcie1, smmu_machine};

/// How long a request may take, in microseconds.
const LIMIT: u64 = 2_000_000;
/// Memory for buffers: 384 pages, so that the lists of pages take two.
const BUFFERS: usize = 384 * PAGE;
const PAGE: usize = 4096;
/// How many bytes of the disk are used: 4 GiB, which is all of an emulated one.
const USED: u64 = 4 << 30;
/// How many entries the queue has, and how many requests can be open.
const DEPTH: u64 = 32;
const OPEN: usize = DEPTH as usize - 1;

/// Memory for rings, which one window can have.
#[repr(C, align(0x8000))]
struct Rings([u8; rings_length(BUFFERS)]);
/// Memory for buffers, which two can have: one of 1 MiB and one of 512 KiB.
#[repr(C, align(0x8_0000))]
struct Data([u8; BUFFERS]);

/// The parts of a machine that a caller has to know.
pub(crate) struct Place<'a> {
    /// The registers of the controller.
    pub(crate) registers: usize,
    /// The register of the interrupt controller that shows whether this interrupt is raised, and its bit.
    pub(crate) pending: (usize, u32),
    /// How far the device's addresses of the main memory are above ours, and how many bits they have.
    pub(crate) above: u64,
    pub(crate) bits: u64,
    /// What says which memory the disk reaches, if there is something above it that can.
    pub(crate) guard: Option<Guard<'a>>,
}

/// What stands between a disk and the memory.
pub(crate) enum Guard<'a> {
    /// The windows of the bridge above it.
    Windows(pcie1::Guard),
    /// An SMMU.
    Smmu(smmu_machine::Guard<'a>),
}

/// What a disk is given instead of its buffers.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Instead {
    /// Its rings, and nothing for the buffers.
    Rings,
    /// The same, and the buffers belong to another device.
    Another,
    /// Nothing at all.
    Nothing,
}

impl Guard<'_> {
    /// Lets the disk reach these two ranges and nothing else.
    fn open(&mut self, rings: Buffer, buffers: Buffer) -> Result<(), Failure> {
        match self {
            Self::Windows(windows) => windows
                .open(rings, buffers)
                .map_err(|_| Failure("the windows were refused", 0)),
            Self::Smmu(smmu) => smmu.open(rings, buffers),
        }
    }

    /// Lets it reach nothing.
    fn close(&mut self) -> Result<(), Failure> {
        match self {
            Self::Windows(windows) => windows
                .close()
                .map_err(|_| Failure("the bridge is gone", 0)),
            Self::Smmu(smmu) => smmu.close(),
        }
    }

    /// Gives it something else. `false` if this guard knows no other device.
    fn open_instead(
        &mut self,
        what: Instead,
        rings: Buffer,
        buffers: Buffer,
    ) -> Result<bool, Failure> {
        match (self, what) {
            (guard, Instead::Nothing) => guard.close()?,
            (Self::Windows(_), Instead::Another) => return Ok(false),
            (guard @ Self::Windows(_), Instead::Rings) => guard.open(
                rings,
                Buffer {
                    length: 0,
                    ..buffers
                },
            )?,
            (Self::Smmu(smmu), Instead::Rings) => smmu.open_rings(rings, buffers, false)?,
            (Self::Smmu(smmu), Instead::Another) => smmu.open_rings(rings, buffers, true)?,
        }
        Ok(true)
    }
}

/// Runs everything on the machine with this name. `false` if it has no controller that is known here.
pub(crate) fn run(name: &str, out: &mut impl Write) -> Result<bool, Failure> {
    let mut place = if name.contains("nvme-virt") {
        crate::usb_machine::plug_in();
        Place {
            registers: crate::usb_machine::WINDOW,
            pending: pending(0x0800_0000, 3 + 1),
            above: 0,
            bits: 64,
            guard: None,
        }
    } else if name.contains("nvme-pi5") {
        let guard = Some(Guard::Windows(pcie1::turn_on()?));
        Place {
            registers: pcie1::WINDOW,
            pending: pending(0x10_7fff_9000, 219),
            above: pcie1::ABOVE,
            bits: 40,
            guard,
        }
    } else {
        return Ok(false);
    };
    on(&mut place, out)?;
    Ok(true)
}

/// Everything on one machine.
pub(crate) fn on(place: &mut Place<'_>, out: &mut impl Write) -> Result<(), Failure> {
    let mut rings = Rings([0; rings_length(BUFFERS)]);
    let mut data = Data([0; BUFFERS]);
    let mut memory = [0; ROOM];
    let (rings_at, data_at) = (
        NonNull::from(&mut rings.0).cast::<u8>(),
        NonNull::from(&mut data.0).cast::<u8>(),
    );
    let bytes = Cell::new([0; 2]);
    let lender = Lender {
        start: data_at,
        above: place.above,
    };
    // A caller that does not know the size of a block hears it.
    let mut block = 512;
    for _ in 0..2 {
        // SAFETY: the registers are those of an NVMe controller, which is quiet after the machine's start, or was told to
        // stop by the driver before, and the next one waits until it has. Both parts of the memory live as long as the
        // device, are used by nothing else in that time but by `Lender`, and the device finds them so far above the
        // addresses that they have here.
        let machine = unsafe {
            let region = |start: NonNull<u8>, length| {
                Region::new(start, start.addr().get() as u64 + place.above, length)
                    .ok_or(Failure("no region", 0))
            };
            Device {
                registers: Registers::new(address(place.registers), 0x4000, Nvme),
                board: BoardRegisters::none(),
                descriptors: region(rings_at, rings_length(BUFFERS))?,
                rings: Counting(&bytes),
                buffers: &[region(data_at, BUFFERS)?],
                data: Counting(&bytes),
            }
        };
        let whole = (machine.descriptors.buffer(), machine.buffers[0].buffer());
        if let Some(guard) = &mut place.guard {
            guard.open(whole.0, whole.1)?;
        }
        let settings = Settings {
            block,
            depth: DEPTH,
            limit: LIMIT,
        };
        let driver = Driver::new(&mut memory, machine, &PLAIN, place.bits, settings);
        let driver = driver.map_err(|why| {
            let _ = writeln!(out, "{why:?}");
            Failure("the controller was refused", 0)
        })?;
        let mut caller = Caller {
            driver,
            pending: place.pending,
            open: [None; OPEN],
            calls: 0,
            ahead: 0,
        };
        let since = now();
        while caller.driver.blocks().is_none() && caller.driver.unfit().is_none() {
            ensure(now() - since < 60_000_000, "the disk is not ready", 0)?;
            caller.turn()?;
        }
        if let Some(format) = caller.driver.unfit() {
            let _ = writeln!(out, "{format:?}");
            ensure(
                format.beside == 0 && format.block != block,
                "no such disk",
                0,
            )?;
            block = format.block;
            continue;
        }
        let blocks = caller.driver.blocks().unwrap_or(0);
        let most = caller.driver.most().unwrap_or(0);
        let _ = writeln!(
            out,
            "a disk with {blocks} blocks of {block} bytes, {most} bytes at once, after {} calls",
            caller.calls
        );
        ensure(
            blocks >= USED / block,
            "the disk is too small",
            blocks as usize,
        )?;
        let disk = Disk { block, blocks };
        requests(&mut caller, &lender, disk, &bytes)?;
        together(&mut caller, &lender, disk)?;
        refuses(&mut caller, &lender, disk)?;
        idle(&mut caller, out)?;
        stopped(&mut caller, &lender, disk, out)?;
        if let Some(guard) = &mut place.guard {
            kept_out(&mut caller, &lender, disk, guard, whole, out)?;
            // A caller that is done with a disk cuts it off.
            guard.close()?;
        }
        let _ = writeln!(out, "all is well");
        return Ok(());
    }
    Err(Failure("the disk says another size each time", 0))
}

/// A disk.
#[derive(Clone, Copy)]
struct Disk {
    /// How many bytes a block has, and how many there are.
    block: u64,
    blocks: u64,
}

impl Disk {
    /// A request for the block that has this byte, for as many as fill the buffer.
    fn job(self, reads: bool, at: u64, buffer: Buffer) -> Job {
        let (first, blocks) = (at / self.block, buffer.length / self.block);
        if reads {
            Job::Read {
                first,
                blocks,
                buffer,
            }
        } else {
            Job::Write {
                first,
                blocks,
                buffer,
            }
        }
    }
}

/// Where this program writes, in bytes of the disk, and how many. All are multiples of the largest block.
/// `xtask/src/disks.rs` knows them too.
const WRITTEN: [(u64, u64); 5] = [
    (0x5000, 0x1000),
    (0x9000, 0x3000),
    (0x2_1000, 0x1_0000),
    (0x10_3000, 0x2_0000),
    (USED - 0x1000, 0x1000),
];
/// The same for what it writes at one time: 15 pages, with a page between each and the next.
const TOGETHER: (u64, u64) = (0x20_0000, 15);

/// What the disk holds at the start: each word its own number.
pub(crate) fn fresh(at: u64) -> impl Fn(usize) -> u64 {
    move |i| at / 8 + i as u64
}

/// What this program writes.
pub(crate) fn written(at: u64) -> impl Fn(usize) -> u64 {
    move |i| !(at / 8 + i as u64)
}

/// Reads, writes, flushes and reads again, one request at a time.
fn requests<M: Machine>(
    caller: &mut Caller<'_, M>,
    lender: &Lender,
    disk: Disk,
    bytes: &Cell<[usize; 2]>,
) -> Result<(), Failure> {
    // Places in the memory for buffers: with a page, beside one, and where a list of pages ends.
    for (i, (at, length)) in WRITTEN.into_iter().enumerate() {
        for offset in [0, 0x200, 254 * PAGE + 0xe00] {
            let buffer = lender.buffer(offset, length as usize);
            lender.fill(buffer, |_| 0);
            bytes.set([0; 2]);
            let read = caller.does(disk.job(true, at, buffer))?;
            ensure(read == Some(length), "nothing was read", i)?;
            // The buffer once each way, and the command. The answers were looked at, too.
            let [cleaned, refreshed] = bytes.get();
            let right = cleaned >= length as usize && refreshed >= length as usize;
            ensure(right, "a buffer was not cleaned or refreshed", i)?;
            ensure(
                lender.holds(buffer, fresh(at)),
                "other blocks were read",
                offset,
            )?;
        }
        let from = lender.buffer(0x600, length as usize);
        lender.fill(from, written(at));
        let wrote = caller.does(disk.job(false, at, from))?;
        ensure(wrote == Some(length), "nothing was written", i)?;
        ensure(
            caller.does(Job::Flush)? == Some(0),
            "nothing was flushed",
            i,
        )?;
        let back = lender.buffer(0x8_0000, length as usize);
        lender.fill(back, |_| 0);
        let read = caller.does(disk.job(true, at, back))?;
        ensure(read == Some(length), "nothing was read back", i)?;
        ensure(
            lender.holds(back, written(at)),
            "other blocks were read back",
            i,
        )?;
    }
    // The most that one request can move, from a place where nothing was written.
    let most = caller.driver.most().unwrap_or(0);
    let at = 0x100_0000;
    for offset in [0, 0x200, 17 * PAGE + 0x800] {
        let buffer = lender.buffer(offset, most as usize);
        lender.fill(buffer, |_| 0);
        let read = caller.does(disk.job(true, at, buffer))?;
        ensure(read == Some(most), "nothing was read", offset)?;
        ensure(
            lender.holds(buffer, fresh(at)),
            "other blocks were read",
            offset,
        )?;
    }
    Ok(())
}

/// Many requests at a time, until the queue is full, several times around.
fn together<M: Machine>(
    caller: &mut Caller<'_, M>,
    lender: &Lender,
    disk: Disk,
) -> Result<(), Failure> {
    let (start, count) = TOGETHER;
    let place = |i: u64| start + 2 * PAGE as u64 * i;
    let buffer = |i: u64| lender.buffer(3 * PAGE * i as usize + 0x200, PAGE);
    for i in 0..count {
        lender.fill(buffer(i), written(place(i)));
        let taken = caller.hand(disk.job(false, place(i), buffer(i)))?;
        ensure(taken.is_some(), "a request was refused", i as usize)?;
    }
    caller.all()?;
    ensure(
        caller.does(Job::Flush)? == Some(0),
        "nothing was flushed",
        0,
    )?;
    for round in 0..10 {
        for i in 0..OPEN as u64 {
            lender.fill(buffer(i), |_| 0);
            let taken = caller.hand(disk.job(true, place(i), buffer(i)))?;
            ensure(taken.is_some(), "a request was refused", i as usize)?;
        }
        // Now the queue is full, unless some of them are over.
        caller.hand(Job::Flush)?;
        caller.all()?;
        for i in 0..OPEN as u64 {
            let right = if i < count {
                lender.holds(buffer(i), written(place(i)))
            } else {
                lender.holds(buffer(i), fresh(place(i)))
            };
            ensure(right, "other blocks were read at one time", round)?;
        }
    }
    Ok(())
}

/// What must be refused, and that the driver goes on after it.
fn refuses<M: Machine>(
    caller: &mut Caller<'_, M>,
    lender: &Lender,
    disk: Disk,
) -> Result<(), Failure> {
    let one = lender.buffer(0, disk.block as usize);
    let outside = Buffer {
        address: 0x1000,
        length: disk.block,
    };
    let beside = Buffer {
        address: one.address + 4,
        length: disk.block,
    };
    let wrong = [
        (disk.blocks, 1, one),
        (u64::MAX, 1, one),
        (0, 0, lender.buffer(0, 0)),
        (0, 2, one),
        (0, 1, outside),
        (0, 1, beside),
        (
            disk.blocks - 1,
            2,
            lender.buffer(0, 2 * disk.block as usize),
        ),
    ];
    for (i, (first, blocks, buffer)) in wrong.into_iter().enumerate() {
        for job in [
            Job::Read {
                first,
                blocks,
                buffer,
            },
            Job::Write {
                first,
                blocks,
                buffer,
            },
        ] {
            ensure(caller.hand(job)?.is_none(), "it was not refused", i)?;
        }
    }
    // Two requests cannot have one buffer. No call lies between them, in which the first could end.
    let job = disk.job(true, 0, one);
    ensure(caller.hand(job)?.is_some(), "a request was refused", 100)?;
    let second = caller.submit(job)?;
    ensure(second.is_none(), "one buffer was given twice", 100)?;
    caller.all()?;
    let last = Job::Read {
        first: disk.blocks - 1,
        blocks: 1,
        buffer: one,
    };
    ensure(
        caller.does(last)? == Some(disk.block),
        "the last block was refused",
        0,
    )
}

/// A driver without requests wants to be called about once a second.
fn idle<M: Machine>(caller: &mut Caller<'_, M>, out: &mut impl Write) -> Result<(), Failure> {
    let (since, calls) = (now(), caller.calls);
    while now() - since < 2_000_000 {
        caller.turn()?;
    }
    let idle = caller.calls - calls;
    let _ = writeln!(out, "{idle} calls in 2 seconds in which nothing happened");
    ensure(idle <= 4, "an idle driver wants to be called", idle)
}

/// The controller is stopped while blocks are on their way, as if they took too long. When the buffers are given back, and
/// long after that, nothing may change them: assumption A3 of `docs/THREAT_MODEL.md`. Only a real board can
/// show a late write.
fn stopped<M: Machine>(
    caller: &mut Caller<'_, M>,
    lender: &Lender,
    disk: Disk,
    out: &mut impl Write,
) -> Result<(), Failure> {
    /// How many times, and for how long the buffers are looked at each time, in microseconds.
    const TIMES: usize = 20;
    const LONG: u64 = 2000;
    let all = lender.buffer(0, BUFFERS);
    let each = 0x1_0000;
    let mut moved = 0;
    for time in 0..TIMES {
        let since = now();
        while caller.driver.blocks().is_none() {
            ensure(
                now() - since < 60_000_000,
                "the disk did not start again",
                time,
            )?;
            caller.turn()?;
        }
        lender.fill(all, |_| 7);
        for i in 0..16 {
            let job = disk.job(true, 0x100_0000, lender.buffer(each * i, each));
            ensure(caller.hand(job)?.is_some(), "a request was refused", i)?;
        }
        // The driver hears of the time a little later each time, so that more blocks have come.
        let since = now();
        while now() - since < time as u64 * 20 {}
        caller.ahead += LIMIT;
        caller.call()?;
        let failed = caller.driver.blocks().is_none();
        ensure(failed, "a request did not run out of time", time)?;
        while caller.open.iter().any(Option::is_some) {
            ensure(now() - since < 60_000_000, "a buffer never came back", time)?;
            caller.turn()?;
        }
        let look = || {
            let mut sum = 0_u64;
            lender.words(all, |_, at| {
                // SAFETY: as in `Lender::fill`.
                let word = unsafe { at.read_volatile() };
                sum = sum.rotate_left(5) ^ word;
            });
            sum
        };
        let before = look();
        moved += usize::from(!lender.holds(all, |_| 7));
        let since = now();
        while now() - since < LONG {}
        ensure(look() == before, "a write came after the end", time)?;
    }
    let _ = writeln!(
        out,
        "the controller was stopped {TIMES} times, {moved} of them after blocks had come, and never wrote later"
    );
    let since = now();
    while caller.driver.blocks().is_none() {
        ensure(
            now() - since < 60_000_000,
            "the disk did not start again",
            TIMES,
        )?;
        caller.turn()?;
    }
    let one = lender.buffer(0, PAGE);
    let read = caller.does(disk.job(true, 0x100_0000, one))?;
    let right = read == Some(PAGE as u64) && lender.holds(one, fresh(0x100_0000));
    ensure(right, "nothing was read after a stop", 0)
}

/// The disk is asked to write to memory that it does not reach, as if it did so by itself: once with the rings alone, once while another device has
/// that memory, and once with nothing. Not a byte may change there: assumptions A10 and A11 of `docs/THREAT_MODEL.md`. Then all goes on as before.
fn kept_out<M: Machine>(
    caller: &mut Caller<'_, M>,
    lender: &Lender,
    disk: Disk,
    guard: &mut Guard<'_>,
    (rings, data): (Buffer, Buffer),
    out: &mut impl Write,
) -> Result<(), Failure> {
    let all = lender.buffer(0, BUFFERS);
    let one = lender.buffer(0, 0x1_0000);
    let job = disk.job(true, 0x100_0000, one);
    let mut times = 0;
    for what in [Instead::Rings, Instead::Another, Instead::Nothing] {
        lender.fill(all, |_| 7);
        if !guard.open_instead(what, rings, data)? {
            continue;
        }
        times += 1;
        let with_rings = what != Instead::Nothing;
        ensure(caller.hand(job)?.is_some(), "a request was refused", 200)?;
        let since = now();
        let mut end = None;
        while caller.open.iter().any(Option::is_some) {
            ensure(now() - since < 60_000_000, "a buffer never came back", 200)?;
            end = caller.turn()?.or(end);
        }
        ensure(
            lender.holds(all, |_| 7),
            "the disk wrote to memory that is not its own",
            times,
        )?;
        // No write on PCIe is answered. So a disk that has its rings may well say that all went well. Without them it says nothing.
        ensure(
            with_rings || end == Some(Err(Failed)),
            "a disk without its rings was heard",
            0,
        )?;
        guard.open(rings, data)?;
        while caller.driver.blocks().is_none() {
            ensure(
                now() - since < 60_000_000,
                "the disk did not start again",
                200,
            )?;
            caller.turn()?;
        }
        let read = caller.does(job)?;
        let right = read == Some(one.length) && lender.holds(one, fresh(0x100_0000));
        ensure(right, "nothing was read with its own memory back", 200)?;
    }
    let _ = writeln!(
        out,
        "the disk was kept out of memory that is not its own, {times} times"
    );
    Ok(())
}

/// Reaches the buffers while they are not lent.
pub(crate) struct Lender {
    pub(crate) start: NonNull<u8>,
    /// How far the device's addresses are above those here.
    pub(crate) above: u64,
}

impl Lender {
    /// A buffer.
    fn buffer(&self, offset: usize, length: usize) -> Buffer {
        Buffer {
            address: (self.start.addr().get() + offset) as u64 + self.above,
            length: length as u64,
        }
    }

    /// Goes through its words.
    fn words(&self, buffer: Buffer, mut each: impl FnMut(usize, NonNull<u64>)) {
        let start = (buffer.address - self.above) as usize;
        for i in 0..buffer.length as usize / 8 {
            each(i, address(start + 8 * i).cast());
        }
    }

    /// Fills it.
    pub(crate) fn fill(&self, buffer: Buffer, word: impl Fn(usize) -> u64) {
        // SAFETY: every buffer comes from `buffer` and lies in the memory that `on` made. The device does not have
        // it now, because each request before that had it was over.
        self.words(buffer, |i, at| unsafe { at.write_volatile(word(i)) });
    }

    /// Whether it holds this.
    pub(crate) fn holds(&self, buffer: Buffer, word: impl Fn(usize) -> u64) -> bool {
        let mut same = true;
        self.words(buffer, |i, at| {
            // SAFETY: as in `fill`.
            same &= unsafe { at.read_volatile() } == word(i);
        });
        same
    }
}

/// A request that is open, and how it ended.
type Open = (Ticket, Option<Result<u64, Failed>>);

/// The caller's loop.
struct Caller<'a, M> {
    driver: Driver<'a, M>,
    pending: (usize, u32),
    open: [Option<Open>; OPEN],
    calls: usize,
    /// How much later it is for the driver than it is.
    ahead: u64,
}

impl<M: Machine> Caller<'_, M> {
    /// The time for the driver.
    fn time(&self) -> u64 {
        now() + self.ahead
    }

    /// Waits for a reason to call, and calls. The answer is how the last request ended that did.
    fn turn(&mut self) -> Result<Option<Result<u64, Failed>>, Failure> {
        let (register, bit) = self.pending;
        let raised = || {
            // SAFETY: reading this register of the interrupt controller changes nothing.
            unsafe { address(register).cast::<u32>().read_volatile() & bit != 0 }
        };
        let wake = self.driver.wake().unwrap_or(u64::MAX);
        while self.time() < wake && !raised() {}
        self.call()
    }

    /// Calls the driver.
    fn call(&mut self) -> Result<Option<Result<u64, Failed>>, Failure> {
        self.calls += 1;
        let (time, open) = (self.time(), &mut self.open);
        let (mut last, mut strange) = (None, false);
        let polled = self
            .driver
            .poll(time, |event| hear(open, event, &mut last, &mut strange));
        polled.map_err(|_| Failure("a fault", self.calls))?;
        ensure(!strange, "news of another request", self.calls)?;
        Ok(last)
    }

    /// Hands over a request. `None` if it was refused.
    fn hand(&mut self, job: Job) -> Result<Option<Ticket>, Failure> {
        // All that is over is heard now, and not while a request is handed over.
        self.call()?;
        self.submit(job)
    }

    /// Hands over a request and hears nothing.
    fn submit(&mut self, job: Job) -> Result<Option<Ticket>, Failure> {
        let submitted = self.driver.submit(0, job, |_| {});
        match submitted.map_err(|_| Failure("a fault while submitting", self.calls))? {
            Submitted::Accepted(ticket) => {
                self.note(ticket)?;
                Ok(Some(ticket))
            }
            Submitted::Refused => Ok(None),
        }
    }

    /// A request is open.
    fn note(&mut self, ticket: Ticket) -> Result<(), Failure> {
        let free = self.open.iter_mut().find(|open| open.is_none());
        *free.ok_or(Failure("too many requests", 0))? = Some((ticket, None));
        Ok(())
    }

    /// Hands over a request and waits for its end. The answer is how many bytes were moved.
    fn does(&mut self, job: Job) -> Result<Option<u64>, Failure> {
        if self.hand(job)?.is_none() {
            return Ok(None);
        }
        let mut end = None;
        while self.open.iter().any(Option::is_some) {
            end = self.turn()?.or(end);
        }
        match end {
            Some(Ok(moved)) => Ok(Some(moved)),
            _ => Err(Failure("a request failed", self.calls)),
        }
    }

    /// Waits until all requests ended well.
    fn all(&mut self) -> Result<(), Failure> {
        while self.open.iter().any(Option::is_some) {
            let failed = matches!(self.turn()?, Some(Err(_)));
            ensure(!failed, "a request failed", self.calls)?;
        }
        Ok(())
    }
}

/// Keeps the account of the requests.
fn hear(
    open: &mut [Option<Open>],
    event: Event,
    last: &mut Option<Result<u64, Failed>>,
    strange: &mut bool,
) {
    let (Event::Finished(ticket, _) | Event::Returned(ticket)) = event;
    let found = open
        .iter_mut()
        .find(|open| open.is_some_and(|open| open.0 == ticket));
    match (event, found) {
        (Event::Finished(_, end), Some(Some((_, ended @ None)))) => {
            *ended = Some(end);
            // One that failed is not forgotten.
            *last = Some(last.map_or(end, |before| before.and(end)));
        }
        (Event::Returned(_), Some(place @ Some((_, Some(_))))) => *place = None,
        _ => *strange = true,
    }
}
