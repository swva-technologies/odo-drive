// SPDX-License-Identifier: MIT
//! The whole SD card driver on the emulated machines, with a real card behind it.
//!
//! The same program runs on both. It gets the name of the machine from its command line, and only [`run`]
//! depends on it: the rest is what any caller does. Like a caller, it calls the driver only when
//! the controller raises its interrupt or when the time comes that the driver named.
//!
//! `cargo xtask machines` makes the card: its first 32 MiB and its last 512 KiB hold their own numbers. This
//! program reads, writes, flushes and reads again. It asks for the card to be taken out and put back. At the
//! end `cargo xtask` compares the whole card with what had to come of it.

#![allow(unsafe_code)]

use core::arch::asm;
use core::fmt::Write;
use core::ptr::NonNull;

use odo_drive_core::{BoardRegisters, Buffer, Cache, Device, Layout, Machine, Region, Registers};
use odo_drive_sd::{
    bcm2712, Board, Card, Driver, Job, Sdhci, Submitted, LENGTH, MOST_BUFFERS, PLAIN, ROOM,
};

use crate::vectors::{ensure, Failure};

/// How long a request may take, in microseconds.
const LIMIT: u64 = 2_000_000;
/// How many bytes a block has.
const BLOCK: usize = 512;
/// Memory for buffers: two ranges of so many bytes.
const RANGE: usize = 0x4_0000;
/// How many blocks of the card are used: 4 GiB, which is all of an emulated one. QEMU makes smaller cards of the
/// older kind that is not served.
const BLOCKS: u64 = 8_388_608;
/// The cache line that the driver has to care for.
const LINE: usize = 64;

/// Memory for the device. It lies on whole cache lines.
#[repr(C, align(64))]
pub(crate) struct Lent<const BYTES: usize>(pub(crate) [u8; BYTES]);

/// The parts of a machine that a caller has to know.
struct Place {
    /// The registers of the controller.
    registers: usize,
    /// The register of the interrupt controller that shows whether this interrupt is raised, and its bit.
    pending: (usize, u32),
    /// How many bits an address has for the device.
    bits: u64,
}

/// The register that shows interrupt `number` of the devices, counted from 0.
pub(crate) const fn pending(distributor: usize, number: usize) -> (usize, u32) {
    let id = 32 + number;
    (distributor + 0x200 + id / 32 * 4, 1 << (id % 32))
}

/// The register of a Raspberry Pi 5's chip RP1 that shows interrupt `number` of the devices in it, as section 6.1 of
/// its data sheet says.
pub(crate) const fn raised(number: usize) -> (usize, u32) {
    (0x1f_0010_8108 + number / 32 * 4, 1 << (number % 32))
}

/// Runs everything on the machine with this name. `false` if it has no controller that is known here.
pub(crate) fn run(name: &str, out: &mut impl Write) -> Result<bool, Failure> {
    // The Raspberry Pi 5 of `rpi5_machine`, with the board part of its chip.
    if name.contains("raspi5b") {
        let place = Place {
            registers: 0x10_00ff_f000,
            pending: pending(0x10_7fff_9000, 273),
            bits: 40,
        };
        // SAFETY: these are the chip's own registers beside its SD controller, and no other part of this
        // program uses them. None says where the controller finds memory.
        let cfg = || unsafe {
            BoardRegisters::new(address(0x10_00ff_f400), bcm2712::LENGTH, bcm2712::Cfg)
        };
        on(&place, &bcm2712::BOARD, cfg, out)?;
        // The machine keeps what the board part wrote, to no effect.
        for (offset, value) in [(0x44, 2), (0x1ac, 0x8000_0000)] {
            // SAFETY: as above, and the driver is gone.
            let found = unsafe {
                address(0x10_00ff_f400 + offset)
                    .cast::<u32>()
                    .read_volatile()
            };
            ensure(found == value, "the board part was not written", offset)?;
        }
    } else if name.contains("versal") {
        let place = Place {
            registers: 0xf104_0000,
            pending: pending(0xf900_0000, 126),
            bits: 44,
        };
        on(&place, &PLAIN, BoardRegisters::none, out)?;
    } else {
        return Ok(false);
    }
    Ok(true)
}

/// A register's or memory's address on a machine without an MMU.
pub(crate) fn address(address: usize) -> NonNull<u8> {
    NonNull::new(core::ptr::with_exposed_provenance_mut(address)).unwrap_or(NonNull::dangling())
}

/// Counts what the driver cleans and refreshes. The machines have no caches, so this is all there is to see.
pub(crate) struct Counting<'a>(pub(crate) &'a core::cell::Cell<[usize; 2]>);

impl Cache for Counting<'_> {
    fn line(&self) -> u64 {
        LINE as u64
    }
    fn clean(&mut self, _: NonNull<u8>, length: usize) {
        let [clean, refresh] = self.0.get();
        self.0.set([clean + length, refresh]);
    }
    fn refresh(&mut self, _: NonNull<u8>, length: usize) {
        let [clean, refresh] = self.0.get();
        self.0.set([clean, refresh + length]);
    }
}

/// The time in microseconds.
pub(crate) fn now() -> u64 {
    let (count, frequency): (u64, u64);
    // SAFETY: these registers only tell the time.
    unsafe {
        asm!("isb", "mrs {}, cntpct_el0", "mrs {}, cntfrq_el0", out(reg) count, out(reg) frequency,
            options(nomem, nostack, preserves_flags));
    }
    (u128::from(count) * 1_000_000 / u128::from(frequency.max(1))) as u64
}

/// Everything on one machine: with descriptors that have long addresses, and with those that have short ones.
fn on<B: Layout>(
    place: &Place,
    board: &Board,
    cfg: impl Fn() -> BoardRegisters<B>,
    out: &mut impl Write,
) -> Result<(), Failure> {
    let mut table = Lent([0; 12 * MOST_BUFFERS]);
    let mut data = Lent([0; 2 * RANGE]);
    let mut memory = [0; ROOM];
    let (table_at, data_at) = (
        NonNull::from(&mut table.0).cast::<u8>(),
        NonNull::from(&mut data.0).cast::<u8>(),
    );
    for (bits, limit) in [(place.bits, LIMIT), (32, LIMIT), (place.bits, 0)] {
        let bytes = core::cell::Cell::new([0; 2]);
        // SAFETY: the registers are those of a controller of the kind that `Sdhci` describes, which is quiet
        // after the machine's start or after the driver before was idle. Both parts of the memory live as
        // long as the device, are used by nothing else in that time but by `Lender`, and have the same
        // addresses for the device as here.
        let device = unsafe {
            let region = |start: NonNull<u8>, length| {
                Region::new(start, start.addr().get() as u64, length).ok_or(Failure("no region", 0))
            };
            Device {
                registers: Registers::new(address(place.registers), LENGTH, Sdhci),
                board: cfg(),
                descriptors: region(table_at, 12 * MOST_BUFFERS)?,
                rings: Counting(&bytes),
                buffers: &[region(data_at, RANGE)?, region(data_at.add(RANGE), RANGE)?],
                data: Counting(&bytes),
            }
        };
        let lender = Lender(data_at);
        let driver = Driver::new(&mut memory, device, board, bits, limit)
            .map_err(|_| Failure("the controller was refused", bits as usize))?;
        let mut caller = Caller {
            driver,
            pending: place.pending,
            calls: 0,
        };
        let card = caller.card()?;
        let _ = writeln!(
            out,
            "a card with {} blocks, with addresses of {bits} bits, after {} calls",
            card.blocks, caller.calls
        );
        ensure(card.blocks >= BLOCKS && card.number == 1, "another card", 0)?;
        if limit == 0 {
            stopped(&mut caller, &lender, out)?;
            continue;
        }
        requests(&mut caller, &lender, card, &bytes, bits)?;
        if bits == 32 {
            pulled(&mut caller, &lender, out)?;
        }
    }
    Ok(())
}

/// Each request is out of time at once, so the controller is reset while blocks are on their way. When the
/// buffers are given back, and long after that, nothing may change them: assumption A3 of
/// `docs/THREAT_MODEL.md`. Only a real board can show a late write.
fn stopped<M: Machine>(
    caller: &mut Caller<'_, M>,
    lender: &Lender,
    out: &mut impl Write,
) -> Result<(), Failure> {
    /// How many times, and for how long the buffers are looked at each time, in microseconds.
    const TIMES: usize = 50;
    const LONG: u64 = 2000;
    let buffers = [lender.buffer(0, 0, 0x1_0000), lender.buffer(1, 0, 0x1_0000)];
    let mut moved = 0;
    for time in 0..TIMES {
        caller.card()?;
        lender.fill(&buffers, |_| 7);
        let read = Job::Read {
            first: 1000 + time as u64,
            blocks: 256,
            buffers: &buffers,
        };
        // The driver hears of the time a little later each time, so that more blocks have come.
        let answer = caller.after(time as u64 * 20, read);
        let failed = matches!(answer, Err(Failure("a request failed", _)));
        ensure(failed, "a request did not run out of time", time)?;
        let look = || {
            let mut sum = 0_u64;
            lender.words(&buffers, |_, at| {
                // SAFETY: as in `Lender::fill`.
                let word = unsafe { at.read_volatile() };
                sum = sum.rotate_left(5) ^ word;
            });
            sum
        };
        let before = look();
        moved += usize::from(!lender.hold(&buffers, |_| 7));
        let since = now();
        while now() - since < LONG {}
        ensure(look() == before, "a write came after the end", time)?;
    }
    let _ = writeln!(
        out,
        "{TIMES} requests were stopped, {moved} of them after blocks had come, and none wrote later"
    );
    Ok(())
}

/// The card is taken out and put back, by `cargo xtask`, which reads the two lines that this prints.
fn pulled<M: Machine>(
    caller: &mut Caller<'_, M>,
    lender: &Lender,
    out: &mut impl Write,
) -> Result<(), Failure> {
    let one = [lender.buffer(0, 0, BLOCK)];
    let read = Job::Read {
        first: 5000,
        blocks: 1,
        buffers: &one,
    };
    let _ = writeln!(out, "take the card out");
    let since = now();
    // A request that was taken fails, and gives its buffer back. After that there is no card.
    while caller.driver.card().is_some() {
        match caller.does(read) {
            Ok(_) | Err(Failure("a request failed", _)) => {}
            Err(other) => return Err(other),
        }
        ensure(now() - since < 60_000_000, "the card is still there", 0)?;
    }
    ensure(caller.does(read)?.is_none(), "a request without a card", 0)?;
    let _ = writeln!(out, "put the card back");
    let card = caller.card()?;
    ensure(card.blocks >= BLOCKS, "another card came back", 0)?;
    lender.fill(&one, |_| 0);
    ensure(caller.does(read)? == Some(512), "nothing was read", 5000)?;
    ensure(
        lender.hold(&one, fresh(5000)),
        "other blocks were read",
        5000,
    )?;
    let _ = writeln!(out, "the card was found again");
    Ok(())
}

/// Reaches the buffers while they are not lent.
struct Lender(NonNull<u8>);

impl Lender {
    /// A buffer in one of the two ranges.
    fn buffer(&self, range: usize, offset: usize, length: usize) -> Buffer {
        Buffer {
            address: (self.0.addr().get() + range * RANGE + offset) as u64,
            length: length as u64,
        }
    }

    /// Goes through the words of some buffers, as one row.
    fn words(&self, buffers: &[Buffer], mut each: impl FnMut(usize, NonNull<u64>)) {
        let words = buffers
            .iter()
            .flat_map(|b| (b.address..b.address + b.length).step_by(8));
        for (i, at) in words.enumerate() {
            each(i, address(at as usize).cast());
        }
    }

    /// Fills them.
    fn fill(&self, buffers: &[Buffer], word: impl Fn(usize) -> u64) {
        // SAFETY: every buffer comes from `buffer` and lies in the memory that `on` made. The device has none
        // of them now, because each request before was over.
        self.words(buffers, |i, at| unsafe { at.write_volatile(word(i)) });
    }

    /// Whether they hold this.
    fn hold(&self, buffers: &[Buffer], word: impl Fn(usize) -> u64) -> bool {
        let mut same = true;
        self.words(buffers, |i, at| {
            // SAFETY: as in `fill`.
            let found = unsafe { at.read_volatile() };
            same &= found == word(i);
        });
        same
    }
}

/// What the card holds at the start, as `cargo xtask` makes it: each word its own number.
fn fresh(first: u64) -> impl Fn(usize) -> u64 {
    move |i| first * (BLOCK as u64 / 8) + i as u64
}

/// What this program writes, another pattern for short and for long addresses. `xtask/src/machines.rs` knows it
/// too.
fn written(first: u64, round: u64) -> impl Fn(usize) -> u64 {
    move |i| !(first * (BLOCK as u64 / 8) + i as u64) ^ u64::from(round == 32) << 32
}

/// The caller's loop.
struct Caller<'a, M> {
    driver: Driver<'a, M>,
    pending: (usize, u32),
    calls: usize,
}

impl<M: Machine> Caller<'_, M> {
    /// Waits for a reason to call, and calls.
    fn turn(&mut self) -> Result<odo_drive_sd::Heard, Failure> {
        let (register, bit) = self.pending;
        let raised = || {
            // SAFETY: reading this register of the interrupt controller changes nothing.
            unsafe { address(register).cast::<u32>().read_volatile() & bit != 0 }
        };
        let wake = self.driver.wake().unwrap_or(u64::MAX);
        let mut time = now();
        while time < wake && !raised() {
            time = now();
        }
        self.calls += 1;
        self.driver
            .poll(time)
            .map_err(|_| Failure("a fault", self.calls))
    }

    /// Waits for a card, up to three minutes.
    fn card(&mut self) -> Result<Card, Failure> {
        let since = now();
        while now() - since < 180_000_000 {
            if let Some(card) = self.driver.card() {
                return Ok(card);
            }
            let _ = self.turn()?;
        }
        Err(Failure("no card", self.calls))
    }

    /// Hands over a request and waits for its end. The answer is how many bytes were moved.
    fn does(&mut self, job: Job<'_>) -> Result<Option<u64>, Failure> {
        self.after(0, job)
    }

    /// The same, and does not call the driver for so many microseconds after handing it over.
    fn after(&mut self, wait: u64, job: Job<'_>) -> Result<Option<u64>, Failure> {
        let since = now();
        let submitted = self.driver.submit(since, job);
        let submitted = submitted.map_err(|_| Failure("a fault while submitting", self.calls))?;
        let Submitted::Accepted(ticket) = submitted else {
            return Ok(None);
        };
        while now() - since < wait {}
        let mut end = None;
        for _ in 0..50_000 {
            let heard = self.turn()?;
            end = end.or(heard.finished);
            if heard.returned.is_some() {
                let right = heard.returned == Some(ticket) && end.is_some_and(|e| e.0 == ticket);
                ensure(right, "news of another request", self.calls)?;
                let good = end.and_then(|(_, end)| end.ok());
                return good
                    .map(Some)
                    .ok_or(Failure("a request failed", self.calls));
            }
        }
        Err(Failure("a request does not end", self.calls))
    }
}

/// Reads, writes, flushes, and asks for what must be refused.
fn requests<M: Machine>(
    caller: &mut Caller<'_, M>,
    lender: &Lender,
    card: Card,
    bytes: &core::cell::Cell<[usize; 2]>,
    round: u64,
) -> Result<(), Failure> {
    // Up to the most that one request can have here: 128 buffers.
    let mut many = [lender.buffer(0, 0, BLOCK); MOST_BUFFERS];
    for (i, buffer) in many.iter_mut().enumerate() {
        // From the end to the start of each range, and from both by turns.
        *buffer = lender.buffer(i % 2, RANGE - (i / 2 + 1) * BLOCK, BLOCK);
    }
    let one = [lender.buffer(0, 0, BLOCK)];
    let large = [
        lender.buffer(1, 0, 0x1_0000),
        lender.buffer(0, 0x1_0000, 0x1_0000),
    ];
    let small = [
        lender.buffer(0, 0x400, 64),
        lender.buffer(1, 0x40, 384),
        lender.buffer(0, 0, 64),
        lender.buffer(1, 0x1000, BLOCK),
    ];
    // Each shape has places of its own, and each round. The last is the end of the part that is used.
    let place = |number: u64| 8192 * (2 * number + u64::from(round == 32)) + 5;
    let end = BLOCKS - 128;
    let shapes: [(&[Buffer], u64, u64); 5] = [
        (&one, 1, place(0)),
        (&small, 2, place(1)),
        (&large, 256, place(2)),
        (&many, 128, place(3)),
        (&many, 128, end),
    ];
    for (buffers, blocks, first) in shapes {
        let at = first as usize;
        let all = 512 * blocks;
        let read = Job::Read {
            first,
            blocks,
            buffers,
        };
        let write = Job::Write {
            first,
            blocks,
            buffers,
        };
        // What was there.
        lender.fill(buffers, |_| 0);
        bytes.set([0; 2]);
        ensure(caller.does(read)? == Some(all), "nothing was read", at)?;
        // The buffers once each way, and the table in front of its last word and after it.
        let table = buffers.len() * if round > 32 { 24 } else { 16 };
        ensure(
            bytes.get() == [all as usize + table, all as usize],
            "other bytes were cleaned or refreshed",
            bytes.get()[0],
        )?;
        // This one was written in the round before.
        let before = first == end && round == 32 || lender.hold(buffers, fresh(first));
        ensure(before, "other blocks were read", at)?;
        // Something else.
        lender.fill(buffers, written(first, round));
        ensure(caller.does(write)? == Some(all), "nothing was written", at)?;
        ensure(
            caller.does(Job::Flush)? == Some(0),
            "nothing was flushed",
            at,
        )?;
        // And back.
        lender.fill(buffers, |_| 0);
        ensure(caller.does(read)? == Some(all), "nothing was read back", at)?;
        let same = lender.hold(buffers, written(first, round));
        ensure(same, "other blocks were read back", at)?;
    }
    refuses(caller, lender, card, &one)
}

/// What must be refused, and that the driver goes on after it.
fn refuses<M: Machine>(
    caller: &mut Caller<'_, M>,
    lender: &Lender,
    card: Card,
    one: &[Buffer],
) -> Result<(), Failure> {
    let outside = [Buffer {
        address: 0x1000,
        length: BLOCK as u64,
    }];
    let too_many = [lender.buffer(0, 0, 8); MOST_BUFFERS + 1];
    let wrong: [(u64, u64, &[Buffer]); 7] = [
        (card.blocks, 1, one),
        (u64::MAX, 1, one),
        (0, 0, &[]),
        (0, 2, one),
        (0, 1, &outside),
        (0, 1, &too_many),
        (card.blocks - 1, 2, one),
    ];
    for (i, (first, blocks, buffers)) in wrong.into_iter().enumerate() {
        for job in [
            Job::Read {
                first,
                blocks,
                buffers,
            },
            Job::Write {
                first,
                blocks,
                buffers,
            },
        ] {
            ensure(caller.does(job)?.is_none(), "it was not refused", i)?;
        }
    }
    let last = Job::Read {
        first: card.blocks - 1,
        blocks: 1,
        buffers: one,
    };
    ensure(
        caller.does(last)? == Some(512),
        "the last block was refused",
        0,
    )
}
