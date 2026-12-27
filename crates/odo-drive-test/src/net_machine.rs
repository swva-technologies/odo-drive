// SPDX-License-Identifier: MIT
//! The whole Ethernet driver on emulated machines and on a real board, with a network behind it.
//!
//! The same program runs on all. It gets the name of the machine from its command line, and only [`run`]
//! depends on it: the rest is what any caller does. Like a caller, it calls the driver only when
//! the controller raises its interrupt or when the time comes that the driver named.
//!
//! On the other side is what any home network has: somebody who hands out addresses (DHCP) and answers a ping. In
//! QEMU that is its own network. The program asks for an address, sends pings of all lengths, several at a time, and
//! compares every byte that comes back. `cargo xtask machines` takes the cable out and puts it back when this asks for it.

#![allow(unsafe_code)]

use core::arch::asm;
use core::fmt::Write;
use core::ptr::NonNull;

use odo_drive_core::{BoardRegisters, Buffer, Device, Machine, Region, Registers};
use odo_drive_net::{
    rings_length, rp1, Board, Driver, Event, Gem, Job, Settings, Submitted, Ticket, LENGTH, ROOM,
};

use crate::net_packets::{self as packets, Heard, Me, MOST};
use crate::sd_machine::{address, now, pending, raised, Counting, Lent};
use crate::vectors::{ensure, Failure};

/// How many frames can wait in each direction, and the size of a buffer.
const RECEIVES: usize = 8;
const SENDS: usize = 4;
const BUFFER: usize = 1536;
/// One buffer for each.
const BUFFERS: usize = RECEIVES + SENDS;
/// How far any of these controllers may read ahead.
const AHEAD: usize = 32;
/// How long sending a frame may take, in microseconds.
const LIMIT: u64 = 100_000;
/// How many pings are sent.
const PINGS: u16 = 300;

/// The parts of a machine that a caller has to know.
struct Place {
    /// The registers of the controller.
    registers: usize,
    /// The register of the interrupt controller that shows whether this interrupt is raised, and its bit. Without
    /// one, the driver is called every millisecond.
    pending: Option<(usize, u32)>,
    /// How far the device's addresses of the main memory are above ours.
    above: u64,
    /// How many bits an address has for the device.
    bits: &'static [u64],
    /// How long the network and its user may take, in microseconds.
    patience: u64,
}

/// QEMU's link chip needs nothing, and is at this address.
const EMULATED: Board = Board {
    chip: 23,
    clock: 125,
    pins: 1,
    fixes: &[],
};

/// Runs everything on the machine with this name. `false` if it has no controller that is known here.
pub(crate) fn run(name: &str, out: &mut impl Write) -> Result<bool, Failure> {
    let (place, board) = if name.contains("net-versal") {
        let place = Place {
            registers: 0xff0c_0000,
            pending: Some(pending(0xf900_0000, 56)),
            above: 0,
            bits: &[44, 32],
            patience: 5_000_000,
        };
        (place, EMULATED)
    } else if name.contains("net-zynqmp") {
        let place = Place {
            registers: 0xff0b_0000,
            pending: Some(pending(0xf901_0000, 57)),
            above: 0,
            bits: &[40, 32],
            patience: 5_000_000,
        };
        (place, EMULATED)
    } else if name.contains("net-rp1") {
        // As a processor of a Raspberry Pi 5 sees it when the firmware has left the way to the chip RP1 open and the
        // link chip out of its reset. The driver's own checks find out if the way is closed: then every register reads
        // as ones. On the emulated one, RP1's own register shows the interrupt.
        let emulated = name.contains("emulated");
        let place = Place {
            registers: 0x1f_0010_0000,
            pending: emulated.then_some(raised(6)),
            above: 0x10_0000_0000,
            bits: &[40],
            patience: if emulated { 5_000_000 } else { 60_000_000 },
        };
        (place, rp1::BOARD)
    } else {
        return Ok(false);
    };
    on(&place, &board, out)?;
    Ok(true)
}

/// Everything on one machine: with long addresses and with short ones, and at last with a controller that is
/// stopped in the middle of its work.
fn on(place: &Place, board: &Board, out: &mut impl Write) -> Result<(), Failure> {
    const ROOM_FOR_RINGS: usize = rings_length(RECEIVES, SENDS, AHEAD);
    let mut rings = Lent([0; ROOM_FOR_RINGS]);
    let mut data = Lent([0; BUFFERS * BUFFER]);
    let mut memory = [0; ROOM];
    let rings_at = NonNull::from(&mut rings.0).cast::<u8>();
    let data_at = NonNull::from(&mut data.0).cast::<u8>();
    let first = place.bits.first().copied().unwrap_or(32);
    let rounds = place.bits.iter().map(|&bits| (bits, LIMIT));
    for (bits, limit) in rounds.chain([(first, 0)]) {
        quiet(place.registers)?;
        let bytes = core::cell::Cell::new([0; 2]);
        // SAFETY: the registers are those of a controller of the kind that `Gem` describes, which `quiet` has
        // stopped. Both parts of the memory live as long as the device, are used by nothing else in that time but by
        // `Caller`, which keeps to what the driver says, and the device finds them where `above` says.
        let device = unsafe {
            let region = |start: NonNull<u8>, length| {
                let address = start.addr().get() as u64 + place.above;
                Region::new(start, address, length).ok_or(Failure("no region", 0))
            };
            Device {
                registers: Registers::new(address(place.registers), LENGTH, Gem),
                board: BoardRegisters::none(),
                descriptors: region(rings_at, ROOM_FOR_RINGS)?,
                // The descriptors are not cached: the MMU is off.
                rings: odo_drive_core::Same,
                buffers: &[region(data_at, BUFFERS * BUFFER)?],
                data: Counting(&bytes),
            }
        };
        let settings = Settings {
            receives: RECEIVES as u16,
            sends: SENDS as u16,
            buffer: BUFFER as u16,
            limit,
        };
        let driver = Driver::new(&mut memory, device, board, bits, settings).map_err(|why| {
            let _ = writeln!(out, "{why:?}");
            Failure("the controller was refused", bits as usize)
        })?;
        let mut caller = Caller {
            driver,
            pending: place.pending,
            patience: place.patience,
            above: place.above,
            data: data_at,
            lent: [None; BUFFERS],
            full: [None; BUFFERS],
            failed: 0,
            calls: 0,
            me: Me::default(),
        };
        if limit == 0 {
            stopped(&mut caller, out)?;
            continue;
        }
        let _ = writeln!(out, "with addresses of {bits} bits:");
        talk(&mut caller, PINGS, out)?;
        ensure(
            bytes.get().iter().all(|&bytes| bytes >= 1000),
            "nothing was cleaned or refreshed",
            0,
        )?;
        if bits == first {
            unplugged(&mut caller, out)?;
        }
    }
    say(out, "all is well");
    Ok(())
}

/// Hands the controller over as duty C1 of `docs/CALLER.md` says: after a driver before, or after firmware.
fn quiet(registers: usize) -> Result<(), Failure> {
    let register = |offset| address(registers + offset).cast::<u32>();
    // SAFETY: these are Network Control and Transmit Status, and no driver is at work.
    unsafe {
        register(0x00).write_volatile(0);
        let since = now();
        while register(0x14).read_volatile() & 1 << 3 != 0 {
            ensure(now() - since < 10_000, "the controller does not stop", 0)?;
        }
    }
    Ok(())
}

/// Tells the user something.
fn say(out: &mut impl Write, what: &str) {
    let _ = writeln!(out, "{what}");
}

/// Waits for a link, asks for an address, and sends pings. Every byte that comes back is compared.
fn talk<M: Machine>(
    caller: &mut Caller<'_, M>,
    pings: u16,
    out: &mut impl Write,
) -> Result<(), Failure> {
    let link = caller.link()?;
    caller.join()?;
    let me = caller.me;
    let since = now();
    let mut answered = [false; PINGS as usize];
    let (mut sent, mut lost) = (0, 0);
    // The first number that is not answered yet. There are never more under way than fit.
    let mut done = 0;
    while done < pings {
        let mut frame = [0; MOST];
        while sent < pings && usize::from(sent - done) < SENDS {
            let length = packets::ping(&mut frame, &me, sent);
            if !caller.send(&frame[..length])? {
                break;
            }
            sent += 1;
        }
        let mut late = true;
        let start = now();
        while late && now() - start < 1_000_000 {
            caller.hear(|heard| {
                if let Heard::Pong(number) = heard {
                    if let Some(answered) = answered.get_mut(usize::from(number)) {
                        *answered = true;
                    }
                }
            })?;
            late = sent > done && !answered[usize::from(done)] && caller.failed == 0;
            if late {
                caller.turn()?;
            }
        }
        ensure(caller.failed == 0, "the driver gave up", sent.into())?;
        while done < sent && (answered[usize::from(done)] || late) {
            // A network may lose something, but not much.
            lost += usize::from(!answered[usize::from(done)]);
            late = false;
            done += 1;
        }
        ensure(lost <= usize::from(pings / 50), "too much was lost", lost)?;
    }
    let _ = writeln!(
        out,
        "{link:?}: {pings} pings of 60 to {MOST} bytes, {lost} lost, in {} ms and {} calls",
        (now() - since) / 1000,
        caller.calls
    );
    ensure(lost == 0 || caller.by_hand(), "something was lost", lost)?;
    // Nobody does anything: then there is little reason to call.
    let (since, calls) = (now(), caller.calls);
    while now() - since < 2_000_000 {
        caller.turn()?;
        caller.hear(|_| {})?;
    }
    let idle = caller.calls - calls;
    let _ = writeln!(out, "{idle} calls in 2 s without a frame of ours");
    ensure(
        idle <= 20 || caller.by_hand(),
        "an idle driver wants to be called",
        idle,
    )
}

/// The cable is taken out and put back, by `cargo xtask`, or by the user of a board.
fn unplugged<M: Machine>(caller: &mut Caller<'_, M>, out: &mut impl Write) -> Result<(), Failure> {
    say(out, "take the cable out");
    let since = now();
    while caller.driver.link().is_some() {
        ensure(now() - since < 60_000_000, "the link is still there", 0)?;
        caller.turn()?;
        if caller.driver.link().is_some() {
            caller.hear(|_| {})?;
        }
    }
    // Every request has ended, and once the controller stands still, every buffer is back.
    while caller.lent.iter().any(Option::is_some) {
        ensure(now() - since < 61_000_000, "a buffer did not come back", 0)?;
        caller.turn()?;
    }
    ensure(caller.failed != 0, "requests ended well without a link", 0)?;
    caller.failed = 0;
    say(out, "put the cable back");
    talk(caller, 50, out)?;
    say(out, "the link was found again");
    Ok(())
}

/// Every frame is out of time at once, so the controller is stopped while frames come in. When the buffers are given
/// back, and after that, nothing may change them: assumption A3 of `docs/THREAT_MODEL.md`. Only a real board can
/// show a late write.
fn stopped<M: Machine>(caller: &mut Caller<'_, M>, out: &mut impl Write) -> Result<(), Failure> {
    const TIMES: u16 = 50;
    const LONG: u64 = 2000;
    let mut came = 0;
    for time in 0..TIMES {
        caller.link()?;
        for number in 0..BUFFERS {
            caller.write(number, &[7; BUFFER]);
        }
        caller.offer()?;
        // To everybody, so that a switch sends it on. An answer may come at any time.
        let mut frame = [0; MOST];
        let length = packets::discover(&mut frame, u32::from(time));
        for _ in 0..SENDS {
            if !caller.send(&frame[..length])? {
                break;
            }
        }
        let since = now();
        while caller.lent.iter().any(Option::is_some) {
            ensure(now() - since < 5_000_000, "a buffer did not come back", 1)?;
            caller.turn()?;
        }
        ensure(caller.failed != 0, "nothing was stopped", time.into())?;
        caller.failed = 0;
        came += (0..RECEIVES)
            .filter(|&number| {
                let mut first = [0];
                caller.read(number, &mut first);
                first != [7]
            })
            .count();
        caller.full = [None; BUFFERS];
        let before = caller.sum();
        let since = now();
        while now() - since < LONG {}
        ensure(
            caller.sum() == before,
            "a write came after the end",
            time.into(),
        )?;
    }
    let _ = writeln!(
        out,
        "the controller was stopped {TIMES} times, after {came} frames had come, and never wrote later"
    );
    Ok(())
}

/// What a buffer is lent for.
#[derive(Clone, Copy, Debug)]
struct Loan {
    ticket: Ticket,
    receives: bool,
}

/// The caller's loop. The first [`RECEIVES`] buffers are for receiving, the others for sending.
struct Caller<'a, M> {
    driver: Driver<'a, M>,
    pending: Option<(usize, u32)>,
    patience: u64,
    above: u64,
    data: NonNull<u8>,
    lent: [Option<Loan>; BUFFERS],
    /// The length of a frame that came into a buffer and was not looked at.
    full: [Option<u64>; BUFFERS],
    /// Requests that failed.
    failed: usize,
    calls: usize,
    me: Me,
}

impl<M: Machine> Caller<'_, M> {
    /// Whether the user is a person at a real board.
    fn by_hand(&self) -> bool {
        self.pending.is_none()
    }

    /// Waits for a reason to call, and calls.
    fn turn(&mut self) -> Result<(), Failure> {
        let raised = || {
            let Some((register, bit)) = self.pending else {
                return false;
            };
            // SAFETY: reading this register of the interrupt controller changes nothing.
            unsafe { address(register).cast::<u32>().read_volatile() & bit != 0 }
        };
        let since = now();
        let most = if self.pending.is_some() {
            1_000_000
        } else {
            1000
        };
        let wake = self.driver.wake().unwrap_or(0).min(since + most);
        let mut time = since;
        while time < wake && !raised() {
            // SAFETY: this only lets others run.
            unsafe { asm!("yield", options(nomem, nostack, preserves_flags)) };
            time = now();
        }
        self.calls += 1;
        let (lent, full, failed) = (&mut self.lent, &mut self.full, &mut self.failed);
        self.driver
            .poll(time, |event| note(lent, full, failed, event))
            .map_err(|_| Failure("a fault", self.calls))
    }

    /// Waits for a link.
    fn link(&mut self) -> Result<odo_drive_net::Link, Failure> {
        let since = now();
        loop {
            if let Some(link) = self.driver.link() {
                return Ok(link);
            }
            ensure(now() - since < self.patience, "there is no link", 0)?;
            self.turn()?;
        }
    }

    /// The buffer with this number, as the device finds it.
    fn buffer(&self, number: usize, length: usize) -> Buffer {
        let address = (self.data.addr().get() + number * BUFFER) as u64 + self.above;
        Buffer {
            address,
            length: length as u64,
        }
    }

    /// Fills the front of a buffer that is not lent.
    fn write(&mut self, number: usize, bytes: &[u8]) {
        assert!(self.lent[number].is_none() && bytes.len() <= BUFFER);
        for (i, &byte) in bytes.iter().enumerate() {
            // SAFETY: the byte lies in the memory that `on` made, in a buffer that the driver has given back.
            unsafe { self.data.add(number * BUFFER + i).write_volatile(byte) };
        }
    }

    /// Copies the front of a buffer that is not lent.
    fn read(&self, number: usize, bytes: &mut [u8]) {
        assert!(self.lent[number].is_none() && bytes.len() <= BUFFER);
        for (i, byte) in bytes.iter_mut().enumerate() {
            // SAFETY: as in `write`.
            *byte = unsafe { self.data.add(number * BUFFER + i).read_volatile() };
        }
    }

    /// A sum of all buffers, none of which is lent.
    fn sum(&self) -> u64 {
        let mut sum = 0_u64;
        for number in 0..BUFFERS {
            let mut bytes = [0; BUFFER];
            self.read(number, &mut bytes);
            for word in bytes.chunks_exact(4) {
                sum = sum.rotate_left(5)
                    ^ u64::from(u32::from_le_bytes([word[0], word[1], word[2], word[3]]));
            }
        }
        sum
    }

    /// Hands over a buffer. `false` if the driver does not take it now.
    fn submit(&mut self, number: usize, length: usize, receives: bool) -> Result<bool, Failure> {
        let buffer = self.buffer(number, length);
        let job = if receives {
            Job::Receive(buffer)
        } else {
            Job::Send(buffer)
        };
        let (lent, full, failed) = (&mut self.lent, &mut self.full, &mut self.failed);
        let submitted = self
            .driver
            .submit(now(), job, |event| note(lent, full, failed, event))
            .map_err(|_| Failure("a fault", self.calls))?;
        if let Submitted::Accepted(ticket) = submitted {
            self.lent[number] = Some(Loan { ticket, receives });
            return Ok(true);
        }
        Ok(false)
    }

    /// Hands over every buffer for receiving that is empty and not lent.
    fn offer(&mut self) -> Result<(), Failure> {
        for number in 0..RECEIVES {
            if self.lent[number].is_none() && self.full[number].is_none() {
                self.submit(number, BUFFER, true)?;
            }
        }
        Ok(())
    }

    /// Sends a frame, if a buffer is free.
    fn send(&mut self, frame: &[u8]) -> Result<bool, Failure> {
        let free = (RECEIVES..BUFFERS).find(|&number| self.lent[number].is_none());
        let Some(number) = free else {
            return Ok(false);
        };
        self.write(number, frame);
        self.submit(number, frame.len(), false)
    }

    /// Looks at every frame that came in, answers who asks where we are, and hands the buffers over again.
    fn hear(&mut self, mut tell: impl FnMut(Heard)) -> Result<(), Failure> {
        for number in 0..RECEIVES {
            let Some(length) = self.full[number].take() else {
                continue;
            };
            let mut frame = [0; BUFFER];
            let frame = frame
                .get_mut(..length as usize)
                .ok_or(Failure("a frame is longer than its buffer", number))?;
            self.read(number, frame);
            let heard = packets::read(frame, &self.me).map_err(|what| Failure(what, number))?;
            if let Heard::Asks(answer) = &heard {
                // If there is no room now, it asks again.
                self.send(answer)?;
            }
            tell(heard);
        }
        self.offer()
    }

    /// Asks for an address, until there is one.
    fn join(&mut self) -> Result<(), Failure> {
        self.me = Me::default();
        let since = now();
        let mut next = since;
        while !self.me.joined {
            ensure(
                now() - since < self.patience,
                "nobody hands out addresses",
                0,
            )?;
            if now() >= next {
                let mut frame = [0; MOST];
                let length = if self.me.address == [0; 4] {
                    packets::discover(&mut frame, 1)
                } else {
                    packets::request(&mut frame, &self.me, 1)
                };
                self.send(&frame[..length])?;
                next = now() + 1_000_000;
            }
            self.turn()?;
            let mut me = self.me;
            self.hear(|heard| {
                if let Heard::Offer(offered) = heard {
                    me = offered;
                }
            })?;
            if me != self.me {
                self.me = me;
                next = 0;
            }
        }
        Ok(())
    }
}

/// Keeps an account of what the driver says.
fn note(
    lent: &mut [Option<Loan>; BUFFERS],
    full: &mut [Option<u64>; BUFFERS],
    failed: &mut usize,
    event: Event,
) {
    let find = |ticket| {
        let found = lent
            .iter()
            .position(|loan| loan.is_some_and(|loan| loan.ticket == ticket));
        found.expect("news of a request that is not open")
    };
    match event {
        Event::Finished(ticket, end) => {
            let number = find(ticket);
            match end {
                Ok(length) if lent[number].is_some_and(|loan| loan.receives) => {
                    full[number] = Some(length);
                }
                Ok(_) => {}
                Err(_) => *failed += 1,
            }
        }
        Event::Returned(ticket) => {
            let number = find(ticket);
            lent[number] = None;
        }
    }
}
