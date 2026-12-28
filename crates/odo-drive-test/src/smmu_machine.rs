// SPDX-License-Identifier: MIT
//! The driver of an SMMU on emulated machines, with an NVMe disk behind it.
//!
//! The disk's own driver runs as always, by `nvme_machine.rs`. Before that the SMMU lends the disk its memory, and later it takes that away
//! while the disk is told to write there.

#![allow(unsafe_code)]

use core::fmt::Write;

use odo_drive_core::{BoardRegisters, Buffer, Device, NoRegisters, Region, Registers, Same};
use odo_drive_smmu::{
    rings_alignment, rings_length, shut, Driver, Event, Job, Memory, Settings, Smmu, Submitted,
    Ticket, REGISTERS_LENGTH, ROOM,
};

use crate::nvme_machine;
use crate::sd_machine::{address, now, pending};
use crate::vectors::{ensure, Failure};

/// How many bytes devices can be given. This program and its stack are there. The last two pages are for nothing else.
const ROOM_FOR_DEVICES: u64 = 0x3e0_0000;
/// A page.
const PAGE: u64 = 4096;
/// How far after the first address of the main memory that begins, and where the tables of the SMMU are, which this program has no other use for.
const PROGRAM: u64 = 0x20_0000;
const TABLES: u64 = 0x400_0000;
/// Another device, which is not there.
const OTHER: u32 = 3;
/// How long the SMMU may take, in microseconds.
const LIMIT: u64 = 1_000_000;

/// The SMMU as this program sees it.
type Machine = Device<'static, Smmu, NoRegisters, Same, Same>;

/// The parts of a machine that a caller has to know.
struct Place {
    /// The registers of the SMMU.
    registers: usize,
    /// Where the main memory begins, and how many bits an address in it has.
    main: u64,
    bits: u64,
    /// The configuration of the devices on PCI, where the disk's registers go, and which device it is.
    pci: (usize, usize),
    device: u32,
    /// The registers of the interrupt controller.
    interrupts: usize,
}

/// Runs everything on the machine with this name. `false` if it has no SMMU that is known here.
pub(crate) fn run(name: &str, out: &mut impl Write) -> Result<bool, Failure> {
    let place = if name.contains("smmu-virt") {
        Place {
            registers: 0x0905_0000,
            main: 0x4000_0000,
            bits: 32,
            pci: (0x3f00_0000, 0x1000_0000),
            device: 1,
            interrupts: 0x0800_0000,
        }
    } else if name.contains("smmu-sbsa") {
        Place {
            registers: 0x6005_0000,
            main: 1 << 40,
            bits: 41,
            pci: (0xf000_0000, 0x8000_0000),
            device: 3,
            interrupts: 0x4006_0000,
        }
    } else {
        return Ok(false);
    };
    let settings = |depth, cached| Settings {
        depth,
        devices: 2,
        limit: LIMIT,
        cached,
    };
    let mut memory = [0; ROOM];
    // The first driver gives another device all that there is, and is gone.
    let mut before = Guard::start(&place, settings(8, false), &mut memory, out)?;
    let half = |n| Buffer {
        address: before.devices.address + n * before.devices.length / 2,
        length: before.devices.length / 2,
    };
    let (first, second) = (half(0), half(1));
    before.lend(1, first, second)?;
    // The next one finds the SMMU at work.
    let guard = Guard::start(&place, settings(9, true), &mut memory, out)?;
    let (configuration, window) = place.pci;
    crate::usb_machine::plug_in_at(
        configuration + (place.device as usize) * (1 << 15),
        window as u32,
    );
    let mut disk = nvme_machine::Place {
        registers: window,
        // The four interrupts go round among the devices.
        pending: pending(place.interrupts, 3 + place.device as usize % 4),
        above: 0,
        bits: 64,
        guard: Some(nvme_machine::Guard::Smmu(guard)),
    };
    nvme_machine::on(&mut disk, out)?;
    Ok(true)
}

/// An SMMU and the disk behind it.
pub(crate) struct Guard<'a> {
    driver: Driver<'a, Machine>,
    /// The numbers that the SMMU knows the disk and the other device by.
    streams: [u32; 2],
    /// The memory that they can be given.
    devices: Buffer,
    /// What was lent to the disk and to the other device, and is not back.
    lent: [Option<Ticket>; 2],
    calls: usize,
}

impl<'a> Guard<'a> {
    /// Shuts the SMMU, starts its driver, and waits until it is ready.
    fn start(
        place: &Place,
        settings: Settings,
        memory: &'a mut Memory,
        out: &mut impl Write,
    ) -> Result<Self, Failure> {
        let start = place.main + TABLES;
        let tables = address(start as usize);
        let length = rings_length(&settings, place.bits);
        ensure(
            start.is_multiple_of(rings_alignment(&settings) as u64),
            "the tables are not aligned",
            0,
        )?;
        // SAFETY: the registers are those of an SMMU, which nothing else uses. The memory for its tables is used by nothing else, and the
        // SMMU finds it at the same address.
        let mut machine = unsafe {
            Device {
                registers: Registers::new(address(place.registers), REGISTERS_LENGTH, Smmu),
                board: BoardRegisters::none(),
                descriptors: Region::new(tables, start, length).ok_or(Failure("no region", 0))?,
                rings: Same,
                buffers: &[],
                data: Same,
            }
        };
        let since = now();
        while !shut(&mut machine).map_err(|_| Failure("a fault while shutting", 0))? {
            ensure(now() - since < LIMIT, "the SMMU was not shut", 0)?;
        }
        let devices = Buffer {
            address: place.main + PROGRAM,
            length: ROOM_FOR_DEVICES,
        };
        let driver = Driver::new(memory, machine, devices, place.bits, settings);
        let driver = driver.map_err(|why| {
            let _ = writeln!(out, "{why:?}");
            Failure("the SMMU was refused", 0)
        })?;
        let mut guard = Self {
            driver,
            // Bus 0, function 0.
            streams: [place.device << 3, OTHER],
            devices,
            lent: [None; 2],
            calls: 0,
        };
        guard.settle()?;
        let _ = writeln!(out, "the SMMU is ready after {} calls", guard.calls);
        Ok(guard)
    }

    /// Goes on until requests can be made. Everything has to go well.
    fn settle(&mut self) -> Result<[Option<Ticket>; 2], Failure> {
        let since = now();
        let (mut ended, mut back) = ([None; 2], [None; 2]);
        let mut good = true;
        while !self.driver.ready() {
            ensure(now() - since < 2 * LIMIT, "the SMMU is not ready", 0)?;
            while self.driver.wake().is_some_and(|wake| now() < wake) {}
            self.calls += 1;
            let polled = self.driver.poll(now(), |event| {
                let (into, ticket) = match event {
                    Event::Finished(ticket, end) => {
                        good &= end.is_ok();
                        (&mut ended, ticket)
                    }
                    Event::Returned(ticket) => (&mut back, ticket),
                };
                match into.iter_mut().find(|place| place.is_none()) {
                    Some(place) => *place = Some(ticket),
                    None => good = false,
                }
            });
            polled.map_err(|_| Failure("a fault of the SMMU", self.calls))?;
        }
        ensure(good && ended == back, "a request failed", self.calls)?;
        Ok(back)
    }

    /// Hands over a request, and waits until it is done.
    fn does(&mut self, job: Job) -> Result<(Ticket, [Option<Ticket>; 2]), Failure> {
        let submitted = self.driver.submit(now(), job, |_| {});
        match submitted.map_err(|_| Failure("a fault of the SMMU", 1))? {
            Submitted::Accepted(ticket) => Ok((ticket, self.settle()?)),
            Submitted::Refused => Err(Failure("the SMMU's driver refused", self.calls)),
        }
    }

    /// Lends memory to the disk, or to the other device.
    fn lend(&mut self, which: usize, rings: Buffer, buffers: Buffer) -> Result<(), Failure> {
        let stream = self.streams[which];
        ensure(!self.driver.opened(stream), "it has memory already", which)?;
        let (ticket, ended) = self.does(Job::Lend {
            stream,
            rings,
            buffers,
        })?;
        ensure(ended == [None; 2], "something else ended", which)?;
        ensure(self.driver.opened(stream), "it did not get it", which)?;
        self.lent[which] = Some(ticket);
        Ok(())
    }

    /// Cuts one of them off, if it has something.
    fn cut(&mut self, which: usize) -> Result<(), Failure> {
        let stream = self.streams[which];
        let Some(lent) = self.lent[which].take() else {
            return ensure(!self.driver.opened(stream), "it has memory still", which);
        };
        let (ticket, ended) = self.does(Job::Cut { stream })?;
        let right = ended == [Some(lent), Some(ticket)] && !self.driver.opened(stream);
        ensure(right, "it was not cut off", which)
    }

    /// Lets the disk reach these two ranges and nothing else.
    pub(crate) fn open(&mut self, rings: Buffer, buffers: Buffer) -> Result<(), Failure> {
        self.close()?;
        self.lend(0, rings, buffers)
    }

    /// The last page, or the one before it, which are lent where something has to be.
    fn spare(&self, before: u64) -> Buffer {
        Buffer {
            address: self.devices.address + self.devices.length - PAGE * (1 + before),
            length: PAGE,
        }
    }

    /// Lets the disk reach its rings, and no buffers. If `beside`, they belong to the other device meanwhile.
    pub(crate) fn open_rings(
        &mut self,
        rings: Buffer,
        buffers: Buffer,
        beside: bool,
    ) -> Result<(), Failure> {
        self.close()?;
        self.lend(0, rings, self.spare(0))?;
        if beside {
            self.lend(1, buffers, self.spare(1))?;
        }
        Ok(())
    }

    /// Lets no device reach anything.
    pub(crate) fn close(&mut self) -> Result<(), Failure> {
        self.cut(1)?;
        self.cut(0)
    }
}
