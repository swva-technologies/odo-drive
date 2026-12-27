// SPDX-License-Identifier: MIT
//! The whole USB driver on emulated machines, with hubs, keyboards and mice behind it.
//!
//! The same program runs on all. It gets the name of the machine from its command line, and only [`run`]
//! depends on it: the rest is what any caller does. Like a caller, it calls the driver only when
//! the controller raises its interrupt or when the time comes that the driver named.
//!
//! `cargo xtask machines` plays the user: it reads what this program asks for, presses keys, moves the mouse,
//! and takes devices out and puts them back.

#![allow(unsafe_code)]

use core::arch::asm;
use core::fmt::Write;
use core::ptr::NonNull;

use odo_drive_core::{BoardRegisters, Device, Machine, Region};
use odo_drive_usb::{
    data_length, dwc3, registers, rings_length, Act, Board, Button, Driver, Event, Limits, Memory,
};

use crate::sd_machine::{address, now, pending, Counting, Lent};
use crate::vectors::{ensure, Failure};

/// The most devices on any of these machines.
const DEVICES: usize = 32;
/// The size of the controllers' pages. None of them asks for scratchpads.
const PAGE: usize = 4096;

/// Memory for rings, which begins with a page.
#[repr(C, align(4096))]
struct Rings([u8; rings_length(DEVICES, 0, PAGE)]);

/// The parts of a machine that a caller has to know.
struct Place {
    /// The registers of the controller, and how many bytes they have.
    registers: (usize, usize),
    /// The register of the interrupt controller that shows whether this interrupt is raised, and its bit.
    pending: (usize, u32),
    /// How many bits an address has for the device.
    bits: u64,
}

/// Runs everything on the machine with this name. `false` if it has no controller that is known here.
pub(crate) fn run(name: &str, out: &mut impl Write) -> Result<bool, Failure> {
    let (place, board) = if name.contains("usb-virt") {
        plug_in();
        let place = Place {
            registers: (WINDOW, 0x4000),
            pending: pending(0x0800_0000, 3 + 1),
            bits: 64,
        };
        let board = Board {
            ports: &[1, 2, 3, 4, 5, 6, 7, 8],
            devices: 4,
        };
        (place, board)
    } else if name.contains("usb-versal") {
        let place = Place {
            registers: (0xfe20_0000, dwc3::START),
            pending: pending(0xf900_0000, 22),
            bits: 44,
        };
        // SAFETY: these are the global registers of this DWC3, and nothing else uses them.
        let global = unsafe {
            BoardRegisters::new(
                address(0xfe20_0000 + dwc3::START),
                dwc3::LENGTH,
                dwc3::Global,
            )
        };
        dwc3::prepare(&global, dwc3::PLAIN).map_err(|_| Failure("no global registers", 0))?;
        let board = Board {
            ports: &[1],
            devices: 2,
        };
        (place, board)
    } else {
        return Ok(false);
    };
    on(&place, &board, out)?;
    Ok(true)
}

/// Where the controller's registers go on QEMU's `virt`, whose window for such devices begins there.
const WINDOW: usize = 0x1000_0000;

/// On QEMU's `virt` the controller is a PCI device, the first behind the bridge. It gets a place for its
/// registers, and may use memory.
fn plug_in() {
    /// The configuration of the devices, without high memory, and that of device 1.
    const CONFIGURATION: usize = 0x3f00_0000 + (1 << 15);
    for (offset, value) in [(0x10, WINDOW as u32), (0x14, 0), (0x04, 0x6)] {
        // SAFETY: this is the configuration space of that device, and nothing else uses it.
        unsafe {
            address(CONFIGURATION + offset)
                .cast::<u32>()
                .write_volatile(value);
        }
    }
}

/// Everything on one machine.
fn on(place: &Place, board: &Board, out: &mut impl Write) -> Result<(), Failure> {
    let mut rings = Rings([0; rings_length(DEVICES, 0, PAGE)]);
    let mut data = Lent([0; data_length(DEVICES) + 1024]);
    let mut memory = Memory::EMPTY;
    let rings_at = NonNull::from(&mut rings.0).cast::<u8>();
    let data_at = NonNull::from(&mut data.0).cast::<u8>();
    let gap = data_at.addr().get().next_multiple_of(1024) - data_at.addr().get();
    let bytes = core::cell::Cell::new([0; 2]);
    // SAFETY: the registers are those of a controller of the kind that `Xhci` describes, which is quiet after
    // the machine's start. Both parts of the memory live as long as the device, are used by nothing else, and
    // have the same addresses for the device as here.
    let device = unsafe {
        let region = |start: NonNull<u8>, length| {
            Region::new(start, start.addr().get() as u64, length).ok_or(Failure("no region", 0))
        };
        let (start, length) = place.registers;
        Device {
            registers: registers(address(start), length)
                .map_err(|_| Failure("the registers are nowhere", 0))?,
            board: BoardRegisters::none(),
            descriptors: region(rings_at, rings.0.len())?,
            rings: Counting(&bytes),
            buffers: &[region(data_at.add(gap), data_length(DEVICES))?],
            data: Counting(&bytes),
        }
    };
    let driver = Driver::new(
        &mut memory,
        device,
        board.ports,
        board.devices,
        place.bits,
        Limits::default(),
    )
    .map_err(|why| {
        let _ = writeln!(out, "{why:?}");
        Failure("the controller was refused", 0)
    })?;
    let mut caller = Caller {
        driver,
        pending: place.pending,
        calls: 0,
    };
    let _ = writeln!(out, "ready");
    let since = now();
    while now() - since < 600_000_000 {
        caller.turn(&mut |event| {
            let _ = writeln!(out, "{event:?}");
        })?;
    }
    let _ = writeln!(out, "{} calls", caller.calls);
    ensure(true, "", 0)
}

/// The caller's loop.
struct Caller<'a, M> {
    driver: Driver<'a, M>,
    pending: (usize, u32),
    calls: usize,
}

impl<M: Machine> Caller<'_, M> {
    /// Waits for a reason to call, and calls.
    fn turn(&mut self, hear: &mut impl FnMut(Event)) -> Result<(), Failure> {
        let (register, bit) = self.pending;
        let raised = || {
            // SAFETY: reading this register of the interrupt controller changes nothing.
            unsafe { address(register).cast::<u32>().read_volatile() & bit != 0 }
        };
        let since = now();
        let wake = self
            .driver
            .wake()
            .unwrap_or(u64::MAX)
            .min(since + 1_000_000);
        let mut time = since;
        while time < wake && !raised() {
            // SAFETY: this only lets others run. QEMU takes devices out and puts them in only between the turns
            // of an emulated processor.
            unsafe { asm!("yield", options(nomem, nostack, preserves_flags)) };
            time = now();
        }
        self.calls += 1;
        self.driver
            .poll(time, hear)
            .map_err(|_| Failure("a fault", self.calls))
    }
}
