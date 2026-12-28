// SPDX-License-Identifier: MIT
//! The whole USB driver on emulated machines, with hubs, keyboards and mice behind it.
//!
//! The same program runs on all. It gets the name of the machine from its command line, and only [`run`]
//! depends on it: the rest is what any caller does. Like a caller, it calls the driver only when
//! the controller raises its interrupt or when the time comes that the driver named.
//!
//! `cargo xtask machines` plays the user: it reads what this program asks for, presses keys, moves the mouse,
//! and takes devices out and puts them back. Where the name asks for disks, `usb_disk_machine.rs` says what happens.

#![allow(unsafe_code)]

use core::arch::asm;
use core::fmt::Write;
use core::ptr::NonNull;

use odo_drive_core::{BoardRegisters, Device, Machine, Region};
use odo_drive_usb::{
    data_length, dwc3, registers, rings_length, Act, Board, Button, Chip, Disk, Driver, Event,
    Limits, Memory,
};

use crate::nvme_machine::Lender;
use crate::sd_machine::{address, now, pending, raised, Counting, Lent};
use crate::usb_disk_machine::{self, Disks};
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
    /// The register of the interrupt controller that shows whether this interrupt is raised, and its bit. Without
    /// one, the driver is called every millisecond.
    pending: Option<(usize, u32)>,
    /// How far the device's addresses of the main memory are above ours.
    above: u64,
    /// How long the user may take, in microseconds.
    patience: u64,
    /// How many bits an address has for the device.
    bits: u64,
}

/// Runs everything on the machine with this name. `false` if it has no controller that is known here.
pub(crate) fn run(name: &str, out: &mut impl Write) -> Result<bool, Failure> {
    let (place, board) = if name.contains("usb-virt") {
        plug_in();
        let place = Place {
            registers: (WINDOW, 0x4000),
            pending: Some(pending(0x0800_0000, 3 + 1)),
            above: 0,
            patience: PATIENCE,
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
            pending: Some(pending(0xf900_0000, 22)),
            above: 0,
            patience: PATIENCE,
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
    } else if name.contains("usb-rp1") {
        // The first of the two, or on the emulated board also the second, as a processor of a Raspberry Pi 5 sees it when the firmware has left the way to
        // the chip RP1 open. The driver's own checks find out if it has not: then every register reads as ones.
        let (start, number) = if name.contains("second") {
            (0x1f_0030_0000, 36)
        } else {
            (0x1f_0020_0000, 31)
        };
        let emulated = name.contains("emulated");
        // SAFETY: these are the global registers of this DWC3, and nothing else uses them.
        let global = unsafe {
            BoardRegisters::new(address(start + dwc3::START), dwc3::LENGTH, dwc3::Global)
        };
        dwc3::prepare(&global, dwc3::rp1::BITS).map_err(|_| Failure("no global registers", 0))?;
        let place = Place {
            registers: (start, dwc3::START),
            pending: emulated.then_some(raised(number)),
            above: 0x10_0000_0000,
            bits: 40,
            patience: if emulated { PATIENCE } else { 60_000_000 },
        };
        let ports = ports(start).ok_or(Failure("no ports for USB 2", 0))?;
        let _ = writeln!(out, "the ports for USB 2: {ports:?}");
        let board = Board {
            ports,
            ..dwc3::rp1::BOARD
        };
        (place, board)
    } else {
        return Ok(false);
    };
    if name.contains("disks") {
        // Fewer devices, because each has a buffer of 64 KiB.
        let board = if name.contains("versal") {
            // Those for USB 3 come first in the QEMU that this runs with, and there are only two slots.
            Board {
                ports: &[1, 2],
                devices: 1,
            }
        } else if name.contains("rp1") {
            Board {
                devices: 5,
                ..dwc3::rp1::BOARD_WITH_DISKS
            }
        } else {
            Board {
                devices: 2,
                ..board
            }
        };
        let mut disks = Disks::default();
        on(&place, &board, &mut disks.places, &mut disks.data, out)?;
    } else {
        let mut data = Lent([0; data_length(DEVICES) + 1024]);
        let gap = data.0.as_ptr().align_offset(1024);
        let data = &mut data.0[gap..][..data_length(DEVICES)];
        on(&place, &board, &mut [], data, out)?;
    }
    Ok(true)
}

/// The two ports for USB 2, as the controller itself names them in its Supported Protocol capabilities (section 7.2 of
/// the xHCI standard). `None` if it says anything else.
fn ports(start: usize) -> Option<&'static [u8]> {
    // SAFETY: these are capabilities of a controller, and reading them changes nothing.
    let read = |offset| unsafe { address(start + offset).cast::<u32>().read_volatile() };
    let mut at = (read(0x10) >> 16) as usize * 4;
    // The list is short, and each step goes on by at least one word.
    for _ in 0..32 {
        if at == 0 || at + 12 > dwc3::START {
            return None;
        }
        let head = read(at);
        if head & 0xff == 2 && head >> 24 == 2 {
            return match read(at + 8) & 0xffff {
                0x0201 => Some(&[1, 2]),
                0x0202 => Some(&[2, 3]),
                _ => None,
            };
        }
        let next = (head >> 8 & 0xff) as usize * 4;
        if next == 0 {
            return None;
        }
        at += next;
    }
    None
}

/// Where the controller's registers go on QEMU's `virt`, whose window for such devices begins there.
pub(crate) const WINDOW: usize = 0x1000_0000;

/// On QEMU's `virt` the controller is a PCI device, the first behind the bridge. It gets a place for its
/// registers, and may use memory.
pub(crate) fn plug_in() {
    // The configuration of the devices, without high memory, and that of device 1.
    plug_in_at(0x3f00_0000 + (1 << 15), WINDOW as u32);
}

/// The same for a device whose configuration is there. Its registers go to `window`.
pub(crate) fn plug_in_at(configuration: usize, window: u32) {
    for (offset, value) in [(0x10, window), (0x14, 0), (0x04, 0x6)] {
        // SAFETY: this is the configuration space of that device, and nothing else uses it.
        unsafe {
            address(configuration + offset)
                .cast::<u32>()
                .write_volatile(value);
        }
    }
}

/// What reaches the shared memory of these machines.
pub(crate) type Bytes<'a> = &'a core::cell::Cell<[usize; 2]>;

/// Everything on one machine, with disks if there is a place for one. `data` begins where the driver needs it.
fn on(
    place: &Place,
    board: &Board<'_>,
    disks: &mut [Disk],
    data: &mut [u8],
    out: &mut impl Write,
) -> Result<(), Failure> {
    let mut rings = Rings([0; rings_length(DEVICES, 0, PAGE)]);
    let mut memory = Memory::EMPTY;
    let with_disks = !disks.is_empty();
    let rings_at = NonNull::from(&mut rings.0).cast::<u8>();
    let room = data.len();
    let data_at = NonNull::from(data).cast::<u8>();
    let bytes = core::cell::Cell::new([0; 2]);
    // SAFETY: the registers are those of a controller of the kind that `Xhci` describes, which is quiet after
    // the machine's start. Both parts of the memory live as long as the device, are used by nothing else, and
    // have the same addresses for the device as here.
    let device = unsafe {
        let region = |start: NonNull<u8>, length| {
            let address = start.addr().get() as u64 + place.above;
            Region::new(start, address, length).ok_or(Failure("no region", 0))
        };
        let (start, length) = place.registers;
        Device {
            registers: registers(address(start), length)
                .map_err(|_| Failure("the registers are nowhere", 0))?,
            board: BoardRegisters::none(),
            descriptors: region(rings_at, rings.0.len())?,
            rings: Counting(&bytes),
            buffers: &[region(data_at, room)?],
            data: Counting(&bytes),
        }
    };
    let driver = Driver::new(
        &mut memory,
        disks,
        device,
        Chip::STANDARD,
        board,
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
        patience: place.patience,
        calls: 0,
        heard: [None; 16],
        count: 0,
        late: (0, 0),
    };
    if !with_disks {
        return script(&mut caller, out);
    }
    let lender = Lender {
        start: data_at,
        above: place.above,
    };
    usb_disk_machine::script(&mut caller, (&lender, &bytes), board, out)
}

/// The keys that the user presses, by the HID Usage Tables: A, B, 5 and the left Shift.
const KEYS: [u8; 4] = [KEY_A, 5, 34, 225];
/// The key that the user presses until it is heard.
const KEY_A: u8 = 4;
/// How long the user of an emulated machine waits before pressing a key again that was not heard, in microseconds.
/// That is longer than `cargo xtask machines` holds a key.
const PATIENCE: u64 = 3_000_000;

/// What happens on every machine. At the start there is a keyboard in one of the controller's own ports.
fn script<M: Machine>(caller: &mut Caller<'_, M>, out: &mut impl Write) -> Result<(), Failure> {
    let [a, b, five, shift] = KEYS;
    let first = typed(caller, out, a)?;
    say(out, "press shift and 5");
    let mut heard = [None; 4];
    for one in &mut heard {
        *one = caller.event(caller.patience)?;
    }
    let together = [
        Act::KeyDown(shift),
        Act::KeyDown(five),
        Act::KeyUp(shift),
        Act::KeyUp(five),
    ];
    // Both go down in this order, and up in any.
    let all = |act| heard.contains(&Some(Event { device: first, act }));
    ensure(
        together.into_iter().all(all),
        "shift and 5 were not heard",
        0,
    )?;
    ensure(
        heard[0].map(|e| e.act) == Some(together[0]),
        "5 came before shift",
        0,
    )?;

    // A key that is held when its keyboard goes away goes up at once.
    say(out, "hold b");
    caller.expect(first, Act::KeyDown(b))?;
    say(out, "take the keyboard out");
    let since = now();
    caller.expect(first, Act::KeyUp(b))?;
    ensure(
        now() - since < 700_000 || caller.by_hand(),
        "the user let go before the driver did",
        0,
    )?;

    say(out, "put the hubs in");
    say(out, "put a keyboard in behind them");
    let second = typed(caller, out, a)?;
    ensure(second > first, "two devices have the same number", 0)?;
    say(out, "take that keyboard out");
    say(out, "put a mouse in behind them");
    let mouse = moved(caller, out)?;
    ensure(mouse > second, "two devices have the same number", 1)?;

    // The same for a button, when the hub before the mouse goes away.
    say(out, "press the left button");
    caller.expect(mouse, Act::ButtonDown(Button::Left))?;
    say(out, "take the hubs out");
    caller.expect(mouse, Act::ButtonUp(Button::Left))?;
    say(out, "put the keyboard back");
    let third = typed(caller, out, a)?;
    ensure(third > mouse, "two devices have the same number", 2)?;

    // Nobody does anything: then there is no reason to call. First the user may still press A again.
    ensure(caller.event(500_000)?.is_none(), "an act of nobody", 1)?;
    let (since, calls) = (now(), caller.calls);
    ensure(caller.event(2_000_000)?.is_none(), "an act of nobody", 0)?;
    let idle = caller.calls - calls;
    let _ = writeln!(
        out,
        "{} calls in all, {idle} in the last {} ms",
        caller.calls,
        (now() - since) / 1000
    );
    // Those are the ones that `Caller::turn` makes without a reason.
    ensure(
        idle <= 4 || caller.pending.is_none(),
        "an idle driver wants to be called",
        idle,
    )?;
    say(out, "all is well");
    Ok(())
}

/// Tells the user something.
pub(crate) fn say(out: &mut impl Write, what: &str) {
    let _ = writeln!(out, "{what}");
}

/// Has the user press A until a keyboard is ready to hear it, and says which one did.
fn typed<M: Machine>(
    caller: &mut Caller<'_, M>,
    out: &mut impl Write,
    key: u8,
) -> Result<u64, Failure> {
    for before in 0..4 {
        say(out, "press a");
        if let Some(event) = caller.event(caller.patience)? {
            ensure(event.act == Act::KeyDown(key), "another key", 0)?;
            caller.expect(event.device, Act::KeyUp(key))?;
            caller.late = (event.device, 2 * before);
            return Ok(event.device);
        }
    }
    Err(Failure("no key was heard", 0))
}

/// Has the user move the mouse until it is ready, and says which one it is.
fn moved<M: Machine>(caller: &mut Caller<'_, M>, out: &mut impl Write) -> Result<u64, Failure> {
    for before in 0..4 {
        say(out, "move the mouse 5 to the right and 3 up");
        if let Some(event) = caller.event(caller.patience)? {
            // A person does not move it so exactly.
            let right = match event.act {
                Act::Moved(x, y) => (x, y) == (5, -3) || caller.by_hand(),
                _ => false,
            };
            ensure(right, "another way", 0)?;
            caller.late = (event.device, before);
            return Ok(event.device);
        }
    }
    Err(Failure("no mouse was heard", 0))
}

/// The caller's loop.
pub(crate) struct Caller<'a, M> {
    pub(crate) driver: Driver<'a, M>,
    pending: Option<(usize, u32)>,
    patience: u64,
    pub(crate) calls: usize,
    /// What was heard and not looked at yet.
    heard: [Option<Event>; 16],
    count: usize,
    /// The device that the user was asked for more than once, and how many acts of that may still come.
    late: (u64, usize),
}

impl<M: Machine> Caller<'_, M> {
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
        let wake = self.driver.wake().unwrap_or(u64::MAX).min(since + most);
        let mut time = since;
        while time < wake && !raised() {
            // SAFETY: this only lets others run. QEMU takes devices out and puts them in only between the turns
            // of an emulated processor.
            unsafe { asm!("yield", options(nomem, nostack, preserves_flags)) };
            time = now();
        }
        self.calls += 1;
        let (heard, count) = (&mut self.heard, &mut self.count);
        self.driver
            .poll(time, |event| {
                if let Some(into) = heard.get_mut(*count) {
                    *into = Some(event);
                }
                *count += 1;
            })
            .map_err(|_| Failure("a fault", self.calls))?;
        ensure(self.count <= self.heard.len(), "too much was heard", 0)
    }

    /// The next act, if there is one before so much time is over.
    pub(crate) fn event(&mut self, patience: u64) -> Result<Option<Event>, Failure> {
        let since = now();
        loop {
            while self.count == 0 && now() - since < patience {
                self.turn()?;
            }
            let event = self.heard[0].take();
            self.heard.rotate_left(1);
            self.count = self.count.saturating_sub(1);
            if !event.is_some_and(|event| self.is_late(event)) {
                return Ok(event);
            }
        }
    }

    /// Whether this is an answer to what the user was asked again. A slow user does the same twice, and the second
    /// time comes when the program has gone on.
    fn is_late(&mut self, event: Event) -> bool {
        let (device, left) = &mut self.late;
        let again = matches!(
            event.act,
            Act::KeyDown(KEY_A) | Act::KeyUp(KEY_A) | Act::Moved(..)
        );
        let late = *left > 0 && event.device == *device && again;
        *left -= usize::from(late);
        late
    }

    /// Whether the user is a person at a real board.
    fn by_hand(&self) -> bool {
        self.patience != PATIENCE
    }

    /// The next act has to be this one. A mouse in a hand also moves a little.
    fn expect(&mut self, device: u64, act: Act) -> Result<(), Failure> {
        let mut event = self.event(self.patience)?;
        while self.by_hand() && matches!(event.map(|e| e.act), Some(Act::Moved(..))) {
            event = self.event(self.patience)?;
        }
        ensure(event == Some(Event { device, act }), "another act", 0)
    }
}
