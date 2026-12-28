// SPDX-License-Identifier: MIT
//! The driver of a serial port on emulated machines. `ports.rs` of `xtask` sits at the other end of the line: it sends back one more than each byte that it
//! gets.
//!
//! Everything waits for the port's interrupt, or for the time that the driver names. So an interrupt that does not come ends in a failure.

#![allow(unsafe_code)]

use core::fmt::Write;

use odo_drive_core::{Alone, Registers};
use odo_drive_serial::{Driver, Heard, Pl011, Quality, Wishes, REGISTERS_LENGTH, ROOM};

use crate::sd_machine::{address, now, pending};
use crate::vectors::{ensure, Failure};

/// How many bytes go there and back.
const TEXT: usize = 5_000;
/// How many are on their way at a time at most.
const WINDOW: usize = 200;
/// How long the other end may take, in microseconds.
const LIMIT: u64 = 10_000_000;

/// The parts of a machine that a caller has to know.
struct Place {
    registers: usize,
    /// The register that shows its interrupt.
    pending: (usize, u32),
    wishes: Wishes,
}

/// Byte number `i` of the text.
fn text(i: usize) -> u8 {
    (i * 7 + i / 256) as u8
}

/// Runs everything on the machine with this name. `false` if it has no port that is known here.
pub(crate) fn run(name: &str, out: &mut impl Write) -> Result<bool, Failure> {
    let place = if name.contains("serial-virt") {
        Place {
            registers: 0x0900_0000,
            pending: pending(0x0800_0000, 1),
            wishes: Wishes {
                clock: 24_000_000,
                speed: 115_200,
                identity: None,
            },
        }
    } else if name.contains("serial-pi5") {
        Place {
            registers: 0x10_7d00_1000,
            pending: pending(0x10_7fff_9000, 121),
            // The device tree says what it is.
            wishes: Wishes {
                clock: 9_216_000,
                speed: 115_200,
                identity: Some(0x0034_1011),
            },
        }
    } else {
        return Ok(false);
    };
    on(&place, out)?;
    Ok(true)
}

/// Runs everything there.
fn on(place: &Place, out: &mut impl Write) -> Result<(), Failure> {
    let mut memory = [0; ROOM];
    // SAFETY: these are the registers of a PL011, which nothing else here uses.
    let registers = unsafe { Registers::new(address(place.registers), REGISTERS_LENGTH, Pl011) };
    let driver = Driver::new(&mut memory, Alone(registers), place.wishes);
    let mut driver = driver.map_err(|why| {
        let _ = writeln!(out, "{why:?}");
        Failure("the port was refused", 0)
    })?;
    // SAFETY: this address is a register of the interrupt controller, and reading it changes nothing.
    let raised =
        || unsafe { address(place.pending.0).cast::<u32>().read_volatile() } & place.pending.1 != 0;
    let (mut calls, mut interrupts) = (0, 0);
    // One turn: waits until there is a reason to call, or for a moment if there is something new to send.
    let mut turn = |text: &[u8], new: bool, hear: &mut dyn FnMut(Heard)| {
        let since = now();
        let mut called = new;
        while !called {
            let time = now();
            if raised() {
                interrupts += 1;
                called = true;
            } else {
                called = driver.wake().is_none_or(|wake| wake <= time);
                ensure(time - since < LIMIT, "the port says nothing", calls)?;
            }
        }
        calls += 1;
        let sent = driver.poll(now(), text, hear);
        let sent = sent.map_err(|_| Failure("a fault of the port", calls))?;
        Ok::<_, Failure>((sent, driver.ready()))
    };
    while !turn(&[], false, &mut |_| {})?.1 {}
    let _ = writeln!(out, "connect the line");
    let mut greeting = 0;
    while greeting == 0 {
        turn(&[], false, &mut |heard| greeting = heard.byte)?;
    }
    ensure(greeting == b'!', "another greeting", greeting.into())?;
    // How many bytes the port has, how many it was offered, and how many are back.
    let (mut sent, mut offered, mut back) = (0, 0, 0);
    let mut wrong = None;
    while back < TEXT {
        let end = (back + WINDOW).min(TEXT);
        let (new, room) = (end > offered, end - sent);
        offered = end;
        let mut bytes = [0; WINDOW];
        for (i, byte) in bytes[..room].iter_mut().enumerate() {
            *byte = text(sent + i);
        }
        let taken = turn(&bytes[..room], new, &mut |heard| {
            let right = Heard {
                byte: text(back).wrapping_add(1),
                quality: Quality::Good,
                lost: false,
            };
            if heard != right {
                wrong = wrong.or(Some(back));
            }
            back += 1;
        })?;
        sent += taken.0;
    }
    if let Some(at) = wrong {
        return Err(Failure("another byte came back", at));
    }
    let _ = writeln!(out, "send a break");
    let mut quality = None;
    while quality.is_none() {
        turn(&[], false, &mut |heard| quality = Some(heard.quality))?;
    }
    ensure(quality == Some(Quality::Break), "that was no break", 0)?;
    let _ = writeln!(
        out,
        "{TEXT} bytes went there and back in {calls} calls, {interrupts} of them after an interrupt"
    );
    ensure(interrupts != 0, "there was no interrupt", calls)?;
    let _ = writeln!(out, "all is well");
    Ok(())
}
