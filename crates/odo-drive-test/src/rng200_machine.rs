// SPDX-License-Identifier: MIT
//! The driver of a random number generator on emulated machines. The two have models of the chip that are not related. That of the Raspberry Pi 4 stops
//! after 32 KiB, so the driver has to notice that and start it anew.

#![allow(unsafe_code)]

use core::fmt::Write;

use odo_drive_core::{Alone, Registers};
use odo_drive_random::{Drawn, Driver, Rng200, MOST, REGISTERS_LENGTH, ROOM};

use crate::sd_machine::{address, now};
use crate::vectors::{ensure, Failure};

/// How many words are drawn: 80 KiB.
const WORDS: usize = 20_480;

/// Runs everything on the machine with this name. `false` if it has no such chip that is known here.
pub(crate) fn run(name: &str, out: &mut impl Write) -> Result<bool, Failure> {
    let registers = if name.contains("random-pi5") {
        0x10_7d20_8000
    } else if name.contains("random-pi4") {
        0xfe10_4000
    } else {
        return Ok(false);
    };
    let mut memory = [0; ROOM];
    // SAFETY: these are the registers of an RNG200, which nothing else here uses.
    let registers = unsafe { Registers::new(address(registers), REGISTERS_LENGTH, Rng200) };
    let mut driver = Driver::new(&mut memory, Alone(registers));
    let (mut drawn, mut ones, mut failed, mut calls) = (0, 0, 0, 0);
    let since = now();
    while drawn < WORDS {
        while driver.wake().is_some_and(|wake| now() < wake) {}
        let mut words = [0; MOST];
        calls += 1;
        match driver.draw(now(), &mut words) {
            Ok(Drawn::Words(count)) => {
                drawn += count;
                ones += words[..count]
                    .iter()
                    .map(|word| word.count_ones() as usize)
                    .sum::<usize>();
            }
            Ok(Drawn::Failed) => failed += 1,
            Err(_) => return Err(Failure("a fault of the chip", calls)),
        }
        ensure(now() - since < 30_000_000, "too few words", drawn)?;
    }
    let _ = writeln!(
        out,
        "{drawn} random words in {calls} calls, {ones} of their bits are 1, and the chip was started anew {failed} times"
    );
    // Half of the bits, give or take ten times the standard deviation.
    let bits = 32 * drawn;
    let off = (2 * ones).abs_diff(bits);
    ensure(off * off <= 100 * bits, "they are not random", ones)?;
    ensure(failed <= 5, "the chip failed too often", failed)?;
    let _ = writeln!(out, "all is well");
    Ok(true)
}
