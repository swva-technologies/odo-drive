// SPDX-License-Identifier: MIT
//! What a caller has to do on a Raspberry Pi 4 for the slot of its SD card. Its power and the level of its signals hang on
//! pins that only the firmware reaches, so the firmware is asked through its mailbox.

#![allow(unsafe_code)]

use core::arch::asm;

use odo_drive_sd::Supply;

use crate::sd_machine::{address, now};
use crate::vectors::{ensure, Failure};

/// The registers of the mailboxes: what the firmware says, whether it said something, what it is told, and whether it can be
/// told something.
const HEARD: usize = 0xfe00_b880;
const NOTHING: (usize, u32) = (0xfe00_b898, 1 << 30);
const TOLD: usize = 0xfe00_b8a0;
const FULL: (usize, u32) = (0xfe00_b8b8, 1 << 31);
/// The mailbox for questions about the board.
const CHANNEL: u32 = 8;
/// Where a question lies. The firmware reaches only the first GiB of memory, this program does not lie here, and the
/// caches are off.
const QUESTION: u32 = 0x10_0000;
/// Where the firmware finds the memory, past its own cache.
const FIRMWARE: u32 = 0xc000_0000;

/// How a pin is set up: its number, whether it is driven, whether it is turned around, and whether and how it is pulled.
const GET_CONFIG: u32 = 0x3_0043;
/// The same, with the level to drive it to.
const SET_CONFIG: u32 = 0x3_8043;

/// Gives the slot what the driver says. The board's device tree names the two pins: number 6 is high for power, and
/// number 4 for signals at 1.8 volts.
pub(crate) fn slot(supply: Supply) -> Result<(), Failure> {
    let (power, low) = match supply {
        Supply::Off => (0, 0),
        Supply::High => (1, 0),
        Supply::Low => (1, 1),
    };
    for (pin, level) in [(4, low), (6, power)] {
        // The firmware counts these pins from 128 on.
        let pin = 128 + pin;
        let [_, _, turned, ..] = ask(GET_CONFIG, [pin, 0, 0, 0, 0])?;
        ask(SET_CONFIG, [pin, 1, turned, 0, 0, level])?;
    }
    Ok(())
}

/// Asks the firmware one thing. The first word of its answer is 0 if it did what it was asked.
fn ask<const WORDS: usize>(tag: u32, words: [u32; WORDS]) -> Result<[u32; WORDS], Failure> {
    let silent = Failure("the firmware does not answer", tag as usize);
    let question = |i: usize| address(QUESTION as usize + 4 * i).cast::<u32>();
    let bytes = 4 * WORDS as u32;
    // SAFETY: these addresses are ordinary memory that nothing else uses.
    unsafe {
        for (i, word) in [bytes + 24, 0, tag, bytes, 0].into_iter().enumerate() {
            question(i).write_volatile(word);
        }
        for (i, word) in words.into_iter().chain([0]).enumerate() {
            question(5 + i).write_volatile(word);
        }
    }
    let wait = |(register, bit): (usize, u32)| {
        let since = now();
        // SAFETY: reading this register changes nothing.
        while unsafe { address(register).cast::<u32>().read_volatile() } & bit != 0 {
            if now() - since > 1_000_000 {
                return Err(silent);
            }
        }
        Ok(())
    };
    let message = FIRMWARE | QUESTION | CHANNEL;
    wait(FULL)?;
    // SAFETY: only this function uses the mailbox. The firmware writes no more than the question's own words.
    unsafe {
        asm!("dsb sy", options(nostack, preserves_flags));
        address(TOLD).cast::<u32>().write_volatile(message);
    }
    loop {
        wait(NOTHING)?;
        // SAFETY: as above.
        if unsafe { address(HEARD).cast::<u32>().read_volatile() } == message {
            break;
        }
    }
    let mut answer = words;
    // SAFETY: as above, and the firmware is done with them.
    let whole = unsafe {
        asm!("dsb sy", options(nostack, preserves_flags));
        for (i, word) in answer.iter_mut().enumerate() {
            *word = question(5 + i).read_volatile();
        }
        question(1).read_volatile()
    };
    let good = whole == 0x8000_0000 && answer.first() == Some(&0);
    ensure(good, "the firmware refused a pin", tag as usize)?;
    Ok(answer)
}
