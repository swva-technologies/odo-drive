// SPDX-License-Identifier: MIT
//! Test program. It is never part of a product.
//!
//! It runs on the host and as a bare-metal program under QEMU, and does the same in both:
//!
//! * replays what the specification of the action lists says against the linked cores (`lists`);
//! * does the same for the SD card driver and its judge (`sd`);
//! * carries out lists on a machine that answers each read with another value, and checks each step
//!   (`hostile`);
//! * runs the whole SD card driver with controllers and cards that lie, stall and go away (`sd_hostile`);
//! * uses registers and shared memory in ordinary memory, and outside of it (`memory`).
//!
//! The bare-metal form also reads a register of QEMU's machine that changes with each read, and counts
//! instructions. `cargo xtask image` runs both.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod bare_metal;
mod hostile;
mod lists;
mod memory;
mod sd;
mod sd_hostile;
#[cfg(target_os = "none")]
mod sd_machine;
mod sd_measure;
mod sd_written;
#[cfg(target_os = "none")]
mod usb_machine;
mod vectors;
mod written;

/// Runs everything that both forms do. The answer is how many vectors agreed, of lists and of the SD card
/// driver.
fn all() -> Result<[usize; 2], vectors::Failure> {
    let agreed = lists::replay::<lists::Linked>()?;
    lists::replay::<lists::Written>()?;
    hostile::check()?;
    memory::check()?;
    sd_hostile::check()?;
    Ok([agreed, sd::replay()?])
}

#[cfg(not(target_os = "none"))]
fn main() -> Result<(), vectors::Failure> {
    let [lists, sd] = all()?;
    println!("lists of actions: {lists} vectors agree with the specification");
    println!("SD card driver: {sd} vectors agree with the specification");
    // Nothing is counted here, but both versions have to do the same.
    sd_measure::measure(&mut String::new(), || 0)?;
    println!("hostile devices, registers and shared memory: as they should be");
    Ok(())
}
