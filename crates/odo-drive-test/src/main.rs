// SPDX-License-Identifier: MIT
//! Test program. It is never part of a product.
//!
//! It runs on the host and as a bare-metal program under QEMU, and does the same in both:
//!
//! * replays what the specification of the action lists says against the linked cores (`lists`);
//! * carries out lists on a machine that answers each read with another value, and checks each step
//!   (`hostile`);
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
mod vectors;
mod written;

/// Runs everything that both forms do. The answer is how many vectors agreed.
fn all() -> Result<usize, vectors::Failure> {
    let agreed = lists::replay::<lists::Linked>()?;
    lists::replay::<lists::Written>()?;
    hostile::check()?;
    memory::check()?;
    Ok(agreed)
}

#[cfg(not(target_os = "none"))]
fn main() -> Result<(), vectors::Failure> {
    let agreed = all()?;
    println!("lists of actions: {agreed} vectors agree with the specification");
    println!("hostile memory, registers and shared memory: as they should be");
    Ok(())
}
