// SPDX-License-Identifier: MIT
//! Test program. It is never part of a product.
//!
//! It runs on the host and as a bare-metal program under QEMU, and does the same in both:
//!
//! * replays what the specification of the action lists says against the linked cores (`lists`);
//! * does the same for the drivers of SD cards (`sd`), of USB (`usb`), of Ethernet (`net`) and of NVMe disks
//!   (`nvme`), with their judges, for the windows of a bridge (`bridge`), for an SMMU (`smmu`), and for a serial
//!   port and random numbers (`plain`);
//! * carries out lists on a machine that answers each read with another value, and checks each step
//!   (`hostile`);
//! * runs the whole SD card driver with controllers and cards that lie, stall and go away (`sd_hostile`);
//! * does the same with the whole USB driver, controllers and devices (`usb_hostile`), with the whole Ethernet driver
//!   (`net_hostile`), the whole NVMe driver (`nvme_hostile`) the whole driver of an SMMU (`smmu_hostile`),
//!   that of a serial port (`pl011_hostile`) and that of a random number generator (`rng200_hostile`);
//! * uses registers and shared memory in ordinary memory, and outside of it (`memory`);
//! * reads a small device tree (`tree`).
//!
//! The bare-metal form also reads a register of QEMU's machine that changes with each read, and counts
//! instructions. `cargo xtask image` runs both.

#![cfg_attr(target_os = "none", no_std, no_main)]

#[cfg(target_os = "none")]
mod bare_metal;
mod bridge;
mod constant;
mod dice;
mod hostile;
mod lists;
mod lone;
mod memory;
mod net;
mod net_hostile;
#[cfg(target_os = "none")]
mod net_machine;
mod net_measure;
#[cfg(target_os = "none")]
mod net_packets;
mod net_written;
mod nvme;
mod nvme_hostile;
#[cfg(target_os = "none")]
mod nvme_machine;
mod nvme_measure;
mod nvme_written;
#[cfg(target_os = "none")]
mod pcie1;
#[cfg(target_os = "none")]
mod pi4;
mod pl011_hostile;
#[cfg(target_os = "none")]
mod pl011_machine;
mod plain;
mod plain_measure;
mod rng200_hostile;
#[cfg(target_os = "none")]
mod rng200_machine;
mod sd;
mod sd_hostile;
#[cfg(target_os = "none")]
mod sd_machine;
mod sd_measure;
mod sd_written;
mod smmu;
mod smmu_hostile;
#[cfg(target_os = "none")]
mod smmu_machine;
mod smmu_measure;
mod tree;
mod usb;
#[cfg(target_os = "none")]
mod usb_disk_machine;
mod usb_hostile;
#[cfg(target_os = "none")]
mod usb_machine;
mod usb_measure;
mod usb_stick;
mod usb_world;
mod vectors;
mod written;

/// Runs everything that both forms do. The answer is how many vectors agreed: of lists, of the SD card driver, of
/// the driver of an xHCI controller, of USB devices, of a USB disk, of the Ethernet driver, of the NVMe driver, of the
/// windows of a bridge, of the driver of an SMMU, of that of a serial port and of that of a random number generator.
fn all() -> Result<[usize; 11], vectors::Failure> {
    let agreed = lists::replay::<lists::Linked>()?;
    lists::replay::<lists::Written>()?;
    hostile::check()?;
    memory::check()?;
    tree::check()?;
    sd_hostile::check()?;
    usb_hostile::check()?;
    net_hostile::check()?;
    nvme_hostile::check()?;
    smmu_hostile::check()?;
    pl011_hostile::check()?;
    rng200_hostile::check()?;
    Ok([
        agreed,
        sd::replay()?,
        usb::controller()?,
        usb::devices()?,
        usb::disk()?,
        net::replay()?,
        nvme::replay()?,
        bridge::replay()?,
        smmu::replay()?,
        plain::replay()?,
        plain::random()?,
    ])
}

/// Says how many vectors agreed.
fn say(out: &mut impl core::fmt::Write, agreed: [usize; 11]) {
    let of = [
        "lists of actions",
        "SD card driver",
        "driver of an xHCI controller",
        "devices behind USB",
        "USB disk",
        "Ethernet driver",
        "NVMe driver",
        "windows of a bridge",
        "driver of an SMMU",
        "driver of a serial port",
        "driver of a random number generator",
    ];
    for (of, agreed) in of.into_iter().zip(agreed) {
        let _ = writeln!(out, "{of}: {agreed} vectors agree with the specification");
    }
}

#[cfg(not(target_os = "none"))]
fn main() -> Result<(), vectors::Failure> {
    let mut out = String::new();
    say(&mut out, all()?);
    print!("{out}");
    // Nothing is counted here, but both versions have to do the same.
    sd_measure::measure(&mut String::new(), || 0)?;
    usb_measure::measure(&mut String::new(), || 0)?;
    net_measure::measure(&mut String::new(), || 0)?;
    nvme_measure::measure(&mut String::new(), || 0)?;
    bridge::measure(&mut String::new(), || 0)?;
    smmu_measure::measure(&mut String::new(), || 0)?;
    plain_measure::measure(&mut String::new(), || 0)?;
    println!("hostile devices, registers and shared memory: as they should be");
    Ok(())
}
