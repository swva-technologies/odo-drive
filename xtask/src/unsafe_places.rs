// SPDX-License-Identifier: MIT
//! Holds `unsafe` to a list of files, and each to a number of uses, by what the compiler reports. More
//! uses, or fewer, change the list in the same pull request, so that a review sees it.
//!
//! The compiler's lint `unsafe_code` is made to speak even where a file allows it. It covers blocks,
//! functions, implementations, inline assembly at the top level, and attributes that name a symbol.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

/// Each file, and how many uses the compiler sees in it. `None` is for the parts of the test program that
/// run on the bare machine: they may have any number.
const ALLOWED: &[(&str, Option<usize>)] = &[
    // The face of the shared core, with the declaration that its build script writes.
    ("odo-drive-core: calls.rs", Some(1)),
    ("crates/odo-drive-core/src/actions.rs", Some(1)),
    // Barriers, registers and shared memory.
    ("crates/odo-drive-core/src/barriers.rs", Some(2)),
    ("crates/odo-drive-core/src/registers.rs", Some(4)),
    ("crates/odo-drive-core/src/shared.rs", Some(4)),
    // The faces of the SD card driver's cores.
    ("odo-drive-sd: calls.rs", Some(1)),
    ("crates/odo-drive-sd/src/cores.rs", Some(4)),
    // The faces of the USB driver's cores.
    ("odo-drive-usb: calls.rs", Some(1)),
    ("crates/odo-drive-usb/src/cores.rs", Some(4)),
    // Where a controller says that its registers are.
    ("crates/odo-drive-usb/src/registers.rs", Some(3)),
    // The faces of the Ethernet driver's cores.
    ("odo-drive-net: calls.rs", Some(1)),
    ("crates/odo-drive-net/src/cores.rs", Some(2)),
    // The faces of the NVMe driver's cores.
    ("odo-drive-nvme: calls.rs", Some(1)),
    ("crates/odo-drive-nvme/src/cores.rs", Some(2)),
    // The face of the core for the windows of a bridge.
    ("odo-drive-bridge: calls.rs", Some(1)),
    ("crates/odo-drive-bridge/src/cores.rs", Some(1)),
    // The faces of the cores for an SMMU.
    ("odo-drive-smmu: calls.rs", Some(1)),
    ("crates/odo-drive-smmu/src/cores.rs", Some(4)),
    // The faces of the cores for a serial port, and that of the core for random numbers.
    ("odo-drive-serial: calls.rs", Some(1)),
    ("crates/odo-drive-serial/src/cores.rs", Some(2)),
    ("odo-drive-random: calls.rs", Some(1)),
    ("crates/odo-drive-random/src/cores.rs", Some(1)),
    // The test program, which is never part of a product.
    ("odo-drive-test: calls.rs", Some(1)),
    ("crates/odo-drive-test/src/lists.rs", Some(1)),
    ("crates/odo-drive-test/src/memory.rs", Some(1)),
    ("crates/odo-drive-test/src/sd_measure.rs", Some(4)),
    ("crates/odo-drive-test/src/sd_machine.rs", None),
    ("crates/odo-drive-test/src/pi4.rs", None),
    ("crates/odo-drive-test/src/usb_machine.rs", None),
    ("crates/odo-drive-test/src/net_machine.rs", None),
    ("crates/odo-drive-test/src/net_measure.rs", Some(4)),
    ("crates/odo-drive-test/src/nvme_machine.rs", None),
    ("crates/odo-drive-test/src/pcie1.rs", None),
    ("crates/odo-drive-test/src/smmu_machine.rs", None),
    ("crates/odo-drive-test/src/pl011_machine.rs", None),
    ("crates/odo-drive-test/src/rng200_machine.rs", None),
    ("crates/odo-drive-test/src/nvme_measure.rs", Some(6)),
    ("crates/odo-drive-test/src/constant.rs", Some(6)),
    ("crates/odo-drive-test/src/bare_metal.rs", None),
    ("crates/odo-drive-test/src/semihosting.rs", None),
    ("crates/odo-drive-test/src/serial.rs", None),
];

/// What is compiled: everything here, and what runs on the target there, because each leaves out code of
/// the other.
const BUILDS: [&str; 3] = [
    "--workspace --all-targets",
    "-p odo-drive-test --features usb --target aarch64-unknown-none-softfloat",
    "-p odo-drive-core -p odo-drive-sd -p odo-drive-usb -p odo-drive-net -p odo-drive-nvme -p odo-drive-bridge -p odo-drive-smmu -p odo-drive-serial -p odo-drive-random -p odo-drive-test --target aarch64-unknown-none-softfloat",
];

/// Runs the check on the tree at `root`.
pub(crate) fn check(root: &Path) -> bool {
    println!("$ cargo check, with every use of unsafe reported");
    let mut places = BTreeSet::new();
    for build in BUILDS {
        match reported(root, build) {
            Ok(found) => places.extend(found),
            Err(why) => {
                eprintln!("{why}");
                return false;
            }
        }
    }
    let faults = compare(&places);
    for fault in &faults {
        eprintln!("{fault}");
    }
    faults.is_empty()
}

/// Every place, as `file:line:column`, where the compiler sees `unsafe`.
fn reported(root: &Path, build: &str) -> Result<Vec<String>, String> {
    let output = Command::new("cargo")
        .args("check --locked --message-format short --target-dir target/unsafe".split(' '))
        .args(build.split(' '))
        .env("RUSTFLAGS", "--force-warn unsafe_code")
        .current_dir(root)
        .output()
        .map_err(|error| format!("cargo did not start: {error}"))?;
    let said = String::from_utf8_lossy(&output.stderr);
    if !output.status.success() {
        return Err(format!("the code does not compile:\n{said}"));
    }
    Ok(said.lines().filter_map(place).collect())
}

/// The place that a line of the compiler's short messages names. Any warning counts: this code has no
/// other, or clippy would refuse it.
fn place(line: &str) -> Option<String> {
    let (place, _) = line.split_once(": warning: ")?;
    // What a build script wrote lies in a directory with the crate's name and a hash.
    let generated = place.split_once("/build/").and_then(|(_, rest)| {
        let (directory, file) = rest.split_once("/out/")?;
        let (name, _) = directory.rsplit_once('-')?;
        Some(format!("{name}: {file}"))
    });
    Some(generated.unwrap_or_else(|| place.to_owned()))
}

/// What differs from the list.
fn compare(places: &BTreeSet<String>) -> Vec<String> {
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for place in places {
        // Without the line and the column.
        let file = place.rsplitn(3, ':').last().unwrap_or(place);
        *counts.entry(file).or_default() += 1;
    }
    let mut faults = Vec::new();
    for (file, allowed) in ALLOWED {
        match (counts.remove(file), allowed) {
            (None, _) => faults.push(format!(
                "{file}: it is on the list and has no unsafe, or was not read"
            )),
            (Some(found), Some(allowed)) if found != *allowed => faults.push(format!(
                "{file}: {found} uses of unsafe, and the list says {allowed}"
            )),
            _ => {}
        }
    }
    let others = counts.keys();
    faults.extend(others.map(|file| format!("{file}: unsafe is not allowed here")));
    faults
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_place_is_read_from_a_message() {
        let line = "crates/a/src/b.rs:1:2: warning: usage of an `unsafe` block";
        assert_eq!(place(line).as_deref(), Some("crates/a/src/b.rs:1:2"));
        let line = "/x/target/debug/build/odo-a-0123/out/calls.rs:2:1: warning: usage";
        assert_eq!(place(line).as_deref(), Some("odo-a: calls.rs:2:1"));
        assert_eq!(place("warning: `a` generated 2 warnings"), None);
    }
}
