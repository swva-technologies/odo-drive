// SPDX-License-Identifier: MIT
//! Links the core that writes lists by a script, and makes the vectors from the specification on every
//! build, so that they cannot be older than it.

#[path = "../build/core.rs"]
mod core;

use std::error::Error;
use std::path::Path;
use std::process::Command;

fn main() -> Result<(), Box<dyn Error>> {
    core::Core {
        name: "odo_drive_test",
        modules: &[core::Module {
            name: "OdoDriveTest.Writer.Impl",
            calls: &[(
                "odo_drive_test_list",
                "(size: u64, script: u64, count: u64, memory: *mut u64) -> *mut u64",
                "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
            )],
        }],
        // The last one is no proof, but the scripts below need it.
        proofs: &["OdoDrive.Actions.Refinement", "OdoDriveTest.Dice.Spec"],
    }
    .link()?;
    let here = std::env::var("CARGO_MANIFEST_DIR")?;
    make_vectors(&here, "ActionVectors", "actions.vectors")?;
    make_vectors(&here, "SdVectors", "sd.vectors")?;
    make_vectors(&here, "XhciVectors", "xhci.vectors")?;
    make_vectors(&here, "UsbVectors", "usb.vectors")?;
    make_vectors(&here, "UsbVectors disk", "usb-disk.vectors")?;
    make_vectors(&here, "GemVectors", "gem.vectors")?;
    make_vectors(&here, "NvmeVectors", "nvme.vectors")?;
    make_vectors(&here, "BridgeVectors", "bridge.vectors")?;
    make_vectors(&here, "SmmuVectors", "smmu.vectors")?;
    make_vectors(&here, "Pl011Vectors", "pl011.vectors")?;
    make_vectors(&here, "Rng200Vectors", "rng200.vectors")?;
    if std::env::var("CARGO_CFG_TARGET_OS")? == "none" {
        let script = if std::env::var_os("CARGO_FEATURE_BOARD").is_some() {
            "board.ld"
        } else if std::env::var_os("CARGO_FEATURE_HIGH").is_some() {
            "high.ld"
        } else {
            "image.ld"
        };
        println!("cargo::rustc-link-arg-bins=-T{here}/{script}");
        println!("cargo::rerun-if-changed={here}/{script}");
    }
    Ok(())
}

/// Runs a script of Lean that prints vectors, with the arguments after its name, and keeps them.
fn make_vectors(here: &str, script: &str, name: &str) -> Result<(), Box<dyn Error>> {
    let mut words = script.split(' ');
    let script = format!("{here}/{}.lean", words.next().unwrap_or_default());
    println!("cargo::rerun-if-changed={script}");
    let made = Command::new("lake")
        .args(["env", "lean", "--run", &script])
        .args(words)
        .current_dir(Path::new(here).join("../.."))
        .output()?;
    if !made.status.success() {
        let said = String::from_utf8_lossy(&made.stderr).into_owned();
        return Err(format!("{name} was not made:\n{said}").into());
    }
    let out = std::env::var("OUT_DIR")?;
    std::fs::write(Path::new(&out).join(name), made.stdout)?;
    Ok(())
}
