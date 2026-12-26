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
        module: "OdoDriveTest.Writer",
        proof: "OdoDrive.Refinement.Actions",
        calls: &[(
            "odo_drive_test_list",
            "(size: u64, script: u64, count: u64, memory: *mut u64) -> *mut u64",
            "lean_object *(uint64_t, uint64_t, uint64_t, lean_object *)",
        )],
    }
    .link()?;
    let here = std::env::var("CARGO_MANIFEST_DIR")?;
    println!("cargo::rerun-if-changed={here}/ActionVectors.lean");
    println!("cargo::rerun-if-changed={here}/image.ld");
    let made = Command::new("lake")
        .args(["env", "lean", "--run"])
        .arg(format!("{here}/ActionVectors.lean"))
        .current_dir(Path::new(&here).join("../.."))
        .output()?;
    if !made.status.success() {
        let said = String::from_utf8_lossy(&made.stderr).into_owned();
        return Err(format!("the vectors were not made:\n{said}").into());
    }
    let out = std::env::var("OUT_DIR")?;
    std::fs::write(Path::new(&out).join("actions.vectors"), made.stdout)?;
    if std::env::var("CARGO_CFG_TARGET_OS")? == "none" {
        println!("cargo::rustc-link-arg-bins=-T{here}/image.ld");
    }
    Ok(())
}
