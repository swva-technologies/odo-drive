// SPDX-License-Identifier: MIT
//! Links the cores of the driver for a serial port.

#[path = "../build/core.rs"]
mod core;

/// The type of both cores in Rust: each gets its memory and gives it back.
const RUST: &str = "(memory: *mut u64) -> *mut u64";
/// And in C.
const C: &str = "lean_object *(lean_object *)";

/// The driver after its start.
const DRIVER: core::Module = core::Module {
    name: "OdoDrive.Pl011.Driver.Impl",
    calls: &[("odo_drive_pl011_step", RUST, C)],
};

/// The judge of a port.
const JUDGE: core::Module = core::Module {
    name: "OdoDrive.Pl011.Judge.Impl",
    calls: &[("odo_drive_pl011_judge", RUST, C)],
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        name: "odo_drive_serial",
        modules: &[DRIVER, JUDGE],
        proofs: &[
            "OdoDrive.Pl011.Driver.Refinement",
            "OdoDrive.Pl011.Judge.Refinement",
        ],
    }
    .link()
}
