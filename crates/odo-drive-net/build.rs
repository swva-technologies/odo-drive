// SPDX-License-Identifier: MIT
//! Links the cores of the Ethernet driver.

#[path = "../build/core.rs"]
mod core;

/// The type of both cores in Rust: each gets its memory and gives it back.
const RUST: &str = "(memory: *mut u64) -> *mut u64";
/// And in C.
const C: &str = "lean_object *(lean_object *)";

/// The driver after its start.
const DRIVER: core::Module = core::Module {
    name: "OdoDrive.Gem.Driver.Impl",
    calls: &[("odo_drive_gem_step", RUST, C)],
};

/// The judge of a controller.
const JUDGE: core::Module = core::Module {
    name: "OdoDrive.Gem.Judge.Impl",
    calls: &[("odo_drive_gem_judge", RUST, C)],
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        name: "odo_drive_net",
        modules: &[DRIVER, JUDGE],
        proofs: &[
            "OdoDrive.Gem.Driver.Refinement",
            "OdoDrive.Gem.Judge.Refinement",
        ],
    }
    .link()
}
