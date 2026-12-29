// SPDX-License-Identifier: MIT
//! Links the core of the driver for a random number generator.

#[path = "../build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        name: "odo_drive_random",
        modules: &[core::Module {
            name: "OdoDrive.Rng200.Driver.Impl",
            calls: &[(
                "odo_drive_rng200_step",
                "(memory: *mut u64) -> *mut u64",
                "lean_object *(lean_object *)",
            )],
        }],
        proofs: &["OdoDrive.Rng200.Driver.Refinement"],
    }
    .link()
}
