// SPDX-License-Identifier: MIT
//! Links the cores of the NVMe driver.

#[path = "../build/core.rs"]
mod core;

/// The type of both cores in Rust: each gets its memory and gives it back.
const RUST: &str = "(memory: *mut u64) -> *mut u64";
/// And in C.
const C: &str = "lean_object *(lean_object *)";

/// The driver after its start.
const DRIVER: core::Module = core::Module {
    name: "OdoDrive.Nvme.Driver.Impl",
    calls: &[("odo_drive_nvme_step", RUST, C)],
};

/// The judge of a controller.
const JUDGE: core::Module = core::Module {
    name: "OdoDrive.Nvme.Judge.Impl",
    calls: &[("odo_drive_nvme_judge", RUST, C)],
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        name: "odo_drive_nvme",
        modules: &[DRIVER, JUDGE],
        proofs: &[
            "OdoDrive.Nvme.Driver.Refinement",
            "OdoDrive.Nvme.Judge.Refinement",
        ],
    }
    .link()
}
