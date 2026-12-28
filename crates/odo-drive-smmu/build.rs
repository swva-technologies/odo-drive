// SPDX-License-Identifier: MIT
//! Links the cores of the driver for an SMMU.

#[path = "../build/core.rs"]
mod core;

/// The type of all cores in Rust: each gets its memory and gives it back.
const RUST: &str = "(memory: *mut u64) -> *mut u64";
/// And in C.
const C: &str = "lean_object *(lean_object *)";

/// The driver after its start, and whether a device has its memory.
const DRIVER: core::Module = core::Module {
    name: "OdoDrive.Smmu.Driver.Impl",
    calls: &[
        ("odo_drive_smmu_step", RUST, C),
        ("odo_drive_smmu_opened", RUST, C),
    ],
};

/// The judge of an SMMU.
const JUDGE: core::Module = core::Module {
    name: "OdoDrive.Smmu.Judge.Impl",
    calls: &[("odo_drive_smmu_judge", RUST, C)],
};

/// What has to happen before an SMMU is shut.
const CLOSING: core::Module = core::Module {
    name: "OdoDrive.Smmu.Closing.Impl",
    calls: &[("odo_drive_smmu_close", RUST, C)],
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        name: "odo_drive_smmu",
        modules: &[DRIVER, JUDGE, CLOSING],
        proofs: &[
            "OdoDrive.Smmu.Driver.Refinement",
            "OdoDrive.Smmu.Judge.Refinement",
            "OdoDrive.Smmu.Closing.Refinement",
        ],
    }
    .link()
}
