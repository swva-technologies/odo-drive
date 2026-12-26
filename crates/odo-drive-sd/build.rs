// SPDX-License-Identifier: MIT
//! Links the cores of the SD card driver.

#[path = "../build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        name: "odo_drive_sd",
        module: "OdoDrive.Core.Sdhci",
        proofs: &[
            "OdoDrive.Refinement.Sdhci",
            "OdoDrive.Refinement.SdhciJudge",
        ],
        calls: &[
            (
                "odo_drive_sd_judge",
                "(memory: *mut u64) -> *mut u64",
                "lean_object *(lean_object *)",
            ),
            (
                "odo_drive_sd_step",
                "(memory: *mut u64, what: u64, a: u64, b: u64, count: u64, now: u64) -> *mut u64",
                "lean_object *(lean_object *, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t)",
            ),
            (
                "odo_drive_sd_blocks",
                "(memory: *mut u64) -> *mut u64",
                "lean_object *(lean_object *)",
            ),
        ],
    }
    .link()
}
