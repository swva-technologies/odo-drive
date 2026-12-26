// SPDX-License-Identifier: MIT
//! Links the reader of lists of actions.

#[path = "../build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        name: "odo_drive_actions",
        module: "OdoDrive.Actions.Impl",
        proofs: &["OdoDrive.Actions.Refinement"],
        calls: &[(
            "odo_drive_actions_next",
            "(size: u64, memory: *mut u64) -> *mut u64",
            "lean_object *(uint64_t, lean_object *)",
        )],
    }
    .link()
}
