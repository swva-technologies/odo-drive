// SPDX-License-Identifier: MIT
//! Links the core that plans the windows of a bridge.

#[path = "../build/core.rs"]
mod core;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        name: "odo_drive_bridge",
        modules: &[core::Module {
            name: "OdoDrive.Bridge.Windows.Impl",
            calls: &[(
                "odo_drive_bridge_plan",
                "(memory: *mut u64) -> *mut u64",
                "lean_object *(lean_object *)",
            )],
        }],
        proofs: &["OdoDrive.Bridge.Windows.Refinement"],
    }
    .link()
}
