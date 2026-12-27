// SPDX-License-Identifier: MIT
//! Links the cores of the USB driver.

#[path = "../build/core.rs"]
mod core;

/// The type of every core here in Rust: it gets its memory and gives it back.
const RUST: &str = "(memory: *mut u64) -> *mut u64";
/// And in C.
const C: &str = "lean_object *(lean_object *)";

/// The driver of the controller, after its start.
const CONTROLLER: core::Module = core::Module {
    name: "OdoDrive.Xhci.Driver.Impl",
    calls: &[("odo_drive_xhci_step", RUST, C)],
};

/// The judge of a controller.
const JUDGE: core::Module = core::Module {
    name: "OdoDrive.Xhci.Judge.Impl",
    calls: &[("odo_drive_xhci_judge", RUST, C)],
};

/// What a configuration says, which has no call of its own.
const CONFIGURATION: core::Module = core::Module {
    name: "OdoDrive.Usb.Configuration.Impl",
    calls: &[],
};

/// The same for reports.
const REPORT: core::Module = core::Module {
    name: "OdoDrive.Usb.Report.Impl",
    calls: &[],
};

/// Hubs, keyboards and mice.
const DEVICES: core::Module = core::Module {
    name: "OdoDrive.Usb.Devices.Impl",
    calls: &[("odo_drive_usb_step", RUST, C)],
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    core::Core {
        name: "odo_drive_usb",
        modules: &[CONTROLLER, JUDGE, CONFIGURATION, REPORT, DEVICES],
        proofs: &[
            "OdoDrive.Xhci.Driver.Refinement",
            "OdoDrive.Xhci.Judge.Refinement",
            "OdoDrive.Usb.Configuration.Refinement",
            "OdoDrive.Usb.Devices.Refinement",
        ],
    }
    .link()
}
