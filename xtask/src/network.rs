// SPDX-License-Identifier: MIT
//! Runs the Ethernet driver on two emulated machines, and takes the cable out and puts it back when the program asks
//! for it. What answers there is QEMU's own network, which no other machine is part of.

use std::path::Path;
use std::process::Command;

use crate::user::converse;

/// The names of the machines for the program, and for QEMU.
const MACHINES: [(&str, &str); 2] = [
    ("net-versal", "xlnx-versal-virt"),
    ("net-zynqmp", "xlnx-zcu102"),
];

/// Runs the program on one machine.
fn run(name: &str, machine: &str, program: &Path, work: &Path) -> Result<(), String> {
    let mut command = Command::new("timeout");
    command.args(["60", "qemu-system-aarch64", "-machine", machine]);
    command.args([
        "-m",
        "2G",
        "-audio",
        "none",
        "-nic",
        "user,id=net",
        "-device",
    ]);
    command.arg(format!("loader,cpu-num=0,file={}", program.display()));
    converse(name, command, work, |line| match line {
        "take the cable out" => vec!["set_link net off".to_owned()],
        "put the cable back" => vec!["set_link net on".to_owned()],
        _ => Vec::new(),
    })
}

/// Runs the program on both machines at once.
pub(crate) fn both(program: &Path, work: &Path) -> bool {
    std::thread::scope(|scope| {
        let runs = MACHINES.map(|(name, machine)| {
            scope.spawn(move || {
                let result = run(name, machine, program, work);
                if let Err(why) = &result {
                    eprintln!("{name}: {why}");
                }
                result.is_ok()
            })
        });
        runs.map(|run| run.join().unwrap_or(false)) == [true; 2]
    })
}
