// SPDX-License-Identifier: MIT
//! Runs the Ethernet driver on three emulated machines, and takes the cable out and puts it back when the program asks
//! for it. What answers there is QEMU's own network, which no other machine is part of. The third is the emulated
//! Raspberry Pi 5. There the program for a real board runs too, as it is.

use std::path::Path;
use std::process::Command;

use crate::machines::raspi5b;
use crate::user::converse;

/// The names of the machines for the program, and what QEMU gets for them.
const MACHINES: [(&str, &str); 4] = [
    ("net-versal", "-machine xlnx-versal-virt -m 2G"),
    ("net-zynqmp", "-machine xlnx-zcu102 -m 2G"),
    ("net-rp1-emulated", PI),
    (BOARD, PI),
];
/// The emulated Raspberry Pi 5, for QEMU. It starts as the firmware leaves a real one with `pciex4_reset=0`: with the
/// way to the chip RP1 open.
const PI: &str = "-machine raspi5b,pcie2-preinit=on -m 4G";
/// The run of the program for a real board.
const BOARD: &str = "net-rp1-as-on-a-board";

/// Runs the program on one machine.
fn run(name: &str, machine: &str, program: &Path, work: &Path) -> Result<(), String> {
    let mut command = Command::new("timeout");
    command.arg("60").arg(if machine == PI {
        raspi5b()
    } else {
        "qemu-system-aarch64".into()
    });
    command.args(machine.split(' '));
    command.args(["-nic", "user,id=net"]);
    if machine != PI {
        command.args(["-audio", "none"]);
    }
    let board = name == BOARD;
    if board {
        command.arg("-kernel").arg(program);
    } else {
        command.arg("-device");
        command.arg(format!("loader,cpu-num=0,file={}", program.display()));
    }
    converse(name, board, command, work, |line| match line {
        "take the cable out" => vec!["set_link net off".to_owned()],
        "put the cable back" => vec!["set_link net on".to_owned()],
        _ => Vec::new(),
    })
}

/// Runs the program on all machines at once, and `kernel`, which is the one for a real board.
pub(crate) fn all(program: &Path, kernel: &Path, work: &Path) -> bool {
    std::thread::scope(|scope| {
        let runs = MACHINES.map(|(name, machine)| {
            let program = if name == BOARD { kernel } else { program };
            scope.spawn(move || {
                let result = run(name, machine, program, work);
                if let Err(why) = &result {
                    eprintln!("{name}: {why}");
                }
                result.is_ok()
            })
        });
        runs.map(|run| run.join().unwrap_or(false)) == [true; 4]
    })
}
