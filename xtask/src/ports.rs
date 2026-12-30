// SPDX-License-Identifier: MIT
//! Runs the drivers of a serial port and of a random number generator, each on two emulated machines, and sits at the other end of the serial line.

use std::io::{Read, Write};
use std::os::unix::net::UnixStream;
use std::path::Path;
use std::process::Command;

use crate::machines::{raspi5b, PI};
use crate::user::converse;

/// The names of the machines for the program, and what QEMU gets for them. The two Raspberry Pis have models of the random number generator that are
/// not related.
const MACHINES: [(&str, &str); 4] = [
    ("serial-virt", "-machine virt -cpu cortex-a76 -m 128M"),
    ("serial-pi5", PI),
    ("random-pi4", "-machine raspi4b -m 2G"),
    ("random-pi5", PI),
];

/// Sits at the other end of the line: greets, and sends back one more than each byte that comes, until the line is gone.
fn answer(mut line: UnixStream) -> std::io::Result<()> {
    line.write_all(b"!")?;
    let mut bytes = [0; 4096];
    loop {
        let count = line.read(&mut bytes)?;
        if count == 0 {
            return Ok(());
        }
        for byte in &mut bytes[..count] {
            *byte = byte.wrapping_add(1);
        }
        line.write_all(&bytes[..count])?;
    }
}

/// Runs the program on one machine.
fn run(name: &str, machine: &str, program: &Path, work: &Path) -> Result<(), String> {
    let mut command = Command::new("timeout");
    command
        .arg(crate::EMULATED_SECONDS)
        .arg(if name == "serial-virt" {
            "qemu-system-aarch64".into()
        } else {
            raspi5b()
        });
    command.args(machine.split(' '));
    let line = work.join(format!("{name}-line"));
    if name.starts_with("serial") {
        command.arg("-chardev").arg(format!(
            "socket,id=line,path={},server=on,wait=off",
            line.display()
        ));
        command.args(["-serial", "chardev:line"]);
    }
    if name == "serial-virt" {
        command.arg("-kernel").arg(program);
    } else {
        command.arg("-device");
        command.arg(format!("loader,cpu-num=0,file={}", program.display()));
    }
    converse(name, false, command, work, |said| match said {
        "connect the line" => {
            // If this fails, the program hears nothing and says so.
            match UnixStream::connect(&line) {
                Ok(line) => drop(std::thread::spawn(move || answer(line))),
                Err(error) => eprintln!("{name}: {error}"),
            }
            Vec::new()
        }
        "send a break" => vec!["chardev-send-break line".to_owned()],
        _ => Vec::new(),
    })
}

/// Runs the program on all machines at once.
pub(crate) fn all(program: &Path, work: &Path) -> bool {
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
        runs.map(|run| run.join().unwrap_or(false)) == [true; 4]
    })
}
