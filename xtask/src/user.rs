// SPDX-License-Identifier: MIT
//! Runs the USB driver on emulated machines, and plays the user: it presses keys, moves the mouse, and takes
//! devices out and puts them in, when the program asks for it.
//!
//! One is QEMU's `virt` with an xHCI controller on PCI. Another is `xlnx-versal-virt`, whose controller sits
//! inside of a DWC3 and takes only two devices. The third is the emulated Raspberry Pi 5, with each of the two
//! controllers in its chip RP1.

use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};

use crate::machines::{order, raspi5b, PI};

/// A machine, and where the user plugs things in.
struct Machine {
    name: &'static str,
    /// What QEMU gets for it, without the program.
    arguments: &'static str,
    /// Whether it is the emulated Raspberry Pi 5, which no other QEMU has.
    pi: bool,
    /// Whether the program is a kernel there. Otherwise a device loads it.
    kernel: bool,
    /// The bus of the controller.
    bus: &'static str,
    /// The controller's port for the first keyboard.
    port: &'static str,
    /// The ports for the hubs, each behind the one before.
    hubs: &'static [&'static str],
    /// The port behind them all.
    behind: &'static str,
}

/// All of them.
const MACHINES: [Machine; 4] = [
    Machine {
        name: "usb-virt",
        // The card reader is there to be left alone.
        arguments: "-machine virt,highmem=off -cpu cortex-a76 -m 128M -nic none \
             -device qemu-xhci,id=x,addr=1 -device usb-ccid,bus=x.0,port=4",
        pi: false,
        kernel: true,
        bus: "x.0",
        port: "2",
        hubs: &["2", "2.3"],
        behind: "2.3.8",
    },
    Machine {
        name: "usb-versal",
        arguments: "-machine xlnx-versal-virt -m 2G",
        pi: false,
        kernel: false,
        bus: "usb-bus.0",
        port: "1",
        hubs: &["1"],
        behind: "1.2",
    },
    Machine {
        name: "usb-rp1-emulated-first",
        arguments: PI,
        pi: true,
        kernel: false,
        bus: "usb-bus.0",
        port: "2",
        hubs: &["1", "1.3"],
        behind: "1.3.8",
    },
    Machine {
        name: "usb-rp1-emulated-second",
        arguments: PI,
        pi: true,
        kernel: false,
        bus: "usb-bus.1",
        port: "1",
        hubs: &["2", "2.3"],
        behind: "2.3.8",
    },
];

impl Machine {
    /// Puts something in.
    fn add(&self, what: &str, name: &str, port: &str) -> String {
        let bus = self.bus;
        format!("device_add {what},id={name},bus={bus},port={port}")
    }

    /// What the user does when the program says this. Each number of a mouse's buttons has one bit for each.
    fn orders(&self, line: &str) -> Vec<String> {
        let one = |order: &str| vec![order.to_owned()];
        match line {
            "press a" => one("sendkey a"),
            "press shift and 5" => one("sendkey shift-5"),
            // It is out before the second is over.
            "hold b" => one("sendkey b 1000"),
            "take the keyboard out" => one("device_del key"),
            "put the hubs in" => {
                let hubs = self.hubs.iter().enumerate();
                hubs.map(|(i, port)| self.add("usb-hub", &format!("hub{i}"), port))
                    .collect()
            }
            "put a keyboard in behind them" => vec![self.add("usb-kbd", "far", self.behind)],
            "take that keyboard out" => one("device_del far"),
            "put a mouse in behind them" => vec![self.add("usb-mouse", "mouse", self.behind)],
            "move the mouse 5 to the right and 3 up" => one("mouse_move 5 -3"),
            "press the left button" => one("mouse_button 1"),
            "take the hubs out" => one("device_del hub0"),
            "put the keyboard back" => vec![self.add("usb-kbd", "key", self.port)],
            _ => Vec::new(),
        }
    }

    /// Runs the program on it.
    fn run(&self, program: &Path, work: &Path) -> Result<(), String> {
        let mut command = Command::new("timeout");
        command.arg(crate::EMULATED_SECONDS).arg(if self.pi {
            raspi5b()
        } else {
            "qemu-system-aarch64".into()
        });
        // The only thread has to find time to take a device out while the processor waits.
        command.args(["-accel", "tcg,thread=single"]);
        command.args(self.arguments.split_whitespace());
        let first = format!("usb-kbd,id=key,bus={},port={}", self.bus, self.port);
        command.args(["-device", &first]);
        let program = program.display().to_string();
        if self.kernel {
            command.args(["-kernel", &program]);
        } else {
            command.args(["-device", &format!("loader,cpu-num=0,file={program}")]);
        }
        converse(self.name, false, command, work, |line| self.orders(line))
    }
}

/// Runs a program that asks for things, and does what `orders` says at each line. It has to end with the line
/// "all is well". The program for a real board says that and does not stop, so this stops the machine.
pub(crate) fn converse(
    name: &str,
    board: bool,
    mut command: Command,
    work: &Path,
    orders: impl Fn(&str) -> Vec<String>,
) -> Result<(), String> {
    let said = |error: std::io::Error| error.to_string();
    let monitor = work.join(name);
    let serial = if board { "chardev:out" } else { "none" };
    command.args(["-display", "none", "-serial", serial]);
    command.args(["-chardev", "stdio,id=out", "-monitor"]);
    command.arg(format!("unix:{},server=on,wait=off", monitor.display()));
    if !board {
        command.arg("-semihosting-config");
        command.arg(format!("enable=on,target=native,chardev=out,arg={name}"));
    }
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|error| format!("QEMU did not start: {error}"))?;
    let (mut well, mut once) = (false, false);
    // Without the monitor QEMU has ended. What the program said before that says why, so it is read to its end.
    let mut refused = None;
    for line in BufReader::new(child.stdout.take().ok_or("no output")?).lines() {
        let line = line.map_err(said)?;
        let line = line.trim();
        println!("{name}: {line}");
        well = line == "all is well";
        for one in orders(line) {
            if let Err(error) = order(&monitor, &one) {
                refused.get_or_insert(format!("\"{one}\" was not carried out: {error}"));
            }
        }
        // The program itself says "all is well" once, and what runs it on a board once more.
        if board && (line == "it failed" || well && std::mem::replace(&mut once, true)) {
            order(&monitor, "quit").map_err(said)?;
        }
    }
    let status = child.wait().map_err(said)?;
    match refused {
        None if status.success() && well => Ok(()),
        None => Err(format!("the program failed: {status}")),
        Some(refused) => Err(format!("the program failed: {status}, and {refused}")),
    }
}

/// Runs the program on all machines at once.
pub(crate) fn all(program: &Path, work: &Path) -> bool {
    std::thread::scope(|scope| {
        let runs = MACHINES.map(|machine| {
            scope.spawn(move || {
                let result = machine.run(program, work);
                if let Err(why) = &result {
                    eprintln!("{}: {why}", machine.name);
                }
                result.is_ok()
            })
        });
        runs.map(|run| run.join().unwrap_or(false)) == [true; 4]
    })
}
