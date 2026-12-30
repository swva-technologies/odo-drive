// SPDX-License-Identifier: MIT
//! Runs the USB driver with disks on emulated machines. It takes a disk out while it is used, puts it in behind a hub, adds another, and
//! compares both with what had to come of them.
//!
//! The machines are those of `user.rs`: an xHCI controller of QEMU on PCI, the one inside of a DWC3 of `xlnx-versal-virt`, which
//! takes only two devices, and both controllers of the emulated Raspberry Pi 5. The disk is QEMU's `usb-storage` on all of them. In a port of
//! the controller it runs at the speed of USB 3, and behind the emulated hub at that of USB 1.

use std::cell::Cell;
use std::fs::{self, File};
use std::io::{Read, Seek, SeekFrom};
use std::path::Path;
use std::process::Command;

use crate::machines::{fresh, look, make, raspi5b, PI, WORDS};
use crate::user::converse;

/// Where the program writes on the first disk, in bytes, and how many: `FIRST` and `BEHIND` in `usb_disk_machine.rs`.
const ONE: [(u64, u64); 6] = [
    (0x5000, 0x1000),
    (0x9000, 0x3000),
    (0x2_1000, 0x1_0000),
    ((4 << 30) - 0x1000, 0x1000),
    (0x4_0000, 0x1000),
    (0x10_3000, 0x8000),
];
/// The same for the other: `OTHER`, without the last place.
const OTHER: [(u64, u64); 2] = [(0x5000, 0x1000), (0x2_1000, 0x1_0000)];
/// That last place. The disk ends 1 MiB after 2 TiB, so that the number of a block there has more than 32 bits.
const FAR: (u64, u64) = ((1 << 41) + 0x3000, 0x2000);
const LARGE: u64 = (1 << 41) + (1 << 20);

/// A machine, and where things are plugged in.
struct Machine {
    name: &'static str,
    /// What QEMU gets for it, without the program.
    arguments: &'static str,
    /// Whether it runs with the QEMU that is built here. Only that one has a Raspberry Pi 5, and only that one lets a disk on USB
    /// have blocks of 4096 bytes: version 8.2.2 takes the order for it and gives the disk 512.
    built: bool,
    /// Whether the program is a kernel there. Otherwise a device loads it.
    kernel: bool,
    /// How large the blocks of the first disk are.
    block: u32,
    /// The bus of the controller, and its ports for the first disk and for the other.
    bus: &'static str,
    port: &'static str,
    other: &'static str,
}

/// All of them.
const MACHINES: [Machine; 4] = [
    Machine {
        name: "usb-virt-disks",
        arguments: "-machine virt,highmem=off -cpu cortex-a76 -m 128M -nic none -device qemu-xhci,id=x,addr=1",
        built: false,
        kernel: true,
        block: 512,
        bus: "x.0",
        port: "1",
        other: "2",
    },
    Machine {
        name: "usb-versal-disks",
        arguments: "-machine xlnx-versal-virt -m 2G",
        built: true,
        kernel: false,
        block: 4096,
        bus: "usb-bus.0",
        port: "1",
        other: "2",
    },
    Machine {
        name: "usb-rp1-emulated-first-disks",
        arguments: PI,
        built: true,
        kernel: false,
        block: 4096,
        bus: "usb-bus.0",
        port: "2",
        other: "1",
    },
    Machine {
        name: "usb-rp1-emulated-second-disks",
        arguments: PI,
        built: true,
        kernel: false,
        block: 512,
        bus: "usb-bus.1",
        port: "1",
        other: "2",
    },
];

/// A part of a disk after the program wrote to these places.
fn expected(places: &[(u64, u64)], part: (u64, u64)) -> Vec<u64> {
    let mut words = fresh(part);
    for &(at, bytes) in places {
        for number in at / 8..(at + bytes) / 8 {
            let place = number.checked_sub(part.0 * WORDS);
            let word = place.and_then(|at| words.get_mut(usize::try_from(at).ok()?));
            if let Some(word) = word {
                *word = !number;
            }
        }
    }
    words
}

/// What is wrong with the far end of the large disk.
fn far(image: &Path) -> std::io::Result<Option<String>> {
    let mut file = File::open(image)?;
    file.seek(SeekFrom::Start(1 << 41))?;
    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes)?;
    let right = bytes.chunks_exact(8).zip((1 << 38)..).all(|(found, i)| {
        let changed = FAR.0 / 8 <= i && i < (FAR.0 + FAR.1) / 8;
        found == (if changed { !i } else { 0_u64 }).to_le_bytes()
    });
    Ok((!right || bytes.len() != 1 << 20).then(|| "its end is not what it has to be".to_owned()))
}

/// Runs the program on one machine.
fn run(machine: &Machine, program: &Path, work: &Path) -> Result<(), String> {
    let said = |error: std::io::Error| error.to_string();
    let name = machine.name;
    let [one, other] = ["one", "other"].map(|disk| work.join(format!("{name}.{disk}")));
    make(&one).map_err(said)?;
    make(&other).map_err(said)?;
    let large = File::options().write(true).open(&other).map_err(said)?;
    large.set_len(LARGE).map_err(said)?;
    let room = fs::metadata(&one).map_err(said)?;
    let mut command = Command::new("timeout");
    command.arg(crate::EMULATED_SECONDS).arg(if machine.built {
        raspi5b()
    } else {
        "qemu-system-aarch64".into()
    });
    command.args(["-accel", "tcg,thread=single"]);
    command.args(machine.arguments.split_whitespace());
    // Unlike one that is made with `-drive`, a disk is still there when its device is gone.
    for (disk, image) in [("one", &one), ("other", &other)] {
        command.arg("-blockdev");
        command.arg(format!(
            "driver=raw,node-name={disk},file.driver=file,file.filename={}",
            image.display()
        ));
    }
    let bus = machine.bus;
    let device = |disk: &str, port: &str, block: u32| {
        format!("usb-storage,id=stick-{disk},drive={disk},bus={bus},port={port},logical_block_size={block},physical_block_size={block}")
    };
    command.arg("-device");
    command.arg(device("one", machine.port, machine.block));
    let program = program.display().to_string();
    if machine.kernel {
        command.args(["-kernel", &program]);
    } else {
        command.args(["-device", &format!("loader,cpu-num=0,file={program}")]);
    }
    let size = format!(" blocks of {} bytes,", machine.block);
    let right = Cell::new(false);
    converse(name, false, command, work, |line| match line {
        "take the disk out" => vec!["device_del stick-one".to_owned()],
        "put the disk in behind a hub" => vec![
            format!("device_add usb-hub,id=hub,bus={bus},port={}", machine.port),
            format!(
                "device_add {}",
                device("one", &format!("{}.3", machine.port), machine.block)
            ),
        ],
        "put the disk back" => vec![format!(
            "device_add {}",
            device("one", machine.port, machine.block)
        )],
        "put the other disk in" => {
            vec![format!(
                "device_add {}",
                device("other", machine.other, 512)
            )]
        }
        _ => {
            right.set(right.get() || line.contains(&size));
            Vec::new()
        }
    })?;
    if !right.get() {
        return Err(format!("no disk had{size} as it was to have"));
    }
    let first = look(&one, Some(&room), |part| expected(&ONE, part)).map_err(said)?;
    let near = look(&other, None, |part| expected(&OTHER, part)).map_err(said)?;
    let far = far(&other).map_err(said)?;
    first.or(near).or(far).map_or(Ok(()), Err)
}

/// Runs the program on all machines at once.
pub(crate) fn all(program: &Path, work: &Path) -> bool {
    std::thread::scope(|scope| {
        let runs = MACHINES.map(|machine| {
            scope.spawn(move || {
                let result = run(&machine, program, work);
                match &result {
                    Ok(()) => println!("{}: the disks hold what they have to", machine.name),
                    Err(why) => eprintln!("{}: {why}", machine.name),
                }
                result.is_ok()
            })
        });
        runs.map(|run| run.join().unwrap_or(false)) == [true; 4]
    })
}
