// SPDX-License-Identifier: MIT
//! Runs the NVMe driver on two emulated machines, and behind the SMMU of two, each with a disk of its own, and compares the disk with what had to come of
//! it.
//!
//! One is QEMU's `virt` with the disk on PCI. The other is the emulated Raspberry Pi 5 with the disk in its PCIe
//! connector, where the program for a real board runs too, as it is. All are run by the QEMU that `cargo xtask emulator`
//! builds: that of Ubuntu 24.04, 8.2.2, sometimes crashes when a disk is stopped at work. The disk is QEMU's model on all of them: once with blocks
//! of 4096 bytes, and once with requests of up to 1 MiB.
//!
//! The SMMUs are those of `virt` and of `sbsa-ref`, whose main memory begins at 1 TiB, so the program for it is linked there. Both are QEMU's model of an
//! SMMU of version 3, which can do both stages of translation or one of them. Here it is told to have the second.

use std::fs;
use std::path::Path;
use std::process::Command;

use crate::machines::{fresh, look, make, raspi5b, PI, WORDS};
use crate::user::converse;

/// Where the program writes, in bytes of the disk, and how many: `WRITTEN` in `nvme_machine.rs`.
const WRITTEN: [(u64, u64); 5] = [
    (0x5000, 0x1000),
    (0x9000, 0x3000),
    (0x2_1000, 0x1_0000),
    (0x10_3000, 0x2_0000),
    ((4 << 30) - 0x1000, 0x1000),
];
/// The pages that it writes at one time, with a page between each and the next: `TOGETHER` there.
const TOGETHER: (u64, u64) = (0x20_0000, 15);

/// The run of the program for a real board.
const BOARD: &str = "nvme-pi5-as-on-a-board";
/// The machine whose main memory begins at 1 TiB.
const HIGH: &str = "smmu-sbsa";
/// The names of the machines for the program, what QEMU gets for them, and for the disk.
const MACHINES: [(&str, &str, &str); 5] = [
    (
        "nvme-virt",
        "-machine virt,highmem=off -cpu cortex-a76 -m 128M",
        "addr=1,mdts=8",
    ),
    (
        "nvme-pi5",
        PI,
        "bus=pcie1.0,logical_block_size=4096,physical_block_size=4096",
    ),
    (BOARD, PI, "bus=pcie1.0"),
    (
        "smmu-virt",
        "-machine virt,highmem=off,iommu=smmuv3 -global arm-smmuv3.stage=2 -cpu cortex-a76 -m 128M",
        "addr=1,mdts=8",
    ),
    (
        HIGH,
        "-machine sbsa-ref -global arm-smmuv3.stage=2 -m 1G",
        "addr=3,logical_block_size=4096,physical_block_size=4096",
    ),
];

/// A part of the disk after the program ran.
fn expected(part: (u64, u64)) -> Vec<u64> {
    let mut words = fresh(part);
    let pages = (0..TOGETHER.1).map(|page| (TOGETHER.0 + 0x2000 * page, 0x1000));
    for (at, bytes) in WRITTEN.into_iter().chain(pages) {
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

/// Runs the program on one machine.
fn run(name: &str, machine: &str, disk: &str, program: &Path, work: &Path) -> Result<(), String> {
    let said = |error: std::io::Error| error.to_string();
    let (image, log) = (
        work.join(format!("{name}.disk")),
        work.join(format!("{name}.log")),
    );
    make(&image).map_err(said)?;
    let room = fs::metadata(&image).map_err(said)?;
    let mut command = Command::new("timeout");
    command.arg(crate::EMULATED_SECONDS).arg(raspi5b());
    command.args(machine.split(' ')).args(["-nic", "none"]);
    command.arg("-drive");
    command.arg(format!(
        "if=none,id=disk,format=raw,file={}",
        image.display()
    ));
    command.arg("-device");
    command.arg(format!("nvme,drive=disk,serial=1,{disk}"));
    command.args(["-d", "guest_errors", "-D"]).arg(&log);
    let board = name == BOARD;
    if board || machine.starts_with("-machine virt") {
        command.arg("-kernel").arg(program);
    } else {
        command.arg("-device");
        command.arg(format!("loader,cpu-num=0,file={}", program.display()));
    }
    converse(name, board, command, work, |_| Vec::new())?;
    // QEMU says here what no driver may do.
    let errors = fs::read_to_string(&log).map_err(said)?;
    if let Some(error) = errors.lines().find(|line| line.contains("nvme")) {
        return Err(format!("the disk was used wrongly: {error}"));
    }
    look(&image, Some(&room), expected)
        .map_err(said)?
        .map_or(Ok(()), Err)
}

/// Runs the program on all machines at once. `kernel` is the one for a real board, and `high` the one for memory that begins at 1 TiB.
pub(crate) fn all(program: &Path, kernel: &Path, high: &Path, work: &Path) -> bool {
    std::thread::scope(|scope| {
        let runs = MACHINES.map(|(name, machine, disk)| {
            let program = match name {
                BOARD => kernel,
                HIGH => high,
                _ => program,
            };
            scope.spawn(move || {
                let result = run(name, machine, disk, program, work);
                match &result {
                    Ok(()) => println!("{name}: the disk holds what it has to"),
                    Err(why) => eprintln!("{name}: {why}"),
                }
                result.is_ok()
            })
        });
        runs.map(|run| run.join().unwrap_or(false)) == [true; 5]
    })
}

/// Compares a disk, or a copy of one, with what the program had to leave on it.
pub(crate) fn compare(disk: &Path) -> bool {
    crate::machines::compared(disk, look(disk, None, expected))
}

#[cfg(test)]
mod tests {
    use super::{expected, TOGETHER, WRITTEN};
    use crate::machines::NUMBERED;

    /// Everything that the program writes lies in the parts that are compared.
    #[test]
    fn all_is_compared() {
        let changed: usize = NUMBERED
            .into_iter()
            .map(|part| {
                expected(part)
                    .iter()
                    .filter(|word| **word >> 63 == 1)
                    .count()
            })
            .sum();
        let bytes = WRITTEN.iter().map(|(_, bytes)| bytes).sum::<u64>() + 0x1000 * TOGETHER.1;
        assert_eq!(changed as u64 * 8, bytes);
    }
}
