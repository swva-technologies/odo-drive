// SPDX-License-Identifier: MIT
//! Runs the drivers on emulated machines. That for SD cards runs on three, each with a card of its own. This takes the card
//! out while it runs, and compares it with what had to come of it. `user.rs` does the same for USB, `network.rs` for
//! Ethernet, `disks.rs` for NVMe, and `ports.rs` for serial ports and random numbers. It also makes what the tests on a real board need, and runs the one for the SD card on the emulated boards first.
//!
//! One is the `xlnx-versal-virt` of QEMU. The others are a Raspberry Pi 5 and the slot of a Raspberry Pi 4, which only the
//! QEMU of `swva-technologies/rpi5_machine` has. `cargo xtask emulator` builds that from one pinned commit. Only its card can
//! take signals at 1.8 volts, so all machines of the SD card driver are run by it.

use std::fs::{self, File, Metadata};
use std::io::{BufRead, BufReader, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::MetadataExt;
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::{root, TARGET};

/// Where both of them are from.
const REPOSITORY: &str = "https://github.com/swva-technologies/rpi5_machine";
/// Which one.
const COMMIT: &str = "38a93449258eef6551042b6fb73a61aa9464a64f";
/// The emulated Raspberry Pi 5, for QEMU. It starts as the firmware leaves a real one with `pciex4_reset=0`: with the
/// way to the chip RP1 open.
pub(crate) const PI: &str = "-machine raspi5b,pcie2-preinit=on -m 4G";
/// What that QEMU has: the machines, the device that loads a program, what every build of it needs, what the user of USB
/// puts in, and an NVMe disk.
const DEVICES: &str =
    "CONFIG_RASPI5=y\nCONFIG_RASPI=y\nCONFIG_XLNX_VERSAL=y\nCONFIG_XILINX_AXI=y\nCONFIG_SPLIT_IRQ=y\n\
     CONFIG_SSI_M25P80=y\nCONFIG_GENERIC_LOADER=y\nCONFIG_ARM_GICV5=y\n\
     CONFIG_USB_HID=y\nCONFIG_USB_HUB=y\nCONFIG_USB_STORAGE_CLASSIC=y\nCONFIG_NVME_PCI=y\nCONFIG_ARM_VIRT=y\nCONFIG_SBSA_REF=y\n";
/// What is changed in QEMU: a file, what is there once, and what has to be there. The emulated SMMU works out which of up to 16 first tables of
/// a second stage an address belongs to, and then drops that number by aligning the address of the table to the size of all of them. So
/// every address of 512 GiB and above is looked up in the wrong one, and the main memory of `sbsa-ref` is there. Arm's
/// standard has them side by side. QEMU's main branch had the same fault on 28 December 2026 (decision D88).
const CHANGE: (&str, &str, &str) = (
    "qemu/hw/arm/smmu-common.c",
    "    dma_addr_t indexmask = VMSA_IDXMSK(inputsize, stride, level);\n\n    baseaddr &= ~indexmask;",
    "    dma_addr_t indexmask = (1 << granule_sz) - 1;\n\n    baseaddr &= ~indexmask;",
);
/// How it is configured: nothing that the test does not use.
const CONFIGURE: &str = "--target-list=aarch64-softmmu --disable-docs --disable-user \
     --without-default-features --enable-tcg --enable-fdt=system --enable-slirp --enable-hmp --without-default-devices \
     --with-devices-aarch64=../../../../tests/configs/odo-drive";

/// Where the emulator is. The tree that is tested can be another one than this.
fn home() -> PathBuf {
    root().join("target/rpi5_machine")
}

/// The emulator of the Raspberry Pi 5: the one that `RASPI5B_QEMU` names, or the one built here.
pub(crate) fn raspi5b() -> PathBuf {
    std::env::var_os("RASPI5B_QEMU")
        .map_or_else(|| home().join("build/qemu-system-aarch64"), PathBuf::from)
}

/// Builds the emulator, unless it is there. This takes a few minutes.
pub(crate) fn emulator() -> bool {
    let home = home();
    let stamp = home.join("built");
    let wanted = format!("{COMMIT}\n{DEVICES}{CONFIGURE}\n{}\n", CHANGE.2);
    if fs::read_to_string(&stamp).is_ok_and(|built| built == wanted) {
        println!("the emulated Raspberry Pis are there");
        return true;
    }
    // Another commit changes other files of QEMU, and would not go over what the one before left there.
    let old = if home.exists() {
        fs::remove_dir_all(&home)
    } else {
        Ok(())
    };
    if let Err(error) = old.and_then(|()| fs::create_dir_all(&home)) {
        eprintln!("{}: {error}", home.display());
        return false;
    }
    let git = |args: &str| crate::run(&home, "git", &args.split(' ').collect::<Vec<_>>());
    let configure = format!("CONFIGURE_FLAGS={CONFIGURE}");
    git("init --quiet")
        && git(&format!("fetch --quiet --depth 1 {REPOSITORY} {COMMIT}"))
        && git("checkout --quiet --force FETCH_HEAD")
        && crate::run(&home, "make", &["setup"])
        && change(&home)
        && fs::write(home.join("tests/configs/odo-drive.mak"), DEVICES).is_ok()
        && crate::run(&home, "make", &["configure", &configure])
        && crate::run(
            &home,
            "ninja",
            &["--quiet", "-C", "build", "qemu-system-aarch64"],
        )
        && fs::write(stamp, wanted).is_ok()
}

/// Makes [`CHANGE`], if the place is as it was.
fn change(home: &Path) -> bool {
    let (file, old, new) = CHANGE;
    let path = home.join(file);
    let text = fs::read_to_string(&path).unwrap_or_default();
    if text.matches(old).count() != 1 {
        eprintln!("{file}: what has to be changed there is not there once");
        return false;
    }
    fs::write(path, text.replace(old, new)).is_ok()
}

/// Builds the emulator and runs the test program on both machines.
pub(crate) fn run(root: &Path) -> bool {
    emulator() && both(root)
}

/// How many blocks a card has: 4 GiB, most of them never written.
const BLOCKS: u64 = 8_388_608;
/// The parts of it that hold their own numbers at the start: a first block and how many.
pub(crate) const NUMBERED: [(u64, u64); 2] = [(0, 65536), (BLOCKS - 1024, 1024)];
/// How many 64-bit words a block has.
pub(crate) const WORDS: u64 = 64;

/// A part of a new card or disk.
pub(crate) fn fresh((first, blocks): (u64, u64)) -> Vec<u64> {
    (first * WORDS..(first + blocks) * WORDS).collect()
}

/// The same part after the program ran: `requests` in `sd_machine.rs` writes these places.
fn expected(part: (u64, u64)) -> Vec<u64> {
    let mut words = fresh(part);
    for short in [0, 1] {
        let place = |number: u64| 8192 * (2 * number + short) + 5;
        for (first, blocks) in [
            (place(0), 1),
            (place(1), 2),
            (place(2), 256),
            (place(3), 128),
            (BLOCKS - 128, 128),
        ] {
            for number in first * WORDS..(first + blocks) * WORDS {
                let at = number.checked_sub(part.0 * WORDS);
                let word = at.and_then(|at| words.get_mut(usize::try_from(at).ok()?));
                if let Some(word) = word {
                    *word = !number ^ short << 32;
                }
            }
        }
    }
    words
}

/// Makes a card or a disk.
pub(crate) fn make(card: &Path) -> std::io::Result<()> {
    let mut file = File::create(card)?;
    file.set_len(BLOCKS * 512)?;
    for part in NUMBERED {
        file.seek(SeekFrom::Start(part.0 * 512))?;
        let bytes: Vec<u8> = fresh(part).into_iter().flat_map(u64::to_le_bytes).collect();
        file.write_all(&bytes)?;
    }
    file.sync_all()
}

/// What is wrong with a card or a disk, after the program ran. If it is known what its file was before, nothing may have been
/// written where there was nothing.
pub(crate) fn look(
    card: &Path,
    before: Option<&Metadata>,
    expected: impl Fn((u64, u64)) -> Vec<u64>,
) -> std::io::Result<Option<String>> {
    let mut file = File::open(card)?;
    for part in NUMBERED {
        let expected = expected(part);
        let mut bytes = vec![0; expected.len() * 8];
        file.seek(SeekFrom::Start(part.0 * 512))?;
        file.read_exact(&mut bytes)?;
        let same = |(found, word): &(&[u8], &u64)| found[..] == word.to_le_bytes();
        let found = bytes.chunks_exact(8).zip(&expected);
        if let Some(at) = found.into_iter().position(|pair| !same(&pair)) {
            let block = part.0 + at as u64 / WORDS;
            return Ok(Some(format!("block {block} is not what it has to be")));
        }
    }
    let room = file.metadata()?.blocks();
    let other = before.is_some_and(|before| room > before.blocks());
    Ok(other.then(|| "something was written elsewhere".to_owned()))
}

/// Builds the test program, and says where it is. Those for real boards have a directory of their own, and so has the one with the feature `high`,
/// because all have the same name.
fn program(root: &Path, feature: Option<&str>) -> Option<PathBuf> {
    let build = format!("build --locked --release -p odo-drive-test --target {TARGET}");
    let mut build: Vec<&str> = build.split(' ').collect();
    let target = match feature {
        None => "target",
        Some("high") => "target/high",
        Some(_) => "target/board",
    };
    if let Some(feature) = feature {
        build.extend(["--features", feature, "--target-dir", target]);
    }
    let program = root.join(format!("{target}/{TARGET}/release/odo-drive-test"));
    crate::run(root, "cargo", &build).then_some(program)
}

/// Makes what `docs/BOARD_TEST.md` asks for: a program for each driver as a kernel, and what a card or a disk holds at the start.
pub(crate) fn board(root: &Path) -> bool {
    for (feature, name) in [
        ("board", "kernel_2712.img"),
        ("usb", "usb/kernel_2712.img"),
        ("net", "net/kernel_2712.img"),
        ("nvme", "nvme/kernel_2712.img"),
    ] {
        let kernel = root.join("target/board").join(name);
        let made = program(root, Some(feature)).is_some_and(|program| {
            let directory = kernel.parent().map_or(Ok(()), fs::create_dir_all);
            directory.and_then(|()| fs::copy(program, &kernel)).is_ok()
        });
        if !made {
            eprintln!("{} could not be made", kernel.display());
            return false;
        }
        println!("{}", kernel.display());
    }
    let card = root.join("target/board/card.img");
    match make(&card) {
        Ok(()) => {
            println!("{}", card.display());
            true
        }
        Err(error) => {
            eprintln!("{error}");
            false
        }
    }
}

/// Compares a card, or a copy of one, with what the program had to leave on it.
pub(crate) fn compare(card: &Path) -> bool {
    compared(card, look(card, None, expected))
}

/// Says what came of a comparison.
pub(crate) fn compared(what: &Path, found: std::io::Result<Option<String>>) -> bool {
    let why = match found {
        Ok(None) => {
            println!("it holds what it has to");
            return true;
        }
        Ok(Some(why)) => why,
        Err(error) => error.to_string(),
    };
    eprintln!("{}: {why}", what.display());
    false
}

/// Runs the test program on all machines, and those for a real board on its emulation.
pub(crate) fn both(root: &Path) -> bool {
    let work = std::env::temp_dir().join(format!("odo-drive-cards-{}", std::process::id()));
    // The programs for a real board are all made at the same place.
    let [net, nvme] = ["net", "nvme"].map(|feature| {
        let kernel = work.join(format!("{feature}-kernel"));
        let copied = |from| fs::create_dir_all(&work).and_then(|()| fs::copy(from, &kernel));
        let made = program(root, Some(feature)).is_some_and(|program| copied(program).is_ok());
        if !made {
            eprintln!("{} could not be made", kernel.display());
        }
        made.then_some(kernel)
    });
    let (Some(net), Some(nvme)) = (net, nvme) else {
        return false;
    };
    let (Some(high), Some(program), Some(kernel)) = (
        program(root, Some("high")),
        program(root, None),
        program(root, Some("board")),
    ) else {
        return false;
    };
    let run = |name, machine, program, real| Run {
        name,
        machine,
        program,
        real,
    };
    let machines = [
        run("raspi5b", "raspi5b", &program, false),
        run("raspi4b", "raspi4b", &program, false),
        run("xlnx-versal-virt", "xlnx-versal-virt", &program, false),
        run("as on a Pi 5", "raspi5b", &kernel, true),
        run("as on a Pi 4", "raspi4b", &kernel, true),
    ];
    let good = std::thread::scope(|scope| {
        let runs = machines.map(|run| {
            let name = run.name;
            let work = work.join(name.replace(' ', "-"));
            scope.spawn(move || {
                let result = one(&run, &work);
                match &result {
                    Ok(()) => println!("{name}: the card holds what it has to"),
                    Err(why) => eprintln!("{name}: {why}"),
                }
                result.is_ok()
            })
        });
        // All are waited for.
        runs.map(|run| run.join().unwrap_or(false)) == [true; 5]
    });
    // After those, because here a user waits for answers.
    let good = crate::user::all(&program, &work) && good;
    let good = crate::usb_disks::all(&program, &work) && good;
    let good = crate::network::all(&program, &net, &work) && good;
    let good = crate::disks::all(&program, &nvme, &high, &work) && good;
    let good = crate::ports::all(&program, &work) && good;
    let _ = fs::remove_dir_all(&work);
    good
}

/// Where [`firmware_of_a_pi4`] lies.
const FIRMWARE: u32 = 0x1f_0000;

/// What a Raspberry Pi 4's firmware leaves behind, as far as the program sees it: a few instructions that start the program with the
/// address of a device tree, and that tree. It says that the SD card's controller finds the memory where the processor does,
/// as on the newest stepping, which the emulated one is.
fn firmware_of_a_pi4() -> Vec<u8> {
    let text = |text: &[u8; 4]| u32::from_be_bytes(*text);
    // Put 0x1f0010 into x0 and 0x200000 into x1, and go there.
    let code = [0xd2a0_03e0, 0xf280_0200, 0xd2a0_0401, 0xd61f_0020_u32];
    let structure = [
        // The root, and the bus in it.
        [1, 0, 1, text(b"emmc"), text(b"2bus"), 0].as_slice(),
        // Its first property, with 20 bytes: from address 0 there to address 0 here, for 1 GiB.
        &[3, 20, 0, 0, 0, 0, 0, 0x4000_0000],
        // The end of both, and of all.
        &[2, 2, 9],
    ]
    .concat();
    let names = [text(b"dma-"), text(b"rang"), text(b"es\0\0")];
    let begin = 40;
    let after = begin + 4 * structure.len() as u32;
    let length = after + 4 * names.len() as u32;
    let head = [0xd00d_feed, length, begin, after, 0, 17, 16, 0, 0, 0];
    let tree = [&head, structure.as_slice(), &names].concat();
    let code = code.into_iter().flat_map(u32::to_le_bytes);
    code.chain(tree.into_iter().flat_map(u32::to_be_bytes))
        .collect()
}

/// How long one run of the SD card's test program may take, in seconds, before it counts as hung. It replays every
/// driver's vectors and then starts the card three times, with a removal between, without a counted clock, so on a busy
/// runner it can take more than a minute; a program that hangs still fails.
const SD_RUN_SECONDS: u32 = 180;

/// A run of the test program on one machine.
struct Run<'a> {
    /// What it is called here.
    name: &'static str,
    machine: &'static str,
    program: &'a Path,
    /// Whether the program is the one for a real board.
    real: bool,
}

/// Runs a program on one machine. It says when the card has to be taken out and put back.
fn one(run: &Run<'_>, work: &Path) -> Result<(), String> {
    /// How the program says at which speed the card runs. Some controllers have only the lower one.
    const TUNED: &str = "its signals are at 1.8 volts, tuned for ";
    let &Run {
        name,
        machine,
        program,
        real,
    } = run;
    // A Raspberry Pi 4 has no other size here.
    let pi4 = machine == "raspi4b";
    let (memory, speed) = if pi4 {
        ("2G", "SDR50")
    } else {
        ("4G", "SDR104")
    };
    let qemu = raspi5b();
    let said = |error: std::io::Error| error.to_string();
    let (card, monitor, log) = (work.join("card"), work.join("monitor"), work.join("log"));
    fs::create_dir_all(work).map_err(said)?;
    make(&card).map_err(said)?;
    let room = fs::metadata(&card).map_err(said)?;
    let program = program.display();
    let mut command = Command::new("timeout");
    command.arg(SD_RUN_SECONDS.to_string()).arg(&qemu);
    command.args(["-machine", machine, "-m", memory, "-display", "none"]);
    command.args(["-chardev", "stdio,id=out", "-monitor"]);
    command.arg(format!("unix:{},server=on,wait=off", monitor.display()));
    command.args(["-global", "sd-card.uhs-i=on", "-drive"]);
    command.arg(format!("if=sd,id=card,format=raw,file={}", card.display()));
    command.args(["-d", "guest_errors", "-D"]).arg(&log);
    if real && pi4 {
        // QEMU would put a kernel elsewhere than the firmware does. So this does what the firmware does.
        let firmware = work.join("firmware");
        fs::write(&firmware, firmware_of_a_pi4()).map_err(said)?;
        command.args(["-serial", "chardev:out"]);
        for part in [
            format!("addr={FIRMWARE:#x},cpu-num=0,file={}", firmware.display()),
            format!("addr=0x200000,file={program}"),
        ] {
            command.arg("-device");
            command.arg(format!("loader,force-raw=on,{part}"));
        }
    } else if real {
        command.args(["-serial", "chardev:out", "-kernel"]);
        command.arg(program.to_string());
    } else {
        // As a kernel, the program would have to lie where QEMU's `virt` has no memory.
        command.args(["-serial", "none", "-semihosting-config"]);
        command.arg(format!("enable=on,target=native,chardev=out,arg={machine}"));
        command.arg("-device");
        command.arg(format!("loader,cpu-num=0,file={program}"));
    }
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|error| format!("{} did not start: {error}", qemu.display()))?;
    let output = child.stdout.take().ok_or("no output")?;
    let (mut again, mut well) = (false, false);
    let mut fast = 0;
    for line in BufReader::new(output).lines() {
        let line = line.map_err(said)?;
        println!("{name}: {line}");
        match line.trim() {
            "take the card out" => order(&monitor, "eject -f card").map_err(said)?,
            "put the card back" => {
                let change = format!("change card {} raw", card.display());
                order(&monitor, &change).map_err(said)?;
            }
            "the card was found again, Low" => again = true,
            tuned if tuned.strip_prefix(TUNED) == Some(speed) => fast += 1,
            // On a board, nothing else says that it is over.
            end @ ("all is well" | "it failed") => {
                well = end == "all is well";
                order(&monitor, "quit").map_err(said)?;
            }
            _ => {}
        }
    }
    let status = child.wait().map_err(said)?;
    // The Raspberry Pi 4's controller loses a write that comes too soon, and the emulator says so. This comes first,
    // because a card may then never start.
    let errors = fs::read_to_string(&log).map_err(said)?;
    if let Some(lost) = errors.lines().find(|line| line.contains(" lost: ")) {
        return Err(format!("a write was lost: {lost}"));
    }
    if !status.success() || !again || real && !well {
        return Err(format!("the program failed: {status}"));
    }
    if fast != 2 {
        return Err(format!("{fast} of 2 starts reached {speed}"));
    }
    look(&card, Some(&room), expected)
        .map_err(said)?
        .map_or(Ok(()), Err)
}

/// Gives QEMU an order, and waits until it was carried out: then it asks for the next one, or is gone.
pub(crate) fn order(monitor: &Path, order: &str) -> std::io::Result<()> {
    let mut monitor = UnixStream::connect(monitor)?;
    writeln!(monitor, "{order}")?;
    // The monitor repeats the whole order for each letter of it, so only the end of what it says is looked at.
    let (mut prompts, mut last, mut byte) = (0, [0; 7], [0]);
    while prompts < 2 {
        match monitor.read(&mut byte) {
            Ok(1) => {
                last.rotate_left(1);
                last[6] = byte[0];
                prompts += u8::from(&last == b"(qemu) ");
            }
            _ => break,
        }
    }
    Ok(())
}
