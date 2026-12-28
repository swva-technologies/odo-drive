// SPDX-License-Identifier: MIT
//! The bare-metal form: entry, a register that changes at each read, and instruction counts.
//!
//! It runs alone with the MMU off. Its way to the outside is semihosting, on emulated machines, or with the
//! feature `board` the serial port of a real Raspberry Pi 4 or 5. On QEMU's `virt` machine it counts instructions,
//! and the counts are exact when QEMU runs with `-icount`.

#![allow(unsafe_code)]

use core::arch::{asm, global_asm};
use core::fmt::{self, Write};
use core::hint::black_box;
use core::panic::PanicInfo;
use core::ptr::NonNull;

use odo_drive_core::{
    carry_out, Action, Answer, BoardRegisters, Buffer, Device, Fault, Machine, Region, Registers,
    Same,
};

#[cfg_attr(feature = "board", path = "serial.rs")]
#[cfg_attr(not(feature = "board"), path = "semihosting.rs")]
mod outside;

use crate::lists::{Linked, Lists, Written, LIST, WORDS};
use crate::memory::Mixed;
use crate::vectors::{ensure, Failure};

/// How often each call is measured.
const CALLS: u64 = 1000;

/// A core may take at most half as many instructions again as the same written in Rust: this over 2.
const BUDGET: u64 = 3;

global_asm!(
    ".section .text.entry, \"ax\"",
    ".global entry",
    "entry:",
    "adrp x9, stack_top",
    "add x9, x9, :lo12:stack_top",
    "mov sp, x9",
    "bl {run}",
    run = sym run,
);

/// Runs everything and stops the machine with the result. The firmware of a real board says where its device tree is.
extern "C" fn run(tree: *const u8) -> ! {
    let mut out = Console;
    let mut line = [0; 256];
    // Without a command line, or on a board, everything else runs first.
    if outside::EMULATED {
        let name = outside::machine(&mut line);
        match machine(name, None, &mut out) {
            Ok(false) => {}
            result => finish(result.map(|_| ())),
        }
    }
    let result = crate::all().and_then(|agreed| {
        crate::say(&mut out, agreed);
        if outside::EMULATED {
            changing()?;
        }
        let _ = writeln!(
            out,
            "hostile devices, registers and shared memory: as they should be"
        );
        if !outside::EMULATED {
            let known = machine(outside::machine(&mut line), Some(described(tree)), &mut out)?;
            return ensure(known, "this test is not for this board", 0);
        }
        measure(&mut out)?;
        crate::sd_measure::measure(&mut out, retired)?;
        crate::usb_measure::measure(&mut out, retired)?;
        crate::net_measure::measure(&mut out, retired)?;
        crate::nvme_measure::measure(&mut out, retired)?;
        crate::bridge::measure(&mut out, retired)?;
        crate::smmu_measure::measure(&mut out, retired)?;
        crate::plain_measure::measure(&mut out, retired)
    });
    finish(result)
}

/// The device tree that begins here, or nothing if none does.
fn described<'a>(tree: *const u8) -> &'a [u8] {
    if tree.is_null() || !tree.addr().is_multiple_of(8) {
        return &[];
    }
    // SAFETY: the firmware put a tree here or left an address of memory, and nothing writes there. The tree says itself how
    // long it is.
    unsafe {
        let length = u32::from_be(tree.cast::<u32>().add(1).read()) as usize;
        let known = tree.cast::<u32>().read() == u32::from_be(0xd00d_feed);
        core::slice::from_raw_parts(tree, if known { length } else { 0 })
    }
}

/// Runs a driver on the machine with this name, and with this device tree if it is a real board. `false` if it is not known.
fn machine(name: &str, tree: Option<&[u8]>, out: &mut Console) -> Result<bool, Failure> {
    let mut known = crate::net_machine::run(name, out);
    if known == Ok(false) {
        known = crate::usb_machine::run(name, out);
    }
    if known == Ok(false) {
        known = crate::nvme_machine::run(name, out);
    }
    if known == Ok(false) {
        known = crate::smmu_machine::run(name, out);
    }
    if known == Ok(false) {
        known = crate::pl011_machine::run(name, out);
    }
    if known == Ok(false) {
        known = crate::rng200_machine::run(name, out);
    }
    if known == Ok(false) {
        known = crate::sd_machine::run(name, tree, out);
    }
    known
}

/// Says what went wrong, if anything did, and stops the machine.
fn finish(result: Result<(), Failure>) -> ! {
    let mut out = Console;
    if let Err(Failure(what, at)) = &result {
        let _ = writeln!(out, "{what}, after {at}");
    }
    outside::stop(u64::from(result.is_err()))
}

/// The data register of QEMU's `fw_cfg` device on this machine. Each read takes the next bytes of a file,
/// and the file that is open at the start holds the letters `QEMU`. So a second read finds something else.
const CHANGING: usize = 0x0902_0000;

/// Reads that register through the real registers, a byte at a time, and as shared memory, a word at once. If
/// either reads twice where it should read once, a letter is missing.
fn changing() -> Result<(), Failure> {
    let start = NonNull::new(core::ptr::without_provenance_mut::<u8>(CHANGING))
        .ok_or(Failure("no address", 0))?;
    // SAFETY: 8 bytes from here on are this device's data register, and nothing else uses it. It touches no
    // memory unless its other registers are written, which nobody does.
    let (registers, word) =
        unsafe { (Registers::new(start, 8, Letters), Region::new(start, 0, 4)) };
    let mut list = [0; WORDS];
    list[LIST..LIST + 4].copy_from_slice(&[4, 0, 1, 0]);
    Linked::list(&mut list, LIST, 1);
    let mut device = Device {
        registers,
        board: BoardRegisters::none(),
        descriptors: word.ok_or(Failure("no region", 0))?,
        rings: Same,
        buffers: &[],
        data: Same,
    };
    let (q, e) = (device.read(0), device.read(0));
    ensure(
        (q, e) == (Ok(b'Q'.into()), Ok(b'E'.into())),
        "a register was not read once",
        0,
    )?;
    // The word begins where the letters go on, and zeros follow them.
    let word = match carry_out(&mut list, &mut device) {
        Ok(Answer::Descriptor(loaded)) => loaded.words().first().copied(),
        _ => None,
    };
    ensure(
        word == Some(u32::from_le_bytes(*b"MU\0\0")),
        "a word of shared memory was not read once",
        1,
    )
}

/// The register of `changing`.
struct Letters;

impl odo_drive_core::Layout for Letters {
    fn place(&self, _: u32) -> Option<odo_drive_core::Place> {
        Some(odo_drive_core::Place {
            offset: 0,
            width: odo_drive_core::Width::Byte,
        })
    }
}

/// Lists that are measured: how many actions each has, and its steps.
const MEASURED: [(&str, u64, &[[u64; 4]]); 3] = [
    ("a register write", 8, &[[1, 0, 7, 0]; 8]),
    ("a descriptor of 4 words", 1, &DESCRIPTOR),
    ("a buffer to clean", 8, &[[6, 0x1000, 64, 0]; 8]),
];

/// A descriptor of four words.
const DESCRIPTOR: [[u64; 4]; 5] = [
    [9, 0, 1, 0],
    [9, 1, 2, 0],
    [9, 2, 3, 0],
    [9, 3, 4, 0],
    [3, 0x1000, 4, 3],
];

/// Counts the instructions of the cores beside the same in Rust, and of a whole list beside the bare
/// accesses. Fails if a core is over its budget.
fn measure(out: &mut Console) -> Result<(), Failure> {
    let _ = writeln!(
        out,
        "instructions for each action, compiled from Lean / written in Rust"
    );
    for (name, actions, steps) in MEASURED {
        let mut good = true;
        let [lean, rust] = [
            one::<Linked>(steps, actions, &mut good),
            one::<Written>(steps, actions, &mut good),
        ];
        for (what, i) in [("written by a script", 0), ("read", 1)] {
            let _ = writeln!(
                out,
                "{name}, {what}: {} / {}",
                Tenths(lean[i]),
                Tenths(rust[i])
            );
            // A count of 0 means that nothing was counted.
            good &= rust[i] != 0 && 2 * lean[i] <= BUDGET * rust[i];
        }
        ensure(good, "over budget, or read wrongly", 0)?;
    }
    let (listed, bare) = handed_over()?;
    let _ = writeln!(
        out,
        "a descriptor of 4 words and a register write, read from a list and carried out / the bare \
         accesses: {} / {}",
        Tenths(listed),
        Tenths(bare)
    );
    ensure(bare != 0, "nothing was counted", 0)
}

/// Instructions for `CALLS` actions to write a list by its script, and to read it.
#[inline(never)]
fn one<L: Lists>(steps: &[[u64; 4]], actions: u64, good: &mut bool) -> [u64; 2] {
    let mut memory = [0; WORDS];
    for (into, step) in memory[LIST..].chunks_exact_mut(4).zip(steps) {
        into.copy_from_slice(step);
    }
    let mut counts = [0; 2];
    for _ in 0..CALLS / 8 {
        let start = retired();
        L::list(black_box(&mut memory), LIST, steps.len());
        let written = retired();
        let mut found = 0;
        while let Ok(Some(action)) = L::next(black_box(&mut memory)) {
            let _: &Action<'_> = black_box(&action);
            found += 1;
        }
        counts[1] += retired() - written;
        counts[0] += written - start;
        *good &= found == actions;
    }
    counts.map(|count| count * 8 / actions)
}

/// Instructions for `CALLS` times a descriptor and the register write that tells the device of it, by a list
/// that is there, and by the accesses alone.
#[inline(never)]
fn handed_over() -> Result<(u64, u64), Failure> {
    let mut room = [0_u32; 8];
    let start = NonNull::from(&mut room).cast::<u8>();
    // SAFETY: both parts lie in `room` side by side, and nothing else uses it while the device lives.
    let (registers, descriptors) = unsafe {
        (
            Registers::new(start, 16, Mixed),
            Region::new(start.add(16), 0x1000, 16),
        )
    };
    let mut device = Device {
        registers,
        board: BoardRegisters::none(),
        descriptors: descriptors.ok_or(Failure("no region", 0))?,
        rings: Same,
        buffers: &[],
        data: Same,
    };
    let mut list = [0; WORDS];
    let steps = DESCRIPTOR.iter().chain(&[[1, 0, 7, 0]]);
    for (into, step) in list[LIST..].chunks_exact_mut(4).zip(steps) {
        into.copy_from_slice(step);
    }
    let mut good = true;
    let (mut listed, mut bare) = (0, 0);
    for _ in 0..CALLS {
        Linked::list(&mut list, LIST, 6);
        let start = retired();
        good &= carry_out(black_box(&mut list), black_box(&mut device)) == Ok(Answer::Nothing);
        listed += retired() - start;
        let start = retired();
        good &= accesses(black_box(&mut device)).is_ok();
        bare += retired() - start;
    }
    ensure(good, "a list was not carried out", 0)?;
    Ok((listed, bare))
}

/// The same accesses, with their places checked, and without a list.
#[inline(never)]
fn accesses(device: &mut impl Machine) -> Result<(), Fault> {
    let whole = Buffer {
        address: 0x1000,
        length: 16,
    };
    for i in 0..3 {
        device.put(0x1000 + 4 * u64::from(i), i + 1)?;
    }
    device.clean_descriptor(whole)?;
    device.writes_first();
    device.put(0x100c, 4)?;
    device.clean_descriptor(whole)?;
    device.writes_first();
    device.write(0, 7)
}

/// A total over [`CALLS`], shown for one with one decimal.
struct Tenths(u64);

impl fmt::Display for Tenths {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let tenths = self.0 * 10 / CALLS;
        write!(f, "{}.{}", tenths / 10, tenths % 10)
    }
}

/// Instructions retired so far, from performance counter 0.
fn retired() -> u64 {
    /// The architectural event "instruction architecturally executed".
    const INST_RETIRED: u64 = 8;
    let count;
    // SAFETY: the program owns the performance monitor, and these registers
    // affect no memory. Setting them again to the same values keeps the count.
    unsafe {
        asm!(
            "msr pmevtyper0_el0, {event}",
            "msr pmcntenset_el0, {one}",
            "msr pmcr_el0, {one}",
            "isb",
            "mrs {count}, pmevcntr0_el0",
            event = in(reg) INST_RETIRED,
            one = in(reg) 1_u64,
            count = lateout(reg) count,
            options(nomem, nostack, preserves_flags),
        );
    }
    count
}

/// The terminal.
struct Console;

impl Write for Console {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        text.bytes().for_each(outside::print);
        Ok(())
    }
}

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    let _ = writeln!(Console, "{info}");
    outside::stop(1)
}
