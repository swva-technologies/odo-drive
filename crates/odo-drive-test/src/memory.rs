// SPDX-License-Identifier: MIT
//! The real registers and shared memory, laid over ordinary memory, where the test can see what they do and
//! that they do nothing outside.

#![allow(unsafe_code)]

use core::ptr::NonNull;
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

use odo_drive_core::{
    carry_out, Answer, BoardRegisters, Cache, Device, Fault, Layout, Place, Region, Registers,
    Width,
};

use crate::lists::{Linked, Lists, LIST, WORDS};
use crate::vectors::{ensure, Failure};

/// Registers of each width, one that lies across the end of the window and one that is not aligned.
pub(crate) struct Mixed;

impl Layout for Mixed {
    fn place(&self, register: u32) -> Option<Place> {
        let (offset, width) = match register {
            0 => (0, Width::Word),
            1 => (4, Width::Half),
            2 => (7, Width::Byte),
            3 => (16, Width::Word),
            4 => (9, Width::Half),
            _ => return None,
        };
        Some(Place { offset, width })
    }
}

/// Counts what it is asked for, in bytes.
struct Counting {
    clean: usize,
    refresh: usize,
}

impl Cache for Counting {
    fn line(&self) -> u64 {
        16
    }
    fn clean(&mut self, _: NonNull<u8>, length: usize) {
        self.clean += length;
    }
    fn refresh(&mut self, _: NonNull<u8>, length: usize) {
        self.refresh += length;
    }
}

/// Where the device finds the memory for descriptors. It has more than 32 bits.
const RINGS: u64 = 0x10_0000_0000;
/// Where it finds the memory for buffers.
const BUFFERS: u64 = 0x10_0001_0000;
/// The steps of a script, four numbers each.
type Script<'a> = &'a [[u64; 4]];

/// Everything that a device has here: 4 words of the controller's registers, 4 of the board's and 8 for
/// descriptors, with a word before and after each that nothing may change.
const ROOM: usize = 1 + 4 + 1 + 4 + 1 + 8 + 1;
/// What those words hold.
const GUARD: u32 = 0x5a5a_a5a5;

/// How long the driver paused, in microseconds. It does not begin with 0, because on a real board nobody clears memory
/// for this program (`board.ld`).
static PAUSED: AtomicU32 = AtomicU32::new(1);

/// Runs a script on new memory. Returns what came of it, the memory, and the bytes that were cleaned and
/// refreshed, of descriptors and of buffers.
fn run(script: Script<'_>) -> (Result<Answer, Fault>, [u32; ROOM], [usize; 4]) {
    run_with(script, |registers| registers)
}

/// The same, with a change to the registers before.
fn run_with(
    script: Script<'_>,
    change: fn(Registers<Mixed>) -> Registers<Mixed>,
) -> (Result<Answer, Fault>, [u32; ROOM], [usize; 4]) {
    let mut list = [0; WORDS];
    for (into, step) in list[LIST..].chunks_exact_mut(4).zip(script) {
        into.copy_from_slice(step);
    }
    Linked::list(&mut list, LIST, script.len());

    let mut room = [0_u32; ROOM];
    for guard in [0, 5, 10, 19] {
        room[guard] = GUARD;
    }
    let count = || Counting {
        clean: 0,
        refresh: 0,
    };
    let start = NonNull::from(&mut room).cast::<u32>();
    // SAFETY: the three parts lie in `room` side by side, and nothing else uses it while the device lives.
    // The region for buffers is only compared with, never reached: it lies over the descriptors.
    let (answer, bytes) = unsafe {
        let descriptors = Region::new(start.add(11).cast(), RINGS, 32);
        let buffers = Region::new(start.add(11).cast(), BUFFERS, 32);
        let (Some(descriptors), Some(buffers)) = (descriptors, buffers) else {
            return (Err(Fault::List), room, [0; 4]);
        };
        let mut device = Device {
            registers: change(Registers::new(start.add(1).cast(), 16, Mixed)),
            board: BoardRegisters::new(start.add(6).cast(), 16, Mixed),
            descriptors,
            rings: count(),
            buffers: &[buffers],
            data: count(),
        };
        let answer = carry_out(&mut list, &mut device);
        let Device { rings, data, .. } = device;
        (
            answer,
            [rings.clean, rings.refresh, data.clean, data.refresh],
        )
    };
    (answer, room, bytes)
}

/// Checks what gets where, and that nothing gets anywhere else.
pub(crate) fn check() -> Result<(), Failure> {
    let right = |holds, at| ensure(holds, "registers or shared memory went wrong", at);

    // Each width, for the controller and the board, and a descriptor with its last word first.
    let (answer, room, bytes) = run(&[
        [1, 0, 0x0102_0304, 0],
        [1, 1, 0xabcd, 0],
        [5, 2, 0xef, 0],
        [9, 0, 7, 0],
        [9, 1, 8, 0],
        [3, RINGS + 8, 2, 0],
        [6, BUFFERS + 16, 16, 0],
        [7, BUFFERS, 32, 0],
        [4, RINGS + 4, 3, 1],
    ]);
    let mut expected = [0; ROOM];
    for (at, word) in [(0, GUARD), (5, GUARD), (10, GUARD), (19, GUARD)] {
        expected[at] = word;
    }
    (expected[1], expected[2]) = (0x0102_0304, 0xabcd);
    expected[7] = 0xef00_0000;
    (expected[13], expected[14]) = (7, 8);
    right(room == expected, 0)?;
    // A descriptor is cleaned before and after its last word, and refreshed before and after its first.
    right(bytes == [16, 24, 16, 32], 1)?;
    let Ok(Answer::Descriptor(loaded)) = answer else {
        return right(false, 2);
    };
    right(loaded.words() == [0, 7, 8] && loaded.first() == 1, 3)?;
    let (answer, ..) = run(&[[1, 1, 0xabcd, 0], [2, 1, 0, 0]]);
    let expected = Answer::Register {
        register: 1,
        value: 0xabcd,
    };
    right(answer == Ok(expected), 4)?;

    // A pause comes after its write, as long as was asked. Without a way to pause there is no going on.
    let script = &[[8, 1, 0xabcd, 25], [1, 0, 1, 0]];
    let paused = run_with(script, |registers| {
        PAUSED.store(0, Relaxed);
        registers.with_pause(|time| {
            PAUSED.fetch_add(time, Relaxed);
        })
    });
    let good = paused.0 == Ok(Answer::Nothing) && paused.1[1] == 1 && paused.1[2] == 0xabcd;
    right(good && PAUSED.load(Relaxed) == 25, 5)?;
    let stopped = run(script);
    right(stopped.0 == Err(Fault::Pause) && stopped.1[1] == 0, 6)?;

    // What does not fit is refused, and nothing is changed.
    let refused: [(Script<'_>, Fault); 13] = [
        (&[[1, 1, 0x1_0000, 0]], Fault::Value(1)),
        (&[[5, 2, 0x100, 0]], Fault::Value(2)),
        (&[[1, 3, 1, 0]], Fault::Register(3)),
        (&[[1, 4, 1, 0]], Fault::Register(4)),
        (&[[5, 9, 1, 0]], Fault::Register(9)),
        (&[[2, 9, 0, 0]], Fault::Register(9)),
        (&[[3, RINGS - 4, 1, 0]], Fault::Address(RINGS - 4)),
        (&[[3, RINGS + 32, 1, 0]], Fault::Address(RINGS + 32)),
        (&[[3, RINGS + 2, 1, 0]], Fault::Address(RINGS + 2)),
        (&[[3, RINGS, 2, 2]], Fault::Word(2)),
        (&[[4, u64::MAX - 7, 2, 0]], Fault::Address(u64::MAX - 7)),
        (&[[6, BUFFERS + 8, 25, 0]], Fault::Address(BUFFERS + 8)),
        (&[[7, RINGS, 4, 0]], Fault::Address(RINGS)),
    ];
    let (_, untouched, _) = run(&[]);
    for (i, (script, fault)) in refused.into_iter().enumerate() {
        let (answer, room, bytes) = run(script);
        let nothing = room == untouched && bytes == [0; 4];
        right(answer == Err(fault) && nothing, 10 + i)?;
    }
    // More words than an answer holds, and a first word that is not there.
    right(run(&[[4, RINGS, 17, 0]]).0 == Err(Fault::Word(17)), 30)?;
    right(run(&[[4, RINGS, 2, 2]]).0 == Err(Fault::Word(2)), 31)
}
