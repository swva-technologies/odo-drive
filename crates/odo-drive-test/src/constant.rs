// SPDX-License-Identifier: MIT
//! A machine in ordinary memory whose registers always say the same, so that the instructions of a whole driver can be
//! counted beside those of the bare accesses.

#![allow(unsafe_code)]

use core::ptr::NonNull;

use odo_drive_core::{
    BoardRegisters, Buffer, Device, Fault, Layout, Lines, Machine, NoRegisters, Region, Registers,
    Same,
};

/// Where the device finds the descriptors and the buffers.
pub(crate) const RINGS: u64 = 0x1000;
pub(crate) const BUFFERS: u64 = 0x10_0000;
/// A page.
const PAGE: usize = 4096;
/// Where each part begins, in pages, and where the last one ends: what is read from registers, what is written there, the
/// descriptors, and the buffers.
const STARTS: [usize; 5] = [0, 2, 4, 11, 15];

/// How many bytes a part has.
const fn size(part: usize) -> usize {
    (STARTS[part + 1] - STARTS[part]) * PAGE
}

/// All of them, in ordinary memory.
#[repr(C, align(64))]
pub(crate) struct Parts([[u32; PAGE / 4]; STARTS[4]]);

impl Default for Parts {
    fn default() -> Self {
        Self([[0; PAGE / 4]; STARTS[4]])
    }
}

impl Parts {
    /// Where a part begins.
    ///
    /// # Safety
    ///
    /// `parts` points to a value of this type.
    unsafe fn at(parts: NonNull<Self>, part: usize) -> NonNull<u8> {
        parts.cast::<u8>().add(STARTS[part] * PAGE)
    }

    /// The memory for buffers.
    ///
    /// # Safety
    ///
    /// As for [`constant`].
    pub(crate) unsafe fn buffers(parts: NonNull<Self>) -> Option<[Region; 1]> {
        Region::new(Self::at(parts, 3), BUFFERS, size(3)).map(|region| [region])
    }

    /// Changes a word of the descriptors, as a device does.
    ///
    /// # Safety
    ///
    /// `parts` points to a value of this type, and no call of a driver is under way.
    pub(crate) unsafe fn change(parts: NonNull<Self>, word: usize, value: u32) {
        assert!(word < size(2) / 4);
        Self::at(parts, 2)
            .cast::<u32>()
            .add(word)
            .write_volatile(value);
    }

    /// What was written to a register last.
    ///
    /// # Safety
    ///
    /// As for [`Parts::change`].
    pub(crate) unsafe fn written(parts: NonNull<Self>, register: u32) -> u32 {
        let at = register as usize;
        assert!(at < size(1) && at.is_multiple_of(4));
        Self::at(parts, 1).add(at).cast::<u32>().read_volatile()
    }

    /// Changes what a register says.
    ///
    /// # Safety
    ///
    /// As for [`Parts::change`].
    pub(crate) unsafe fn say(parts: NonNull<Self>, register: u32, value: u32) {
        let at = register as usize;
        assert!(at < size(0) && at.is_multiple_of(4));
        Self::at(parts, 0)
            .add(at)
            .cast::<u32>()
            .write_volatile(value);
    }
}

/// Registers in ordinary memory. What is written goes to one window, and what is read comes from another.
pub(crate) struct Constant<'a, L> {
    device: Device<'a, L, NoRegisters, Same, Same>,
    reads: Registers<L>,
}

impl<L: Layout> Machine for Constant<'_, L> {
    fn rings(&self) -> Buffer {
        self.device.rings()
    }
    fn buffers(&self, number: usize) -> Option<Buffer> {
        self.device.buffers(number)
    }
    fn lines(&self) -> Lines {
        self.device.lines()
    }
    #[inline]
    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.device.write(register, value)
    }
    #[inline]
    fn pause(&mut self, microseconds: u32) -> Result<(), Fault> {
        self.device.pause(microseconds)
    }
    #[inline]
    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.reads.read(register)
    }
    fn board(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.device.board(register, value)
    }
    #[inline]
    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.device.put(address, word)
    }
    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        self.device.get(address)
    }
    #[inline]
    fn writes_first(&mut self) {
        self.device.writes_first();
    }
    #[inline]
    fn reads_first(&mut self) {
        self.device.reads_first();
    }
    fn clean_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        self.device.clean_descriptor(descriptor)
    }
    fn refresh_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        self.device.refresh_descriptor(descriptor)
    }
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.device.clean(buffer)
    }
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.device.refresh(buffer)
    }
}

/// The parts as a machine whose registers give these answers, with so many bytes for descriptors.
///
/// # Safety
///
/// The parts and their buffers live as long as the machine, and nothing else uses them in that time.
pub(crate) unsafe fn constant<'a, L: Layout>(
    parts: NonNull<Parts>,
    buffers: &'a [Region],
    layouts: [L; 2],
    answers: &[(u32, u32)],
    descriptors: usize,
) -> Option<Constant<'a, L>> {
    for &(register, value) in answers {
        Parts::say(parts, register, value);
    }
    let [writes, reads] = layouts;
    Some(Constant {
        device: Device {
            registers: Registers::new(Parts::at(parts, 1), size(1), writes).with_pause(|_| {}),
            board: BoardRegisters::none(),
            descriptors: Region::new(Parts::at(parts, 2), RINGS, descriptors.min(size(2)))?,
            rings: Same,
            buffers,
            data: Same,
        },
        reads: Registers::new(Parts::at(parts, 0), size(0), reads),
    })
}
