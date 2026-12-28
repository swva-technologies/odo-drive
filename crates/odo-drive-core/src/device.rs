// SPDX-License-Identifier: MIT
//! The machine that is real.

use crate::{
    barriers, BoardRegisters, Buffer, Cache, Fault, Layout, Lines, Machine, Region, Registers,
};

/// One device: its registers, those of its board part, and its memory. `rings` and `data` say how each kind
/// of memory is shared, because the two can differ (decision D10).
pub struct Device<'a, L, B, R, D> {
    /// The registers of the controller.
    pub registers: Registers<L>,
    /// The registers of the board part.
    pub board: BoardRegisters<B>,
    /// The memory for descriptors.
    pub descriptors: Region,
    /// How it is shared.
    pub rings: R,
    /// The memory for buffers.
    pub buffers: &'a [Region],
    /// How it is shared.
    pub data: D,
}

impl<L: Layout, B: Layout, R: Cache, D: Cache> Machine for Device<'_, L, B, R, D> {
    fn rings(&self) -> Buffer {
        self.descriptors.buffer()
    }

    fn buffers(&self, number: usize) -> Option<Buffer> {
        self.buffers.get(number).map(Region::buffer)
    }

    fn lines(&self) -> Lines {
        Lines {
            rings: self.rings.line(),
            buffers: self.data.line(),
        }
    }

    #[inline]
    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.registers.write(register, value)
    }

    #[inline]
    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.registers.read(register)
    }

    #[inline]
    fn board(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.board.write(register, value)
    }

    #[inline]
    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.descriptors.put(address, word)
    }

    #[inline]
    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        self.descriptors.get(address)
    }

    #[inline]
    fn writes_first(&mut self) {
        barriers::writes_first();
    }

    #[inline]
    fn reads_first(&mut self) {
        barriers::reads_first();
    }

    #[inline]
    fn clean_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        let (start, length) = self.descriptors.find_words(descriptor)?;
        self.rings.clean(start, length);
        Ok(())
    }

    #[inline]
    fn refresh_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        let (start, length) = self.descriptors.find_words(descriptor)?;
        self.rings.refresh(start, length);
        Ok(())
    }

    #[inline]
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        let (start, length) = find(self.buffers, buffer)?;
        self.data.clean(start, length);
        Ok(())
    }

    #[inline]
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        let (start, length) = find(self.buffers, buffer)?;
        self.data.refresh(start, length);
        Ok(())
    }

    #[inline]
    fn pause(&mut self, microseconds: u32) -> Result<(), Fault> {
        self.registers.pause(microseconds)
    }

    #[inline]
    fn take(&mut self, address: u64) -> Result<u32, Fault> {
        let word = Buffer { address, length: 4 };
        let mut found = self.buffers.iter().filter(|r| r.find(word).is_some());
        found.next().ok_or(Fault::Address(address))?.get(address)
    }
}

/// Where the processor finds a buffer that lies in one of these whole.
#[inline]
fn find(regions: &[Region], buffer: Buffer) -> Result<(core::ptr::NonNull<u8>, usize), Fault> {
    let mut found = regions.iter().filter_map(|region| region.find(buffer));
    found.next().ok_or(Fault::Address(buffer.address))
}
