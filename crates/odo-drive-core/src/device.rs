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
        holding(self.buffers, address)?.get(address)
    }

    #[inline]
    fn fill(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        holding(self.buffers, address)?.put(address, word)
    }
}

/// A device that has registers and shares no memory with the processor.
pub struct Alone<L>(
    /// Its registers.
    pub Registers<L>,
);

impl<L: Layout> Machine for Alone<L> {
    fn rings(&self) -> Buffer {
        Buffer {
            address: 0,
            length: 0,
        }
    }

    fn buffers(&self, _: usize) -> Option<Buffer> {
        None
    }

    fn lines(&self) -> Lines {
        Lines {
            rings: 0,
            buffers: 0,
        }
    }

    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.0.write(register, value)
    }

    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.0.read(register)
    }

    fn board(&mut self, register: u32, _: u32) -> Result<(), Fault> {
        Err(Fault::Register(register))
    }

    fn put(&mut self, address: u64, _: u32) -> Result<(), Fault> {
        Err(Fault::Address(address))
    }

    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        Err(Fault::Address(address))
    }

    fn writes_first(&mut self) {
        barriers::writes_first();
    }

    fn reads_first(&mut self) {
        barriers::reads_first();
    }

    fn clean_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(descriptor.address))
    }

    fn refresh_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(descriptor.address))
    }

    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(buffer.address))
    }

    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        Err(Fault::Address(buffer.address))
    }
}

/// The one of these in which the word at this address lies.
#[inline]
fn holding(regions: &[Region], address: u64) -> Result<&Region, Fault> {
    let word = Buffer { address, length: 4 };
    let mut found = regions.iter().filter(|region| region.find(word).is_some());
    found.next().ok_or(Fault::Address(address))
}

/// Where the processor finds a buffer that lies in one of these whole.
#[inline]
fn find(regions: &[Region], buffer: Buffer) -> Result<(core::ptr::NonNull<u8>, usize), Fault> {
    let mut found = regions.iter().filter_map(|region| region.find(buffer));
    found.next().ok_or(Fault::Address(buffer.address))
}
