// SPDX-License-Identifier: MIT
//! What an action needs of a machine.

use crate::Buffer;

/// Why an action could not be carried out. The proofs of a driver rule each of these out, so one of them
/// means that the caller handed over something else than it said, or that there is a fault in this crate.
/// The driver's core and its device may then disagree about what happened. The caller has to stop the
/// device by other means and start the driver again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    /// The memory of the core holds no driver or no list of actions, or a list asked for something that this
    /// driver never asks for.
    List,
    /// The device has no such register.
    Register(u32),
    /// The register is too narrow for the value.
    Value(u32),
    /// The driver was not given the memory at this bus address, or it is not aligned.
    Address(u64),
    /// A descriptor has no such word, or too many.
    Word(usize),
    /// The driver has to pause after a write, and the caller gave it no way to.
    Pause,
}

/// The size in bytes of a cache line that needs care, or 0 where the device sees what the processor does:
/// `OdoDrive.Sharing`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lines {
    /// For descriptors.
    pub rings: u64,
    /// For buffers.
    pub buffers: u64,
}

/// The smallest steps that actions are made of. Each does one thing, once, before it returns.
///
/// [`Device`](crate::Device) is the one for real hardware. The test program has others, which note what is
/// asked of them and answer with lies.
pub trait Machine {
    /// The memory for descriptors, as the device sees it.
    fn rings(&self) -> Buffer;
    /// The memory for buffers with this number, from 0 on without a gap.
    fn buffers(&self, number: usize) -> Option<Buffer>;
    /// What the caches need for each kind of memory.
    fn lines(&self) -> Lines;
    /// Writes a register of the controller.
    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault>;
    /// Reads a register of the controller.
    fn read(&mut self, register: u32) -> Result<u32, Fault>;
    /// Writes a register of the board.
    fn board(&mut self, register: u32, value: u32) -> Result<(), Fault>;
    /// Writes a word of shared memory.
    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault>;
    /// Reads a word of shared memory. The device may have changed it since the last time.
    fn get(&mut self, address: u64) -> Result<u32, Fault>;
    /// The device sees all that was written to memory so far before anything that is written after this,
    /// be it to memory or to a register.
    fn writes_first(&mut self);
    /// Everything that was read so far was read before anything that is read after this.
    fn reads_first(&mut self);
    /// Makes this part of the memory for descriptors visible to the device.
    fn clean_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault>;
    /// Makes this part of the memory for descriptors visible to the processor.
    fn refresh_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault>;
    /// Makes this buffer visible to the device.
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault>;
    /// Makes this buffer visible to the processor.
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault>;
    /// Reads a word of a buffer that the device is done with, once. Only a driver whose devices say something
    /// that it has to understand itself asks for this.
    fn take(&mut self, address: u64) -> Result<u32, Fault> {
        Err(Fault::Address(address))
    }
    /// Writes a word of a buffer that the device does not have. Only a driver that says something to its devices by itself asks
    /// for this.
    fn fill(&mut self, address: u64, _word: u32) -> Result<(), Fault> {
        Err(Fault::Address(address))
    }
    /// Lets at least so many microseconds pass after the last write to a register. Only a driver
    /// whose controllers can lose a write asks for this.
    fn pause(&mut self, _microseconds: u32) -> Result<(), Fault> {
        Err(Fault::Pause)
    }
}
