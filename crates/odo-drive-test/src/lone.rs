// SPDX-License-Identifier: MIT
//! Stand-ins for devices that reach no memory. Such a device has registers and nothing else, and whoever asks it for more has a fault.

use core::cell::RefCell;

use odo_drive_core::{Buffer, Fault, Lines, Machine};

/// A device of which only the registers matter.
pub(crate) trait Device {
    fn read(&mut self, register: u32) -> u32;
    fn write(&mut self, register: u32, value: u32);
}

/// It as a machine. The test looks at it too.
pub(crate) struct Lone<'a, D>(pub(crate) &'a RefCell<D>);

impl<D: Device> Machine for Lone<'_, D> {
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
        self.0.borrow_mut().write(register, value);
        Ok(())
    }

    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        Ok(self.0.borrow_mut().read(register))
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

    fn writes_first(&mut self) {}

    fn reads_first(&mut self) {}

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
