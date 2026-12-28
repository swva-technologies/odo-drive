// SPDX-License-Identifier: MIT
//! Registers of a device, read and written once each and only where the device has one.
//!
//! The registers of the controller and those of the board part are two types. An action for one cannot
//! reach the other, so a board part cannot give the device an address.

#![allow(unsafe_code)]

use core::ptr::NonNull;

use crate::Fault;

/// How wide a register is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width {
    /// 8 bits.
    Byte,
    /// 16 bits.
    Half,
    /// 32 bits.
    Word,
}

impl Width {
    /// In bytes.
    const fn bytes(self) -> usize {
        match self {
            Self::Byte => 1,
            Self::Half => 2,
            Self::Word => 4,
        }
    }
}

/// Where a register is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// Its distance from the first register, in bytes.
    pub offset: usize,
    /// How wide it is.
    pub width: Width,
}

/// Which registers a kind of device has.
pub trait Layout {
    /// Where the register with this number is, by the numbers in `OdoDrive/Hardware/`. `None` if the driver
    /// has no use for it.
    fn place(&self, register: u32) -> Option<Place>;
}

/// The layout of a device without any.
#[derive(Clone, Copy, Debug)]
pub struct NoRegisters;

impl Layout for NoRegisters {
    fn place(&self, _: u32) -> Option<Place> {
        None
    }
}

/// Mapped registers.
struct Window<L> {
    start: NonNull<u8>,
    length: usize,
    layout: L,
}

impl<L: Layout> Window<L> {
    /// The address and width of a register, if it is in the window and aligned.
    #[inline]
    fn find(&self, register: u32) -> Result<(*mut u8, Width), Fault> {
        let found = self.layout.place(register).and_then(|place| {
            let bytes = place.width.bytes();
            let inside = place.offset.checked_add(bytes)? <= self.length;
            let address = self.start.as_ptr().wrapping_add(place.offset);
            (inside && address.addr().is_multiple_of(bytes)).then_some((address, place.width))
        });
        found.ok_or(Fault::Register(register))
    }

    #[inline]
    fn read(&self, register: u32) -> Result<u32, Fault> {
        let (address, width) = self.find(register)?;
        // SAFETY: `find` returns an aligned address with room for a register of this width in the
        // window, which whoever made it said is mapped and may be read.
        Ok(unsafe {
            match width {
                Width::Byte => address.read_volatile().into(),
                Width::Half => address.cast::<u16>().read_volatile().into(),
                Width::Word => address.cast::<u32>().read_volatile(),
            }
        })
    }

    #[inline]
    fn write(&self, register: u32, value: u32) -> Result<(), Fault> {
        let (address, width) = self.find(register)?;
        let narrow = |_| Fault::Value(register);
        // SAFETY: as in `read`, and the window may be written. What a write makes the device do to
        // memory is what the driver's main theorem is about.
        unsafe {
            match width {
                Width::Byte => address.write_volatile(value.try_into().map_err(narrow)?),
                Width::Half => address
                    .cast::<u16>()
                    .write_volatile(value.try_into().map_err(narrow)?),
                Width::Word => address.cast::<u32>().write_volatile(value),
            }
        }
        Ok(())
    }
}

/// The registers of a controller. Only a list of actions writes them.
pub struct Registers<L> {
    window: Window<L>,
    pause: Option<fn(u32)>,
}

impl<L: Layout> Registers<L> {
    /// Takes the registers of a controller.
    ///
    /// # Safety
    ///
    /// The `length` bytes from `start` on are the registers of the controller that `layout` describes, mapped
    /// as device memory for as long as this value lives, and nothing else uses them. The
    /// controller is quiet, as duty C1 of `docs/CALLER.md` says.
    pub const unsafe fn new(start: NonNull<u8>, length: usize, layout: L) -> Self {
        Self {
            window: Window {
                start,
                length,
                layout,
            },
            pause: None,
        }
    }

    /// Gives a way to let time pass, for a driver that needs one: the SD card's. `pause` returns after at least as many
    /// microseconds as it is told, by a clock that runs whatever the device does. See duty C14 of
    /// `docs/CALLER.md`.
    #[must_use]
    pub fn with_pause(mut self, pause: fn(u32)) -> Self {
        self.pause = Some(pause);
        self
    }

    /// Lets at least so much time pass.
    #[inline]
    pub(crate) fn pause(&self, microseconds: u32) -> Result<(), Fault> {
        self.pause.ok_or(Fault::Pause)?(microseconds);
        Ok(())
    }

    /// Reads a register, once. A driver reads what a controller says of itself before it starts.
    #[inline]
    pub fn read(&self, register: u32) -> Result<u32, Fault> {
        self.window.read(register)
    }

    #[inline]
    pub(crate) fn write(&self, register: u32, value: u32) -> Result<(), Fault> {
        self.window.write(register, value)
    }
}

/// The registers of a board part, none of which tells the device an address.
pub struct BoardRegisters<L>(Window<L>);

impl BoardRegisters<NoRegisters> {
    /// Those of a board that needs none.
    #[must_use]
    pub const fn none() -> Self {
        Self(Window {
            start: NonNull::dangling(),
            length: 0,
            layout: NoRegisters,
        })
    }
}

impl<L: Layout> BoardRegisters<L> {
    /// Takes the registers of a board part.
    ///
    /// # Safety
    ///
    /// The `length` bytes from `start` on are the registers that `layout` describes, mapped as device memory
    /// for as long as this value lives, and nothing else uses them. None of them changes which
    /// memory the controller reads or writes (assumption A4 of `docs/THREAT_MODEL.md`).
    pub const unsafe fn new(start: NonNull<u8>, length: usize, layout: L) -> Self {
        Self(Window {
            start,
            length,
            layout,
        })
    }

    /// Gives some bits of a register another value, before the driver starts. `mask` says which.
    pub fn adjust(&self, register: u32, mask: u32, value: u32) -> Result<(), Fault> {
        let old = self.0.read(register)?;
        self.0.write(register, old & !mask | value & mask)
    }

    #[inline]
    pub(crate) fn write(&self, register: u32, value: u32) -> Result<(), Fault> {
        self.0.write(register, value)
    }
}
