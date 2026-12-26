// SPDX-License-Identifier: MIT
//! Memory that a driver shares with its device.

#![allow(unsafe_code)]

use core::ptr::NonNull;

use crate::{Buffer, Fault};

/// Memory that the device can reach.
///
/// There is never a reference to it, because the device may change it at any time. A word is read or
/// written once, as a whole.
#[derive(Debug)]
pub struct Region {
    start: NonNull<u8>,
    address: u64,
    length: u64,
}

impl Region {
    /// Takes `length` bytes that the processor finds at `start` and the device at the bus address
    /// `address`. `None` if they are not aligned to words, or if either end is no address.
    ///
    /// # Safety
    ///
    /// The bytes may be read and written for as long as this value lives. Nothing else uses them but
    /// the device and, between a request's return and the next, the caller. The device
    /// finds the same bytes at `address` (duties C2 and C4 of `docs/CALLER.md`).
    #[must_use]
    pub unsafe fn new(start: NonNull<u8>, address: u64, length: usize) -> Option<Self> {
        let aligned = start.addr().get().is_multiple_of(4) && address.is_multiple_of(4);
        start.addr().get().checked_add(length)?;
        let length = u64::try_from(length).ok()?;
        address.checked_add(length)?;
        aligned.then_some(Self {
            start,
            address,
            length,
        })
    }

    /// The memory as the device sees it.
    #[must_use]
    pub const fn buffer(&self) -> Buffer {
        Buffer {
            address: self.address,
            length: self.length,
        }
    }

    /// Where the processor finds a buffer, if it lies in this memory whole.
    #[inline]
    pub(crate) fn find(&self, buffer: Buffer) -> Option<(NonNull<u8>, usize)> {
        let offset = buffer.address.checked_sub(self.address)?;
        let inside = offset.checked_add(buffer.length)? <= self.length;
        let offset = usize::try_from(offset).ok().filter(|_| inside)?;
        let length = usize::try_from(buffer.length).ok()?;
        // SAFETY: the offset is at most the length of the memory that `new` was told of, so the sum
        // stays in it or at its end.
        Some((unsafe { self.start.add(offset) }, length))
    }

    /// The same for words, so the buffer has to begin at one.
    #[inline]
    pub(crate) fn find_words(&self, buffer: Buffer) -> Result<(NonNull<u8>, usize), Fault> {
        self.find(buffer)
            .filter(|_| buffer.address.is_multiple_of(4))
            .ok_or(Fault::Address(buffer.address))
    }

    #[inline]
    fn word(&self, address: u64) -> Result<NonNull<u32>, Fault> {
        let length = 4;
        let (place, _) = self.find_words(Buffer { address, length })?;
        Ok(place.cast())
    }

    /// Reads the word at a bus address, once.
    #[inline]
    pub(crate) fn get(&self, address: u64) -> Result<u32, Fault> {
        let place = self.word(address)?;
        // SAFETY: `word` returns an aligned place in the memory that `new` was told of. The device may
        // write it at the same time, so the read is volatile and the value is a copy.
        Ok(unsafe { place.read_volatile() })
    }

    /// Writes the word at a bus address, once.
    #[inline]
    pub(crate) fn put(&self, address: u64, word: u32) -> Result<(), Fault> {
        let place = self.word(address)?;
        // SAFETY: as in `get`, and the memory may be written.
        unsafe { place.write_volatile(word) };
        Ok(())
    }
}

/// How shared memory is made visible to the other side. The caller brings this, because only it knows how
/// the memory is mapped and what the kernel lets it do.
///
/// Both calls get memory of a [`Region`] by the address that the processor uses, and return when the work is
/// done. If the caller gave out buffers of whole cache lines, as duty C4 of `docs/CALLER.md`
/// says, a range has whole lines, or is a descriptor that shares its lines with none that the
/// device writes.
pub trait Cache {
    /// How many bytes a cache line has, or 0 if there is nothing to do. The answer never changes.
    fn line(&self) -> u64;
    /// Writes back what the processor wrote, so that the device sees it.
    fn clean(&mut self, start: NonNull<u8>, length: usize);
    /// Drops what the cache holds, so that the processor sees what the device wrote.
    fn refresh(&mut self, start: NonNull<u8>, length: usize);
}

/// For a device that snoops the caches, or memory that is not cached: there is nothing to do.
#[derive(Clone, Copy, Debug)]
pub struct Same;

impl Cache for Same {
    #[inline]
    fn line(&self) -> u64 {
        0
    }
    #[inline]
    fn clean(&mut self, _: NonNull<u8>, _: usize) {}
    #[inline]
    fn refresh(&mut self, _: NonNull<u8>, _: usize) {}
}
