// SPDX-License-Identifier: MIT
//! Reads the vectors, which are decimal numbers with white space between them.

use core::str::SplitAsciiWhitespace;

/// What went wrong, and after how many vectors or steps that were right.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Failure(pub(crate) &'static str, pub(crate) usize);

/// Fails with these words unless something holds.
pub(crate) fn ensure(holds: bool, what: &'static str, at: usize) -> Result<(), Failure> {
    if holds {
        Ok(())
    } else {
        Err(Failure(what, at))
    }
}

/// The numbers that are left, and how many vectors have agreed.
#[derive(Clone)]
pub(crate) struct Vectors {
    numbers: SplitAsciiWhitespace<'static>,
    pub(crate) agreed: usize,
}

impl Vectors {
    /// The vectors of the action lists.
    pub(crate) fn actions() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/actions.vectors")))
    }

    /// The vectors of the SD card driver.
    pub(crate) fn sd() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/sd.vectors")))
    }

    /// The vectors of the driver of an xHCI controller.
    pub(crate) fn xhci() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/xhci.vectors")))
    }

    /// The vectors of hubs, keyboards and mice.
    pub(crate) fn usb() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/usb.vectors")))
    }

    /// Those of the driver of a disk.
    pub(crate) fn disk() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/usb-disk.vectors")))
    }

    /// The vectors of the driver of a GEM.
    pub(crate) fn gem() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/gem.vectors")))
    }

    /// The vectors of the NVMe driver.
    pub(crate) fn nvme() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/nvme.vectors")))
    }

    /// The vectors of the windows of a bridge.
    pub(crate) fn bridge() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/bridge.vectors")))
    }

    /// The vectors of the driver of an SMMU.
    pub(crate) fn smmu() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/smmu.vectors")))
    }

    /// The vectors of the driver of a serial port.
    pub(crate) fn pl011() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/pl011.vectors")))
    }

    /// The vectors of the driver of a random number generator.
    pub(crate) fn rng200() -> Self {
        Self::new(include_str!(concat!(env!("OUT_DIR"), "/rng200.vectors")))
    }

    fn new(text: &'static str) -> Self {
        Self {
            numbers: text.split_ascii_whitespace(),
            agreed: 0,
        }
    }

    /// The next number, or `None` at the end.
    pub(crate) fn first(&mut self) -> Result<Option<u64>, Failure> {
        let malformed = self.malformed();
        let number = self.numbers.next();
        number.map(|n| n.parse().map_err(|_| malformed)).transpose()
    }

    /// The next number, which must be there.
    pub(crate) fn next(&mut self) -> Result<u64, Failure> {
        self.first()?.ok_or(self.malformed())
    }

    /// Fills the front of `into` with as many numbers as the next one says, and returns that part.
    pub(crate) fn fill<'a>(&mut self, into: &'a mut [u64]) -> Result<&'a mut [u64], Failure> {
        let count = usize::try_from(self.next()?).map_err(|_| self.malformed())?;
        let part = into.get_mut(..count).ok_or(self.malformed())?;
        for word in &mut *part {
            *word = self.next()?;
        }
        Ok(part)
    }

    /// Writes words to their places: as many pairs of a place and a word as the next number says.
    pub(crate) fn put(&mut self, into: &mut [u64]) -> Result<(), Failure> {
        for _ in 0..self.next()? {
            let place = usize::try_from(self.next()?).map_err(|_| self.malformed())?;
            let word = self.next()?;
            *into.get_mut(place).ok_or(self.malformed())? = word;
        }
        Ok(())
    }

    /// The failure of vectors that are not in their format.
    pub(crate) fn malformed(&self) -> Failure {
        Failure("the vectors are not in their format", self.agreed)
    }
}
