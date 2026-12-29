// SPDX-License-Identifier: MIT
//! The driver: hands to the core what happens, and to the machine what the core lists.

use odo_drive_core::{carry_out, Answer, Fault, Machine};

use crate::cores::{self, word, Memory};

/// The most registers that the core reads in one call: `OdoDrive.Rng200.Source.driver`.
pub const QUESTIONS: usize = 20;

/// The most words that one call gives.
pub const MOST: usize = 16;

/// What came of a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Drawn {
    /// So many words were put at the front of the caller's memory. It is 0 while the chip has nothing yet.
    Words(usize),
    /// The chip failed a test, or made nothing for a second. What it gave last was thrown away, and it is started anew. A chip that does this again and again
    /// is broken.
    Failed,
}

/// The driver of one random number generator, on one machine. It has no other state than the words of its core.
pub struct Driver<'a, M> {
    memory: &'a mut Memory,
    machine: M,
    fault: Option<Fault>,
}

impl<'a, M: Machine> Driver<'a, M> {
    /// Nothing is read or written before the first [`Driver::draw`].
    pub fn new(memory: &'a mut Memory, machine: M) -> Self {
        // A memory of zeros is a driver at its start: `OdoDrive.Rng200.start_fits`.
        memory.fill(0);
        Self {
            memory,
            machine,
            fault: None,
        }
    }

    /// Puts random words into `out`, as many as it has room for and the chip has made, at most [`MOST`]. `now` is in microseconds. The driver keeps no copy of what it
    /// gives.
    pub fn draw(&mut self, now: u64, out: &mut [u32]) -> Result<Drawn, Fault> {
        if let Some(fault) = self.fault {
            return Err(fault);
        }
        self.memory[word::WANTED] = out.len() as u64;
        self.run(now, out).inspect_err(|&fault| {
            // The core and the chip may disagree now, so there is no way on. Every later call fails as this one.
            self.fault = Some(fault);
        })
    }

    /// When it is worth to call [`Driver::draw`] again, in microseconds, if more is wanted. `None` after a fault.
    #[must_use]
    pub fn wake(&self) -> Option<u64> {
        self.fault.is_none().then(|| self.memory[word::WAKE])
    }

    /// Takes a step for each register that the core asks for, until it asks for nothing more.
    #[inline]
    fn run(&mut self, now: u64, out: &mut [u32]) -> Result<Drawn, Fault> {
        let mut told = [0, now];
        let mut drawn = Drawn::Words(0);
        for _ in 0..=QUESTIONS {
            self.memory[word::TOLD].copy_from_slice(&told);
            cores::step(self.memory);
            if self.memory[word::ANSWERED] != 1 {
                break;
            }
            let answer = carry_out(self.memory, &mut self.machine)?;
            match self.memory[word::NEWS] {
                0 => {}
                1 => drawn = Drawn::Words(self.give(out)?),
                _ => drawn = Drawn::Failed,
            }
            told = match answer {
                Answer::Nothing => return Ok(drawn),
                Answer::Register { value, .. } => [1, value.into()],
                // The driver has no descriptors.
                Answer::Descriptor(_) => break,
            };
        }
        Err(Fault::List)
    }

    /// Hands over the words that the core gives, and forgets them. The core has no more use for their places.
    #[inline]
    fn give(&mut self, out: &mut [u32]) -> Result<usize, Fault> {
        let count = usize::try_from(self.memory[word::GIVEN]).map_err(|_| Fault::List)?;
        let into = out.get_mut(..count).ok_or(Fault::List)?;
        let from = &mut self.memory[word::GOT];
        let given = from.get(..count).ok_or(Fault::List)?;
        for (into, &word) in into.iter_mut().zip(given) {
            *into = word.try_into().map_err(|_| Fault::List)?;
        }
        from.fill(0);
        Ok(count)
    }
}
