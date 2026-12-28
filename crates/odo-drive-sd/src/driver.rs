// SPDX-License-Identifier: MIT
//! The driver: hands to the core what happens, and to the machine what the core lists.

use odo_drive_core::{carry_out, Answer, Buffer, Fault, Machine};

use crate::board::Board;
use crate::cores::{self, Call, Memory};
use crate::registers::{CAPABILITIES, MODES, VERSION};

/// The most buffers that a request can have: `OdoDrive.Sdhci.most`. A small memory for descriptors allows
/// fewer, one for each 12 bytes of it, or 8 if addresses have 32 bits.
pub const MOST_BUFFERS: usize = 128;

/// How many ranges of memory for buffers there can be.
const MOST_RANGES: usize = 15;
/// How many writes a board part can ask for.
const MOST_WRITES: usize = 8;
/// The most registers that the core asks for in one call: `OdoDrive.Sdhci.questions_end`, and the first one.
const MOST_QUESTIONS: usize = 24;

/// Words of the core's memory, by the table in `OdoDrive.Sdhci.Driver.Spec`.
mod word {
    use core::ops::Range;

    pub(super) const RANGES: usize = 8;
    pub(super) const RING_LINE: usize = 9;
    pub(super) const BUFFER_LINE: usize = 10;
    pub(super) const ADDRESS_BITS: usize = 11;
    pub(super) const LIMIT: usize = 14;
    pub(super) const WRITES: usize = 17;
    pub(super) const WAKE: usize = 21;
    pub(super) const NUMBER: usize = 26;
    pub(super) const ANSWERED: usize = 40;
    pub(super) const NEWS: usize = 41;
    pub(super) const TICKET: usize = 42;
    pub(super) const BYTES: usize = 43;
    pub(super) const BLOCKS: usize = 45;
    pub(super) const SUPPLY: usize = 46;
    pub(super) const SAYS: usize = 48;
    pub(super) const VERSION: usize = 49;
    pub(super) const CLOCK: usize = 50;
    pub(super) const REFUSAL: usize = 51;
    pub(super) const MODES: usize = 52;
    pub(super) const SWITCHED: usize = 53;
    pub(super) const REACH: usize = 54;
    /// The memory for descriptors: a start and a length.
    pub(super) const RINGS: Range<usize> = 64..66;
    /// The same of each range of memory for buffers.
    pub(super) const SPANS: Range<usize> = 66..66 + 2 * super::MOST_RANGES;
    pub(super) const BOARD: Range<usize> = 96..96 + super::MOST_WRITES;
    /// The buffers of a request.
    pub(super) const ASKED: Range<usize> = 384..384 + 2 * super::MOST_BUFFERS;
}

/// The number of a request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ticket(pub u64);

/// What a caller can want of a card. A block has 512 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Job<'a> {
    /// Move blocks from the card to the buffers.
    Read {
        /// The first block.
        first: u64,
        /// How many, at most 65535.
        blocks: u64,
        /// Where to, by the addresses that the device uses. See [`Job::Write`].
        buffers: &'a [Buffer],
    },
    /// Move blocks from the buffers to the card.
    Write {
        /// The first block.
        first: u64,
        /// How many, at most 65535.
        blocks: u64,
        /// Where from. Each has 8 to 65536 bytes, begins and ends at a multiple of 8 bytes and of the cache
        /// line, if the caches need care, and lies in one range of the memory for buffers. None lies across a
        /// multiple of 128 MiB, by the addresses that the device uses. They share nothing, and have as many
        /// bytes together as the blocks.
        buffers: &'a [Buffer],
    },
    /// Wait until the card has stored everything that was written, and say whether all of it was.
    Flush,
}

/// What became of a request that was handed over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub enum Submitted {
    /// It is under way. Its buffers belong to the device until [`Heard::returned`] names it.
    Accepted(Ticket),
    /// It was not taken, and nothing was done: no card is ready, another request is open, the blocks are
    /// not all on the card, or the buffers are not as [`Job::Write`] says.
    Refused,
}

/// A request that failed. The card may have done all of it, a part or nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failed;

/// What happened during a call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[must_use = "a request may be over"]
pub struct Heard {
    /// This request is over, with so many bytes moved. Each request ends once.
    pub finished: Option<(Ticket, Result<u64, Failed>)>,
    /// The device is done with the buffers of this request. After a failure this can come later than the
    /// end, or never if the controller does not even reset itself (duty C9 of `docs/CALLER.md`).
    pub returned: Option<Ticket>,
}

/// A card that can be used.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Card {
    /// How many cards there were so far, this one included. A caller that finds another number has another
    /// card before it.
    pub number: u64,
    /// How many blocks of 512 bytes it has.
    pub blocks: u64,
}

/// What the slot can do beside giving a card 3.3 volts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    /// Nothing. A card runs with signals at 3.3 volts, at up to 50 MHz.
    Fixed,
    /// Its power can be cut, and its signals can change to 1.8 volts and back. Either the caller does so as
    /// [`Driver::supply`] says, or the controller does it by its own registers. A card that can will run at up to
    /// 208 MHz if the controller has the mode SDR104, and at up to 100 MHz if it has only SDR50.
    Switched,
}

/// What the slot has to give the card: `OdoDrive.Sdhci.Supply`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Supply {
    /// No power, and signals at 3.3 volts.
    Off,
    /// Power, and signals at 3.3 volts.
    High,
    /// Power, and signals at 1.8 volts.
    Low,
}

/// Why a controller or its memory cannot be served: `OdoDrive.Sdhci.Refusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// There are more than 15 ranges for buffers, or more than 8 writes to the board.
    Many,
    /// The controller follows a version of the standard before 3.00.
    Version,
    /// It has no ADMA2.
    Descriptors,
    /// It cannot supply a card with 3.3 volts.
    Voltage,
    /// Its clock is not known, or cannot be divided for a new card.
    Clock,
    /// Addresses have more than 32 bits, and it has no long ones, or more than the [`Board`] says that it can use.
    Reach,
    /// A range goes beyond the last address, two share something, or one is not made of whole cache lines.
    Memory,
    /// There is no room for a table, or its place is not aligned: to 8 bytes with long addresses, else to 4.
    Table,
}

/// Why there is no driver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The judge said no.
    Judged(Refusal),
    /// The machine did not do what it was asked.
    Fault(Fault),
}

/// The driver of one controller, on one machine. It has no other state than the words of its core.
pub struct Driver<'a, M> {
    memory: &'a mut Memory,
    machine: M,
    fault: Option<Fault>,
}

impl<'a, M: Machine> Driver<'a, M> {
    /// Reads what the controller says of itself, once, and lets the core judge it. Nothing is written to the
    /// controller before the first [`Driver::poll`], which the caller owes at once.
    ///
    /// `address_bits` is how many bits the device's addresses have on this machine: 32 to 64. No request
    /// takes longer than `limit` microseconds. With [`Slot::Switched`] the caller owes duty C11 of
    /// `docs/CALLER.md`, from before this call on. The machine has to be able to pause (duty C13): the driver does so for 10
    /// microseconds after each write while the card's clock is slow, because some controllers lose the next one
    /// otherwise.
    pub fn new(
        memory: &'a mut Memory,
        mut machine: M,
        board: &Board,
        address_bits: u64,
        limit: u64,
        slot: Slot,
    ) -> Result<Self, Refused> {
        // Without a way to pause no card would start, so the caller hears of it now.
        machine.pause(0).map_err(Refused::Fault)?;
        memory.fill(0);
        let lines = machine.lines();
        let ranges = (0..=MOST_RANGES).map_while(|i| machine.buffers(i)).count();
        // One too many is enough for the judge to say so.
        memory[word::RANGES] = ranges as u64;
        memory[word::RING_LINE] = lines.rings;
        memory[word::BUFFER_LINE] = lines.buffers;
        memory[word::ADDRESS_BITS] = address_bits;
        memory[word::LIMIT] = limit;
        memory[word::WRITES] = board.writes.len() as u64;
        memory[word::CLOCK] = board.clock;
        memory[word::REACH] = board.reach;
        memory[word::SAYS] = machine.read(CAPABILITIES).map_err(Refused::Fault)?.into();
        memory[word::MODES] = machine.read(MODES).map_err(Refused::Fault)?.into();
        memory[word::SWITCHED] = (slot == Slot::Switched).into();
        memory[word::VERSION] = machine.read(VERSION).map_err(Refused::Fault)?.into();
        put(&mut memory[word::RINGS], [machine.rings()]);
        put(
            &mut memory[word::SPANS],
            (0..MOST_RANGES).map_while(|i| machine.buffers(i)),
        );
        for (into, &(register, value)) in memory[word::BOARD].iter_mut().zip(board.writes) {
            *into = u64::from(register) << 32 | u64::from(value);
        }
        cores::judge(memory);
        let refusal = match memory[word::REFUSAL] {
            0 => {
                return Ok(Self {
                    memory,
                    machine,
                    fault: None,
                })
            }
            1 => Refusal::Many,
            2 => Refusal::Version,
            3 => Refusal::Descriptors,
            4 => Refusal::Voltage,
            5 => Refusal::Clock,
            6 => Refusal::Reach,
            7 => Refusal::Memory,
            8 => Refusal::Table,
            _ => return Err(Refused::Fault(Fault::List)),
        };
        Err(Refused::Judged(refusal))
    }

    /// Lets the driver go on: at an interrupt of the controller, and at the time that [`Driver::wake`]
    /// names. More calls do no harm. `now` is in microseconds.
    pub fn poll(&mut self, now: u64) -> Result<Heard, Fault> {
        let mut heard = Heard::default();
        self.run(Call::Time { now }, |memory| note(memory, &mut heard))?;
        Ok(heard)
    }

    /// Hands over a request. `now` is in microseconds.
    pub fn submit(&mut self, now: u64, job: Job<'_>) -> Result<Submitted, Fault> {
        let (what, first, blocks, buffers) = match job {
            Job::Read {
                first,
                blocks,
                buffers,
            } => (2, first, blocks, buffers),
            Job::Write {
                first,
                blocks,
                buffers,
            } => (3, first, blocks, buffers),
            Job::Flush => (4, 0, 0, &[][..]),
        };
        // The core gets the true number. If it is too large, the request is refused.
        put(&mut self.memory[word::ASKED], buffers.iter().copied());
        let call = Call::Ask {
            what,
            first,
            blocks,
            buffers: buffers.len() as u64,
            now,
        };
        let mut submitted = Submitted::Refused;
        self.run(call, |memory| {
            if memory[word::NEWS] == 1 {
                submitted = Submitted::Accepted(Ticket(memory[word::TICKET]));
            }
        })?;
        Ok(submitted)
    }

    /// When to call [`Driver::poll`], in microseconds, if no interrupt comes before. `None` if only an
    /// interrupt or a request is a reason to call.
    ///
    /// The controller's interrupt can stay raised after a call, while a card is busy. A caller that
    /// finds it raised again at once can leave it masked until this time.
    #[must_use]
    pub fn wake(&self) -> Option<u64> {
        Some(self.memory[word::WAKE]).filter(|&time| time != u64::MAX && self.fault.is_none())
    }

    /// The card, if one can be used. A card that is pulled out is noticed at the next request, which fails.
    #[must_use]
    pub fn card(&mut self) -> Option<Card> {
        cores::blocks(self.memory);
        let blocks = self.memory[word::BLOCKS];
        let number = self.memory[word::NUMBER];
        (blocks != 0 && self.fault.is_none()).then_some(Card { number, blocks })
    }

    /// What the slot has to give the card from now on. The caller looks after each call of [`Driver::poll`] and
    /// [`Driver::submit`], and switches before the next one. For a [`Slot::Fixed`] it is always [`Supply::High`]. After a fault it
    /// changes no more.
    #[must_use]
    pub fn supply(&mut self) -> Supply {
        cores::supply(self.memory);
        match self.memory[word::SUPPLY] {
            0 => Supply::Off,
            2 => Supply::Low,
            _ => Supply::High,
        }
    }

    /// Takes a step for each thing that the core asks for, until it asks for nothing more. `note` sees the
    /// memory after each. After a fault the core and the device may disagree, so there is no way on.
    #[inline]
    fn run(&mut self, mut call: Call, mut note: impl FnMut(&Memory)) -> Result<(), Fault> {
        if let Some(fault) = self.fault {
            return Err(fault);
        }
        for _ in 0..=MOST_QUESTIONS {
            cores::step(self.memory, call);
            let answer = if self.memory[word::ANSWERED] == 1 {
                note(self.memory);
                carry_out(self.memory, &mut self.machine)
            } else {
                Err(Fault::List)
            };
            call = match answer {
                Ok(Answer::Nothing) => return Ok(()),
                Ok(Answer::Register { register, value }) => Call::Register {
                    register: register.into(),
                    value: value.into(),
                },
                Ok(Answer::Descriptor(_)) => return Err(self.stop(Fault::List)),
                Err(fault) => return Err(self.stop(fault)),
            };
        }
        Err(self.stop(Fault::List))
    }

    /// Every later call fails as this one.
    fn stop(&mut self, fault: Fault) -> Fault {
        self.fault = Some(fault);
        fault
    }
}

/// Adds the news of one step: `OdoDrive.Sdhci.newsOf`. Only one request is open at a time, so there is at most
/// one of each kind in a call.
fn note(memory: &Memory, heard: &mut Heard) {
    let ticket = Ticket(memory[word::TICKET]);
    let (finished, returned) = match memory[word::NEWS] {
        3 => (Some(Err(Failed)), false),
        4 => (Some(Ok(memory[word::BYTES])), true),
        5 => (Some(Err(Failed)), true),
        6 => (None, true),
        _ => (None, false),
    };
    if let Some(end) = finished {
        heard.finished = Some((ticket, end));
    }
    if returned {
        heard.returned = Some(ticket);
    }
}

/// Writes ranges as the core has them, a start and a length each, as far as there is room.
#[inline]
fn put(memory: &mut [u64], buffers: impl IntoIterator<Item = Buffer>) {
    for (into, buffer) in memory.chunks_exact_mut(2).zip(buffers) {
        into.copy_from_slice(&[buffer.address, buffer.length]);
    }
}
