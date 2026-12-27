// SPDX-License-Identifier: MIT
//! The driver: hands to the core what happens, and to the machine what the core lists.

use odo_drive_core::{carry_out, Answer, Buffer, Fault, Machine};

use crate::board::{Board, MOST_FIXES};
use crate::cores::{self, Memory};
use crate::port::{Event, Failed, Job, Link, Speed, Submitted, Ticket};
use crate::registers::{DESIGN1, DESIGN10, DESIGN6};

/// The most questions that the core asks in one call: `OdoDrive.Gem.questions_end`.
pub const QUESTIONS: usize = 1047;

/// Words of the core's memory, by the table in `OdoDrive.Gem.Driver.Spec`.
mod word {
    use core::ops::Range;

    /// The memory for rings: a start and a length.
    pub(super) const RINGS: Range<usize> = 8..10;
    pub(super) const RING_LINE: usize = 10;
    pub(super) const BUFFER_LINE: usize = 11;
    pub(super) const ADDRESS_BITS: usize = 12;
    pub(super) const PINS: usize = 19;
    pub(super) const CHIP: usize = 20;
    /// For the judge, the clock. It leaves how that is divided.
    pub(super) const CLOCK: usize = 21;
    pub(super) const FIXES: usize = 22;
    pub(super) const RECEIVES: usize = 23;
    pub(super) const SENDS: usize = 24;
    pub(super) const BUFFER: usize = 25;
    pub(super) const LIMIT: usize = 27;
    /// The memory for buffers.
    pub(super) const DATA: Range<usize> = 28..30;
    pub(super) const PHASE: usize = 30;
    pub(super) const NOW: usize = 32;
    pub(super) const REST: usize = 33;
    pub(super) const MODE: usize = 40;
    /// The oldest request to receive, and the oldest to send.
    pub(super) const OLDEST: [usize; 2] = [43, 45];
    pub(super) const SENDING: usize = 46;
    pub(super) const ANSWERED: usize = 56;
    pub(super) const NEWS: Range<usize> = 57..60;
    pub(super) const REFUSAL: usize = 57;
    pub(super) const CALL: Range<usize> = 64..69;
    /// What three registers held, for the judge.
    pub(super) const SAYS: Range<usize> = 64..67;
    pub(super) const FIX: Range<usize> = 72..72 + 4 * super::MOST_FIXES;
    /// The requests: those to receive, and then those to send, for 256 descriptors each.
    pub(super) const SLOTS: [usize; 2] = [160, 160 + 4 * 256];
    /// When a frame has to be sent, among the four words of its request.
    pub(super) const DUE: usize = 3;
}

/// The phase in which the controller runs: `OdoDrive.Gem.running`.
const RUNNING: u64 = 4;

/// What the caller decides about a port.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    /// How many frames can wait to be received, 1 to 256.
    pub receives: u16,
    /// How many can wait to be sent, 1 to 256.
    pub sends: u16,
    /// The size of a buffer: a multiple of 64 from 1536 to 16320. The memory for buffers is divided into shares of
    /// this size, of which at most 1024 are used.
    pub buffer: u16,
    /// How long sending a frame may take, in microseconds. When it takes longer, the controller is started again.
    pub limit: u64,
}

/// How many bytes the memory for rings needs. It begins at a multiple of 16. `ahead` is how many descriptors the
/// controller reads ahead at most, which it says itself: with 0 in bits 8 to 15 of Design Configuration 10 it reads none,
/// and else 2 to the power of the greater of the two numbers there.
#[must_use]
pub const fn rings_length(receives: usize, sends: usize, ahead: usize) -> usize {
    (receives + sends + 2 + ahead) * 16
}

/// Why a controller or its memory cannot be served: `OdoDrive.Gem.Refusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The numbers of the controller's queues have a gap, or there are more than 8. A controller that is not there says
    /// that too.
    Queues,
    /// Addresses have more than 32 bits, and the controller takes only short ones.
    Reach,
    /// A ring has no descriptor or more than 256, or the size of a buffer is not as [`Settings`] says.
    Sizes,
    /// What the board part says has no room in the registers, or its clock is 0 or more than 560 MHz.
    Board,
    /// The memory goes beyond the last address, its parts share something, one is not made of whole cache lines, or a
    /// line is longer than a descriptor or does not divide a buffer.
    Memory,
    /// The memory is too short, see [`rings_length`], or goes over a multiple of 4 GiB. Or the rings do not begin at a
    /// multiple of 16, or the buffers at one of 64.
    Room,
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
    /// Only the first range of the machine's memory for buffers is used. `address_bits` is how many bits the
    /// device's addresses have on this machine: 32 to 64.
    pub fn new(
        memory: &'a mut Memory,
        mut machine: M,
        board: &Board,
        address_bits: u64,
        settings: Settings,
    ) -> Result<Self, Refused> {
        memory.fill(0);
        let lines = machine.lines();
        let rings = machine.rings();
        memory[word::RINGS].copy_from_slice(&[rings.address, rings.length]);
        if let Some(data) = machine.buffers(0) {
            memory[word::DATA].copy_from_slice(&[data.address, data.length]);
        }
        memory[word::RING_LINE] = lines.rings;
        memory[word::BUFFER_LINE] = lines.buffers;
        memory[word::ADDRESS_BITS] = address_bits;
        memory[word::PINS] = board.pins.into();
        memory[word::CHIP] = board.chip.into();
        memory[word::CLOCK] = board.clock;
        // One too many is enough for the judge to say so.
        memory[word::FIXES] = board.fixes.len() as u64;
        for (into, fix) in memory[word::FIX].chunks_exact_mut(4).zip(board.fixes) {
            into.copy_from_slice(&[
                fix.register.into(),
                fix.ask.into(),
                fix.keep.into(),
                fix.set.into(),
            ]);
        }
        memory[word::RECEIVES] = settings.receives.into();
        memory[word::SENDS] = settings.sends.into();
        memory[word::BUFFER] = settings.buffer.into();
        memory[word::LIMIT] = settings.limit;
        for (into, register) in memory[word::SAYS]
            .iter_mut()
            .zip([DESIGN6, DESIGN1, DESIGN10])
        {
            *into = machine.read(register).map_err(Refused::Fault)?.into();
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
            1 => Refusal::Queues,
            2 => Refusal::Reach,
            3 => Refusal::Sizes,
            4 => Refusal::Board,
            5 => Refusal::Memory,
            6 => Refusal::Room,
            _ => return Err(Refused::Fault(Fault::List)),
        };
        Err(Refused::Judged(refusal))
    }

    /// Lets the driver go on: at an interrupt of the controller, and at the time that [`Driver::wake`]
    /// names. More calls do no harm. `now` is in microseconds. `hear` gets what became of the requests, in order. It
    /// must return soon too.
    pub fn poll(&mut self, now: u64, mut hear: impl FnMut(Event)) -> Result<(), Fault> {
        self.run([0, now, 0, 0, 0], |memory| news(memory, &mut hear))
    }

    /// Hands over a request. `now` is in microseconds. If that is later than at the last call, this first does all that
    /// [`Driver::poll`] does, so that the limit of the request counts from now on.
    pub fn submit(
        &mut self,
        now: u64,
        job: Job,
        hear: impl FnMut(Event),
    ) -> Result<Submitted, Fault> {
        if now > self.memory[word::NOW] {
            self.poll(now, hear)?;
        }
        let (what, buffer) = match job {
            Job::Receive(buffer) => (3, buffer),
            Job::Send(buffer) => (4, buffer),
        };
        let Buffer { address, length } = buffer;
        let mut submitted = Submitted::Refused;
        self.run([what, address, length, 0, 0], |memory| {
            if let [1, ticket, _] = memory[word::NEWS] {
                submitted = Submitted::Accepted(Ticket(ticket));
            }
        })?;
        Ok(submitted)
    }

    /// When to call [`Driver::poll`], in microseconds, if no interrupt comes before: `OdoDrive.Gem.wake`. A time that is over
    /// means at once. `None` after a fault.
    #[must_use]
    pub fn wake(&self) -> Option<u64> {
        let memory = &self.memory;
        let rest = memory[word::REST];
        let time = if memory[word::PHASE] == RUNNING && memory[word::SENDING] != 0 {
            rest.min(slot(memory, 1, memory[word::OLDEST[1]])[word::DUE])
        } else {
            rest
        };
        self.fault.is_none().then_some(time)
    }

    /// The link, if there is one and the driver is ready for requests. When it goes away or changes, every request ends
    /// before the driver is ready again.
    #[must_use]
    pub fn link(&self) -> Option<Link> {
        let memory = &self.memory;
        let (speed, both_ways) = match memory[word::MODE] {
            _ if memory[word::PHASE] != RUNNING || self.fault.is_some() => return None,
            1 => (Speed::Ten, false),
            2 => (Speed::Ten, true),
            3 => (Speed::Hundred, false),
            4 => (Speed::Hundred, true),
            5 => (Speed::Thousand, true),
            _ => return None,
        };
        Some(Link { speed, both_ways })
    }

    /// Takes a step for each thing that the core asks for, until it asks for nothing more. `note` sees the
    /// memory after each. After a fault the core and the device may disagree, so there is no way on.
    #[inline]
    fn run(&mut self, mut call: [u64; 5], mut note: impl FnMut(&Memory)) -> Result<(), Fault> {
        if let Some(fault) = self.fault {
            return Err(fault);
        }
        for _ in 0..=QUESTIONS {
            self.memory[word::CALL].copy_from_slice(&call);
            cores::step(self.memory);
            let answer = if self.memory[word::ANSWERED] == 1 {
                note(self.memory);
                carry_out(self.memory, &mut self.machine)
            } else {
                Err(Fault::List)
            };
            call = match answer {
                Ok(Answer::Nothing) => return Ok(()),
                Ok(Answer::Register { register, value }) => {
                    [1, register.into(), value.into(), 0, 0]
                }
                Ok(Answer::Descriptor(loaded)) => {
                    let &[first, second] = loaded.words() else {
                        return Err(self.stop(Fault::List));
                    };
                    let (at, before) = (loaded.address(), loaded.first() as u64);
                    [2, at, before, first.into(), second.into()]
                }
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

/// The words of a request, by its ring and its descriptor: 0 is the ring for receiving.
fn slot(memory: &Memory, ring: usize, descriptor: u64) -> [u64; 4] {
    // The core keeps every descriptor's number below 256.
    let at = word::SLOTS[ring] + 4 * usize::from(descriptor.to_le_bytes()[0]);
    core::array::from_fn(|i| memory[at + i])
}

/// Says what became of requests in one step: `OdoDrive.Gem.newsOf`.
fn news(memory: &Memory, hear: &mut impl FnMut(Event)) {
    let &[kind, a, b] = &memory[word::NEWS] else {
        return;
    };
    let mut both = |ticket, end| {
        hear(Event::Finished(Ticket(ticket), end));
        hear(Event::Returned(Ticket(ticket)));
    };
    match kind {
        3 | 4 => {
            // Every request that is open: so many to receive, and so many to send.
            let sizes = [memory[word::RECEIVES], memory[word::SENDS]];
            for (ring, count) in [a, b].into_iter().enumerate() {
                let oldest = memory[word::OLDEST[ring]];
                for i in 0..count.min(sizes[ring]) {
                    let place = oldest + i;
                    let around = if place < sizes[ring] { 0 } else { sizes[ring] };
                    let ticket = Ticket(slot(memory, ring, place - around)[0]);
                    hear(if kind == 3 {
                        Event::Finished(ticket, Err(Failed))
                    } else {
                        Event::Returned(ticket)
                    });
                }
            }
        }
        5 => both(a, Err(Failed)),
        6 => both(a, Ok(b)),
        _ => {}
    }
}
