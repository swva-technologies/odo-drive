// SPDX-License-Identifier: MIT
//! The driver: hands to the core what happens, and to the machine what the core lists.

use odo_drive_core::{carry_out, Answer, Buffer, Fault, Loaded, Machine};

use crate::board::Board;
use crate::cores::{self, word, Memory};
use crate::disk::{Event, Format, Job, Submitted, Ticket};
use crate::registers::CAPABILITIES;

/// The most questions that the core asks in one call: `OdoDrive.Nvme.questions_end`, for a queue of 64.
pub const QUESTIONS: usize = 76;

/// The words of a call.
type Call = [u64; 12];

/// What the caller decides about a disk.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    /// How many bytes a block of the disk has: 512, 1024, 2048 or 4096. The driver asks the disk before it takes a request, and
    /// [`Driver::unfit`] says so if that is wrong.
    pub block: u64,
    /// How many entries the queue has: 16, 32, 48 or 64. One less can be open at a time.
    pub depth: u64,
    /// How long a request may take, in microseconds. When one takes longer, all requests end and the controller is
    /// started again.
    pub limit: u64,
}

/// How many bytes the memory for rings needs, for this many bytes of memory for buffers. It begins at a multiple of 4096. No more
/// than 256 MiB for buffers are used.
#[must_use]
pub const fn rings_length(buffers: usize) -> usize {
    let pages = if buffers / 4096 > 65536 {
        65536
    } else {
        buffers / 4096
    };
    4096 * (6 + pages.div_ceil(256))
}

/// Why a controller or its memory cannot be served: `OdoDrive.Nvme.Refusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It takes no commands for reading and writing, or it has no pages of 4 KiB. A controller that is not there says that
    /// too.
    Commands,
    /// The depth is not as [`Settings`] says, or the controller has only shorter queues.
    Depth,
    /// The size of a block is not as [`Settings`] says.
    Blocks,
    /// Addresses have more bits than the controller can use.
    Reach,
    /// The memory goes beyond the last address, its parts share something, or one is not made of whole cache lines.
    Memory,
    /// The memory for rings is too short, see [`rings_length`], there is no page for buffers, or one of both does not begin
    /// at a multiple of 4096.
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
        memory[word::REACH] = board.reach;
        // The judge refuses 0.
        memory[word::SHIFT] = if settings.block.is_power_of_two() {
            settings.block.trailing_zeros().into()
        } else {
            0
        };
        memory[word::DEPTH] = settings.depth;
        memory[word::LIMIT] = settings.limit;
        for (into, register) in memory[word::SAYS].iter_mut().zip(CAPABILITIES) {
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
            1 => Refusal::Commands,
            2 => Refusal::Depth,
            3 => Refusal::Blocks,
            4 => Refusal::Reach,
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
        self.run(call(&[0, now]), |memory| cores::news(memory, &mut hear))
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
        let moves = |what, first, blocks, buffer: Buffer| {
            call(&[what, first, blocks, buffer.address, buffer.length])
        };
        let asked = match job {
            Job::Read {
                first,
                blocks,
                buffer,
            } => moves(3, first, blocks, buffer),
            Job::Write {
                first,
                blocks,
                buffer,
            } => moves(4, first, blocks, buffer),
            Job::Flush => call(&[5]),
        };
        let mut submitted = Submitted::Refused;
        self.run(asked, |memory| {
            if let [1, ticket, _] = memory[word::NEWS] {
                submitted = Submitted::Accepted(Ticket(ticket));
            }
        })?;
        Ok(submitted)
    }

    /// When to call [`Driver::poll`], in microseconds, if no interrupt comes before. A time that is over means
    /// at once. `None` after a fault.
    #[must_use]
    pub fn wake(&self) -> Option<u64> {
        self.fault.is_none().then(|| cores::wake(self.memory))
    }

    /// How many blocks the disk has, if it is ready for requests. After a failure that is said anew, and it may be another
    /// number.
    #[must_use]
    pub fn blocks(&self) -> Option<u64> {
        self.is_in(cores::RUNNING)
            .then(|| self.memory[word::BLOCKS])
    }

    /// How many bytes a request may move at most, if the disk is ready.
    #[must_use]
    pub fn most(&self) -> Option<u64> {
        self.is_in(cores::RUNNING).then(|| self.memory[word::MOST])
    }

    /// How the disk keeps its blocks, if that is not as [`Settings`] says. The controller was told to stop, and the driver does
    /// nothing more. The caller can begin again with another size of a block, if the disk keeps no other bytes with its blocks.
    #[must_use]
    pub fn unfit(&self) -> Option<Format> {
        let found = self.memory[word::FOUND];
        let block = 1_u64.checked_shl(((found >> 16) & 0xff) as u32);
        self.is_in(cores::UNFIT).then_some(Format {
            // No disk has blocks of one byte: that stands for a format that was not looked at.
            block: block.filter(|&block| block > 1).unwrap_or(0),
            beside: found & 0xffff,
        })
    }

    /// Whether the driver is in this phase.
    fn is_in(&self, phase: u64) -> bool {
        self.fault.is_none() && self.memory[word::PHASE] == phase
    }

    /// Takes a step for each thing that the core asks for, until it asks for nothing more. `note` sees the
    /// memory after each, when its actions are done. After a fault the core and the device may disagree, so there is no
    /// way on.
    #[inline]
    fn run(&mut self, mut call: Call, mut note: impl FnMut(&Memory)) -> Result<(), Fault> {
        if let Some(fault) = self.fault {
            return Err(fault);
        }
        for _ in 0..=QUESTIONS {
            self.memory[word::CALL].copy_from_slice(&call);
            cores::step(self.memory);
            let answer = if self.memory[word::ANSWERED] == 1 {
                // The news comes after the actions: a buffer is refreshed before its owner hears that it is back.
                let answer = carry_out(self.memory, &mut self.machine);
                if answer.is_ok() {
                    note(self.memory);
                }
                answer
            } else {
                Err(Fault::List)
            };
            call = match answer {
                Ok(Answer::Nothing) => return Ok(()),
                Ok(Answer::Register { register, value }) => {
                    self::call(&[1, register.into(), value.into()])
                }
                Ok(Answer::Descriptor(loaded)) => match told(&loaded) {
                    Some(call) => call,
                    None => return Err(self.stop(Fault::List)),
                },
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

/// A call with these words, all others being 0.
fn call(words: &[u64]) -> Call {
    core::array::from_fn(|i| words.get(i).copied().unwrap_or(0))
}

/// The call that tells the core what it asked for. `None` if there are more words than it ever asks for.
fn told(loaded: &Loaded) -> Option<Call> {
    let words = loaded.words();
    let (first, count) = (loaded.first() as u64, words.len() as u64);
    let mut call = call(&[2, loaded.address(), first, count]);
    let into = call.get_mut(4..4 + words.len())?;
    for (into, &word) in into.iter_mut().zip(words) {
        *into = word.into();
    }
    Some(call)
}
