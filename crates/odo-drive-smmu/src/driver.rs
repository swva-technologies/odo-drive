// SPDX-License-Identifier: MIT
//! The driver: hands to the core what happens, and to the machine what the core lists.

use odo_drive_core::{carry_out, Answer, Buffer, Fault, Machine};

use crate::cores::{self, word, Memory};
use crate::jobs::{Event, Job, Submitted, Ticket};
use crate::registers::CAPABILITIES;

/// The most questions that the core asks in one call: `OdoDrive.Smmu.answers_ask_nothing_more`.
pub const QUESTIONS: usize = 1;

/// The words of a call.
type Call = [u64; 6];

/// What the caller decides about an SMMU.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    /// Devices whose stream is below `2 ^ depth` can get memory: 6 to 20. All others are refused.
    pub depth: u32,
    /// How many devices can have memory at a time: 1 to 16.
    pub devices: usize,
    /// How long the SMMU may take to carry out orders, in microseconds. When it takes longer, all requests end and it is started
    /// again. For being switched on or off it may take as long as it likes, because it cannot be told anything else meanwhile.
    pub limit: u64,
    /// Whether the SMMU reads its tables with the caches. If so, the memory for its tables is mapped as normal memory that the caches may
    /// hold, and nothing has to be cleaned. An SMMU that cannot do that is refused.
    pub cached: bool,
}

impl Settings {
    /// How many bytes the table of streams has.
    const fn table(&self) -> usize {
        64 << if self.depth > 20 { 20 } else { self.depth }
    }
}

/// How many pages the first table of a device has.
const fn roots(address_bits: u64) -> usize {
    match address_bits {
        0..=39 => 1,
        40 => 2,
        41 => 4,
        42 => 8,
        _ => 16,
    }
}

/// How many bytes the memory for rings needs. The SMMU's tables are there.
#[must_use]
pub const fn rings_length(settings: &Settings, address_bits: u64) -> usize {
    let devices = if settings.devices > 16 {
        16
    } else {
        settings.devices
    };
    settings.table() + 4096 * ((roots(address_bits) + 8) * devices + 1)
}

/// The memory for rings begins at a multiple of this. That is enough if `depth` is at least `address_bits - 33`: otherwise the
/// first byte after the table of streams, which has `64 << depth` bytes, has to be at a multiple of `4096 << (address_bits - 39)` too.
#[must_use]
pub const fn rings_alignment(settings: &Settings) -> usize {
    settings.table()
}

/// Why an SMMU or its memory cannot be served: `OdoDrive.Smmu.Refusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It lacks something that the driver needs: a second stage of translation, tables for 64 bits, pages of 4 KiB, a queue of four orders, or tables that
    /// the driver can place. Or it keeps requests that fail. An SMMU that is not there says that too.
    Abilities,
    /// The depth is not as [`Settings`] says, or a stream has fewer bits.
    Streams,
    /// The number of devices is not as [`Settings`] says.
    Devices,
    /// The processor caches the tables, but the SMMU does not look there.
    Caches,
    /// Addresses have more than 43 bits, or more than the SMMU can use.
    Reach,
    /// It is not shut: see [`shut`](crate::shut).
    Open,
    /// The memory goes beyond the last address, its parts share something, or one is not made of whole cache lines.
    Memory,
    /// The memory for rings is too short, see [`rings_length`], or does not begin where it has to, see [`rings_alignment`].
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

/// The driver of one SMMU, on one machine. It has no other state than the words of its core.
pub struct Driver<'a, M> {
    memory: &'a mut Memory,
    machine: M,
    fault: Option<Fault>,
}

impl<'a, M: Machine> Driver<'a, M> {
    /// Reads what the SMMU says of itself, once, and lets the core judge it. [`shut`](crate::shut) said before that it is shut. Nothing is
    /// written before the first [`Driver::poll`], which the caller owes at once.
    ///
    /// The machine has the registers and the memory for rings. `devices` is the memory that devices can be given. The driver never uses that
    /// itself, so it is not mapped here. `address_bits` is how many bits the addresses of both have: 32 to 43.
    pub fn new(
        memory: &'a mut Memory,
        mut machine: M,
        devices: Buffer,
        address_bits: u64,
        settings: Settings,
    ) -> Result<Self, Refused> {
        memory.fill(0);
        let rings = machine.rings();
        memory[word::RINGS].copy_from_slice(&[rings.address, rings.length]);
        memory[word::RING_LINE] = machine.lines().rings;
        memory[word::DATA].copy_from_slice(&[devices.address, devices.length]);
        memory[word::ADDRESS_BITS] = address_bits;
        memory[word::DEPTH] = settings.depth.into();
        memory[word::DEVICES] = settings.devices as u64;
        memory[word::CACHED] = settings.cached.into();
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
            1 => Refusal::Abilities,
            2 => Refusal::Streams,
            3 => Refusal::Devices,
            4 => Refusal::Caches,
            5 => Refusal::Reach,
            6 => Refusal::Open,
            7 => Refusal::Memory,
            8 => Refusal::Room,
            _ => return Err(Refused::Fault(Fault::List)),
        };
        Err(Refused::Judged(refusal))
    }

    /// Lets the driver go on, at the time that [`Driver::wake`] names. More calls do no harm. `now` is in microseconds. `hear` gets what
    /// became of the requests, in order. It must return soon too.
    pub fn poll(&mut self, now: u64, mut hear: impl FnMut(Event)) -> Result<(), Fault> {
        self.run([0, now, 0, 0, 0, 0], |memory| {
            cores::news(memory, &mut hear);
        })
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
        let asked = match job {
            Job::Lend {
                stream,
                rings,
                buffers,
            } => [
                2,
                stream.into(),
                rings.address,
                rings.length,
                buffers.address,
                buffers.length,
            ],
            Job::Cut { stream } => [3, stream.into(), 0, 0, 0, 0],
        };
        let mut submitted = Submitted::Refused;
        self.run(asked, |memory| {
            if let [1, ticket, _] = memory[word::NEWS] {
                submitted = Submitted::Accepted(Ticket(ticket));
            }
        })?;
        Ok(submitted)
    }

    /// When to call [`Driver::poll`], in microseconds. A time that is over means at once. While nothing is under way that is never:
    /// `u64::MAX`. `None` after a fault.
    #[must_use]
    pub fn wake(&self) -> Option<u64> {
        self.fault.is_none().then(|| cores::wake(self.memory))
    }

    /// Whether a request can be made now.
    #[must_use]
    pub fn ready(&self) -> bool {
        self.fault.is_none() && self.memory[word::PHASE] == cores::RUNNING
    }

    /// Whether the device with this stream reaches all of its memory. Its own driver may start it only then, and the caller cuts it off only when it
    /// has stopped.
    pub fn opened(&mut self, stream: u32) -> bool {
        self.fault.is_none() && cores::opened(self.memory, stream.into())
    }

    /// Takes a step for each thing that the core asks for, until it asks for nothing more. `note` sees the
    /// memory after each, when its actions are done. After a fault the core and the SMMU may disagree, so there is no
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
                    [1, register.into(), value.into(), 0, 0, 0]
                }
                // The driver never reads what it wrote.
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
