// SPDX-License-Identifier: MIT
//! The driver: hands to the core what happens, and to the machine what the core lists.

use odo_drive_core::{carry_out, Answer, Fault, Machine};

use crate::cores::{self, word, Memory};
use crate::registers::DESCRIBED;

/// The most registers that the core reads in one call: `OdoDrive.Pl011.Line.driver`.
pub const QUESTIONS: usize = 130;

/// The most bytes that one call sends. No port has room for more at once.
pub const CHUNK: usize = 32;

/// What the caller says of a port beside its registers: `OdoDrive.Pl011.Wishes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Wishes {
    /// The clock of the port, in Hz.
    pub clock: u64,
    /// How many bits it shall move in a second.
    pub speed: u64,
    /// What the port is, if the board's device tree says so with `arm,primecell-periphid`. Then the port itself is not believed.
    pub identity: Option<u32>,
}

/// How a character came.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quality {
    /// As it was sent, as far as the port can tell.
    Good,
    /// Its end is wrong, so the byte may be too. Often the two sides have not the same speed.
    Damaged,
    /// It is none: the line was low for longer than a character lasts. The sender did that on purpose, or the line is cut.
    Break,
}

/// A character that came.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Heard {
    /// The byte.
    pub byte: u8,
    /// How it came.
    pub quality: Quality,
    /// Others that came around it are lost, because nobody took them in time.
    pub lost: bool,
}

/// Why a port cannot be served: `OdoDrive.Pl011.Refusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// It is no PL011 of Arm's. A port that is not there says that too.
    Identity,
    /// Its clock cannot be divided so that it has this speed.
    Speed,
}

/// Why there is no driver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The judge said no.
    Judged(Refusal),
    /// The machine did not do what it was asked.
    Fault(Fault),
}

/// What a core said in one step.
enum News {
    None,
    Sent(usize),
    Heard(Heard),
}

/// The driver of one serial port, on one machine. It has no other state than the words of its core.
pub struct Driver<'a, M> {
    memory: &'a mut Memory,
    machine: M,
    fault: Option<Fault>,
}

impl<'a, M: Machine> Driver<'a, M> {
    /// Reads what the port says of itself and which speed firmware left there, once, and lets the core judge it. Nothing is written before the
    /// first [`Driver::poll`], which the caller owes at once.
    pub fn new(memory: &'a mut Memory, mut machine: M, wishes: Wishes) -> Result<Self, Refused> {
        memory.fill(0);
        memory[word::CLOCK] = wishes.clock;
        memory[word::SPEED] = wishes.speed;
        if let Some(identity) = wishes.identity {
            memory[word::IDENTITY].copy_from_slice(&[1, identity.into()]);
        }
        for (into, register) in memory[word::SAYS].iter_mut().zip(DESCRIBED) {
            *into = machine.read(register).map_err(Refused::Fault)?.into();
        }
        cores::judge(memory);
        let refusal = match memory[word::ANSWERED] {
            0 => {
                return Ok(Self {
                    memory,
                    machine,
                    fault: None,
                })
            }
            1 => Refusal::Identity,
            2 => Refusal::Speed,
            _ => return Err(Refused::Fault(Fault::List)),
        };
        Err(Refused::Judged(refusal))
    }

    /// Takes in what came, and sends the first bytes of `out`, at most [`CHUNK`]. The answer is how many of them the port has. The caller offers the others again, with
    /// the next call. `now` is in microseconds. `hear` gets the characters in order. It must return soon too.
    ///
    /// The caller calls this when the port interrupts, when [`Driver::wake`] says, and when it has something new to send. More calls do no harm.
    pub fn poll(
        &mut self,
        now: u64,
        out: &[u8],
        mut hear: impl FnMut(Heard),
    ) -> Result<usize, Fault> {
        if let Some(fault) = self.fault {
            return Err(fault);
        }
        let count = out.len().min(CHUNK);
        for (into, &byte) in self.memory[word::BYTES].iter_mut().zip(out) {
            *into = byte.into();
        }
        self.memory[word::COUNT] = count as u64;
        self.memory[word::MORE] = (count < out.len()).into();
        self.run(now, &mut hear).inspect_err(|&fault| {
            // The core and the port may disagree now, so there is no way on. Every later call fails as this one.
            self.fault = Some(fault);
        })
    }

    /// When to call [`Driver::poll`] at the latest, in microseconds. A time that is over means at once, and `u64::MAX` that only the port's
    /// interrupt matters. `None` after a fault.
    #[must_use]
    pub fn wake(&self) -> Option<u64> {
        self.fault.is_none().then(|| self.memory[word::WAKE])
    }

    /// Whether the port is set up. Before that nothing is sent and nothing is heard.
    #[must_use]
    pub fn ready(&self) -> bool {
        self.fault.is_none() && self.memory[word::PHASE] == cores::RUNNING
    }

    /// Takes a step for each register that the core asks for, until it asks for nothing more.
    #[inline]
    fn run(&mut self, now: u64, hear: &mut impl FnMut(Heard)) -> Result<usize, Fault> {
        let mut told = [0, now];
        let mut sent = 0;
        for _ in 0..=QUESTIONS {
            self.memory[word::TOLD].copy_from_slice(&told);
            cores::step(self.memory);
            if self.memory[word::ANSWERED] != 1 {
                break;
            }
            let answer = carry_out(self.memory, &mut self.machine)?;
            match news(self.memory)? {
                News::None => {}
                News::Sent(count) => sent = count,
                News::Heard(character) => hear(character),
            }
            told = match answer {
                Answer::Nothing => return Ok(sent),
                Answer::Register { value, .. } => [1, value.into()],
                // The driver has no descriptors.
                Answer::Descriptor(_) => break,
            };
        }
        Err(Fault::List)
    }
}

/// What the last step said: `OdoDrive.Pl011.newsOf`.
#[inline]
fn news(memory: &Memory) -> Result<News, Fault> {
    let &[kind, value, quality, lost] = &memory[word::NEWS] else {
        return Err(Fault::List);
    };
    Ok(match kind {
        0 => News::None,
        1 => News::Sent(value.try_into().map_err(|_| Fault::List)?),
        _ => News::Heard(Heard {
            byte: value.try_into().map_err(|_| Fault::List)?,
            quality: match quality {
                0 => Quality::Good,
                1 => Quality::Damaged,
                _ => Quality::Break,
            },
            lost: lost == 1,
        }),
    })
}
