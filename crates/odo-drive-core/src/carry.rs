// SPDX-License-Identifier: MIT
//! Carries out lists of actions: assumption A5 of `docs/THREAT_MODEL.md` is about this file.

use crate::{next_action, Action, Buffer, Fault, Machine, Words};

/// The most words that a load can ask for: `OdoDrive.Actions.mostLoaded`.
pub const MOST_LOADED: usize = 16;

/// What the last action of a list asked for. A driver hands this to its core before it does anything else,
/// because the proofs take it that nothing happened in between.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use = "the driver's core has to hear this before anything else happens"]
pub enum Answer {
    /// Nothing was asked for.
    Nothing,
    /// A register held this value.
    Register {
        /// Its number.
        register: u32,
        /// What it held.
        value: u32,
    },
    /// A descriptor held these words.
    Descriptor(Loaded),
}

/// A copy of a descriptor, each word of which was read once.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Loaded {
    address: u64,
    first: usize,
    count: usize,
    words: [u32; MOST_LOADED],
}

impl Loaded {
    /// The descriptor's bus address.
    #[must_use]
    pub const fn address(&self) -> u64 {
        self.address
    }

    /// The number of the word that was read before all others.
    #[must_use]
    pub const fn first(&self) -> usize {
        self.first
    }

    /// What it held.
    #[must_use]
    pub fn words(&self) -> &[u32] {
        self.words.get(..self.count).unwrap_or_default()
    }
}

/// Carries out the list that a driver's core left in `memory`, in order, up to the first action that asks
/// for something, which is the last one (`Driver.Promise.asks_last`).
#[inline]
pub fn carry_out(memory: &mut [u64], machine: &mut impl Machine) -> Result<Answer, Fault> {
    while let Some(action) = next_action(memory).map_err(|_| Fault::List)? {
        match action {
            Action::Write { register, value } => {
                machine.writes_first();
                machine.write(register, value)?;
            }
            Action::Paced {
                register,
                value,
                pause,
            } => {
                machine.writes_first();
                machine.write(register, value)?;
                machine.pause(pause)?;
            }
            Action::Board { register, value } => {
                machine.writes_first();
                machine.board(register, value)?;
            }
            Action::Store {
                address,
                words,
                last,
            } => store(machine, address, words, last)?,
            Action::Clean(buffer) => machine.clean(buffer)?,
            Action::Refresh(buffer) => machine.refresh(buffer)?,
            Action::Read { register } => {
                let value = machine.read(register)?;
                machine.reads_first();
                return Ok(Answer::Register { register, value });
            }
            Action::Load {
                address,
                count,
                first,
            } => return load(machine, address, count, first).map(Answer::Descriptor),
        }
    }
    Ok(Answer::Nothing)
}

/// Writes a descriptor so that the device sees every other word before the word `last`.
fn store(
    machine: &mut impl Machine,
    address: u64,
    words: Words<'_>,
    last: usize,
) -> Result<(), Fault> {
    let whole = descriptor(address, words.len())?;
    let handing = words.get(last).ok_or(Fault::Word(last))?;
    for i in (0..words.len()).filter(|&i| i != last) {
        machine.put(word_at(address, i)?, words.get(i).ok_or(Fault::Word(i))?)?;
    }
    machine.clean_descriptor(whole)?;
    // Also what the caller wrote to a buffer that this descriptor names.
    machine.writes_first();
    machine.put(word_at(address, last)?, handing)?;
    machine.clean_descriptor(whole)
}

/// Reads each word of a descriptor once, the word `first` before all others.
fn load(
    machine: &mut impl Machine,
    address: u64,
    count: usize,
    first: usize,
) -> Result<Loaded, Fault> {
    let whole = descriptor(address, count)?;
    let mut words = [0; MOST_LOADED];
    let kept = words.get_mut(..count).ok_or(Fault::Word(count))?;
    machine.refresh_descriptor(whole)?;
    *kept.get_mut(first).ok_or(Fault::Word(first))? = machine.get(word_at(address, first)?)?;
    machine.reads_first();
    // The cache may have taken the other words in before the device wrote them.
    machine.refresh_descriptor(whole)?;
    for (i, word) in kept.iter_mut().enumerate().filter(|(i, _)| *i != first) {
        *word = machine.get(word_at(address, i)?)?;
    }
    // Before the caller reads a buffer that this descriptor says is filled.
    machine.reads_first();
    Ok(Loaded {
        address,
        first,
        count,
        words,
    })
}

/// The bus address of a word of a descriptor.
fn word_at(address: u64, i: usize) -> Result<u64, Fault> {
    let fault = Fault::Address(address);
    let offset = u64::try_from(i).ok().and_then(|i| i.checked_mul(4));
    address.checked_add(offset.ok_or(fault)?).ok_or(fault)
}

/// The range of a descriptor of this many words.
fn descriptor(address: u64, count: usize) -> Result<Buffer, Fault> {
    let length = word_at(address, count)? - address;
    Ok(Buffer { address, length })
}
