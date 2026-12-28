// SPDX-License-Identifier: MIT
//! The face of the proved reader, `OdoDrive.Core.Actions.next`.
//!
//! `OdoDrive.Actions.Refinement` proves that it reads any memory as `OdoDrive.Actions.Spec` says, and gives
//! back the actions that a driver's core listed. `view` there and here turn the same words into an action, by
//! the same table.

#![allow(unsafe_code)]

/// The linked core, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Memory as the device sees it: its bus address and its length in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Buffer {
    /// The first byte's bus address.
    pub address: u64,
    /// How many bytes.
    pub length: u64,
}

/// One thing that a driver's core asks for: `OdoDrive.Action`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Action<'a> {
    /// Write a register of the controller.
    Write {
        /// Its number.
        register: u32,
        /// The value.
        value: u32,
    },
    /// Read a register of the controller, once.
    Read {
        /// Its number.
        register: u32,
    },
    /// Write a descriptor, one of its words after all others.
    Store {
        /// Its bus address.
        address: u64,
        /// Its words.
        words: Words<'a>,
        /// The number of the word that comes last.
        last: usize,
    },
    /// Read a descriptor, each word once, one of them before all others.
    Load {
        /// Its bus address.
        address: u64,
        /// How many words it has.
        count: usize,
        /// The number of the word that comes first.
        first: usize,
    },
    /// Write a register of the board.
    Board {
        /// Its number.
        register: u32,
        /// The value.
        value: u32,
    },
    /// Write a register of the controller, and do nothing more for a while.
    Paced {
        /// Its number.
        register: u32,
        /// The value.
        value: u32,
        /// How long, in microseconds.
        pause: u32,
    },
    /// Make what the processor wrote to a buffer visible to the device.
    Clean(Buffer),
    /// Make what the device wrote to a buffer visible to the processor.
    Refresh(Buffer),
}

/// The 32-bit words of a descriptor, as the core left them: one in each 64-bit word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Words<'a>(&'a [u64]);

impl<'a> Words<'a> {
    /// Takes words that each hold 32 bits.
    #[must_use]
    pub const fn new(words: &'a [u64]) -> Self {
        Self(words)
    }

    /// How many there are.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether there are none.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Word `i`, if there is one and it has 32 bits. Every word of a proved list has.
    #[must_use]
    pub fn get(&self, i: usize) -> Option<u32> {
        u32::try_from(*self.0.get(i)?).ok()
    }
}

/// The memory holds no list of actions. No proved core leaves it so.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed;

/// Reads the next action of the list that a driver's core left in its memory, or `None` after the last one.
///
/// The memory may hold anything: then what is read means nothing, but it stays inside, and after a
/// limited number of calls it comes to an end or says that there is no list.
#[inline]
pub fn next_action(memory: &mut [u64]) -> Result<Option<Action<'_>>, Malformed> {
    // SAFETY: the pointer is that of a slice that is ours alone, with its length. The core cannot leave
    // it, whatever it holds, because each access takes a proof. It keeps no pointer.
    unsafe { linked::odo_drive_actions_next(memory.len() as u64, memory.as_mut_ptr()) };
    let &mut [_, _, kind, small, big, a, b, own, ..] = memory else {
        return Err(Malformed);
    };
    if kind == 0 {
        return Ok(None);
    }
    view(memory, [kind, small, big, a, b, own])
        .map(Some)
        .ok_or(Malformed)
}

/// What the reader's words say, if they are an action.
#[inline]
fn view(memory: &[u64], [kind, small, big, a, b, own]: [u64; 6]) -> Option<Action<'_>> {
    let register = || u32::try_from(big).ok();
    let value = || u32::try_from(a).ok();
    let buffer = Buffer {
        address: a,
        length: b,
    };
    Some(match kind {
        1 => Action::Write {
            register: register()?,
            value: value()?,
        },
        2 => Action::Read {
            register: register()?,
        },
        3 => {
            let own = usize::try_from(own).ok()?;
            let end = own.checked_add(usize::try_from(big).ok()?)?;
            Action::Store {
                address: a,
                words: Words(memory.get(own..end)?),
                last: usize::try_from(small).ok()?,
            }
        }
        4 => Action::Load {
            address: a,
            count: usize::try_from(big).ok()?,
            first: usize::try_from(small).ok()?,
        },
        5 => Action::Board {
            register: register()?,
            value: value()?,
        },
        6 => Action::Clean(buffer),
        7 => Action::Refresh(buffer),
        8 => Action::Paced {
            register: register()?,
            value: value()?,
            pause: u32::try_from(b).ok()?,
        },
        _ => return None,
    })
}
