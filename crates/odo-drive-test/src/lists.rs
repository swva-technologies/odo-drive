// SPDX-License-Identifier: MIT
//! Lists of actions: the linked cores against the specification.

#![allow(unsafe_code)]

use odo_drive_core::{next_action, Action, Malformed, Words};

use crate::vectors::{ensure, Failure, Vectors};
use crate::written;

/// The core that writes lists by a script, declared by `build.rs`.
mod linked {
    include!(concat!(env!("OUT_DIR"), "/calls.rs"));
}

/// Words for a list, and after them for its script.
pub(crate) const LIST: usize = 256;
/// Words for both.
pub(crate) const WORDS: usize = LIST + 1024;

/// A writer and a reader.
pub(crate) trait Lists {
    /// Writes the list that the steps from word `script` on ask for.
    fn list(memory: &mut [u64], script: usize, count: usize);
    /// Reads the next action.
    fn next(memory: &mut [u64]) -> Result<Option<Action<'_>>, Malformed>;
}

/// The proved ones.
pub(crate) struct Linked;

impl Lists for Linked {
    #[inline]
    fn list(memory: &mut [u64], script: usize, count: usize) {
        // SAFETY: the pointer is that of a slice that is ours alone, with its length. The core cannot
        // leave it: each access takes a proof.
        unsafe {
            linked::odo_drive_test_list(
                memory.len() as u64,
                script as u64,
                count as u64,
                memory.as_mut_ptr(),
            );
        }
    }

    #[inline]
    fn next(memory: &mut [u64]) -> Result<Option<Action<'_>>, Malformed> {
        next_action(memory)
    }
}

/// Those written in Rust.
pub(crate) struct Written;

impl Lists for Written {
    #[inline]
    fn list(memory: &mut [u64], script: usize, count: usize) {
        // The replay finds what was not written.
        let _ = written::list(memory, script, count);
    }

    #[inline]
    fn next(memory: &mut [u64]) -> Result<Option<Action<'_>>, Malformed> {
        written::next(memory)
    }
}

/// Checks that what was read is what the vectors have next.
fn compare(
    read: Result<Option<Action<'_>>, Malformed>,
    vectors: &mut Vectors,
) -> Result<(), Failure> {
    let numbers = |action| match action {
        Action::Write { register, value } => [1, register.into(), value.into(), 0, 0],
        Action::Read { register } => [2, register.into(), 0, 0, 0],
        Action::Store { address, last, .. } => [3, address, last as u64, 0, 0],
        Action::Load {
            address,
            count,
            first,
        } => [4, address, count as u64, first as u64, 0],
        Action::Board { register, value } => [5, register.into(), value.into(), 0, 0],
        Action::Paced {
            register,
            value,
            pause,
        } => [8, register.into(), value.into(), pause.into(), 0],
        Action::Clean(buffer) => [6, buffer.address, buffer.length, 0, 0],
        Action::Refresh(buffer) => [7, buffer.address, buffer.length, 0, 0],
    };
    let words = match read {
        Ok(Some(Action::Store { words, .. })) => words,
        _ => Words::new(&[]),
    };
    let found = read.map_or([255, 0, 0, 0, 0], |action| action.map_or([0; 5], numbers));
    let at = vectors.agreed;
    for number in found {
        ensure(vectors.next()? == number, "another action was read", at)?;
    }
    ensure(
        vectors.next()? == words.len() as u64,
        "another length was read",
        at,
    )?;
    for i in 0..words.len() {
        // `2 ^ 32` stands for a word that has more than 32 bits.
        let word = words.get(i).map_or(1 << 32, u64::from);
        ensure(vectors.next()? == word, "another word was read", at)?;
    }
    Ok(())
}

/// Replays every vector, and says how many there were.
pub(crate) fn replay<L: Lists>() -> Result<usize, Failure> {
    /// What stands after the memory that a core is given. No core may change it.
    const GUARD: u64 = 0xdead_beef_dead_beef;
    let mut memory = [0; WORDS];
    let mut expected = [0; LIST];
    let mut vectors = Vectors::actions();
    while let Some(kind) = vectors.first()? {
        let at = vectors.agreed;
        if kind == 1 {
            let (front, script) = memory.split_at_mut(LIST);
            let steps = script_of(&mut vectors, script)?;
            let words = vectors.fill(&mut expected)?;
            front.fill(0);
            L::list(&mut memory, LIST, steps);
            let list = memory.get(8..8 + words.len());
            ensure(
                list == Some(&*words) && memory.starts_with(&[8, 8 + words.len() as u64]),
                "another list was written",
                at,
            )?;
            for _ in 0..vectors.next()? {
                compare(L::next(&mut memory), &mut vectors)?;
            }
            let over = matches!(L::next(&mut memory), Ok(None));
            ensure(over, "the list does not end", at)?;
        } else {
            memory.fill(GUARD);
            let size = vectors.fill(&mut memory)?.len();
            let (part, guard) = memory.split_at_mut(size);
            compare(L::next(part), &mut vectors)?;
            let here = part.first().copied().unwrap_or(0);
            ensure(vectors.next()? == here, "the reader is elsewhere", at)?;
            ensure(
                guard.iter().all(|&word| word == GUARD),
                "a core left its memory",
                at,
            )?;
        }
        vectors.agreed += 1;
    }
    ensure(
        vectors.agreed >= 800,
        "there are too few vectors",
        vectors.agreed,
    )?;
    Ok(vectors.agreed)
}

/// Reads a script into memory, and says how many steps it has.
fn script_of(vectors: &mut Vectors, into: &mut [u64]) -> Result<usize, Failure> {
    Ok(vectors.fill(into)?.len() / 4)
}
