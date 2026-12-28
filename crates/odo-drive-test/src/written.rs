// SPDX-License-Identifier: MIT
//! The writer and the reader of action lists written directly in Rust, only to compare their instruction
//! counts with those of the cores. Nothing else may use them.

use odo_drive_core::{Action, Buffer, Malformed, Words};

/// Writes the list that the steps from word `script` on ask for.
pub(crate) fn list(memory: &mut [u64], script: usize, count: usize) -> Option<()> {
    let mut end = 8;
    for step in 0..count {
        let at = script + 4 * step;
        let &[what, a, b, d] = memory.get(at..at + 4)?.first_chunk()?;
        let mut push = |head, second, third, more| {
            let place = memory.get_mut(end..end + 3)?;
            place.copy_from_slice(&[head, second, third]);
            end += 3 + more;
            Some(())
        };
        match what {
            1 | 5 => push(what + (a << 32), b, 0, 0)?,
            2 => push(2 + (a << 32), 0, 0, 0)?,
            3 => push(3 + (d << 8) + (b << 32), a, 0, usize::try_from(b).ok()?)?,
            4 => push(4 + (d << 8) + (b << 32), a, 0, 0)?,
            6 | 7 => push(what, a, b, 0)?,
            8 => push(8 + (a << 32), b, d, 0)?,
            9 => *memory.get_mut(end + 3 + usize::try_from(a).ok()?)? = b,
            _ => {}
        }
    }
    let head = memory.first_chunk_mut::<2>()?;
    *head = [8, end as u64];
    Some(())
}

/// Reads the next action, or `None` after the last one.
#[inline]
pub(crate) fn next(memory: &mut [u64]) -> Result<Option<Action<'_>>, Malformed> {
    if memory.len() < 8 {
        return Err(Malformed);
    }
    if memory.first() == memory.get(1) {
        return Ok(None);
    }
    read(memory).map(Some).ok_or(Malformed)
}

/// Reads an action that is there.
#[inline]
fn read(memory: &mut [u64]) -> Option<Action<'_>> {
    let &mut [here, past, ..] = memory else {
        return None;
    };
    let (here, past) = (usize::try_from(here).ok()?, usize::try_from(past).ok()?);
    let (&[head, a, b], rest) = memory.get(here..past)?.split_first_chunk()?;
    let kind = head & 0xff;
    let small = usize::try_from(head >> 8 & 0xff_ffff).ok()?;
    let big = u32::try_from(head >> 32).ok()?;
    let count = usize::try_from(big).ok()?;
    let more = if kind == 3 { count } else { 0 };
    if here < 8 || !(1..=8).contains(&kind) || more > rest.len() {
        return None;
    }
    let own = here + 3;
    *memory.first_mut()? = (own + more) as u64;
    let buffer = Buffer {
        address: a,
        length: b,
    };
    Some(match kind {
        1 => Action::Write {
            register: big,
            value: u32::try_from(a).ok()?,
        },
        2 => Action::Read { register: big },
        3 => Action::Store {
            address: a,
            words: Words::new(memory.get(own..own + more)?),
            last: small,
        },
        4 => Action::Load {
            address: a,
            count,
            first: small,
        },
        5 => Action::Board {
            register: big,
            value: u32::try_from(a).ok()?,
        },
        6 => Action::Clean(buffer),
        8 => Action::Paced {
            register: big,
            value: u32::try_from(a).ok()?,
            pause: u32::try_from(b).ok()?,
        },
        _ => Action::Refresh(buffer),
    })
}
