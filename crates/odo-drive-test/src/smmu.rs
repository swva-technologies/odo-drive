// SPDX-License-Identifier: MIT
//! The driver of an SMMU: the linked cores against the specification.

use odo_drive_smmu::cores::{self, Closing, Memory};
use odo_drive_smmu::Event;

use crate::vectors::{ensure, Failure, Vectors};

/// Words of the core, by the table in `OdoDrive.Smmu.Driver.Spec`: the judge's words that the vectors name, the state
/// and the places of the devices.
const JUDGED: [usize; 3] = [13, 14, 30];
const STATE: usize = 30;
const STATE_WORDS: usize = 9;
const STEP: usize = 31;
const ANSWERED: usize = 56;
const NEWS: usize = 57;
const CALL: usize = 64;
const CALL_WORDS: usize = 6;
/// Where the list begins.
const LIST: usize = 96;
const PLACES: usize = 128;
/// How many words a place has, and how many of them are used.
const PLACE: usize = 8;
const USED: usize = 7;

/// Checks what came of a call. `before` is the memory as it was.
fn compare(before: &Memory, memory: &Memory, vectors: &mut Vectors) -> Result<(), Failure> {
    let at = vectors.agreed;
    let mut expected = *before;
    for word in &mut expected[STATE..STATE + STATE_WORDS] {
        *word = vectors.next()?;
    }
    for _ in 0..vectors.next()? {
        let key = usize::try_from(vectors.next()?).map_err(|_| vectors.malformed())?;
        for i in 0..USED {
            let word = expected.get_mut(PLACES + PLACE * key + i);
            *word.ok_or(vectors.malformed())? = vectors.next()?;
        }
    }
    let same = |from: usize, to: usize| memory[from..to] == expected[from..to];
    ensure(memory[ANSWERED] == 1, "no answer", at)?;
    ensure(
        same(STATE, STATE + STATE_WORDS),
        "the driver remembers something else",
        at,
    )?;
    ensure(same(PLACES, memory.len()), "another place", at)?;
    ensure(same(8, STATE), "another configuration", at)?;
    ensure(same(CALL, CALL + CALL_WORDS), "the call changed", at)?;
    ensure(
        cores::wake(memory) == vectors.next()?,
        "another time to be called",
        at,
    )?;
    let mut left = vectors.next()?;
    let mut good = Ok(());
    let mut one = |news: [u64; 2]| {
        for word in news {
            if good.is_ok() {
                good = vectors
                    .next()
                    .and_then(|right| ensure(left != 0 && word == right, "other news", at));
            }
        }
        left = left.saturating_sub(1);
    };
    match memory[NEWS] {
        1 => one([1, memory[NEWS + 1]]),
        2 => one([2, 0]),
        _ => cores::news(memory, &mut |event| {
            one(match event {
                Event::Finished(ticket, Err(_)) => [3, ticket.0],
                Event::Finished(ticket, Ok(())) => [6, ticket.0],
                Event::Returned(ticket) => [4, ticket.0],
            });
        }),
    }
    good?;
    ensure(left == 0, "fewer news", at)?;
    let length = vectors.next()?;
    ensure(
        memory[0] == LIST as u64 && memory[1] == LIST as u64 + length,
        "another list",
        at,
    )?;
    for i in 0..length as usize {
        let word = memory.get(LIST + i).copied();
        ensure(word == Some(vectors.next()?), "another list", at)?;
    }
    Ok(())
}

/// Asks whether a device has its memory. That leaves the driver and its places as they are.
fn question(memory: &Memory, vectors: &mut Vectors) -> Result<bool, Failure> {
    let at = vectors.agreed;
    let mut asked = *memory;
    let opened = cores::opened(&mut asked, vectors.next()?);
    ensure(
        opened == (vectors.next()? == 1),
        "a device has its memory, or has not",
        at,
    )?;
    let same = asked[8..STATE + STATE_WORDS] == memory[8..STATE + STATE_WORDS]
        && asked[PLACES..] == memory[PLACES..];
    ensure(same, "a question changed the driver", at)?;
    Ok(opened)
}

/// Replays every vector of the cores, and says how many calls there were.
pub(crate) fn replay() -> Result<usize, Failure> {
    let mut words = [0; cores::ROOM];
    let mut vectors = Vectors::smmu();
    let (mut lives, mut refused, mut opened, mut shut) = (0, 0, 0, [0; 3]);
    while let Some(kind) = vectors.first()? {
        let at = vectors.agreed;
        if kind == 3 {
            let mut says = [0; 5];
            for word in &mut says {
                *word = u32::try_from(vectors.next()?).map_err(|_| vectors.malformed())?;
            }
            let answer = match cores::close(says) {
                Some(Closing::Done) => [0, 0, 0],
                Some(Closing::Wait) => [1, 0, 0],
                Some(Closing::Write { register, value }) => [2, register.into(), value.into()],
                None => return Err(Failure("no answer", at)),
            };
            for word in answer {
                ensure(word == vectors.next()?, "it is shut in another way", at)?;
            }
            shut[answer[0] as usize] += 1;
            vectors.agreed += 1;
            continue;
        }
        words.fill(0);
        vectors.put(&mut words)?;
        // A memory with a call of its own, or a life.
        let mut calls = 1;
        if kind == 1 {
            cores::judge(&mut words);
            let refusal = vectors.next()?;
            ensure(words[NEWS] == refusal, "the judge says something else", at)?;
            vectors.agreed += 1;
            if refusal != 0 {
                refused += 1;
                continue;
            }
            for place in JUDGED {
                let same = words[place] == vectors.next()?;
                ensure(same, "the judge made something else of it", at)?;
            }
            calls = vectors.next()?;
            lives += usize::from(calls != 0);
        }
        for _ in 0..calls {
            if kind == 1 {
                words[STEP] = vectors.next()?;
            }
            for word in &mut words[CALL..CALL + CALL_WORDS] {
                *word = vectors.next()?;
            }
            let before = words;
            cores::step(&mut words);
            if vectors.next()? == 1 {
                compare(&before, &words, &mut vectors)?;
            } else {
                let at = vectors.agreed;
                ensure(words[ANSWERED] == 0, "an answer where there is none", at)?;
            }
            let about = if kind == 1 { &words } else { &before };
            opened += usize::from(question(about, &mut vectors)?);
            vectors.agreed += 1;
        }
    }
    ensure(
        vectors.agreed >= 5_000
            && lives >= 20
            && refused >= 50
            && opened >= 100
            && shut.into_iter().all(|times| times >= 50),
        "there are too few vectors",
        vectors.agreed,
    )?;
    Ok(vectors.agreed)
}
