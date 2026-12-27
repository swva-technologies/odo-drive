// SPDX-License-Identifier: MIT
//! The Ethernet driver: the linked cores against the specification.

use odo_drive_net::cores::{self, Memory};
use odo_drive_net::Event;

use crate::vectors::{ensure, Failure, Vectors};

/// Words of the core, by the table in `OdoDrive.Gem.Driver.Spec`: the judge's words for the configuration that the
/// vectors name, the state, the requests and the marks.
const JUDGED: [usize; 9] = [13, 14, 15, 16, 17, 18, 21, 26, 30];
const STATE: usize = 30;
const STATE_WORDS: usize = 17;
const STEP: usize = 31;
const ANSWERED: usize = 56;
const NEWS: usize = 57;
const CALL: usize = 64;
const CALL_WORDS: usize = 5;
const FIXES: usize = 72;
/// Where the list begins.
const LIST: usize = 96;
const REQUESTS: usize = 160;
const MARKS: usize = 2208;

/// Checks what came of a call. `before` is the memory as it was.
fn compare(before: &Memory, memory: &Memory, vectors: &mut Vectors) -> Result<(), Failure> {
    let at = vectors.agreed;
    let mut expected = *before;
    for word in &mut expected[STATE..STATE + STATE_WORDS] {
        *word = vectors.next()?;
    }
    for (start, words) in [(REQUESTS, 4), (MARKS, 1)] {
        for _ in 0..vectors.next()? {
            let key = usize::try_from(vectors.next()?).map_err(|_| vectors.malformed())?;
            for i in 0..words {
                let word = expected.get_mut(start + words * key + i);
                *word.ok_or(vectors.malformed())? = vectors.next()?;
            }
        }
    }
    let same = |from: usize, to: usize| memory[from..to] == expected[from..to];
    ensure(memory[ANSWERED] == 1, "no answer", at)?;
    ensure(
        same(STATE, STATE + STATE_WORDS),
        "the driver remembers something else",
        at,
    )?;
    ensure(same(REQUESTS, MARKS), "another request", at)?;
    ensure(same(MARKS, memory.len()), "another mark", at)?;
    ensure(same(8, STATE), "another configuration", at)?;
    ensure(same(CALL, CALL + CALL_WORDS), "the call changed", at)?;
    ensure(same(FIXES, LIST), "another fix", at)?;
    ensure(
        cores::wake(memory) == vectors.next()?,
        "another time to be called",
        at,
    )?;
    let mut left = vectors.next()?;
    let mut good = Ok(());
    let mut one = |news: [u64; 3]| {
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
        1 => one([1, memory[NEWS + 1], 0]),
        2 => one([2, 0, 0]),
        _ => cores::news(memory, &mut |event| {
            one(match event {
                Event::Finished(ticket, Err(_)) => [3, ticket.0, 0],
                Event::Finished(ticket, Ok(length)) => [6, ticket.0, length],
                Event::Returned(ticket) => [4, ticket.0, 0],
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

/// Replays every vector of the core and its judge, and says how many calls there were.
pub(crate) fn replay() -> Result<usize, Failure> {
    let mut words = [0; cores::ROOM];
    let mut vectors = Vectors::gem();
    let (mut lives, mut refused) = (0, 0);
    while let Some(kind) = vectors.first()? {
        let at = vectors.agreed;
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
            vectors.agreed += 1;
        }
    }
    ensure(
        vectors.agreed >= 10_000 && lives >= 30 && refused >= 50,
        "there are too few vectors",
        vectors.agreed,
    )?;
    Ok(vectors.agreed)
}
