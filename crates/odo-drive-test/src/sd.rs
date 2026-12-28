// SPDX-License-Identifier: MIT
//! The SD card driver: the linked cores against the specification.

use odo_drive_sd::cores::{self, Call, Memory, ROOM};

use crate::vectors::{ensure, Failure, Vectors};

/// Words of the memory, by the table in `OdoDrive.Sdhci.Driver.Spec`.
const STATE: usize = 18;
/// How many words the state has without the loan.
const STATE_WORDS: usize = 15;
/// Where the rest of it is: the speed, the level of the signals and the strikes.
const LEVEL: usize = 37;
/// Where the list begins.
const LIST: usize = 640;

/// Reads the five numbers of a call.
fn call(vectors: &mut Vectors) -> Result<Call, Failure> {
    let mut numbers = [0; 5];
    for number in &mut numbers {
        *number = vectors.next()?;
    }
    let [what, a, b, count, now] = numbers;
    Ok(match what {
        0 => Call::Time { now },
        1 => Call::Register {
            register: a,
            value: b,
        },
        _ => Call::Ask {
            what,
            first: a,
            blocks: b,
            buffers: count,
            now,
        },
    })
}

/// Checks what came of a call. The state is compared only `whole` if the memory was a driver's own before: any
/// other can hold the same state in more than one way.
fn compare(memory: &mut Memory, vectors: &mut Vectors, whole: bool) -> Result<(), Failure> {
    let at = vectors.agreed;
    for i in 0..STATE_WORDS {
        let expected = vectors.next()?;
        ensure(
            !whole || memory[(STATE + i) % ROOM] == expected,
            "the driver remembers something else",
            at,
        )?;
    }
    for i in 0..3 {
        let expected = vectors.next()?;
        ensure(
            !whole || memory[LEVEL + i] == expected,
            "the driver remembers another speed or level",
            at,
        )?;
    }
    // The other words of a loan mean nothing if there is none, or if it is a flush.
    let kind = vectors.next()?;
    for i in 0..3 {
        let expected = vectors.next()?;
        let same = !(1..=2).contains(&kind) || memory[34 + i] == expected;
        ensure(!whole || same, "another request is open", at)?;
    }
    ensure(!whole || memory[33] == kind, "another loan", at)?;
    let [news, ticket, bytes] = [vectors.next()?, vectors.next()?, vectors.next()?];
    let named = matches!(news, 0 | 2) || memory[42] == ticket;
    let counted = news != 4 || memory[43] == bytes;
    ensure(
        memory[40] == 1 && memory[41] == news && named && counted,
        "other news",
        at,
    )?;
    let blocks = vectors.next()?;
    let supply = vectors.next()?;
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
    cores::blocks(memory);
    ensure(memory[45] == blocks, "another size", at)?;
    cores::supply(memory);
    ensure(memory[46] == supply, "another supply", at)
}

/// Replays every vector, and says how many calls there were.
pub(crate) fn replay() -> Result<usize, Failure> {
    let mut words = [0; ROOM];
    let mut vectors = Vectors::sd();
    let (mut lives, mut refused) = (0, 0);
    while let Some(kind) = vectors.first()? {
        let at = vectors.agreed;
        words.fill(0);
        vectors.put(&mut words)?;
        if kind == 1 {
            cores::judge(&mut words);
            let refusal = vectors.next()?;
            ensure(words[51] == refusal, "the judge says something else", at)?;
            vectors.agreed += 1;
            if refusal != 0 {
                refused += 1;
                continue;
            }
            lives += 1;
            for place in [12, 13, 15, 16, 47, 55] {
                let same = words[place] == vectors.next()?;
                ensure(same, "the judge made something else of it", at)?;
            }
            for _ in 0..vectors.next()? {
                let call = call(&mut vectors)?;
                let count = 2 * vectors.next()? as usize;
                for i in 0..count {
                    *words.get_mut(384 + i).ok_or(vectors.malformed())? = vectors.next()?;
                }
                cores::step(&mut words, call);
                compare(&mut words, &mut vectors, true)?;
                vectors.agreed += 1;
            }
        } else {
            let call = call(&mut vectors)?;
            let blocks = vectors.next()?;
            let mut copy = words;
            cores::blocks(&mut copy);
            ensure(copy[45] == blocks, "another size", at)?;
            cores::step(&mut words, call);
            if vectors.next()? == 1 {
                compare(&mut words, &mut vectors, false)?;
            } else {
                ensure(words[40] == 0, "an answer where there is none", at)?;
            }
            vectors.agreed += 1;
        }
    }
    ensure(
        vectors.agreed >= 8000 && lives >= 100 && refused >= 50,
        "there are too few vectors",
        vectors.agreed,
    )?;
    Ok(vectors.agreed)
}
