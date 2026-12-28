// SPDX-License-Identifier: MIT
//! The driver of a serial port and that of a random number generator: the linked cores against the specification.

use odo_drive_random::cores as random;
use odo_drive_serial::cores as serial;

use crate::vectors::{ensure, Failure, Vectors};

/// Where a core says whether it had an answer, and where its list begins.
struct Places {
    answered: usize,
    list: usize,
}

/// Compares what a step left with the next vector. The answer is whether there was an answer.
fn compare(memory: &[u64], places: &Places, vectors: &mut Vectors) -> Result<bool, Failure> {
    let at = vectors.agreed;
    let answered = vectors.next()? == 1;
    ensure(
        memory[places.answered] == answered.into(),
        "an answer where there is none, or none",
        at,
    )?;
    if answered {
        leaves(memory, vectors)?;
        let length = vectors.next()?;
        let list = places.list as u64;
        ensure(
            memory[0] == list && memory[1] == list + length,
            "another list",
            at,
        )?;
        for i in 0..length as usize {
            let word = memory.get(places.list + i).copied();
            ensure(word == Some(vectors.next()?), "another list", at)?;
        }
    }
    Ok(answered)
}

/// Compares words with pairs of a place and a word.
fn leaves(memory: &[u64], vectors: &mut Vectors) -> Result<(), Failure> {
    for _ in 0..vectors.next()? {
        let place = usize::try_from(vectors.next()?).map_err(|_| vectors.malformed())?;
        let same = memory.get(place).copied() == Some(vectors.next()?);
        ensure(same, "the core left another word", vectors.agreed)?;
    }
    Ok(())
}

/// Replays every vector of the cores for a serial port, and says how many there were.
pub(crate) fn replay() -> Result<usize, Failure> {
    let places = Places {
        answered: 68,
        list: 96,
    };
    let mut words = [0; serial::ROOM];
    let mut vectors = Vectors::pl011();
    let (mut judged, mut answered) = (0, 0);
    while let Some(kind) = vectors.first()? {
        if kind != 0 {
            words.fill(0);
        }
        vectors.put(&mut words)?;
        if kind == 2 {
            serial::judge(&mut words);
            leaves(&words, &mut vectors)?;
            judged += usize::from(words[places.answered] == 0);
        } else {
            serial::step(&mut words);
            answered += usize::from(compare(&words, &places, &mut vectors)?);
        }
        vectors.agreed += 1;
    }
    ensure(
        vectors.agreed >= 6_000 && judged >= 200 && answered >= 4_000,
        "there are too few vectors",
        vectors.agreed,
    )?;
    Ok(vectors.agreed)
}

/// Does the same with those for a random number generator.
pub(crate) fn random() -> Result<usize, Failure> {
    let places = Places {
        answered: 30,
        list: 56,
    };
    let mut words = [0; random::ROOM];
    let mut vectors = Vectors::rng200();
    let mut answered = 0;
    while let Some(kind) = vectors.first()? {
        if kind != 0 {
            words.fill(0);
        }
        vectors.put(&mut words)?;
        random::step(&mut words);
        answered += usize::from(compare(&words, &places, &mut vectors)?);
        vectors.agreed += 1;
    }
    ensure(
        vectors.agreed >= 10_000 && answered >= 10_000,
        "there are too few vectors",
        vectors.agreed,
    )?;
    Ok(vectors.agreed)
}
