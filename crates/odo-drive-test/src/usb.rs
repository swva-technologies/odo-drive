// SPDX-License-Identifier: MIT
//! The USB driver: the linked cores against the specification.

use odo_drive_usb::cores::{self, Controller};

use crate::vectors::{ensure, Failure, Vectors};

/// Words of the controller's core, by the table in `OdoDrive.Xhci.Driver.Spec`: the judge's words for the
/// configuration that the vectors name, the state, how far it is with a piece of work, and the lanes.
const JUDGED: [usize; 6] = [13, 14, 17, 18, 19, 23];
const STATE: usize = 24;
const STATE_WORDS: usize = 29;
const PROGRESS: [usize; 2] = [25, 33];
const LANES: usize = 128;
const LANE_WORDS: usize = 5;
const ANSWERED: usize = 56;
const NEWS: usize = 57;
const CALL: usize = 72;
const CALL_WORDS: usize = 13;
/// Where the list begins.
const LIST: usize = 800;

/// Checks what came of a call. `before` is the memory as it was.
fn compare(before: &Controller, memory: &Controller, vectors: &mut Vectors) -> Result<(), Failure> {
    let at = vectors.agreed;
    let mut expected = *before;
    for word in &mut expected[STATE..STATE + STATE_WORDS] {
        *word = vectors.next()?;
    }
    for _ in 0..vectors.next()? {
        let key = usize::try_from(vectors.next()?).map_err(|_| vectors.malformed())?;
        for i in 0..LANE_WORDS {
            let word = expected.get_mut(LANES + LANE_WORDS * key + i);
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
    ensure(same(LANES, LIST), "another endpoint", at)?;
    ensure(same(8, STATE), "another configuration", at)?;
    ensure(same(CALL, LANES), "the call or the ports changed", at)?;
    // One of the core's news can stand for two: that a request is over, and that its buffers are free.
    let mut count = vectors.next()?;
    for news in memory[NEWS..CALL].chunks_exact(3).take(4) {
        let two = match news[0] {
            0 => continue,
            5 => [[3, news[1], 0], [4, news[1], 0]],
            6 => [[6, news[1], news[2]], [4, news[1], 0]],
            2 => [[2, 0, 0], [0; 3]],
            kind => [[kind, news[1], 0], [0; 3]],
        };
        for one in two.iter().filter(|one| one[0] != 0) {
            count = count.checked_sub(1).ok_or(Failure("more news", at))?;
            for &word in one {
                ensure(word == vectors.next()?, "other news", at)?;
            }
        }
    }
    ensure(count == 0, "fewer news", at)?;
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

/// Replays every vector of the controller's core and its judge, and says how many calls there were.
pub(crate) fn controller() -> Result<usize, Failure> {
    let mut words = [0; 880];
    let mut vectors = Vectors::xhci();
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
                for place in PROGRESS {
                    words[place] = vectors.next()?;
                }
            }
            for word in &mut words[CALL..CALL + CALL_WORDS] {
                *word = vectors.next()?;
            }
            let before = words;
            cores::step(&mut words);
            if kind == 1 || vectors.next()? == 1 {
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

/// Replays every vector of the devices' core, and says how many calls there were.
pub(crate) fn devices() -> Result<usize, Failure> {
    let mut acts = 0;
    let agreed = whole(Vectors::usb(), &mut [0; 1056], |words| {
        cores::devices(words);
        acts += words[32];
    })?;
    ensure(acts >= 200, "there are too few acts", agreed)?;
    Ok(agreed)
}

/// Replays every vector of the core for one disk, and says how many calls there were.
pub(crate) fn disk() -> Result<usize, Failure> {
    let mut news = [0; 7];
    let agreed = whole(Vectors::disk(), &mut [0; 80], |words| {
        cores::disk(words);
        if let Some(count) = news.get_mut(words[24] as usize) {
            *count += 1;
        }
    })?;
    ensure(
        news.iter().all(|&count| count >= 100),
        "something was said too rarely",
        agreed,
    )?;
    Ok(agreed)
}

/// Replays the vectors of a core with this memory. All of its words are compared.
fn whole<const N: usize>(
    mut vectors: Vectors,
    words: &mut [u64; N],
    mut core: impl FnMut(&mut [u64; N]),
) -> Result<usize, Failure> {
    while let Some(empty) = vectors.first()? {
        if empty == 1 {
            words.fill(0);
        }
        vectors.put(words)?;
        let mut expected = *words;
        vectors.put(&mut expected)?;
        core(words);
        ensure(
            *words == expected,
            "a core left something else",
            vectors.agreed,
        )?;
        vectors.agreed += 1;
    }
    ensure(
        vectors.agreed >= 10_000,
        "there are too few vectors",
        vectors.agreed,
    )?;
    Ok(vectors.agreed)
}
