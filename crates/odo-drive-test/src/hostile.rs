// SPDX-License-Identifier: MIT
//! Carries lists out on a machine whose registers and memory hold another value at every read, and that notes
//! every step.
//!
//! Each action is checked by what it owes, not by a list of steps written down a second time. So a word that is
//! read twice, a last word that is not last and a missing barrier are all found here.

use odo_drive_core::{
    carry_out, next_action, Action, Answer, Buffer, Fault, Lines, Loaded, Machine, Words,
};

use crate::lists::{Linked, Lists, LIST, WORDS};
use crate::vectors::{ensure, Failure, Vectors};

/// One step that the machine was asked for, with the value that it was given or gave.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    Write(u32, u32),
    Pause(u32),
    Read(u32, u32),
    Board(u32, u32),
    Put(u64, u32),
    Get(u64, u32),
    WritesFirst,
    ReadsFirst,
    CleanDescriptor(Buffer),
    RefreshDescriptor(Buffer),
    Clean(Buffer),
    Refresh(Buffer),
}

/// This machine was given no memory: it only notes the addresses.
const NOWHERE: Buffer = Buffer {
    address: 0,
    length: 0,
};

/// The most steps that are noted.
const MOST: usize = 256;

/// The machine.
struct Liar {
    /// Where the next lie comes from.
    seed: u64,
    steps: [Step; MOST],
    count: usize,
}

impl Liar {
    fn new(seed: u64) -> Self {
        Self {
            seed,
            steps: [Step::WritesFirst; MOST],
            count: 0,
        }
    }

    /// A value that is another one each time.
    fn lie(&mut self) -> u32 {
        self.seed = self
            .seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.seed >> 32) as u32
    }

    fn note(&mut self, step: Step) -> Result<(), Fault> {
        *self.steps.get_mut(self.count).ok_or(Fault::List)? = step;
        self.count += 1;
        Ok(())
    }

    fn steps(&self) -> &[Step] {
        self.steps.get(..self.count).unwrap_or_default()
    }
}

impl Machine for Liar {
    fn rings(&self) -> Buffer {
        NOWHERE
    }
    fn buffers(&self, _: usize) -> Option<Buffer> {
        None
    }
    fn lines(&self) -> Lines {
        Lines {
            rings: 0,
            buffers: 0,
        }
    }
    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.note(Step::Write(register, value))
    }
    fn pause(&mut self, microseconds: u32) -> Result<(), Fault> {
        self.note(Step::Pause(microseconds))
    }
    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        let value = self.lie();
        self.note(Step::Read(register, value)).map(|()| value)
    }
    fn board(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.note(Step::Board(register, value))
    }
    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.note(Step::Put(address, word))
    }
    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        let value = self.lie();
        self.note(Step::Get(address, value)).map(|()| value)
    }
    fn writes_first(&mut self) {
        // A step too many is found by the check of the count.
        let _ = self.note(Step::WritesFirst);
    }
    fn reads_first(&mut self) {
        let _ = self.note(Step::ReadsFirst);
    }
    fn clean_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        self.note(Step::CleanDescriptor(descriptor))
    }
    fn refresh_descriptor(&mut self, descriptor: Buffer) -> Result<(), Fault> {
        self.note(Step::RefreshDescriptor(descriptor))
    }
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.note(Step::Clean(buffer))
    }
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.note(Step::Refresh(buffer))
    }
}

/// Carries out every list of the vectors, and checks the steps of each action.
pub(crate) fn check() -> Result<(), Failure> {
    let mut memory = [0; WORDS];
    let mut skipped = [0; LIST];
    let mut vectors = Vectors::actions();
    let (mut carried, mut asked) = (0, 0);
    while let Some(1) = vectors.first()? {
        let (_, script) = memory.split_at_mut(LIST);
        let steps = vectors.fill(script)?.len() / 4;
        vectors.fill(&mut skipped)?;
        for _ in 0..vectors.next()? {
            for _ in 0..5 {
                vectors.next()?;
            }
            vectors.fill(&mut skipped)?;
        }
        Linked::list(&mut memory, LIST, steps);
        let mut copy = memory;
        let mut machine = Liar::new(carried as u64);
        let answer = carry_out(&mut memory, &mut machine)
            .map_err(|_| Failure("a list was not carried out", carried))?;
        let mut left = machine.steps();
        let mut asks = false;
        // An action that asks ends the list, so what the vectors have after one is not carried out.
        while !asks {
            let next = next_action(&mut copy).map_err(|_| Failure("the list is gone", carried))?;
            let Some(action) = next else { break };
            asks = matches!(action, Action::Read { .. } | Action::Load { .. });
            left = owes(action, left, &answer)
                .ok_or(Failure("an action was done wrongly", carried))?;
            carried += 1;
        }
        ensure(
            left.is_empty(),
            "something was done that nobody asked for",
            carried,
        )?;
        let silent = answer == Answer::Nothing;
        ensure(silent != asks, "an answer to nothing, or none", carried)?;
        asked += usize::from(asks);
        vectors.agreed += 1;
    }
    ensure(
        carried >= 300 && asked >= 50,
        "too little was carried out",
        carried,
    )
}

/// Takes the steps that an action owes off the front, and returns those that are left. If the action asks for
/// something, `answer` is what the driver's core will hear.
fn owes<'a>(action: Action<'_>, steps: &'a [Step], answer: &Answer) -> Option<&'a [Step]> {
    match (action, steps) {
        (Action::Write { register, value }, [Step::WritesFirst, Step::Write(r, v), rest @ ..])
        | (Action::Board { register, value }, [Step::WritesFirst, Step::Board(r, v), rest @ ..])
            if (register, value) == (*r, *v) =>
        {
            Some(rest)
        }
        (
            Action::Paced {
                register,
                value,
                pause,
            },
            [Step::WritesFirst, Step::Write(r, v), Step::Pause(p), rest @ ..],
        ) if (register, value, pause) == (*r, *v, *p) => Some(rest),
        (Action::Clean(buffer), [Step::Clean(b), rest @ ..]) if buffer == *b => Some(rest),
        (Action::Refresh(buffer), [Step::Refresh(b), rest @ ..]) if buffer == *b => Some(rest),
        (Action::Read { register }, &[Step::Read(r, value), Step::ReadsFirst, ref rest @ ..])
            if register == r && *answer == (Answer::Register { register, value }) =>
        {
            Some(rest)
        }
        (
            Action::Store {
                address,
                words,
                last,
            },
            _,
        ) => owes_store(address, words, last, steps),
        (
            Action::Load {
                address,
                count,
                first,
            },
            _,
        ) => match answer {
            Answer::Descriptor(loaded)
                if (loaded.address(), loaded.words().len(), loaded.first())
                    == (address, count, first) =>
            {
                owes_load(loaded, steps)
            }
            _ => None,
        },
        _ => None,
    }
}

/// The one place among some steps where a word is written or read, and its value.
fn only(steps: &[Step], address: u64) -> Option<(usize, u32)> {
    let mut all = steps
        .iter()
        .enumerate()
        .filter_map(|(i, step)| match *step {
            Step::Put(a, value) | Step::Get(a, value) if a == address => Some((i, value)),
            _ => None,
        });
    all.next().filter(|_| all.next().is_none())
}

/// Every other word is written once, then made visible, then the last word is written, then it is made
/// visible too. That is one step for each word and three more, so nothing else is among them.
fn owes_store<'a>(
    address: u64,
    words: Words<'_>,
    last: usize,
    steps: &'a [Step],
) -> Option<&'a [Step]> {
    let (own, rest) = steps.split_at_checked(words.len() + 3)?;
    let visible = Step::CleanDescriptor(Buffer {
        address,
        length: 4 * words.len() as u64,
    });
    let (at, value) = only(own, address + 4 * last as u64)?;
    let (before, after) = own.split_at(at);
    let mut good = words.get(last) == Some(value)
        && matches!(before, [.., c, Step::WritesFirst] if *c == visible);
    good &= matches!(after, [Step::Put(..), c] if *c == visible);
    for i in (0..words.len()).filter(|&i| i != last) {
        let (at, value) = only(before, address + 4 * i as u64)?;
        good &= words.get(i) == Some(value) && at < before.len() - 2;
    }
    good.then_some(rest)
}

/// The first word is read once, before all others, and each other word once, after the cache was dropped a
/// second time. The core hears what was read then, and not what is there now.
fn owes_load<'a>(loaded: &Loaded, steps: &'a [Step]) -> Option<&'a [Step]> {
    let words = loaded.words();
    let (own, rest) = steps.split_at_checked(words.len() + 4)?;
    let visible = Step::RefreshDescriptor(Buffer {
        address: loaded.address(),
        length: 4 * words.len() as u64,
    });
    let [c, Step::Get(..), Step::ReadsFirst, d, others @ .., Step::ReadsFirst] = own else {
        return None;
    };
    let mut good = *c == visible && *d == visible;
    good &= others.iter().all(|step| matches!(step, Step::Get(..)));
    for (i, word) in words.iter().enumerate() {
        let (at, value) = only(own, loaded.address() + 4 * i as u64)?;
        good &= value == *word && (at == 1) == (i == loaded.first());
    }
    good.then_some(rest)
}
