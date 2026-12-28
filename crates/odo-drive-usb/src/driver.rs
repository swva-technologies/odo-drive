// SPDX-License-Identifier: MIT
//! The driver: carries messages between the two cores, and hands to the machine what the first one lists.

use odo_drive_core::{carry_out, Answer, Fault, Machine};

use crate::board::{Board, Chip};
use crate::cores::{self, Controller, Devices, Disk, Memory};
use crate::disk::{self, DiskNews, Job, Submitted};
use crate::registers::{CAPABILITIES1, PAGE_SIZE, STRUCTURAL1, STRUCTURAL2};

/// How often one [`Driver::poll`] calls the cores at most. Each call does a small and limited amount of work.
/// If there is more to do then, [`Driver::wake`] says so.
pub const CALLS: usize = 512;

/// The most ports that a controller can have for this driver.
const MOST_PORTS: usize = 32;

/// Words of the controller's core, by the table in `OdoDrive.Xhci.Driver.Spec`.
mod word {
    use core::ops::Range;

    /// The memory for rings: a start and a length.
    pub(super) const RINGS: Range<usize> = 8..10;
    pub(super) const RING_LINE: usize = 10;
    pub(super) const BUFFER_LINE: usize = 11;
    pub(super) const ADDRESS_BITS: usize = 12;
    pub(super) const PORTS: usize = 15;
    pub(super) const PER_PORT: usize = 16;
    pub(super) const LIMIT: usize = 20;
    /// The memory for buffers.
    pub(super) const DATA: Range<usize> = 21..23;
    pub(super) const PHASE: usize = 24;
    pub(super) const REST: usize = 27;
    pub(super) const WORK: usize = 28;
    pub(super) const DUE: usize = 29;
    pub(super) const GIVEN: usize = 50;
    pub(super) const PORT: usize = 51;
    pub(super) const STATUS: usize = 52;
    pub(super) const REACH: usize = 53;
    pub(super) const KEEPS: usize = 54;
    /// Whether each slot has a large buffer, too.
    pub(super) const LARGE: usize = 55;
    pub(super) const ANSWERED: usize = 56;
    /// Four times a kind, a ticket and how many bytes. The first one is the judge's refusal too.
    pub(super) const NEWS: Range<usize> = 57..69;
    pub(super) const REFUSAL: usize = 57;
    pub(super) const CALL: Range<usize> = 72..85;
    /// What four registers held, for the judge.
    pub(super) const SAYS: Range<usize> = 72..76;
    pub(super) const PORT_NUMBERS: Range<usize> = 96..128;
}

/// Words of the devices' core, by the tables in `OdoDrive.Usb.Devices.Spec`.
mod known {
    use core::ops::Range;

    pub(super) const PORTS: usize = 11;
    pub(super) const PER_PORT: usize = 12;
    pub(super) const DATA: usize = 13;
    pub(super) const LIMIT: usize = 14;
    pub(super) const ORDER: Range<usize> = 17..30;
    pub(super) const AGAIN: usize = 30;
    pub(super) const WAKE: usize = 31;
    pub(super) const ACTS: usize = 32;
    pub(super) const DEVICE: usize = 33;
    pub(super) const TYPED: usize = 34;
    pub(super) const ORDERED: usize = 35;
    /// Whether disks are served, and what there is to say of one: 1 if it can be used, and 2 if it is gone.
    pub(super) const DISKS: usize = 36;
    pub(super) const DISK: usize = 42;
    pub(super) const SLOT: usize = 43;
    pub(super) const CALL: Range<usize> = 48..53;
    pub(super) const PORT_NUMBERS: Range<usize> = 64..96;
    pub(super) const SENT: Range<usize> = 896..960;
    pub(super) const LIST: Range<usize> = 1024..1056;
}

/// How long things may take, in microseconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// One answer of the controller, or of a device to a question.
    pub answer: u64,
    /// All that it takes to set up one device.
    pub device: u64,
    /// One command to a disk. A disk that takes longer is given up and set up again.
    pub disk: u64,
}

impl Default for Limits {
    /// The standard gives a device 5 seconds for an answer. Real ones take much less. A disk that turns or that sorts its flash
    /// can take many seconds for one command.
    fn default() -> Self {
        Self {
            answer: 1_000_000,
            device: 5_000_000,
            disk: 30_000_000,
        }
    }
}

/// A button of a mouse.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Button {
    /// The left one, or the first.
    Left,
    /// The right one, or the second.
    Right,
    /// The middle one, or the third.
    Middle,
}

/// What happened at a device. A key has the number that the HID Usage Tables give it on their page 7: 4 is the one
/// that says A in America, and 224 to 231 are Ctrl, Shift, Alt and the like.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Act {
    /// A key went down.
    KeyDown(u8),
    /// A key went up, or its keyboard is gone.
    KeyUp(u8),
    /// A button went down.
    ButtonDown(Button),
    /// A button went up, or its mouse is gone.
    ButtonUp(Button),
    /// The mouse was moved so far to the right and towards its user.
    Moved(i8, i8),
    /// It is a disk, and has something to say.
    Disk(DiskNews),
}

/// An act, and where it came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Event {
    /// The number of the device. No two devices ever have the same, not even the same one after it was plugged
    /// in again.
    pub device: u64,
    /// The act.
    pub act: Act,
}

/// Why a controller or its memory cannot be served: `OdoDrive.Xhci.Refusal`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// There is no port, there are more than 32, they do not rise, or the controller does not have one of them.
    Ports,
    /// The ports may take no device, or more than the controller or the driver can take.
    Devices,
    /// The controller does not say one size of pages.
    Page,
    /// Addresses have more than 32 bits, and the controller takes only short ones, or more than its [`Chip`] can use.
    Reach,
    /// The controller wants more than 128 scratchpad pages.
    Scratchpads,
    /// The memory goes beyond the last address, its parts share something, or one is not made of whole lines.
    Memory,
    /// The memory is too short, or does not begin where it has to: see [`rings_length`], [`data_length`] and
    /// [`data_length_with_disks`].
    Room,
}

/// Why there is no driver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The judge said no.
    Judged(Refusal),
    /// The machine did not do what it was asked.
    Fault(Fault),
}

/// How many bytes the memory for rings needs, for so many devices. It begins with a page of the controller.
/// `scratchpads` and `page`, in bytes, are what the controller asks for.
#[must_use]
pub const fn rings_length(devices: usize, scratchpads: usize, page: usize) -> usize {
    scratchpads * page + (devices + 1) * 6144
}

/// How many bytes the memory for buffers needs, if there is no place for a disk. It begins at a multiple of 1024.
#[must_use]
pub const fn data_length(devices: usize) -> usize {
    (devices + 1) * 1024
}

/// The same if there is a place for a disk. Then it begins at a multiple of 65536.
#[must_use]
pub const fn data_length_with_disks(devices: usize) -> usize {
    (devices + 1) * 65536
}

/// What a core has to hear next, before anything else happens.
#[derive(Clone, Copy, Debug)]
enum Next {
    /// The controller's core gets the time.
    Time,
    /// It gets the work that the devices' core has for it.
    Order,
    /// It gets the work that the core of the disk with this number has for it.
    Transfer(usize),
    /// It gets what it asked for.
    Answer(Answer),
    /// The devices' core gets the time.
    Devices,
    /// The cores of so many disks get the time, one after the other.
    Disks(usize),
    /// Nothing is left to do.
    Nothing,
}

/// The driver of one controller, on one machine. It has no other state than the words of its cores, and what
/// they have to hear next.
pub struct Driver<'a, M> {
    memory: &'a mut Memory,
    disks: &'a mut [Disk],
    machine: M,
    next: Next,
    /// The disk that gets the time next.
    turn: usize,
    /// The disk that has asked for the transfer that the controller's core works on.
    asks: Option<usize>,
    /// The phase and the work that the devices' core heard of last.
    told: [u64; 2],
    fault: Option<Fault>,
}

impl<'a, M: Machine> Driver<'a, M> {
    /// Reads what the controller says of itself, once, and lets the core judge it. Nothing is written to the
    /// controller before the first [`Driver::poll`], which the caller owes at once.
    ///
    /// `chip` is what the caller knows of the controller's chip: [`Chip::STANDARD`] unless it is listed there or in
    /// `docs/SOURCES.md`. Only the first range of the machine's memory for buffers is used. `address_bits` is how many bits the
    /// device's addresses have on this machine: 32 to 64.
    ///
    /// `disks` has a place for each disk that can be used at the same time. Without any, disks are left alone and the memory
    /// for buffers can be small. With one, USB 3 devices are served, too.
    pub fn new(
        memory: &'a mut Memory,
        disks: &'a mut [Disk],
        mut machine: M,
        chip: Chip,
        board: &Board<'_>,
        address_bits: u64,
        limits: Limits,
    ) -> Result<Self, Refused> {
        *memory = Memory::EMPTY;
        let host = &mut memory.controller;
        let lines = machine.lines();
        let rings = machine.rings();
        host[word::RINGS].copy_from_slice(&[rings.address, rings.length]);
        if let Some(data) = machine.buffers(0) {
            host[word::DATA].copy_from_slice(&[data.address, data.length]);
        }
        host[word::RING_LINE] = lines.rings;
        host[word::BUFFER_LINE] = lines.buffers;
        host[word::ADDRESS_BITS] = address_bits;
        host[word::REACH] = chip.reach;
        host[word::KEEPS] = chip.keeps.into();
        host[word::LARGE] = (!disks.is_empty()).into();
        // One too many is enough for the judge to say so.
        host[word::PORTS] = board.ports.len() as u64;
        host[word::PER_PORT] = board.devices.into();
        host[word::LIMIT] = limits.answer;
        for (into, &port) in host[word::PORT_NUMBERS].iter_mut().zip(board.ports) {
            *into = port.into();
        }
        let says = [STRUCTURAL1, STRUCTURAL2, CAPABILITIES1, PAGE_SIZE];
        for (into, register) in host[word::SAYS].iter_mut().zip(says) {
            *into = machine.read(register).map_err(Refused::Fault)?.into();
        }
        cores::judge(host);
        let refusal = match host[word::REFUSAL] {
            0 => {
                let known = &mut memory.devices;
                known[known::PORTS] = host[word::PORTS];
                known[known::PER_PORT] = host[word::PER_PORT];
                known[known::DATA] = host[word::DATA.start];
                known[known::LIMIT] = limits.device;
                known[known::DISKS] = host[word::LARGE];
                for disk in disks.iter_mut() {
                    disk.fill(0);
                    disk[disk::word::LIMIT] = limits.disk;
                    disk[disk::word::DATA] = host[word::DATA.start];
                }
                known[known::PORT_NUMBERS][..MOST_PORTS].copy_from_slice(&host[word::PORT_NUMBERS]);
                return Ok(Self {
                    memory,
                    disks,
                    machine,
                    next: Next::Nothing,
                    turn: 0,
                    asks: None,
                    told: [0; 2],
                    fault: None,
                });
            }
            1 => Refusal::Ports,
            2 => Refusal::Devices,
            3 => Refusal::Page,
            4 => Refusal::Reach,
            5 => Refusal::Scratchpads,
            6 => Refusal::Memory,
            7 => Refusal::Room,
            _ => return Err(Refused::Fault(Fault::List)),
        };
        Err(Refused::Judged(refusal))
    }

    /// Lets the driver go on: at an interrupt of the controller, and at the time that [`Driver::wake`]
    /// names. More calls do no harm. `now` is in microseconds. `hear` gets what was done at the keyboards and
    /// mice, and what became of the disks, in order. It must return soon too.
    pub fn poll(&mut self, now: u64, mut hear: impl FnMut(Event)) -> Result<(), Fault> {
        if let Some(fault) = self.fault {
            return Err(fault);
        }
        // What was left over comes first, because the controller's core waits for its answer.
        let mut late = !matches!(self.next, Next::Nothing);
        if !late {
            self.next = Next::Time;
        }
        for _ in 0..CALLS {
            self.next = match self.next {
                Next::Nothing if late => {
                    late = false;
                    Next::Time
                }
                Next::Nothing => return Ok(()),
                Next::Devices => match self.devices([0, now, 0, 0, 0], &mut hear) {
                    Next::Nothing if !self.disks.is_empty() => Next::Disks(self.disks.len()),
                    next => next,
                },
                Next::Disks(left) => match self.time(left, now, &mut hear) {
                    Ok(next) => next,
                    Err(fault) => {
                        self.fault = Some(fault);
                        return Err(fault);
                    }
                },
                call => match self.controller(call, now, &mut hear) {
                    Ok(next) => next,
                    Err(fault) => {
                        // The core and the device may disagree now, so there is no way on.
                        self.fault = Some(fault);
                        return Err(fault);
                    }
                },
            };
        }
        Ok(())
    }

    /// When to call [`Driver::poll`], in microseconds, if no interrupt comes before. A time that is over means
    /// at once. `None` if only an interrupt is a reason to call.
    #[must_use]
    pub fn wake(&self) -> Option<u64> {
        if self.fault.is_some() {
            return None;
        }
        if !matches!(self.next, Next::Nothing) {
            return Some(0);
        }
        let host = &self.memory.controller;
        let due = if host[word::WORK] == 0 {
            u64::MAX
        } else {
            host[word::DUE]
        };
        let time = host[word::REST]
            .min(due)
            .min(self.memory.devices[known::WAKE]);
        let disks = self.disks.iter().map(|disk| disk[disk::word::WAKE]);
        let time = disks.fold(time, u64::min);
        Some(time).filter(|&time| time != u64::MAX)
    }

    /// The controller's core takes one step, and the devices' core hears what is new.
    fn controller(
        &mut self,
        call: Next,
        now: u64,
        hear: &mut impl FnMut(Event),
    ) -> Result<Next, Fault> {
        let Memory {
            controller: host,
            devices: known,
        } = &mut *self.memory;
        let order = match call {
            Next::Transfer(i) => {
                self.asks = Some(i);
                &self.disks.get(i).ok_or(Fault::List)?[disk::word::ORDER]
            }
            _ => &known[known::ORDER],
        };
        ask(&mut host[word::CALL], order, call, now)?;
        cores::step(host);
        if host[word::ANSWERED] != 1 {
            return Err(Fault::List);
        }
        let answer = carry_out(host, &mut self.machine)?;
        self.tell(hear)?;
        Ok(match answer {
            Answer::Nothing => {
                self.asks = None;
                Next::Devices
            }
            _ => Next::Answer(answer),
        })
    }

    /// Tells the devices' core what the last step of the other one says.
    fn tell(&mut self, hear: &mut impl FnMut(Event)) -> Result<(), Fault> {
        let host = &self.memory.controller;
        let state = [host[word::PHASE], host[word::WORK]];
        let [port, status, given] = [word::PORT, word::STATUS, word::GIVEN].map(|w| host[w]);
        let mut news = [0; 12];
        news.copy_from_slice(&host[word::NEWS]);
        if state != self.told {
            self.told = state;
            self.devices([3, state[0], state[1], 0, 0], hear);
        }
        if let Some(place) = port.checked_sub(1) {
            self.devices([1, place, status, 0, 0], hear);
        }
        for one in news.chunks_exact(3).filter(|one| one[0] != 0) {
            let &[kind, ticket, moved] = one else {
                return Err(Fault::List);
            };
            if let (2, Some(asks)) = (kind, self.asks) {
                // What the devices' core asked for was not refused.
                self.refused(asks, hear)?;
                continue;
            }
            if !self.transferred(kind, ticket % 256, moved, hear)? {
                self.copy(ticket % 256, moved)?;
            }
            self.devices([2, kind, ticket, moved, given], hear);
        }
        Ok(())
    }

    /// Copies what a device sent out of the memory that it can write, each word once. The devices' core sees only
    /// the copy. `key` is four times the slot, plus the lane.
    fn copy(&mut self, key: u64, moved: u64) -> Result<(), Fault> {
        let (slot, lane) = (key / 4, key % 4);
        let start = if lane == 0 { 0 } else { 256 + 256 * lane };
        let mut from = self.memory.controller[word::DATA.start]
            .checked_add(1024 * slot + start)
            .ok_or(Fault::List)?;
        let words = usize::try_from(moved.div_ceil(8)).unwrap_or(usize::MAX);
        for into in self.memory.devices[known::SENT].iter_mut().take(words) {
            *into = taken(&mut self.machine, &mut from)?;
        }
        Ok(())
    }

    /// The core of one disk gets the time, and then the next one, until so many had nothing to do.
    fn time(&mut self, left: usize, now: u64, hear: &mut impl FnMut(Event)) -> Result<Next, Fault> {
        let turn = self.turn;
        self.disk(turn, [0, now, 0, 0, 0], hear)?;
        let disk = self.disks.get(turn).ok_or(Fault::List)?;
        let again = disk[disk::word::AGAIN] == 1;
        if disk[disk::word::ORDERED] == 1 {
            let place = disk[disk::word::PLACE];
            if disk[disk::word::WRAPPED] == 1 {
                for (i, word) in (0..).zip(&disk[disk::word::COMMAND]) {
                    for (half, word) in [(0, *word as u32), (4, (word >> 32) as u32)] {
                        self.machine.fill(place + 8 * i + half, word)?;
                    }
                }
            }
            self.turn = (turn + 1) % self.disks.len();
            return Ok(Next::Transfer(turn));
        }
        if disk[disk::word::VERDICT] != 0 {
            // The devices' core has heard something.
            return Ok(Next::Devices);
        }
        if again {
            return Ok(Next::Disks(self.disks.len()));
        }
        self.turn = (turn + 1) % self.disks.len();
        Ok(match left.checked_sub(1) {
            None | Some(0) => Next::Nothing,
            Some(left) => Next::Disks(left),
        })
    }

    /// The core of a disk takes one step. The caller hears its news, and the devices' core what it thinks of the disk.
    fn disk(
        &mut self,
        number: usize,
        call: [u64; 5],
        hear: &mut impl FnMut(Event),
    ) -> Result<(), Fault> {
        let disk = self.disks.get_mut(number).ok_or(Fault::List)?;
        disk[disk::word::CALL].copy_from_slice(&call);
        cores::disk(disk);
        if let Some(news) = disk::news(disk) {
            hear(Event {
                device: disk[disk::word::ID],
                act: Act::Disk(news),
            });
        }
        let (verdict, slot) = (disk[disk::word::VERDICT], disk[disk::word::SLOT]);
        if verdict != 0 {
            self.devices([2, 15 + verdict, 4 * slot + 1, 0, 0], hear);
        }
        Ok(())
    }

    /// The transfer that this disk asked for was refused.
    fn refused(&mut self, number: usize, hear: &mut impl FnMut(Event)) -> Result<(), Fault> {
        let disk = self.disks.get(number).ok_or(Fault::List)?;
        let key = 4 * disk[disk::word::SLOT] + disk[disk::word::LANE];
        self.disk(number, [3, 2, key, 0, 0], hear)
    }

    /// Whether this is news of a transfer of a disk. Its core hears it, and gets a copy of what the disk sent, if that is short.
    fn transferred(
        &mut self,
        kind: u64,
        key: u64,
        moved: u64,
        hear: &mut impl FnMut(Event),
    ) -> Result<bool, Fault> {
        let mine = |disk: &Disk| {
            disk[disk::word::ID] != 0 && disk[disk::word::SLOT] == key / 4 && !key.is_multiple_of(4)
        };
        let Some(number) = self.disks.iter().position(mine) else {
            return Ok(false);
        };
        let disk = &mut self.disks[number];
        if key % 4 == 2 && disk[disk::word::LENGTH] <= disk::SHORT {
            let mut from = disk[disk::word::PLACE];
            let words = usize::try_from(moved.div_ceil(8)).unwrap_or(usize::MAX);
            for into in disk[disk::word::SENT].iter_mut().take(words) {
                *into = taken(&mut self.machine, &mut from)?;
            }
        }
        self.disk(number, [3, kind, key, moved, 0], hear)?;
        Ok(true)
    }

    /// Hands over a request for the disk with this number, which was heard with [`DiskNews::Ready`].
    pub fn submit(&mut self, device: u64, job: Job) -> Result<Submitted, Fault> {
        if let Some(fault) = self.fault {
            return Err(fault);
        }
        let mut disks = self.disks.iter_mut();
        let found = disks.find(|disk| disk[disk::word::ID] == device && device != 0);
        let Some(disk) = found else {
            return Ok(Submitted::Refused);
        };
        disk[disk::word::CALL].copy_from_slice(&job.words());
        cores::disk(disk);
        if disk[disk::word::NEWS] != 5 {
            return Ok(Submitted::Refused);
        }
        if matches!(self.next, Next::Nothing) {
            self.next = Next::Disks(self.disks.len());
        }
        Ok(Submitted::Accepted)
    }

    /// The devices' core takes one step.
    fn devices(&mut self, call: [u64; 5], hear: &mut impl FnMut(Event)) -> Next {
        let known: &mut Devices = &mut self.memory.devices;
        known[known::CALL].copy_from_slice(&call);
        cores::devices(known);
        let acts = usize::try_from(known[known::ACTS]).unwrap_or(usize::MAX);
        for &act in known[known::LIST].iter().take(acts) {
            hear(Event {
                device: known[known::DEVICE],
                act: read(act, known[known::TYPED] == 1),
            });
        }
        let (device, slot) = (known[known::DEVICE], known[known::SLOT]);
        let next = if known[known::ORDERED] == 1 {
            Next::Order
        } else if known[known::AGAIN] == 1 {
            Next::Devices
        } else {
            Next::Nothing
        };
        // A new disk goes to the first place that is free. One that is gone is told to all.
        let (call, new) = match known[known::DISK] {
            0 => return next,
            1 => ([1, device, slot, 0, 0], true),
            _ => ([2, device, 0, 0, 0], false),
        };
        for disk in self.disks.iter_mut() {
            disk[disk::word::CALL].copy_from_slice(&call);
            cores::disk(disk);
            if new && disk[disk::word::TAKEN] == 1 {
                break;
            }
        }
        next
    }
}

/// Reads the two halves of a word that a device wrote, each once, and goes on to the next word.
fn taken(machine: &mut impl Machine, from: &mut u64) -> Result<u64, Fault> {
    let low = u64::from(machine.take(*from)?);
    let word = low | u64::from(machine.take(*from + 4)?) << 32;
    *from += 8;
    Ok(word)
}

/// Writes the words of a call: `OdoDrive.Xhci.callOf`.
fn ask(into: &mut [u64], order: &[u64], call: Next, now: u64) -> Result<(), Fault> {
    let into: &mut [u64; 13] = into.try_into().map_err(|_| Fault::List)?;
    match call {
        Next::Order | Next::Transfer(_) => into.copy_from_slice(order),
        Next::Answer(Answer::Register { register, value }) => {
            into[..3].copy_from_slice(&[1, register.into(), value.into()]);
        }
        Next::Answer(Answer::Descriptor(loaded)) => {
            into[..3].copy_from_slice(&[2, loaded.address(), loaded.first() as u64]);
            let words: &[u32; 4] = loaded.words().try_into().map_err(|_| Fault::List)?;
            into[3..7].copy_from_slice(&words.map(u64::from));
        }
        Next::Time
        | Next::Devices
        | Next::Disks(_)
        | Next::Nothing
        | Next::Answer(Answer::Nothing) => {
            into[..2].copy_from_slice(&[0, now]);
        }
    }
    Ok(())
}

/// What an act's word says: `OdoDrive.Usb.Act.word`.
fn read(word: u64, typed: bool) -> Act {
    let [low, high, kind, ..] = word.to_le_bytes();
    if kind != 0 {
        return Act::Moved(low.cast_signed(), high.cast_signed());
    }
    let button = match low {
        1 => Button::Left,
        2 => Button::Right,
        _ => Button::Middle,
    };
    match (high == 2, typed) {
        (true, true) => Act::KeyDown(low),
        (false, true) => Act::KeyUp(low),
        (true, false) => Act::ButtonDown(button),
        (false, false) => Act::ButtonUp(button),
    }
}

/// The two memories have the sizes that this file takes them to have.
const _: () = assert!(size_of::<Controller>() + size_of::<Devices>() == size_of::<Memory>());
