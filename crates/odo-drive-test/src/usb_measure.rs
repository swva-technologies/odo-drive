// SPDX-License-Identifier: MIT
//! Counts the instructions of the USB driver: of what it does when a key goes down or up, when nothing has happened,
//! when a keyboard is found, and when a disk reads and writes.
//!
//! The controller is the stand-in of `usb_hostile`, which says only what is so here. Its own instructions are left
//! out, so the counts are those of the cores and of the Rust between them, without any access to a device.

use core::cell::{Cell, RefCell};
use core::fmt::Write;

use odo_drive_core::{Buffer, Fault, Lines, Machine};
use odo_drive_usb::{Act, Board, Chip, Disk, DiskNews, Driver, Event, Job, Memory, Submitted};

use crate::usb_hostile::{Controller, Watched, LIMITS};
use crate::vectors::{ensure, Failure};

/// How often a key goes down or up.
const REPORTS: u64 = 100;
/// The most instructions for one of these, on average. No Rust version is there to compare with, so this only
/// catches a change for the worse.
const BUDGET: u64 = 20_000;
/// The same for a request at a disk, which is up to three transfers.
const DISK_BUDGET: u64 = 30_000;

/// What the stand-in took: instructions, and how often it was used.
#[derive(Default)]
struct Aside {
    spent: Cell<u64>,
    uses: Cell<u64>,
}

/// The stand-in, with its instructions put aside.
struct Timed<'a> {
    watched: Watched<'a>,
    aside: &'a Aside,
    retired: fn() -> u64,
}

impl Timed<'_> {
    fn aside<T>(&mut self, go: impl FnOnce(&mut Watched<'_>) -> T) -> T {
        let start = (self.retired)();
        let result = go(&mut self.watched);
        let spent = (self.retired)() - start;
        self.aside.spent.set(self.aside.spent.get() + spent);
        self.aside.uses.set(self.aside.uses.get() + 1);
        result
    }
}

impl Machine for Timed<'_> {
    fn rings(&self) -> Buffer {
        self.watched.rings()
    }
    fn buffers(&self, number: usize) -> Option<Buffer> {
        self.watched.buffers(number)
    }
    fn lines(&self) -> Lines {
        self.watched.lines()
    }
    fn write(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.aside(|machine| machine.write(register, value))
    }
    fn read(&mut self, register: u32) -> Result<u32, Fault> {
        self.aside(|machine| machine.read(register))
    }
    fn board(&mut self, register: u32, value: u32) -> Result<(), Fault> {
        self.aside(|machine| machine.board(register, value))
    }
    fn put(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.aside(|machine| machine.put(address, word))
    }
    fn get(&mut self, address: u64) -> Result<u32, Fault> {
        self.aside(|machine| machine.get(address))
    }
    fn writes_first(&mut self) {}
    fn reads_first(&mut self) {}
    fn clean_descriptor(&mut self, _: Buffer) -> Result<(), Fault> {
        Ok(())
    }
    fn refresh_descriptor(&mut self, _: Buffer) -> Result<(), Fault> {
        Ok(())
    }
    fn clean(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.aside(|machine| machine.clean(buffer))
    }
    fn refresh(&mut self, buffer: Buffer) -> Result<(), Fault> {
        self.aside(|machine| machine.refresh(buffer))
    }
    fn take(&mut self, address: u64) -> Result<u32, Fault> {
        self.aside(|machine| machine.take(address))
    }
    fn fill(&mut self, address: u64, word: u32) -> Result<(), Fault> {
        self.aside(|machine| machine.fill(address, word))
    }
}

/// A sum of calls of the driver.
#[derive(Clone, Copy, Default)]
struct Sum {
    calls: u64,
    uses: u64,
    instructions: u64,
    acts: u64,
}

/// The driver at work.
struct Bench<'a> {
    driver: Driver<'a, Timed<'a>>,
    controller: &'a RefCell<Controller>,
    aside: &'a Aside,
    retired: fn() -> u64,
    now: u64,
    /// The last disk that said something, and what.
    disk: Option<(u64, DiskNews)>,
}

impl Bench<'_> {
    /// Calls the driver once.
    fn call(&mut self, sum: &mut Sum) -> Result<(), Failure> {
        let before = (self.aside.spent.get(), self.aside.uses.get());
        let mut acts = 0;
        let start = (self.retired)();
        let disk = &mut self.disk;
        let done = self.driver.poll(self.now, |event: Event| {
            acts += 1;
            if let Act::Disk(news) = event.act {
                *disk = Some((event.device, news));
            }
        });
        let whole = (self.retired)() - start;
        done.map_err(|_| Failure("a fault", 0))?;
        sum.instructions += whole - (self.aside.spent.get() - before.0);
        sum.uses += self.aside.uses.get() - before.1;
        sum.calls += 1;
        sum.acts += acts;
        Ok(())
    }

    /// Lets the controller and the driver go on until so much was done at the keyboard, or for so many turns.
    fn go(&mut self, acts: u64, turns: usize) -> Result<Sum, Failure> {
        let mut sum = Sum::default();
        for _ in 0..turns {
            if acts != 0 && sum.acts >= acts {
                break;
            }
            let mut controller = self.controller.borrow_mut();
            controller.go_on();
            let interrupt = controller.interrupt;
            drop(controller);
            self.now += 100;
            if interrupt || self.driver.wake().is_some_and(|wake| wake <= self.now) {
                self.call(&mut sum)?;
            }
        }
        ensure(sum.acts >= acts, "a key was not heard", 0)?;
        Ok(sum)
    }

    /// The disk with this number does this, and says so.
    fn request(&mut self, device: u64, job: Job) -> Result<Sum, Failure> {
        let start = (self.retired)();
        let answer = self.driver.submit(device, job);
        let submitted = (self.retired)() - start;
        ensure(
            answer == Ok(Submitted::Accepted),
            "a request was refused",
            0,
        )?;
        let mut sum = self.go(1, 1000)?;
        sum.instructions += submitted;
        let done = self.disk == Some((device, DiskNews::Done));
        ensure(done, "a request was not done", 0)?;
        Ok(sum)
    }

    /// Changes the third key of the first keyboard, which is the only device.
    fn key(&mut self, down: bool) {
        if let Some(keyboard) = &mut self.controller.borrow_mut().world.nodes[0] {
            keyboard.keys[4] = if down { 12 } else { 0 };
        }
    }
}

/// Says how many instructions the driver takes.
pub(crate) fn measure(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let no = Failure("a controller was refused", 0);
    let mut memory = Memory::EMPTY;
    let controller = RefCell::new(Controller::new(0, 4, false));
    let aside = Aside::default();
    let machine = Timed {
        watched: Watched(&controller),
        aside: &aside,
        retired,
    };
    let before = retired();
    let driver = Driver::new(
        &mut memory,
        &mut [],
        machine,
        Chip::STANDARD,
        &Board {
            ports: &[1, 2, 3],
            devices: 4,
        },
        40,
        LIMITS,
    )
    .map_err(|_| no)?;
    let judged = retired() - before;
    let mut bench = Bench {
        driver,
        controller: &controller,
        aside: &aside,
        retired,
        now: 0,
        disk: None,
    };
    let start = bench.go(0, 10_000)?;
    let mut keys = Sum::default();
    for i in 0..REPORTS {
        bench.key(i % 2 == 0);
        let one = bench.go(1, 1000)?;
        ensure(one.acts == 1, "a key was heard twice", i as usize)?;
        keys.calls += one.calls;
        keys.uses += one.uses;
        keys.instructions += one.instructions;
        // What is left of this one is not part of the next.
        bench.go(0, 100)?;
    }
    let mut nothing = Sum::default();
    bench.call(&mut nothing)?;
    let _ = writeln!(
        out,
        "instructions of the USB driver, without the accesses that it makes"
    );
    let _ = writeln!(
        out,
        "to judge the USB controller, with its accesses: {judged}"
    );
    for (what, sum, times) in [
        ("to start and set up a keyboard", start, 1),
        ("for a key that goes down or up", keys, REPORTS),
        ("for a call when nothing has happened", nothing, 1),
    ] {
        let _ = writeln!(
            out,
            "{what}: {}, accesses: {}, calls: {}",
            sum.instructions / times,
            sum.uses / times,
            sum.calls / times
        );
    }
    ensure(keys.instructions <= BUDGET * REPORTS, "over budget", 0)?;
    measure_disk(out, retired)
}

/// The same for a disk.
fn measure_disk(out: &mut impl Write, retired: fn() -> u64) -> Result<(), Failure> {
    let no = Failure("a controller was refused", 0);
    let mut memory = Memory::EMPTY;
    let mut places: [Disk; 1] = [[0; 80]];
    let mut stand_in = Controller::new(0, 4, true);
    stand_in.world.add_disk(1);
    let controller = RefCell::new(stand_in);
    let aside = Aside::default();
    let machine = Timed {
        watched: Watched(&controller),
        aside: &aside,
        retired,
    };
    let board = Board {
        ports: &[1, 2, 3],
        devices: 4,
    };
    let driver = Driver::new(
        &mut memory,
        &mut places,
        machine,
        Chip::STANDARD,
        &board,
        40,
        LIMITS,
    );
    let mut bench = Bench {
        driver: driver.map_err(|_| no)?,
        controller: &controller,
        aside: &aside,
        retired,
        now: 0,
        disk: None,
    };
    let start = bench.go(1, 100_000)?;
    let Some((device, DiskNews::Ready { block, .. })) = bench.disk else {
        return Err(Failure("a disk was not ready", 0));
    };
    let mut sums = [Sum::default(); 3];
    for _ in 0..REPORTS {
        let blocks = 4096 / block;
        let jobs = [
            Job::Read { first: 0, blocks },
            Job::Write { first: 0, blocks },
            Job::Flush,
        ];
        for (sum, job) in sums.iter_mut().zip(jobs) {
            let one = bench.request(device, job)?;
            sum.calls += one.calls;
            sum.uses += one.uses;
            sum.instructions += one.instructions;
        }
    }
    for (what, sum, times) in [
        (
            "to start and set up a keyboard and a USB disk, until the disk is ready",
            start,
            1,
        ),
        ("for a read of 4 KiB from a USB disk", sums[0], REPORTS),
        ("for a write", sums[1], REPORTS),
        ("for a flush", sums[2], REPORTS),
    ] {
        let _ = writeln!(
            out,
            "{what}: {}, accesses: {}, calls: {}",
            sum.instructions / times,
            sum.uses / times,
            sum.calls / times
        );
    }
    let most = sums.iter().map(|sum| sum.instructions).max();
    let within = most.is_some_and(|most| most <= DISK_BUDGET * REPORTS);
    ensure(within, "over budget", 0)
}
