<!-- SPDX-License-Identifier: MIT -->
# Plan

The order of work for version 0.1.22 and after. Steps run in order, and each starts when the one before is
merged. The numbers are the order.

**Status: step 21 is merged, and step 22 is under review. The maintainer paused steps 12 to 16 on 28 December 2026: other kinds of
controllers come before more hardware of the Raspberry Pi. All drivers are proved, and each runs on at least two emulated
machines, one of them the emulated Raspberry Pi 5. That for SD cards also runs on an emulated Raspberry Pi 4. None has run on a real board.**

| Step | Result | Status |
|---|---|---|
| 1 | Rules, threat model, plan and theorem statements | merged |
| 2 | The shared part: memory, the general theorem, register access, gates | merged |
| 3 | SD card on SDHCI, the pilot. It is measured | merged |
| 4 | USB on xHCI: hubs, keyboards and mice | merged |
| 5 | Ethernet on the Cadence GEM family | merged |
| 6 | USB in a DWC3: the order in which a controller learns where its events go | merged |
| 7 | The modes of SD cards at 1.8 volts (decision D32) | merged |
| 8 | Three gaps in the shared statements: stores under the controller's eyes, a context at zero, unknown registers | merged |
| 9 | The models compared with Linux and QEMU, and the multiple of 128 MiB | merged |
| 10 | The chips of [`docs/SOURCES.md`](../docs/SOURCES.md) that do not follow their standard, as proved settings | merged |
| 11 | Raspberry Pi 4: SD card. The steps from here on are in [`RASPBERRY_PI.md`](RASPBERRY_PI.md) | merged |
| 12 | Raspberry Pi 4: USB | paused |
| 13 | Raspberry Pi 4: Ethernet, a new driver for Broadcom's GENET | paused |
| 14 | SD cards without DMA, for the Pi 3 and older | paused |
| 15 | USB on a DWC2, for the Pi 3 and older | paused |
| 16 | The wired network of the Pi 2 and Pi 3, which is a USB device | paused |
| 17 | NVMe disks | merged |
| 18 | A disk behind the Raspberry Pi 5's bridge reaches its own memory and nothing else | merged |
| 19 | The same with an SMMU, on boards that have one | merged, with its correction |
| 20 | Disks and sticks on USB, whose controller is not the disk's own | merged |
| 21 | Serial ports (PL011) and random numbers (RNG200), for a console and for keys | merged |
| 22 | The model of the SMMU from a package of its own, which seLe4n shares | in review |

## The three layers

| Layer | What it is here |
|---|---|
| Device class | what a caller asks for: blocks of a card or a disk, acts of a keyboard or mouse, frames. `odo-drive-sd`, `odo-drive-usb`, `odo-drive-net`, `odo-drive-nvme` |
| Controller | SDHCI, xHCI, GEM, NVMe. Proved for every configuration that `Valid` accepts. A core reads what the controller says of itself and makes the configuration, or refuses with a reason |
| Board part | clocks, resets, the link chip and known faults, as data that a core turns into writes of the board's own registers. These have a type of their own and never carry an address for the device |

A layer is a module until a second controller needs it to be a crate.

## What every core owes

Its specification, its code and its proof are three files of one unit, `Spec`, `Impl` and `Refinement`
(decision D33). The code gives the same answer as the specification, reaches only its own memory, always stops, and goes round its loops
at most as often as its configuration allows (`Core.Promise`). It comes with answers of the specification
that are replayed on the host and under QEMU, with an instruction count.

## Step 1: rules, threat model, plan and statements

| Row | Work |
|---|---|
| 1.1 | What each controller follows in memory: `lean/OdoDrive/Hardware/` |
| 1.2 | Every promise: `lean/OdoDrive/Promises/Spec.lean`, with checks of the definitions |
| 1.3 | The audit of axioms, imports and layers, and the text checks, each with a planted fault |
| 1.4 | The documents |

## Step 2: the shared part

| Row | Work | Needs |
|---|---|---|
| 2.1 | The core's own memory, with a load and store that take a proof of their place, and the one loop function that counts rounds | |
| 2.2 | The general theorem: a driver that writes only addresses checked against its grant, and that keeps the rules of its controller, is `Confined`. Proved for any `Hardware`, so that each driver only shows the rules | 2.1 |
| 2.3 | The list of actions as words in memory, with proof that the reader and the writer agree | 2.1 |
| 2.4 | `odo-drive-core`: registers, shared memory, barriers and cache operations behind one small interface, and the loop that carries out actions. The board's registers have a type of their own | 2.3 |
| 2.5 | The build that links each core by itself and refuses any other symbol | 2.1 |
| 2.6 | The gate on where `unsafe` stands, from the compiler's own output. Two calls into cores could hide in one file, so the gate counts too | 2.4 |
| 2.7 | The bare-metal test program, and memory that changes at each read. A planted double read must be caught by it | 2.4, 2.5 |
| 2.8 | The audit learns to compare a promise with its proof | 2.2 |

The step is done when a core of the shared part, 2.3, runs under QEMU by way of all of this.

**What it measured.** Instructions under QEMU, `cargo xtask image`, on 26 December 2026. They are no times.

| Work | Compiled from Lean | Written in Rust |
|---|---|---|
| Read a register write from a list | 68.5 | 57.8 |
| Read a descriptor of 4 words from a list | 102.0 | 79.0 |
| Write a descriptor of 4 words into a list, by the test's script | 201.0 | 172.0 |

To read a descriptor of 4 words and a register write from a list, and carry them out, takes 362 instructions.
The bare accesses, with their addresses checked, take 56. So a list costs about 300 instructions for
such a request, on top of what the driver's core does. Row 3.7 weighs that. The test fails if a core takes more
than half as many instructions again as its Rust version.

**The Rust that touches registers or shared memory** is `registers.rs`, `shared.rs` and `barriers.rs` of
`odo-drive-core`. `carry.rs` and `device.rs` say in which order.

## Step 3: SD card

| Row | Work | Needs |
|---|---|---|
| 3.1 | The core that judges the controller | |
| 3.2 | The readers of the card's registers: size and speed | |
| 3.3 | The driver as a specification, with proof of `Driver.Promise` and `Sdhci.Card.Promise` | 3.1, 3.2 |
| 3.4 | Its core and proof | 3.3 |
| 3.5 | `odo-drive-sd`, with the board parts of the Raspberry Pi 5 and of the second machine | 3.4 |
| 3.6 | Tests: read, write, flush and capacity on both machines, hostile cards and controllers, a card pulled out | 3.5 |
| 3.7 | Measurements, below. The maintainer has decided on step 4 | 3.6 |
| 3.8 | `docs/BOARD_TEST.md`: the test on a real Raspberry Pi 5, which the maintainer runs, and `docs/ADDING_A_BOARD.md`, shown on the second machine | 3.5 |
| 3.9 | Not built: a check of sorted buffers, for requests with very many. Only if Odo asks for it | 3.7 |

It runs at 3.3 volts, up to 50 MHz and four wires, which the bus limits to 25 MB/s (decision D19). The
modes at 1.8 volts are step 7.

**What it measured.** Instructions under QEMU, `cargo xtask image`, on 26 December 2026. They are no times.

| Work of the core for a request, with care for the cache | Compiled from Lean | Written in Rust |
|---|---|---|
| Take a read or write in 1 buffer, of up to 64 KiB | 300 | 525 |
| Take one in 16 buffers | 3,484 | 2,955 |
| Take one in 128 buffers | 126,796 | 85,107 |
| From the interrupt to the end of a read, 1 buffer | 304 | 219 |
| The same with 128 buffers | 1,070 | 1,870 |
| From the interrupt to the end of a write | 382 | 241 |

The whole driver takes 1,830 instructions for a read into 1 buffer, whether it is 4 KiB or 64 KiB. The bare accesses
to the device, with their addresses checked, take 424 of them. The test fails if the core takes more than twice as
many as the Rust version.

| Size | |
|---|---|
| Machine code of the core | 6,976 bytes, and 152 bytes of constants |
| The core in Lean | 686 lines |
| What it has to do, in Lean: the specification and the hardware | 953 lines |
| Proofs: that the specification keeps the promises, and that the core is the specification | 2,353 and 3,174 lines |
| The driver in Rust, with its registers and board parts | 543 lines |

**What this says.**

- **A core that lists actions is fast enough for this driver, as far as counts can say.** A request costs about 1,400
  instructions more than the bare accesses, and a request can move up to 8 MiB. Only the board can tell the time.
- **Many small buffers are dear.** Each buffer is compared with every other, so 128 of them take about 36 times as
  much as 16. The Rust version has the same shape. A caller that joins neighbors pays little. If Odo needs many, a
  check of sorted buffers would take a number of steps that grows with their count (row 3.9).
- **What was harder than planned.** The controller moves the address of the table on by itself, so the
  model of the hardware in step 1 said too little: it is corrected, and the driver writes the address each time.
  About 8 lines of proof stand for each line of the core. Most of those are about loops over buffers and about the
  order of steps between a command and its end.
- **What this means for USB.** The list of actions, the reader, the build and the tests carry over as they are. The
  xHCI driver keeps far more state at once than one request, so its proof should be cut into rings, slots and
  devices, each with an invariant of its own, before any of its code is written.

**The maintainer decided on 26 December 2026:** USB comes next, built in the same way. The 1.8 volt modes come after
Ethernet.

## Beside the steps: the layout of the Lean files

Decision D33 says what the layout is. Names, statements and proofs stay as they are.

| Row | Work | Status |
|---|---|---|
| L.1 | The shared units: `Memory`, `Words`, `Actions`, `Confined` and the test core. The gates, with a list of the modules that have not moved | merged |
| L.2 | The SD card: `Sdhci/Driver` and `Sdhci/Judge`. The build learns to link a core from two modules | merged |
| L.3 | `Hardware` and `Promises`, after step 4 is merged, which changes both. The list is then empty and goes. `CLAUDE.md` states the rule, and `docs/LEAN_LAYOUT.md` describes it | merged |

## Step 4: USB

| Row | Work | Needs |
|---|---|---|
| 4.1 | A correct start and transfer keep `Confined`. Shown for every one by the proof of 4.3, and the emulated controllers show that the driver does start and transfer | |
| 4.2 | The core that judges the controller | |
| 4.3 | Rings, contexts and commands, with proof of `Driver.Promise` for `Xhci.Host` | 4.1, 4.2 |
| 4.4 | The readers of descriptors and reports, with proof of their promises | |
| 4.5 | Hubs and devices, with proof of `Usb.Machine.Promise` | 4.3, 4.4 |
| 4.6 | `odo-drive-usb`, and the board part for the DWC3 around the controller | 4.5 |
| 4.7 | Tests on both machines: keyboard, mouse, hub, plugging in and out, and hostile devices | 4.6 |
| 4.8 | Measurements, and the board test | 4.7 |

Only hubs, and keyboards and mice of the boot protocol. A device can be both.

**What it measured.** Instructions under QEMU, `cargo xtask image`, on 27 December 2026. They are no times. The
accesses to the device are counted, and their own instructions are not. No Rust version of these cores was written.

| Work of the whole driver | Instructions | Accesses to registers, shared memory and caches |
|---|---|---|
| A key goes down or up | 13,188 | 26 |
| A call when nothing has happened | 2,568 | 7 |
| Start of the controller and of a keyboard, for 12 devices | 2,813,284 | 22,189 |

The test fails if a key takes more than 20,000. A driver with nothing to do does not ask to be called.

| Size | |
|---|---|
| Machine code of the cores | 21,352 bytes |
| The cores in Lean | 1,594 lines |
| What they have to do, in Lean: the specifications and the hardware | 2,022 lines |
| Proofs: that the specifications keep the promises, and that the cores are the specifications | 6,954 and 4,253 lines |
| The driver in Rust, with its registers and board parts | 944 lines |

**What this says.**

- **Two cores, and only one of them can do harm.** The first drives the controller and is the only one that names an
  address. The second knows hubs, keyboards and mice, and gives the first orders without addresses. So the main theorem
  does not depend on anything that is read from a device.
- **The hostile test found what the proofs do not promise.** After a device was taken out, the driver could stop
  noticing new ones: a round over all devices ended with a mark still set and did not ask to go on. No promise was
  broken, because none says that a device is found. The specification, the code and the proofs are corrected, and the
  fault is one of those that the gates plant.
- **What was harder than planned.** The model of the controller from step 1 had a missing pair of brackets, which made
  it allow more than the standard does. It is corrected. About 7 lines of proof stand for each line of the cores.
- **What this means for Ethernet.** Its rings are like those of xHCI: the proof of rings and of the words in them can
  follow the same path. Frames come much more often than keys, so its cores have to be measured against Rust again.

## Step 5: Ethernet

| Row | Work | Needs |
|---|---|---|
| 5.1 | What the controller does, from Linux, from QEMU's model and from what its registers say. RP1's data sheet agrees with the board part, but does not describe the controller's own registers: it names Cadence's guide for them, which was not read. How many queues the board has the driver reads itself. Whether receiving can stop late is a part of the board test | |
| 5.2 | The core that judges the controller | 5.1 |
| 5.3 | Rings, frames and the link, with proof of `Driver.Promise`, `Gem.Port.Promise` and `Ethernet.Frame.Promise` | 5.2 |
| 5.4 | `odo-drive-net`, with the board part for the link chip and the clock | 5.3 |
| 5.5 | Tests on both machines: frames both ways, the link going down and up, hostile lengths and rings | 5.4 |
| 5.6 | Measurements, and the board test | 5.5 |

No offloads. Another Ethernet controller would keep the small interface to the caller. It is not built.

**What it measured.** Instructions under QEMU, `cargo xtask image`, on 27 December 2026. They are no times.

| Work of the core for a frame, with long addresses | Compiled from Lean | Written in Rust |
|---|---|---|
| Take a buffer for a frame that comes in | 202 | 235 |
| From the interrupt until that frame is handed over | 557 | 420 |
| Take a frame to send | 239 | 281 |
| From the interrupt until it is over | 703 | 487 |

| The whole driver, for a frame that comes in | Instructions | The bare accesses, with their addresses checked |
|---|---|---|
| One at a time | 2,007 | 189 |
| Four at once | 1,539 for each | 130 for each |

The test fails if the core takes more than half as many again as the Rust version.

| Size | |
|---|---|
| Machine code of the cores | 8,260 bytes with their constants |
| The cores in Lean | 687 lines |
| What they have to do, in Lean: the specifications and the hardware | 954 lines |
| Proofs: that the specifications keep the promises, and that the cores are the specifications | 3,073 and 2,272 lines |
| The driver in Rust, with its registers and board part | 569 lines |

**What this says.**

- **The core is about as good as Rust,** and has no loop at all. Most of a frame's 1,500 to 2,000 instructions are not the core's:
  they go into reading the list and into carrying it out. If the load on the board is too high, that is the place to look at.
- **What the driver may be told was too narrow.** The model from step 1 did not know that these controllers read descriptors
  ahead, past the end of a ring, and that one register holds the upper half of all addresses of rings. Linux shows both.
  The model, the configuration and the promises say so now.
- **Reviewing the time of a request found a gap.** A frame that was handed over after a long pause could be out of time at
  once. No promise was broken. `submit` now looks at the clock first, and the fault is one that the gates plant.
- **About 8 lines of proof** stand for each line of the cores, as before.

## Step 6: USB in a DWC3

The emulated Raspberry Pi 5 got its chip RP1 on 26 December 2026. On it the USB driver heard nothing, for two reasons.

- **A fault of the driver.** It wrote the two halves of the address of its table of event segments with the low one first. The
  xHCI in a DWC3 reads the table as soon as the low half is written, with the high half from before. Linux writes the high
  half first for each DWC3, and the emulated machine does as the chip does.
- **The numbers of the ports.** In the emulated RP1 the port for USB 3 comes first, and the board part says last. Which is so on
  a real one is not known.

**The first was also a gap in what was proved.** The model of the controller said that it uses the table only when it runs, and
then with both halves. A DWC3 could read, and later write, at an address that was never handed over. On a Raspberry Pi 5 no
memory lies at such an address, as far as is known. On other boards there may be some.

| Row | Work | Needs |
|---|---|---|
| 6.1 | The model of the controller: the table can be read at each write of its address or its size, unless it has no segment | |
| 6.2 | An order of the writes that is right for a DWC3 and for every other xHCI, with proof | 6.1 |
| 6.3 | A hostile controller that reads the table early, and a planted fault | 6.2 |
| 6.4 | The test on both of RP1's controllers, with the numbers of the ports as the controller says them | 6.2 |

**The order.** Both halves of the address are written while the table has no segment, high half first. Then it gets its one
segment, and both halves are written once more. At each of these writes a controller finds either no segment or the right
address. QEMU's `virt` reads the table with the high half, a DWC3 with the low one, and both work.

## Step 7: SD cards at 1.8 volts

| Row | Work | Needs |
|---|---|---|
| 7.1 | A card in QEMU that takes 1.8 volts, and a slot that is switched: `rpi5_machine` | |
| 7.2 | The promises about the slot, two more commands, and the third register that the judge reads | |
| 7.3 | The driver as a specification: the cut, the change of the signals, the speeds, the tuning, and the way back after three failures, with proof | 7.2 |
| 7.4 | Its core and proof | 7.3 |
| 7.5 | `Slot` and `Driver::supply` in `odo-drive-sd` | 7.4 |
| 7.6 | Tests: both machines at SDR104, a card pulled out there, a slot that does not switch, hostile cards and controllers | 7.1, 7.5 |
| 7.7 | The board test, with a round at 1.8 volts | 7.6 |
| 7.8 | Not built: tuning again while the card runs (decision D55). Only if the board test shows that it is needed | |
| 7.9 | Not built: DDR50, and more current for the card (decision D53). Only if Odo asks for it | |

**What was seen.** On both machines the card starts at 3.3 volts, and in the next round at 1.8 volts in SDR104. It reads and writes
there, is taken out and put back, and after requests that fail it goes back to 3.3 volts.

**What only a real board can show:** that the pins switch the slot, that the times suffice, that tuning finds the right moment,
that the wires carry 200 MHz, and how much faster it is.

**What it measured.** Instructions under QEMU, `cargo xtask image`, on 27 December 2026. They are no times. A request takes what it
took before, within 3 in 100: the modes matter only when a card starts.

| Size of the SD card driver now | |
|---|---|
| Machine code of the core | 9,824 bytes, and 224 bytes of constants |
| The core in Lean | 805 lines |
| What it has to do, in Lean: the specification and the hardware | 1,495 lines |
| Proofs: that the specification keeps the promises, and that the core is the specification | 2,357 and 3,598 lines |
| The driver in Rust, with its registers and board parts | 599 lines |

**What this says.** The proof that no address leaves the lent memory did not change: the new steps move no block by themselves.
The proof found one slip in the code, which waited for the wrong sign after the block for tuning.

## Step 8: gaps in the shared statements

Odo found three things that the shared statements left open. The SD card and Ethernet drivers kept to them without a promise.

| Row | Work | Needs |
|---|---|---|
| 8.1 | What a controller may be using right now, and when it has left (`Hardware.At`, `Leaves`, `Uses`); which registers are known (`Known`); a context at zero | |
| 8.2 | The promises `stores_free` and `writes_known` | 8.1 |
| 8.3 | Proof for the SD card and for Ethernet. Neither driver changed | 8.2 |
| 8.4 | Proof for USB, with three corrections of its driver (decisions D59 to D61) | 8.2 |
| 8.5 | Checks of the definitions, and a planted fault | 8.2 |

**What this says.** No whole address that a driver wrote lay outside of its memory. The main theorem holds as before, and now also
for a context at zero. The proof found two places in the USB driver that could write to memory of its own that the controller might still use. A
review found that the driver, the model and the test had the codes 24 and 25 mixed up. A proof cannot show that: it says what follows from the model.

## Step 9: the models against outside sources

| Row | Work | Needs |
|---|---|---|
| 9.1 | Every number and every order in `Hardware/`, the drivers, the board parts and the hostile tests, compared with Linux and QEMU: [`docs/SOURCES.md`](../docs/SOURCES.md) | |
| 9.2 | The multiple of 128 MiB in the model of the SD card's controller, in the driver, its core and the tests (decision D62) | 9.1 |

## Step 10: chips that do otherwise than they say

| Row | Work | Needs |
|---|---|---|
| 10.1 | In the models: how far a chip reaches, whether it keeps old addresses, and reading ahead (decisions D65 to D67) | |
| 10.2 | The settings in the configurations of the SD card and USB drivers. Their judges, the cores and all promises are for the chip that is there, with proof | 10.1 |
| 10.3 | The chips as data in Rust: `Chip` and `reach` | 10.2 |
| 10.4 | Stand-ins that lose upper halves, keep old ones and read ahead; planted faults; the counts before and after | 10.3 |

**What it costs.** Instructions under QEMU, `cargo xtask image`, on 27 December 2026. They are no times.

| | Before | After |
|---|---|---|
| Judge an SD card's controller, once at the start, with its accesses | 4,717 | 4,722 |
| Judge a USB controller, once at the start, with its accesses | 7,545 | 7,558 |
| Read 4 KiB from an SD card, by the whole driver | 1,845 | 1,845 |
| A key that goes down or up | 13,188 | 13,188 |
| A call of the USB driver when nothing has happened | 2,568 | 2,568 |

**What the stand-ins show.** With the right setting nothing goes wrong. When the driver takes such a chip for a standard one and has long
addresses, the stand-in finds itself in other memory, for each of the four kinds. No such chip was tested.

## Step 17: NVMe disks

The maintainer chose this on 28 December 2026. It reads, writes and flushes, and says how large the disk is. That is what the SD card
driver does, too.

| Row | Work | Needs |
|---|---|---|
| 17.1 | What the controller follows: `lean/OdoDrive/Hardware/Nvme/`. The promises: `Nvme.Disk.Promise` | |
| 17.2 | The core that judges the controller | 17.1 |
| 17.3 | The driver as a specification: the start, the lists of pages, the requests and the way back after a failure, with proof | 17.1 |
| 17.4 | Its core and proof | 17.3 |
| 17.5 | `odo-drive-nvme` | 17.4 |
| 17.6 | Tests on both machines, hostile controllers, planted faults | 17.5 |
| 17.7 | Measurements, and the board test | 17.6 |
| 17.8 | Not built: more queues, more than one namespace, discarding blocks, a normal shutdown. Only if Odo asks for it | |

**What it measured.** Instructions under QEMU, `cargo xtask image`, on 28 December 2026. They are no times.

| Work of the core for a request, in a queue of 16 | Compiled from Lean | Written in Rust |
|---|---|---|
| Take a read of 4 KiB | 442 | 802 |
| Take a read of 1 MiB, in one buffer | 452 | 812 |
| From the interrupt to the end of a read | 423 | 372 |
| Take a write of 4 KiB | 454 | 802 |
| From the interrupt to the end of a write | 420 | 304 |

In a queue of 64 it takes 970 to 982 instructions to take one, and as many as before until it is over: each new buffer is compared with those that are out.
The test fails if the core takes more than half as many again as the Rust version.

| The whole driver, for a read of 4 KiB | Instructions | The bare accesses, with their addresses checked |
|---|---|---|
| One at a time | 3,846 | 448 |
| Four at once | 2,848 for each | 351 for each |

| Size | |
|---|---|
| Machine code of the cores | 7,112 bytes |
| The cores in Lean | 551 lines |
| What they have to do, in Lean: the specifications and the hardware | 931 lines |
| Proofs: that the specifications keep the promises, and that the cores are the specifications | 3,232 and 1,945 lines |
| The driver in Rust | 548 lines |

**What this says.**

- **A large request costs as much as a small one.** The lists of pages are written once, when the driver starts, and a request only
  points into them (decision D72).
- **Most of the whole driver's instructions are not the core's,** as with Ethernet: they go into the lists of actions. A command has 16
  words, and each goes through the list.
- **The second machine found a fault.** The driver told the controller at each start that it had read no answers yet. The
  standard has a controller count a doorbell with an old value as an error, and QEMU 8.2.2 then loses count of its interrupts and never lowers the
  line. The newer QEMU of the Raspberry Pi did not mind. No promise was broken. The hostile controllers now refuse it too (decision D77).
- **Planting faults found a gap in the tests.** Nothing noticed when the time of a request began too early. A test of its own does now.
- **About 9 lines of proof** stand for each line of the cores.

## Steps 18 to 20: disks that are not trusted

An NVMe disk is its own controller, so no driver can stop a hostile one. The maintainer asked on 28 December 2026 for all the ways to lessen that:

| Way | Where |
|---|---|
| The bridge above the disk leads to the driver's memory only | step 18 |
| The disk is cut off before its driver starts, when it is done, and when it failed | step 18, duty C16 |
| An SMMU, where a board has one | step 19 |
| A disk on USB: the controller that reaches the memory is the board's, and what the disk says is data | step 20 |
| Encryption and authentication, by the guest that owns the data | Odo's guests: [`HANDOVER.md`](../docs/HANDOVER.md), "New in 0.1.17" |

| Row | Work | Needs |
|---|---|---|
| 18.1 | What the windows of the bridge do: `lean/OdoDrive/Hardware/Bridge/`. The promise: `Bridge.Promise` | |
| 18.2 | Which windows, as a specification, with proof | 18.1 |
| 18.3 | Its core and proof | 18.2 |
| 18.4 | `odo-drive-bridge` | 18.3 |
| 18.5 | Tests: a stand-in for the bridge, the emulated Raspberry Pi 5 with a disk that is sent outside, planted faults | 18.4 |
| 19.1 | Who has the SMMU: the kernel, or a driver with its registers. The maintainer decided for a small program of its own for now (decision D84) | |
| 19.2 | What an SMMUv3 follows, and the promise that a device reaches its own memory only: with the general theorem, the tables are memory of the driver's as well | 19.1 |
| 19.3 | The tables, the core, the crate `odo-drive-smmu`, and the tests on `virt` and `sbsa-ref` with a disk behind their SMMUs, a hostile stand-in, planted faults | 19.2 |
| 19.4 | Not built: a queue for events, so that a refused request is reported (decision D89), more than 16 devices or 43 bits, and a program for a real board. Only if Odo asks for it | |
| 20.1 | Transfers in bulk in the xHCI driver, with buffers of the caller's | |
| 20.2 | The protocol of USB disks (bulk only, with the commands of SCSI) as a core that reads hostile bytes: size, reads, writes, flushes | 20.1 |
| 20.3 | The crate, and the tests with `usb-storage` on two machines. They run on four controllers now | 20.2 |
| 20.4 | Not built, and only if Odo asks for it: the transfer for the answer handed over with the data (decision D95), clearing a stall without a new start (D97), further units of a device, USB Attached SCSI, hubs of USB 3 (D98) | |
| 20.5 | Not built: a program that tests a disk on a real Raspberry Pi 5 | |

**What step 18 measured.** Instructions under QEMU, `cargo xtask image`, on 28 December 2026. They are no times.

| Work of the core | Compiled from Lean | Written in Rust |
|---|---|---|
| Shut all windows | 681 | 816 |
| Open them for 32 KiB and 1.5 MiB | 942 | 1,067 |

This happens when a disk is started or cut off. **A request costs nothing more,** because the bridge does the rest. The specification and the hardware have 153 lines of Lean,
the core 109, and the proofs 856.

**What step 19 measured.** Instructions under QEMU, `cargo xtask image`, on 28 December 2026. They are no times.

| Work of the core, with places for 1 device, and for 16 of which 15 are taken | Compiled from Lean | Written in Rust |
|---|---|---|
| Take memory for a device | 195 and 1,095 | 179 and 993 |
| Write its tables, in 577 calls | 226,151 | 228,891 |
| Cut it off | 185 and 380 | 255 and 585 |

This happens when a device gets its memory or loses it. A request of a disk costs the processor nothing more. The SMMU looks up addresses for each, and only a real board can say what time that takes. The test fails if the core
takes more than half as many again as the Rust version.

| Size | |
|---|---|
| Machine code of the cores | 7,329 bytes with their constants |
| The cores in Lean | 597 lines |
| What they have to do, in Lean: the specifications and the hardware | 983 lines |
| Proofs: that the specifications keep the promises, and that the cores are the specifications | 3,515 and 1,962 lines |
| The driver in Rust | 554 lines |

**What this says.**

- **The general theorem carried over.** An SMMU follows addresses like any controller, and what its devices reach is one more thing that it touches. So the tables and the devices are confined by the same statement as a disk.
- **What an SMMU keeps is the hard part.** Most of the proof is about words that it may have read before and still use. This is why an entry becomes valid in two steps.
- **The second machine found a fault again,** this time QEMU's (decision D88).
- **Only the standard showed two faults in the model** (decision D91). The proofs held, because the model was wrong with the driver.

**What step 20 measured.** Instructions under QEMU, `cargo xtask image`, on 28 December 2026. They are no times. The accesses to the device are counted, and their own instructions are not. No Rust version of these cores was written.

| Work of the whole USB driver | Instructions | Accesses to registers, shared memory and caches |
|---|---|---|
| Read 4 KiB from a disk, in 3 calls | 23,830 | 89 |
| Write them, in 3 calls | 24,028 | 90 |
| A flush, in 2 calls | 17,057 | 65 |
| Start of the controller, a keyboard and a disk, until the disk is ready | 3,151,406 | 23,402 |
| A key goes down or up. It was 13,188 in step 4 | 13,731 | 26 |

The test fails if a read or a write takes more than 30,000. An NVMe disk takes 3,827 for 4 KiB, so for many small requests that is the faster way for the processor. How long a USB disk needs itself, only a real one can say.

| Size | |
|---|---|
| Machine code of the cores for USB, now | 26,096 bytes with their constants |
| New in Lean: the cores | 408 lines |
| New in Lean: what they have to do, with the hardware and the promises | 955 lines |
| New in Lean: proofs that the specifications keep the promises, and that the cores are the specifications | 3,280 and 611 lines |
| New in Rust: the driver | 385 lines |

**What this says.**

- **The main theorem carried over.** A disk's core gives orders without addresses, like the one for keyboards. Only what an order may ask for has grown.
- **Reading the standard paid off a second time.** It showed that slots were given back too early (decision D92), which the comparison with Linux and QEMU and all tests had not shown.
- **More than a third of the proofs is about that one rule,** that nothing is at work when a slot is given back. The code for it is short, but the proof has to follow every endpoint through every step.
- **A request takes three calls of the driver,** one for each transfer. Row 20.4 has what would lessen that.

## Step 21: a serial port and random numbers

Two small devices that Odo needs, for its console (its row VM16.1) and for keys (VM16.4). Neither reaches memory by itself.

| Row | Work | Needs |
|---|---|---|
| 21.1 | What both kinds of chips say and do: `lean/OdoDrive/Hardware/Pl011/` and `Rng200/`. Section 10 of the promises, for drivers of devices that reach no memory | |
| 21.2 | The driver of a serial port, its judge, their cores and proofs | 21.1 |
| 21.3 | The driver of a random number generator, its core and proofs | 21.1 |
| 21.4 | `odo-drive-serial` and `odo-drive-random`, with vectors, hostile stand-ins, two machines each, planted faults | 21.2, 21.3 |
| 21.5 | Not built, and only if Odo asks for it: control of the flow by RTS and CTS, other shapes of a character than 8 bits without parity, the small serial port of the Raspberry Pi 4 and older, a program that tests both on a real board | |

**What step 21 measured.** Instructions under QEMU, `cargo xtask image`, on 28 December 2026. They are no times, and only those of the cores are counted.

| Work of the core, in one call of the driver | Compiled from Lean | Written in Rust |
|---|---|---|
| Serial port: nothing to do | 180 | 153 |
| 32 bytes sent | 347 | 413 |
| 16 characters heard | 2,740 | 2,341 |
| 16 random words | 1,878 | 1,585 |

The test fails if a core takes more than half as many again as the Rust version. What the registers cost is more: 32 bytes take 33 writes and a read, and each character that comes takes two reads. Only a real board can say how long they take.

| Size | |
|---|---|
| Machine code of the cores | 15,602 bytes for the serial port and 7,477 for random numbers, with their constants |
| The cores in Lean | 374 lines |
| What they have to do, in Lean: the specifications, the hardware and the promises | 969 lines |
| Proofs: that the specifications keep the promises, and that the cores are the specifications | 1,797 and 1,618 lines |
| The drivers in Rust | 499 lines |

**What this says.**

- **Without memory a driver is small, but its promises are not.** Here they are about what the caller gets: that no byte is lost on the way out, that each character is told once, that a random word is never given twice.
- **An interrupt that does not come is the main risk of a serial port.** The one for "there is room" comes only if the queue was fuller than its level before. So the driver also names a time, and the test calls it only for a reason.

## Step 22: the model of the SMMU, shared with seLe4n

seLe4n will drive an SMMU for its guests' devices (its rows VZ8.1 and VZ8.2), and needs the same model. The maintainer chose a package of its own (decision D105).

| Row | Work | Needs |
|---|---|---|
| 22.1 | `dma-isolation`: the model of the bus and of the SMMU, in a package for any hardware that limits a device's DMA, checked against IHI 0070 H.a with a second reader, and made stricter | |
| 22.2 | odo-drive takes the package, pinned. `Hardware/Bus` and `Hardware/Smmu` pass its names on, the proofs of the SMMU's driver hold again, the audit and the dependency gate allow exactly the package | 22.1 |

## Machines for the tests

Each driver has at least two. All exist, so nothing has to be left out of the brief.

| Driver | First machine | Second machine | Seen |
|---|---|---|---|
| SD card | `raspi5b` of `swva-technologies/rpi5_machine` | `xlnx-versal-virt` of the same QEMU, SDHCI version 3 with ADMA2 and long addresses | both, with this driver. Also on `raspi4b`, a Raspberry Pi 4 whose controller takes only words of 32 bits, has short addresses and no SDR104, and loses writes that come too soon |
| USB | `virt` with `qemu-xhci` on PCI | `xlnx-versal-virt`, an xHCI inside a DWC3 as in RP1 | both, with this driver. Also on `raspi5b`, with each of the two controllers in its chip RP1 |
| Ethernet | `xlnx-versal-virt`, GEM with two queues and long addresses | `xlnx-zcu102`, another revision of it, on Cortex-A53 | both, with this driver. Also on `raspi5b`, in its chip RP1 |
| NVMe | `virt` with `nvme` on PCI, blocks of 512 bytes and requests of up to 1 MiB | `raspi5b` with `nvme` in its PCI Express connector, blocks of 4,096 bytes and requests of up to 512 KiB | both, with this driver, by the QEMU of `rpi5_machine`. That of Ubuntu 24.04, 8.2.2, crashes at times when a disk is stopped at work |
| USB disks | `virt` with `qemu-xhci` and `usb-storage`, blocks of 512 bytes | `xlnx-versal-virt`, blocks of 4,096 bytes | both, with this driver. Also on `raspi5b`, with each of the two controllers in its chip RP1. The second disk ends beyond 2 TiB |
| SMMU | `virt` with `iommu=smmuv3` and `nvme` behind it, the main memory at 1 GiB | `sbsa-ref` with `nvme`, the main memory at 1 TiB, so the first table is four pages | both, with this driver and that of the disk, by the QEMU of `rpi5_machine` with one line corrected |
| Serial port | `virt`, revision r1p4 with queues of 16 | `raspi5b`, its debug port. The caller says that it is an r1p5 with queues of 32, as the device tree does | both, with this driver. A program at the other end of the line sends everything back |
| Random numbers | `raspi4b` | `raspi5b` | both, with this driver. Their models of the chip have nothing in common |

Cards on `virt` with `sdhci-pci` add a controller that has short addresses only.

**How far the two really differ.** Each pair shares one device model in QEMU. So two machines show that no
board got into the driver. They do not show that it works on other silicon. The other differences found:

| Model | Differs from hardware in |
|---|---|
| all | the caches always agree with the devices, so a missing cache operation or barrier does not show. A test counts them instead |
| all | a device answers at once, so races are rare. The hostile devices bring them |
| SDHCI | a card at 1.8 volts and a slot that switches are in `rpi5_machine` only. The signals have no timing, so tuning always succeeds and any speed works. The clock does nothing, a transfer is over at once, and the Raspberry Pi's own registers only keep what was written |
| xHCI in Versal | only 2 device slots. So there is one hub there, and the mouse takes the keyboard's place. On `virt` there are two hubs in a row |
| DWC3 | its own registers mostly just hold what was written |
| GEM | the link chip is simple, and there is no delay between a clock change and its effect |
| NVMe | both machines have the same model of a disk. What differs is the way to it: the bridge, the addresses, the interrupt and the settings of the disk. It answers in order more often than a real disk, and its reset takes no time |
| `usb-storage` | it stops an endpoint only for a driver that breaks the rules, answers in good order and at once, and has one unit. The stand-in for a disk does what it leaves out |
| PL011 | it sends at once, so its queue for sending is never full, and it interrupts for every character that comes. Its queues have 16 places whatever its revision. The stand-in has a line with a speed, and levels |
| RNG200 | the numbers are the host's, and no test of the chip ever fails. On `raspi4b` the chip stops after 32 KiB, and the driver starts it anew |
| RP1 in `raspi5b` | Its GEM and its DWC3 are QEMU's own models with the board's numbers. What the GEM says of its configuration is a guess there. The link chip answers without its reset and its clock, and nothing is known of the pins |

**Hostile devices** come from a generator with a fixed seed, in the test program. It stands in for registers
and shared memory and answers with any value at any time: descriptors that lie about their length,
completions of nothing, twice or too late, words that change between two reads, silence, and a device that
goes away at each step. After every action the test checks the memory that the controller could touch.

## Measurements

Instructions under QEMU for each call of a core and each request, beside a direct Rust version. Counts are
never called a time. Time, speed and processor load come only from the board, by its test procedure.

After the SD card, the maintainer gets: these counts, the size of the code, the number of lines of proof,
what was harder than planned, and a recommendation for USB.

## Handing back to Odo

At the end of steps 3, 4 and 5, `docs/HANDOVER.md` lists:

- one commit to pin;
- the crates and the Lean libraries, by name;
- the exact names of the theorems to import. Odo's rows VM16.5 and VM17.4 expect
  `transferAddresses_in_driverRegion`, so each driver gives its main theorem that name in its own namespace;
- what the caller must do, from `docs/CALLER.md`;
- the controllers and boards that work, and how each was tested;
- the measurements;
- everything that is trusted or not proved, with every piece of Rust that touches registers or shared memory.

What Odo has to bring: memory for devices with its bus addresses, uncached or with cache operations
(its need X18, see `docs/CALLER.md`), interrupts, and time. Odo's rows on the desktop and the needs X18 to X20 were read
in Odo's pull request #43, at commit `4531bc9`. They were not yet on its `main`.

## Open questions

| Question | Closes in |
|---|---|
| How long a request takes, and whether the four drivers work on a real Raspberry Pi 5 | `docs/BOARD_TEST.md` |
| Whether an SD card runs at 1.8 volts, how fast it is, and whether the controller has to be tuned again as it warms up | `docs/BOARD_TEST.md` |
| Whether each of RP1's USB controllers has its two ports for USB 2 before the one for USB 3. In the emulated one they come after it. The controller says it itself, and the test reads it there | `docs/BOARD_TEST.md` |
| Whether a GEM can still write a frame after it says that receiving is off | `docs/BOARD_TEST.md`. RP1's data sheet does not say it |
| How many queues RP1's GEM has, and how far it reads ahead | `docs/BOARD_TEST.md` |
| Whether the real bridge of a Raspberry Pi 5 keeps a disk out of memory that no window leads to, and how it answers the disk | `docs/BOARD_TEST.md` |
| Whether a real SMMU keeps a disk to its memory. No board with one is at hand | a board with an SMMU of version 3 |
| Whether real USB sticks and disks work, and how much time the three transfers of a request cost | row 20.5 |
| Whether the serial port and the random number generator of a real board work, and how fast that generator is | row 21.5 |
| Whether a real NVMe disk works, and whether it writes late after it says that it stands still | `docs/BOARD_TEST.md` |
