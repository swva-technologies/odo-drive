<!-- SPDX-License-Identifier: MIT -->
# For Odo

What Odo needs to use these drivers. There are six: SD cards, USB keyboards, mice and disks, Ethernet,
NVMe disks, serial ports, and random numbers. Two more crates keep a disk to its own memory: one on a Raspberry Pi 5, one on a board with an SMMU.

## What to pin

The commit on `main` that merges version 0.1.22. Lean 4.37.1, Rust 1.94.1. One Lean package, `dma-isolation`, pinned (decision D105); no other dependency. It holds the drivers for SD
cards, USB, Ethernet, NVMe, serial ports and random numbers.

| | |
|---|---|
| Crates | `odo-drive-core`, `odo-drive-sd`, `odo-drive-usb`, `odo-drive-net`, `odo-drive-nvme`, `odo-drive-bridge`, `odo-drive-smmu`, `odo-drive-serial`, `odo-drive-random` |
| Lean library | `OdoDrive`. It imports only Lean core, `Std` and the package `DmaIsolation` at the commit in `lakefile.toml` |

## Theorems to import: SD card

All in the module `OdoDrive.Sdhci.Driver.Theorems.Promises`, unless another is named.

| Theorem | Says |
|---|---|
| `OdoDrive.Sdhci.transferAddresses_in_driverRegion` | **every address and length that the controller follows lies in the memory that the driver was given,** on every input |
| `OdoDrive.Sdhci.driver_keeps` | all of `Driver.Promise`: each completion ends one request once, no buffer goes back while the device may write to it, every request ends in time. **Nothing is written where the controller may be at work** (`stores_free`), and only registers are written whose part in this is known (`writes_known`) |
| `OdoDrive.Sdhci.card_keeps` | all of `Sdhci.Card.Promise`: a request outside the card is refused, the command and the place on the card are those that were asked for, the size is what the card says. While a request is open, the driver asks to be called no later than at the end of its limit. The signals of a slot go back to 3.3 volts only after a cut of its power, and a caller that looks after each call sees every cut |
| `OdoDrive.Sdhci.failed_write_doubted`, `doubt_stays` and `doubtful_flush_fails` | the next flush after a failed write fails too (decision D28) |
| `OdoDrive.Sdhci.questions_end` | a call reads at most 23 registers in a row after the first |
| `OdoDrive.Sdhci.judge_keeps`, in `OdoDrive.Sdhci.Judge.Theorems` | only a controller and memory that the driver can serve are accepted |
| `OdoDrive.Core.Sdhci.stepper_keeps`, `counter_keeps` and `supplier_keeps`, in `OdoDrive.Sdhci.Driver.Refinement.Calls` | the linked code answers what the specification says, on any content of its memory, with bounded work |
| `OdoDrive.Core.Sdhci.judging_keeps`, in `OdoDrive.Sdhci.Judge.Refinement` | so does the judge |
| `OdoDrive.Core.Sdhci.call_is_steps`, in `OdoDrive.Sdhci.Driver.Refinement.Calls` | a call of the linked code is one or two steps of the driver that the promises are about |

## Theorems to import: USB

| Theorem | In the module | Says |
|---|---|---|
| `OdoDrive.Xhci.transferAddresses_in_driverRegion` | `OdoDrive.Xhci.Driver.Theorems.Kept` | **every address and length that the controller follows lies in the memory that the driver was given,** on every input |
| `OdoDrive.Xhci.driver_keeps` | the same | all of `Driver.Promise`, as for the SD card |
| `OdoDrive.Xhci.host_keeps` | the same | while work with a limit is open, the driver asks to be called no later than at its end. A device's slot is given back only when none of its endpoints is at work |
| `OdoDrive.Xhci.judge_keeps` | `OdoDrive.Xhci.Judge.Theorems` | only a controller and memory that the driver can serve are accepted |
| `OdoDrive.Usb.Devices.machine_keeps` | `OdoDrive.Usb.Devices.Theorems.Promise` | all of `Usb.Machine.Promise`: numbers are never used again, a device costs only itself and what is plugged into it, what a device held goes up when it goes, each port has a fixed share, and one that does not get ready is given up in time |
| `OdoDrive.Usb.report_keeps` | `OdoDrive.Usb.Report.Theorems` | a report of any bytes gives a fixed number of acts at most, and only what changed |
| `OdoDrive.Usb.configuration_keeps` | `OdoDrive.Usb.Configuration.Theorems` | the reader of descriptors answers any bytes |
| `OdoDrive.Usb.Disk.store_keeps` | `OdoDrive.Usb.Disk.Theorems` | all of `Usb.Store.Promise`, for one disk: **what is written is what the caller waits for,** and no command is sent but eight kinds. Done means that the disk said so and that all data moved. A request ends once, with no transfer open. What is taken lies on the disk, by the size that it said itself. A command that takes too long ends the use of the disk |
| `OdoDrive.Core.Xhci.stepper_keeps`, `judger_keeps`, `OdoDrive.Core.Usb.devices_keeps` and `OdoDrive.Core.Usb.Disk.disk_keeps` | `OdoDrive.Xhci.Driver.Refinement.Keeps`, `OdoDrive.Xhci.Judge.Refinement`, `OdoDrive.Usb.Devices.Refinement`, `OdoDrive.Usb.Disk.Refinement` | the linked code answers what the specifications say, on any content of its memory, with bounded work |

## Theorems to import: Ethernet

| Theorem | In the module | Says |
|---|---|---|
| `OdoDrive.Gem.transferAddresses_in_driverRegion` | `OdoDrive.Gem.Driver.Theorems.Kept` | **every address and length that the controller follows lies in the memory that the driver was given,** on every input |
| `OdoDrive.Gem.driver_keeps` | the same | all of `Driver.Promise`, as for the SD card. Waiting for a frame has no limit, sending one has |
| `OdoDrive.Gem.port_keeps` | the same | all of `Gem.Port.Promise`: only buffers and frames of the right size are taken, each length that is reported is the one of an accepted frame, and while a frame is sent the driver asks to be called no later than at the end of its time |
| `OdoDrive.Gem.questions_end` | `OdoDrive.Gem.Driver.Theorems.Ends` | a call asks the controller at most 1,047 questions |
| `OdoDrive.Gem.units_whole`, with `judge_lined` in `OdoDrive.Gem.Judge.Theorems` | `OdoDrive.Gem.Driver.Theorems.Kept` | what is cleaned before a frame is sent has whole lines of the cache, holds the frame and stays in its share |
| `OdoDrive.Ethernet.accept_keeps` | `OdoDrive.Ethernet.Frame.Theorems` | a frame counts only if it is whole, has a header and is no longer than its buffer |
| `OdoDrive.Gem.judge_keeps` | `OdoDrive.Gem.Judge.Theorems` | only a controller and memory that the driver can serve are accepted |
| `OdoDrive.Core.Gem.stepper_keeps`, `judger_keeps` | `OdoDrive.Gem.Driver.Refinement.Keeps`, `OdoDrive.Gem.Judge.Refinement` | the linked code answers what the specifications say, on any content of its memory, with bounded work |

## Theorems to import: NVMe

| Theorem | In the module | Says |
|---|---|---|
| `OdoDrive.Nvme.transferAddresses_in_driverRegion` | `OdoDrive.Nvme.Driver.Theorems.Kept` | **every address and length that the controller follows lies in the memory that the driver was given,** on every input |
| `OdoDrive.Nvme.driver_keeps` | the same | all of `Driver.Promise`, as for the SD card |
| `OdoDrive.Nvme.disk_keeps` | the same | all of `Nvme.Disk.Promise`: a request outside the disk or with a buffer of another size is refused, none is taken before the disk said that its blocks have the stated size, every command that the controller has is that of a request whose buffer is not back and asks for the same blocks, and while a request is open the driver asks to be called no later than at the end of its limit |
| `OdoDrive.Nvme.questions_end` | `OdoDrive.Nvme.Driver.Theorems.Ends` | a call asks the controller at most 76 questions |
| `OdoDrive.Nvme.judge_keeps` | `OdoDrive.Nvme.Judge.Theorems` | only a controller and memory that the driver can serve are accepted |
| `OdoDrive.Core.Nvme.stepper_keeps`, `judger_keeps` | `OdoDrive.Nvme.Driver.Refinement.Keeps`, `OdoDrive.Nvme.Judge.Refinement` | the linked code answers what the specifications say, on any content of its memory, with bounded work |

## Theorems to import: the windows of a bridge

| Theorem | In the module | Says |
|---|---|---|
| `OdoDrive.Bridge.plan_keeps` | `OdoDrive.Bridge.Windows.Theorems` | all of `Bridge.Promise`: **a device behind the bridge reaches the memory of its driver and nothing else,** at every moment after the first ten writes and whatever the registers held before. With no memory, or with a range that is refused, it reaches nothing |
| `OdoDrive.Core.Bridge.planner_keeps` | `OdoDrive.Bridge.Windows.Refinement` | the linked code answers what the specification says, on any content of its memory, with bounded work |

## Theorems to import: an SMMU

| Theorem | In the module | Says |
|---|---|---|
| `OdoDrive.Smmu.guard_keeps` | `OdoDrive.Smmu.Driver.Theorems.Kept` | all of `Smmu.Guard.Promise`: **each device behind the SMMU reaches the memory that was lent to it and nothing else,** at every moment. When the driver says that a device has its memory, it reaches all of it. Once it was cut off, it reaches nothing |
| `OdoDrive.Smmu.transferAddresses_in_driverRegion` | the same | every address that the SMMU follows, and every one that a device behind it reaches, lies in the memory that the driver was given |
| `OdoDrive.Smmu.driver_keeps` | the same | all of `Driver.Promise`, as for the SD card. Lending has no limit, cutting off has |
| `OdoDrive.Smmu.close_keeps` | `OdoDrive.Smmu.Closing.Theorems` | an SMMU that firmware used is shut without a moment in which its devices are free |
| `OdoDrive.Smmu.judge_keeps` | `OdoDrive.Smmu.Judge.Theorems` | only an SMMU and memory that the driver can serve are accepted |
| `OdoDrive.Core.Smmu.stepper_keeps`, `viewer_keeps`, `judger_keeps` and `Closing.closer_keeps` | `OdoDrive.Smmu.Driver.Refinement.Keeps`, `OdoDrive.Smmu.Judge.Refinement`, `OdoDrive.Smmu.Closing.Refinement` | the linked code answers what the specifications say, on any content of its memory, with bounded work |

## Theorems to import: a serial port and random numbers

| Theorem | In the module | Says |
|---|---|---|
| `OdoDrive.Pl011.driver_keeps` | `OdoDrive.Pl011.Driver.Theorems` | all of `Plain.Promise`: **the port is given no address,** one thing is asked for at a time, and a call ends after 130 reads of registers at most, whatever the port says |
| `OdoDrive.Pl011.line_keeps` | the same | all of `Pl011.Line.Promise`: **no byte is written to a full queue, the bytes that count as sent are those that were sent, and each character that was taken is told once, as it came.** No interrupt is lost, a character that waits is noticed, and the port gets ready whatever it says |
| `OdoDrive.Pl011.judge_keeps` | `OdoDrive.Pl011.Judge.Theorems` | only a PL011 of Arm's is accepted, and its speed is the nearest that it has |
| `OdoDrive.Rng200.driver_keeps` | `OdoDrive.Rng200.Driver.Theorems` | all of `Plain.Promise`, with 20 reads at most |
| `OdoDrive.Rng200.source_keeps` | the same | all of `Rng200.Source.Promise`: **each word is given out once, and only after the chip said that its tests found nothing.** A chip that failed is not believed until it was started again, and the caller hears it |
| `OdoDrive.Core.Pl011.stepper_keeps`, `judger_keeps` and `OdoDrive.Core.Rng200.stepper_keeps` | the `Refinement` beside each | the linked code answers what the specifications say, on any content of its memory, with bounded work |

All of these use only `propext`, `Classical.choice` and `Quot.sound`. The list with their exact statements is
`lean/OdoDriveAudit/Kept.lean`, and the words they use are defined in `lean/OdoDrive/Promises/Spec.lean`.

## New in 0.1.22

**The model of the SMMU and of the bus is the package [`dma-isolation`](https://github.com/swva-technologies/arm-smmu-model)** (decision D105), which seLe4n uses too. `Hardware/Bus/Spec.lean` and
`Hardware/Smmu/Spec.lean` only pass its names on, so `OdoDrive.Smmu.*` and `OdoDrive.Bus.*` still work. The model is stricter and the driver keeps every promise against it. No linked code and no Rust interface changed.

What Odo has to do:

- **Pin the package's commit as well** when Lake fetches `OdoDrive`; it comes with it. Odo's dependency gate has to allow it.
- **Two SMMU promises say more:** `Config.Valid` now holds the chip's facts (no preset, a queue of four orders or more, enough streams), and `Config.Agrees` that the SMMU's registers say at least that. The judge already refused less.

## New in 0.1.21

**Drivers for serial ports of the kind PL011 and for the random number generator RNG200** (decisions D99 to D104): the crates `odo-drive-serial` and `odo-drive-random`, and section 10 of `Promises/Spec.lean` with `Hardware/Pl011/` and
`Hardware/Rng200/`. No earlier statement changed, nor did the linked code or the Rust interface of the other drivers.

What Odo has to do for the console:

- **Decide who has the port.** seLe4n prints on the debug port of the Raspberry Pi 5, at `0x107d001000`. Two owners spoil each other's work (duty C18). So the kernel gives it up once the console's program runs, or the
  console uses another port.
- **Call in time** after the interrupt, before 16 more characters came. At 115,200 bits a second that is 1.4 milliseconds.
- **Take a guest's text for hostile** before it goes to a real terminal.
- **On the Raspberry Pi 5:** interrupt 121 of the devices, a clock of 9,216,000 Hz, and the identity `0x00341011`.

And for random numbers:

- **Mix.** Hash what this chip gives together with at least one other source. Never use a word by itself.
- **One generator for each guest,** seeded from that mix, so that no guest learns from another's numbers or empties the chip.
- **On the Raspberry Pi 5** the chip is at `0x107d208000`, on the Raspberry Pi 4 at `0xfe104000`. Only one program gets it.

New to assume is A13 of the [threat model](THREAT_MODEL.md), about the length of a port's queues.

## New in 0.1.20

**The USB driver serves disks and sticks** (decisions D93 to D98), and **a fault of the USB driver is corrected** (decision D92). Use this version for USB, with disks or without.

**The fault.** When a device was unplugged or failed, the driver gave its slot in the controller back while a transfer could still wait there. The xHCI standard forbids that in section 4.6.4 and leaves open what a controller does then. All versions up to 0.1.19 did so.
No address outside of the lent memory was in such a transfer, and no test or machine showed any harm. But no theorem covered it, because the model had no such rule. Now each endpoint is stopped first, and
`Host.Promise.disables_idle` says so.

**A second, smaller one:** a device that was changed for another right after it had failed could be overlooked until it was plugged in again. That touched no promise.

**The Rust interface changed:**

| What | Now |
|---|---|
| `odo_drive_usb::Driver::new` | takes the places for disks after its `Memory`: `&mut []` for none, or an array of `Disk`, one for each disk at the same time |
| `Limits` | has the field `disk`: how long one command to a disk may take. 30 seconds unless the caller says otherwise |
| `Act` | has the new kind `Disk(DiskNews)`. A `match` needs one more case |
| `Driver::submit` with `Job` and `Submitted` | new: read, write and flush |
| `data_length_with_disks` | new: with disks the memory for buffers has 64 KiB for each device and one more, and begins at a multiple of 64 KiB |
| `Board::ports` | its ports may be those for USB 3, too. For the Raspberry Pi 5: `BOARD_WITH_DISKS` |

**`Promises/Spec.lean` and `Hardware/` changed,** and nothing is promised less:

| What | Now |
|---|---|
| `Xhci.Host.Promise` | has `disables_idle`. That work has a limit is not said of transfers in bulk: the driver of the disk has that limit |
| `Xhci.Config` | has the field `large`: there are buffers for disks. `Valid` asks for their memory |
| `Xhci.Endpoint` | has the fields `type` and `burst` |
| `Usb.Store.Promise` and `Hardware/Storage/` | new: what is said to a disk, and what the caller hears |

What Odo has to do for disks:

- **Give a guest a disk by its number,** and give that up at `NotReady`. A disk that comes back has another number, and may be another disk.
- **Copy** between the guest's memory and the disk's buffer, or let the guest's requests end there. The buffers have fixed places (decision D93).
- **Say `NotReady` and `Failed` to the guest as errors.** Never say that a write is safe before a `Flush` was `Done`.
- **Encrypt in the guest,** as for NVMe. A USB disk reaches no memory by itself, so it needs neither the windows nor an SMMU. That makes it the better choice for a disk that one does not trust.

New to assume is A12 of the [threat model](THREAT_MODEL.md), which is about the disk's contents only.

## New in 0.1.19

**The driver of an SMMU is corrected. Do not use that of 0.1.18** (decision D91). When the SMMU did not carry out its orders in time, that one gave the memory of all devices back as soon as the SMMU said that it was
off. By Arm's standard, requests that it took in before may still be on their way then. So a device could write to memory that somebody else had already. It could also tell the SMMU to stop before that had begun,
which the standard forbids. The proofs did not show either, because the model in `Hardware/Smmu/` was wrong in the same way. It is stricter now, and the driver keeps the same promises against it.

- **What changes for a caller:** after a failure the memory comes back later. No name in the interface changed.
- **After a failure, wait for the memory.** All requests fail at once when the SMMU does not answer, but the memory comes back later, or never. Until then it belongs to nobody else.
- **Shutting:** `odo_drive_smmu::shut` waits until the last change of firmware has taken effect, and then writes. It answers `false` meanwhile, as before.
- **One promise is stricter,** in section 9 of `Promises/Spec.lean`: `Closing.Promise` says that a register is left alone while a change to it has not taken effect. The others did not change.
- The other drivers did not change.

## New in 0.1.18

**A device behind an Arm SMMU of version 3 can be kept to its own memory** (decisions D84 to D90): the crate `odo-drive-smmu`, and section 9 of `Promises/Spec.lean` with
`Hardware/Smmu/`. No earlier statement changed, nor did the linked code of the other drivers. The Raspberry Pi 5 has no such SMMU for its PCI Express: use the windows there.

What Odo has to do for it:

- **A small program of its own** that has the SMMU's registers, the memory for its tables, and nothing else but the way in which it is asked. It knows which device has which stream.
- **The order,** duty C17 of [`CALLER.md`](CALLER.md): shut the SMMU, start its driver, lend, wait for `opened`, start the disk's driver. At the end the other way round.
- **Check the port above the device.** A PCI device names itself. If the port does not check that name, a hostile disk can use the memory of another device.
- **When seLe4n takes over the SMMU,** the same core and theorems serve there: they know nothing of who calls them.

This rests on assumption A11 of the [threat model](THREAT_MODEL.md).

## New in 0.1.17

**A disk on a Raspberry Pi 5 can be kept to its own memory** (decisions D80 to D83): the crate `odo-drive-bridge`, and the section `Bridge` in `Promises/Spec.lean` with
`Hardware/Bridge/`. No earlier statement changed, nor did the linked code of the drivers. `odo-drive-core` has one more type, `Alone`, for registers without shared memory.

What Odo has to do for it:

- **Shut the windows before the link comes up, open them for the driver's memory, and shut them at the end** (duty C16 of [`CALLER.md`](CALLER.md)). Whoever has the bridge's registers can
  undo this, so no guest gets them.
- **Line up the memory:** a range that begins at a multiple of its length, a power of two, takes one of the ten windows.
- **Use the interrupt's pin.** The windows leave no room for messages.
- **Encrypt in the guest.** The windows protect all other memory, and not what is on the disk. A guest that uses LUKS with `dm-integrity` or another authenticated way finds data that the disk changed. It does not
  find an old copy that is given back as new. Odo needs no cryptography of its own for this.

This rests on assumption A10 of the [threat model](THREAT_MODEL.md), which only a real board can confirm.

## New in 0.1.16

**A driver for NVMe disks** (decisions D71 to D79): the crate `odo-drive-nvme`, and the section `Nvme` in `Promises/Spec.lean` with
`Hardware/Nvme/`. It is new beside the others. No statement about them changed, nor did their linked code or their Rust interface. A caller that wants no disk has
nothing to do.

What a caller has to know before it uses one:

- **PCI is the caller's** (duty C15 of [`CALLER.md`](CALLER.md)): the bridge, the link, the addresses and the interrupt.
- **A disk is its own controller.** On a board without an SMMU, whoever plugs in a disk can reach what the bridge lets through. See the
  [threat model](THREAT_MODEL.md).
- **One slow request ends all that are open.**

## New in 0.1.15

**The SD card driver serves the Raspberry Pi 4** (decisions D68 to D70). The Rust interface changed in one place:

- The registers that are handed to the SD card driver need a pause: `Registers::new(…).with_pause(pause)`, duty C14 of
  [`CALLER.md`](CALLER.md). Without it `Driver::new` answers `Refused::Fault(Fault::Pause)`. `pause` is a `fn(u32)`, and gets microseconds. A
  `Machine` of the caller's own implements `pause`. The USB and Ethernet drivers never ask for it.

What a caller sees beside that: the driver uses only words of 32 bits, on every controller. A program that passes accesses on, or gives out
rights to single registers, has to know that. On a controller with SDR50 and without SDR104, a card in a `Slot::Switched` now runs at
1.8 volts.

**`Promises/Spec.lean` and `Hardware/Sdhci/` changed,** and no promise was dropped:

| What | Now |
|---|---|
| `Action` | has a new kind, `paced`: a write to a register and then a pause. A proof that goes through all kinds has one more case |
| `Sdhci.hardware` and its registers | speak of whole words. `command` has Transfer Mode in its lower half, `block` the size and the count, `clockControl` the reset |
| `Sdhci.Card.Promise.commands_inside` | says the same, of the new words |
| `Sdhci.Card.Promise.writes_paced` | new: without a pause the driver writes only while the card's clock is above 400 kHz |
| `Sdhci.Config` | has the field `top`: the controller has SDR104. `low` now means SDR50 or SDR104, with a slot that can be switched |

New to assume is A9 of the [threat model](THREAT_MODEL.md): with these pauses no write is lost.

The linked code of the SD card driver changed. A read of 4 KiB takes 1,564 instructions by the whole driver, and took 1,845. The linked code of
the other two did not change.

## New in 0.1.14

**Chips that do otherwise than they say are settings** (decisions D65 to D67). The Rust interface changed in two places:

- `odo_drive_usb::Driver::new` takes a `Chip` after the machine. For the Raspberry Pi 5 it is `Chip::STANDARD`.
- `odo_drive_sd::Board` has a field `reach`. `PLAIN` and `bcm2712::BOARD` have it, with 64. A board part of the caller's own needs it.

**`Promises/Spec.lean` and `Hardware/` changed,** and nothing is promised less. `Driver.hardware` is a function of the configuration now. `Sdhci.Config` has the
field `reach` and `Xhci.Config` the field `chip`, `Valid` asks that the memory's addresses fit them, and `Sdhci.hardware` and `Xhci.hardware` take
them. With `64` and `Chip.standard` the models allow a controller all that they allowed before, and an xHCI also reads a page ahead. A proof that names
`Sdhci.hardware` or `Xhci.hardware` has to say for which chip. The Ethernet driver and `Gem.hardware` are as before.

The linked code of the two judges changed. That of the drivers did not, and a request or a key takes as many instructions as before.

## New in 0.1.12

**The SD card driver refuses a buffer that lies across a multiple of 128 MiB,** by the addresses that the device uses (decision D62). A
caller that can have such a buffer cuts it there in two. Some controllers do not go across such a line, and before this the
theorem left that out. `Sdhci.hardware` and the linked code of this driver changed for it. No call of the Rust interface and no
statement in `Promises/Spec.lean` did. The USB and Ethernet drivers are as before.

All numbers in the models were compared with Linux and QEMU: [`SOURCES.md`](SOURCES.md).

## New in 0.1.11

Three gaps in the statements are closed, for all three drivers. Before, they were kept by the SD card and Ethernet drivers but not promised.

| Gap | Now |
|---|---|
| A descriptor could be written again while the controller may still read it. The model has a store as one step, and memory does not | `Driver.Promise.stores_free`. What is left to assume is A8 of the [threat model](THREAT_MODEL.md) |
| The address of a device's context could be zero, and the model then said nothing | `Xhci.hardware` follows a zero like any other address |
| Registers that the model does not name were free to write | `Driver.Promise.writes_known`, with the list `Hardware.Known` of each controller |

**The linked code of the USB driver changed in three places,** decisions D59 to D61. No call of its Rust interface changed. The third is
that it had two codes of events mixed up. After it stopped a command, it moved the ring of commands before the controller took
that, and could hear nothing until it started the controller again. In the other two the driver
could have written to memory of its own that the controller might still read. A controller that finds half of an address there could
have gone outside of what it was given. The first cannot happen in the whole driver, the second needs a controller that sends
an event nobody asked for, against the standard. Use 0.1.11 or later for USB.

A proof that builds a `Hardware` or a `Driver.Promise` of its own has to fill the new fields: `Leaves`, `Uses`, `Known`, and the two promises.

## What Odo has to do

[`CALLER.md`](CALLER.md), duties C1 to C18 and the section on each driver. In short: its own memory for the
device with true bus addresses, cache operations or uncached memory, interrupts, the time, a pause, and the switches of the SD card's slot.

## What works, and how it was tested

| Controller | Board | Tested |
|---|---|---|
| SDHCI 3.00 or later with ADMA2 | Raspberry Pi 5, `brcm,bcm2712-sdhci` | on the emulated board of `rpi5_machine` at commit `38a9344`. **Not on a real one** |
| the same | Raspberry Pi 4, `brcm,bcm2711-emmc2` | on the emulated `raspi4b` of the same QEMU, which has this controller's limits. **Not on a real one** |
| the same | Xilinx Versal | on QEMU's `xlnx-versal-virt`, by the same QEMU. Not on a real one |
| xHCI, at the speeds of USB 1 and 2 | none | on QEMU's `virt` with `qemu-xhci`, version 8.2.2 |
| the same, inside a DWC3 | Xilinx Versal | on QEMU's `xlnx-versal-virt`. Not on a real one |
| the same | Raspberry Pi 5, the two in RP1 | on the emulated board of `rpi5_machine`. **Not on a real one** |
| USB disks with the protocol bulk only | on all four controllers above | with QEMU's `usb-storage`, at the speeds of USB 3 and USB 1, by the QEMU of `rpi5_machine` for the Raspberry Pi 5 and Versal and by version 8.2.2 for `virt`. **With no real disk** |
| Cadence GEM with up to 8 queues | Xilinx Versal, Xilinx ZynqMP | on QEMU's `xlnx-versal-virt` and `xlnx-zcu102`, version 8.2.2. Not on real ones |
| the same | Raspberry Pi 5, the one in RP1 | on the emulated board of `rpi5_machine`, also with the program for a real board. **Not on a real one** |
| NVM Express over PCI Express | none | on QEMU's `virt`, by the QEMU of `rpi5_machine`, with blocks of 512 bytes |
| the same | Raspberry Pi 5, in its connector | on the emulated board of `rpi5_machine`, with blocks of 4,096 and of 512 bytes, also with the program for a real board. **Not on a real one, and with no real disk** |
| Arm SMMU of version 3 | none | on QEMU's `virt`, with the main memory at 1 GiB, and on `sbsa-ref`, with it at 1 TiB, by the QEMU of `rpi5_machine`. Both have QEMU's model of an SMMU. **On no real one** |
| PL011 | none | on QEMU's `virt`, version 8.2.2 |
| the same | Raspberry Pi 5, its debug port | on the emulated board of `rpi5_machine`. **Not on a real one** |
| RNG200 | Raspberry Pi 5 | on the emulated board of `rpi5_machine`. **Not on a real one** |
| the same | Raspberry Pi 4 | on QEMU's own `raspi4b`, by the QEMU of `rpi5_machine`. **Not on a real one** |

**Do not use a version before 0.1.9 for USB with a DWC3,** which is what the Raspberry Pi 5 has. It told the controller the address
of a table in an order that a DWC3 does not follow. So it heard nothing there, and the controller could reach for memory that it
was not given. The theorems did not cover this, because the model of the controller left it out. Now they do.

**What the emulated RP1 shows of Ethernet and USB,** and what not. It shows that the board part, the addresses behind PCIe and the
interrupt's number fit together, as Linux and the data sheet describe them. The controllers are the same QEMU models as in
the other machines, with the board's numbers. So it says little about the chip itself: how many queues it has, the reset
and the clock of the link chip, the pins, caches, or a write that comes late.

**SD.** Cards of the kinds SDHC and SDXC, with four wires. At 3.3 volts up to 50 MHz, and with `Slot::Switched` at 1.8 volts up
to 208 MHz, in the modes SDR104 and SDR50. **Nothing at 1.8 volts was ever run on a real board.** The emulated card and controller
follow the standard's steps, and refuse a wrong order. They have no wires, so they say nothing about the timing. If in doubt, use
`Slot::Fixed`, which is as the driver was before 0.1.10. On all three machines, with long addresses at 3.3 volts where there are any, and with short ones
at 1.8. The Raspberry Pi 4 runs in SDR50 there, and the others in SDR104:

- reads and writes of 1 to 256 blocks in 1 to 128 buffers, with a flush after each write, compared with the card from
  outside;
- requests that must be refused; a card taken out and put back; reads stopped halfway.

Beside that, 11,470 answers of the specification were compared with the linked code, and 700 controllers that lie, stall or
go away were played against the whole driver. Every address that they got was compared with what was lent,
every command had to find the slot at the level of the controller, and every write had to come in time.

**USB.** Hubs, up to five in a row, and keyboards and mice with the boot protocol. Two devices at one Versal controller,
up to 32 at others. On both machines a script typed, held keys together, moved the mouse, and took out and put back
keyboards, mice and hubs, also while keys were held.

Beside that, 28,930 answers of the specifications were compared with the linked code, and the whole driver met 3,000
controllers with random devices behind them. In half of these the controller lied too. Every address was followed as a
controller does it, and compared with what was lent. In the others every good device had to be heard as it was. The test
that runs each time has 100 of them.

**USB disks.** Reads and writes of 4 KiB to 64 KiB, with blocks of 512 and of 4,096 bytes, each write with a flush and read again, on two disks at once and at a place beyond 2 TiB. Requests that must be refused. A disk was
taken out while it was read, put in again behind a hub, and put back. Afterwards both disks were compared from outside.

Beside that, 17,400 answers of the disk's specification were compared with the linked code, and 5,000 lives of a controller had random devices behind them, good and bad disks among them. About 67,000 requests to good disks were done
there, and each was compared with what the disk held. The bad ones gave wrong answers, wrong lengths, wrong sizes or none. The test that runs each time has 100 lives.

**The disk is QEMU's or a stand-in of this project in all of these.** Real sticks are known for breaking the rules. Such a one is given up here, and not helped along as Linux does with its list of exceptions.

**Ethernet.** Frames of 60 to 1,514 bytes in both directions, each compared when it came back, with long and with short
addresses. The cable was taken out and put back. The controller was stopped 50 times while frames came in, and no buffer changed
later.

Beside that, 10,180 answers of the specifications were compared with the linked code, and the whole driver met 200 controllers
with random queues, sizes and faults: some lied, forgot to send, stood still or lost their link. Every address was followed as a
controller does it, and compared with what was lent.

**NVMe.** Reads of 4 KiB to 1 MiB and writes of 4 KiB to 128 KiB, in buffers that begin at a page and beside one. Each write got a flush and was read again. Up to
31 requests at once. The whole disk was compared from outside afterwards. Requests that must be refused. The controller was stopped 20 times while it
read, and no buffer changed later. An idle driver was called 4 times in 2 seconds. On the emulated Raspberry Pi 5
the disk had windows for its memory only. It was then sent to a buffer without a window, and worked on with none at all: not a byte changed there either time, and it worked again after.

**The disk is QEMU's in all of these.** The machines differ in the way to it, and in the size of its blocks and requests. So nothing here says that a disk of
another maker works.

Beside that, 9,580 answers of the specification were compared with the linked code, and 200 controllers met the whole driver, a quarter of them good. The
others lied, stalled, forgot, failed or answered in another order. Every command was followed as a controller does it, and compared with what was lent.

**The SMMU.** On both machines the NVMe disk ran the whole test behind it, as above. The SMMU was at work with other tables before that, and was shut first. Then the disk was sent to a buffer that was not lent, to
one that belonged to another device, and worked on with nothing at all: not a byte changed there, and it worked again after. Beside that, 9,180 answers of the specification were compared with the
linked code, and 40 SMMUs met the whole driver, with devices behind them that tried addresses all the time. For each word of its tables such an SMMU used what was there, or anything that it had been since the last flush. It lied, stalled and was slow, and what it had taken in before it was off went on until the next flush.
The model was compared with Arm's standard, which found two faults that no test had shown: see [`SOURCES.md`](SOURCES.md). QEMU's own SMMU had a fault with addresses from 512 GiB on, which was corrected for this test (decision D88).

**The serial port.** On both machines 5,000 bytes went out and came back changed by one, each compared, and then a break. The program called the driver only after an interrupt, at the time that the driver named, or with something new to send. Beside that, 6,860 answers of the specifications were
compared with the linked code, and 100 ports met the whole driver. Each had a line with a speed, a user who types, and firmware's characters in its queue. Some lied, and some callers came too late. Every byte had to arrive, in order, and every loss had to be told.

**Random numbers.** 20,480 words on each machine, half of whose bits have to be 1. On the emulated Raspberry Pi 4 the chip stopped twice, as it does there, and was started again. Beside that, 14,000 answers of the specification were compared with the linked code, and 200 chips
met the whole driver. They lied, failed, stopped or gave a word twice, and no word was given out twice, too early or from a chip that had failed.
**The numbers are those of the host.** Nothing here says how good a real chip's are.

[`BOARD_TEST.md`](BOARD_TEST.md) holds the tests on a real board. [`ADDING_A_BOARD.md`](ADDING_A_BOARD.md) says how to
serve another.

## Measurements

In [the plan](../planning/PLAN.md), steps 3 to 7 and 17 to 21. They are instruction counts and say nothing about time.

## What is trusted or not proved

- **Assumptions A1 to A13** of the [threat model](THREAT_MODEL.md). The one to know: when the controller says that it is
  done, it is (A3).
- **That the files say what the standard means:** `lean/OdoDrive/Hardware/Sdhci/Spec.lean`, the same for
  `Xhci`, `Storage`, `Gem`, `Nvme`, `Bridge`, `Smmu`, `Pl011` and `Rng200`, and the specifications.
- **That a real board works.** The facts about the Raspberry Pi 5 come from reading Linux, and the emulated board was
  built from the same source.
- **That a device is found.** The promises allow a driver that hears nothing. The tests show the rest.
- **That data are right,** and how long anything takes.
- **All Rust that touches registers or shared memory:** `registers.rs`, `shared.rs`, `barriers.rs`, `carry.rs` and
  `device.rs` in `crates/odo-drive-core/src/`. In `crates/odo-drive-sd/src/`, `registers.rs` and `board.rs` say where the
  registers are and what the board gets, `cores.rs` calls the linked cores, and `driver.rs` hands answers from
  one side to the other. None of these four touches a device. The same files of `crates/odo-drive-usb/src/` do the same
  for USB, and `disk.rs` puts the words of the disk's core into names. There are two additions. `registers.rs` reads where the controller says that its registers are. `driver.rs` copies
  what a device sent out of the shared memory, each word once, and `board.rs` changes bits of a DWC3's global registers.
  The same files of `crates/odo-drive-net/src/` do for Ethernet what those for the SD card do, and none of them touches a
  device.
  The same files of `crates/odo-drive-nvme/src/` do for NVMe what those for the SD card do. None of them touches a device, and its `board.rs` names no
  register. In `crates/odo-drive-bridge/src/`, `registers.rs` says where the registers of the windows are and `cores.rs` calls the core. In `crates/odo-drive-smmu/src/`, these two files do the same, `driver.rs` hands answers from one side to the other, and `closing.rs` writes the few registers that shut an SMMU, as
  its core says. The files of `crates/odo-drive-serial/src/` and `crates/odo-drive-random/src/` do for their devices what those for the SD card do. `driver.rs` of the second also erases the words that it gave.
