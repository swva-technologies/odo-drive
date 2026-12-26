<!-- SPDX-License-Identifier: MIT -->
# For Odo

What Odo needs to use these drivers. So far there is one: SD cards.

## What to pin

The commit on `main` that merges version 0.1.4. Lean 4.37.1, Rust 1.94.1, no dependencies. It holds the SD card
driver of step 3 with its Lean files in the layout of decision D33. In earlier commits the theorems have the same
names and lie in other modules.

| | |
|---|---|
| Crates | `odo-drive-core`, `odo-drive-sd` |
| Lean library | `OdoDrive`. It imports only Lean core and `Std` |

## Theorems to import

All in the module `OdoDrive.Sdhci.Driver.Theorems.Promises`, unless another is named.

| Theorem | Says |
|---|---|
| `OdoDrive.Sdhci.transferAddresses_in_driverRegion` | **every address and length that the controller follows lies in the memory that the driver was given,** on every input |
| `OdoDrive.Sdhci.driver_keeps` | all of `Driver.Promise`: each completion ends one request once, no buffer goes back while the device may write to it, every request ends in time |
| `OdoDrive.Sdhci.card_keeps` | all of `Sdhci.Card.Promise`: a request outside the card is refused, the command and the place on the card are those that were asked for, the size is what the card says. While a request is open, the driver asks to be called no later than at the end of its limit |
| `OdoDrive.Sdhci.failed_write_doubted`, `doubt_stays` and `doubtful_flush_fails` | the next flush after a failed write fails too (decision D28) |
| `OdoDrive.Sdhci.questions_end` | a call reads at most 23 registers in a row after the first |
| `OdoDrive.Sdhci.judge_keeps`, in `OdoDrive.Sdhci.Judge.Theorems` | only a controller and memory that the driver can serve are accepted |
| `OdoDrive.Core.Sdhci.stepper_keeps` and `counter_keeps`, in `OdoDrive.Sdhci.Driver.Refinement.Calls` | the linked code answers what the specification says, on any content of its memory, with bounded work |
| `OdoDrive.Core.Sdhci.judging_keeps`, in `OdoDrive.Sdhci.Judge.Refinement` | so does the judge |
| `OdoDrive.Core.Sdhci.call_is_steps`, in `OdoDrive.Sdhci.Driver.Refinement.Calls` | a call of the linked code is one or two steps of the driver that the promises are about |

They use only `propext`, `Classical.choice` and `Quot.sound`. The list with their exact statements is
`lean/OdoDriveAudit/Kept.lean`, and the words they use are defined in `lean/OdoDrive/Promises.lean`.

## What Odo has to do

[`CALLER.md`](CALLER.md), duties C1 to C10 and the section on the SD card driver. In short: its own memory for the
device with true bus addresses, cache operations or uncached memory, interrupts, the time, and the slot's power.

## What works, and how it was tested

| Controller | Board | Tested |
|---|---|---|
| SDHCI 3.00 or later with ADMA2 | Raspberry Pi 5, `brcm,bcm2712-sdhci` | on the emulated board of `rpi5_machine` at commit `2d4161c`. **Not on a real one** |
| the same | Xilinx Versal | on QEMU's `xlnx-versal-virt`, version 8.2.2. Not on a real one |

Cards of the kinds SDHC and SDXC, at 3.3 volts, up to 50 MHz, with four wires. On both machines, with long and
with short addresses:

- reads and writes of 1 to 256 blocks in 1 to 128 buffers, with a flush after each write, compared with the card from
  outside;
- requests that must be refused; a card taken out and put back; reads stopped halfway.

Beside that, 8,190 answers of the specification were compared with the linked code, and 500 controllers that lie, stall or
go away were played against the whole driver. Every address that they got was compared with what was lent.

[`BOARD_TEST.md`](BOARD_TEST.md) is the test on a real board. [`ADDING_A_BOARD.md`](ADDING_A_BOARD.md) says how to
serve another.

## Measurements

In [the plan](../planning/PLAN.md), step 3. They are instruction counts and say nothing about time.

## What is trusted or not proved

- **Assumptions A1 to A7** of the [threat model](THREAT_MODEL.md). The one to know: when the controller says that it is
  done, it is (A3).
- **That the files say what the standard means:** `lean/OdoDrive/Hardware/Sdhci.lean` and the specification.
- **That a real board works.** The facts about the Raspberry Pi 5 come from reading Linux, and the emulated board was
  built from the same source.
- **That data are right,** and how long anything takes.
- **All Rust that touches registers or shared memory:** `registers.rs`, `shared.rs`, `barriers.rs`, `carry.rs` and
  `device.rs` in `crates/odo-drive-core/src/`. In `crates/odo-drive-sd/src/`, `registers.rs` and `board.rs` say where the
  registers are and what the board gets, `cores.rs` calls the linked cores, and `driver.rs` hands answers from
  one side to the other. None of these four touches a device.
