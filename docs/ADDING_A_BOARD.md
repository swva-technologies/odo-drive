<!-- SPDX-License-Identifier: MIT -->
# Adding a board

A driver knows a kind of controller, and a board part says what is different on one board. A new board needs a
board part, or nothing at all. It needs no proof: the theorems hold for every configuration that `Valid` accepts,
and a proved judge decides whether a controller and its board part make one.

## What a board part is

For the SD card driver it is a `Board` of `odo-drive-sd`, which is data:

| Field | Says |
|---|---|
| `clock` | the controller's clock in MHz, if the controller does not say it or says it wrongly. Otherwise 0 |
| `writes` | up to 8 registers of the board and what each gets, after every reset of the controller |

If there are `writes`, the board part also names these registers, with a `Layout` of its own. They are not the
controller's registers and have another type. An action for one cannot reach the other, so no board part can give the
controller an address. What stays an assumption is that none of these registers changes where the controller
goes (A4 of the [threat model](THREAT_MODEL.md)).

## How to add one

1. Look up in the board's device tree and in its Linux driver what the controller needs beside the standard. Read
   for facts and copy no code.
2. If it needs nothing, use `PLAIN` and `BoardRegisters::none()`, and go to step 5.
3. If it needs a clock or some writes, add a module to `crates/odo-drive-sd/src/board.rs` like `bcm2712`: the layout
   of its registers and one `Board`.
4. If it needs something else, such as another order of steps or a register that must be read first, it does not fit.
   Tell the maintainer. That is a new field in the configuration, with a promise about it, and not a second driver.
5. Add the machine to `run` in `crates/odo-drive-test/src/sd_machine.rs`, and to `xtask/src/machines.rs` if QEMU has
   it.
6. Name it in [`HANDOVER.md`](HANDOVER.md), with how it was tested.

## Shown on two machines

| | Raspberry Pi 5 | Xilinx Versal |
|---|---|---|
| Controller | `brcm,bcm2712-sdhci` | `xlnx,versal-8.9a`, by Arasan |
| Board part | the module `bcm2712`: a clock and two registers | `PLAIN` |
| Lines of code for it | 40 | 0 |
| Lines of proof for it | 0 | 0 |
| In the test program | its addresses and its interrupt | the same |

Both run the same program, byte for byte, with the same driver in it: `cargo xtask machines`.

On a real Versal board, high speed may need delays that its platform controller sets. That was not looked at.
