<!-- SPDX-License-Identifier: MIT -->
# odo-drive

Proved device drivers for [Odo](https://github.com/swva-technologies/odo), a virtual machine monitor
for the seLe4n microkernel. Version `0.1.3`, MIT license.

**Status: the SD card driver is proved, and runs on two emulated machines. It has not run on a real board.** USB and
Ethernet are not built; `cargo xtask lean` lists the promises that are open.

| Driver | Controllers | First board |
|---|---|---|
| SD card | those that follow the SDHCI standard | Raspberry Pi 5, its own controller |
| USB hubs, keyboards and mice | those that follow the xHCI standard | Raspberry Pi 5, the two in RP1 |
| Ethernet | the Cadence GEM family | Raspberry Pi 5, the one in RP1 |

These devices read and write main memory by themselves, and some boards have nothing that confines them.
So every driver owes one theorem: every address and length it gives its device lies inside the memory it
was given for that device, whatever the device, the cable, the card or the network says.

## Where things are

| Path | Holds |
|---|---|
| [`lean/OdoDrive/Promises.lean`](lean/OdoDrive/Promises.lean) | **start here:** every promised theorem, in one file |
| [`lean/OdoDrive/Hardware/`](lean/OdoDrive/Hardware/) | what each kind of controller follows in memory, from its standard |
| [`lean/OdoDrive/Confined/`](lean/OdoDrive/Confined/) | the general theorem: what a driver has to show to be confined |
| [`lean/OdoDrive/Memory/`](lean/OdoDrive/Memory/), [`Words/`](lean/OdoDrive/Words/), [`Actions/`](lean/OdoDrive/Actions/) | what all cores share: their memory and the one loop, facts about words, and lists of actions |
| [`lean/OdoDrive/Spec/`](lean/OdoDrive/Spec/), [`Core/`](lean/OdoDrive/Core/), [`Refinement/`](lean/OdoDrive/Refinement/) | the SD card driver: what it does, the code that runs, and the proof that they agree. These files still have to move to the layout of decision D33 |
| [`lean/OdoDriveAudit/`](lean/OdoDriveAudit/) | the audits, the promises that are kept, and checks of the definitions |
| [`crates/odo-drive-core/`](crates/odo-drive-core/) | registers, shared memory, barriers, and the loop that carries out a core's actions |
| [`crates/odo-drive-sd/`](crates/odo-drive-sd/) | the SD card driver: its registers, its board parts, and the loop around its core |
| [`crates/odo-drive-test/`](crates/odo-drive-test/) | the test program, for the host, for QEMU and for a real board |
| [`planning/PLAN.md`](planning/PLAN.md) | the order of work, and the machines for tests |
| [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md) | attackers, assumptions, and where the proofs stop |
| [`docs/CALLER.md`](docs/CALLER.md) | the caller's duties, and what is assumed of a Raspberry Pi 5 |
| [`docs/HANDOVER.md`](docs/HANDOVER.md) | for Odo: what to pin, which theorems to import, and what is not proved |
| [`docs/ADDING_A_BOARD.md`](docs/ADDING_A_BOARD.md) | how to serve another board |
| [`docs/BOARD_TEST.md`](docs/BOARD_TEST.md) | the test on a real Raspberry Pi 5 |
| [`docs/DECISIONS.md`](docs/DECISIONS.md) | decisions and their reasons |
| [`CLAUDE.md`](CLAUDE.md) | the rules, for people and agents |

## Checks

```bash
cargo xtask setup   # install the pinned Lean toolchain
cargo xtask ci      # everything CI runs
```
