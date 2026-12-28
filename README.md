<!-- SPDX-License-Identifier: MIT -->
# odo-drive

Proved device drivers for [Odo](https://github.com/swva-technologies/odo), a virtual machine monitor
for the seLe4n microkernel. Version `0.1.21`, MIT license.

**Status: the drivers for SD cards, for USB hubs, keyboards, mice and disks, for Ethernet, for NVMe disks, for serial ports and for random numbers are proved, and each runs on
two emulated machines or more, one of them a Raspberry Pi 5. That for SD cards also runs on an emulated Raspberry Pi 4. None has run
on a real board.**

| Driver | Controllers | First board |
|---|---|---|
| SD card | those that follow the SDHCI standard, at 3.3 volts, and at 1.8 volts up to SDR104 | Raspberry Pi 5, its own controller, and Raspberry Pi 4 |
| USB hubs, keyboards and mice, and disks and sticks | those that follow the xHCI standard | Raspberry Pi 5, the two in RP1 |
| Ethernet | the Cadence GEM family | Raspberry Pi 5, the one in RP1 |
| NVMe disks | those that follow the NVM Express standard over PCI Express | none: any PCI Express connector, such as the Raspberry Pi 5's |
| Windows of a PCI Express bridge: a device behind it reaches its own memory and nothing else | the bridge of the BCM2712 | Raspberry Pi 5 |
| SMMU: each device behind it reaches its own memory and nothing else | those that follow Arm's SMMU of version 3 | none: any board that has one. The Raspberry Pi 5 has none for its PCI Express |
| Serial port | Arm's PL011 | none: almost every 64-bit Arm board has one. The debug port of the Raspberry Pi 5 is one |
| Random numbers | Broadcom's RNG200 | Raspberry Pi 5 and 4 |

Most of these devices read and write main memory by themselves, and some boards have nothing that confines them.
An NVMe disk is its own controller, so for that a bridge or an SMMU has to confine it, too. A USB disk is not: it reaches no memory by itself.
So every driver owes one theorem: every address and length it gives its device lies inside the memory it
was given for that device, whatever the device, the cable, the card or the network says. The last two in the table reach no memory. For them it is a theorem that the driver never lets them.

## Where things are

| Path | Holds |
|---|---|
| [`lean/OdoDrive/Promises/Spec.lean`](lean/OdoDrive/Promises/Spec.lean) | **start here:** every promised theorem, in one file |
| [`lean/OdoDrive/Hardware/`](lean/OdoDrive/Hardware/) | what each kind of controller follows in memory, from its standard |
| [`lean/OdoDrive/Confined/`](lean/OdoDrive/Confined/) | the general theorem: what a driver has to show to be confined |
| [`lean/OdoDrive/Memory/`](lean/OdoDrive/Memory/), [`Words/`](lean/OdoDrive/Words/), [`Actions/`](lean/OdoDrive/Actions/) | what all cores share: their memory and the one loop, facts about words, and lists of actions |
| [`lean/OdoDrive/Sdhci/`](lean/OdoDrive/Sdhci/) | the SD card: the driver, and the judge of a controller. Each has what it does (`Spec`), the code that runs (`Impl`), the proof that they agree (`Refinement`) and the proofs of the promises (`Theorems`) |
| [`lean/OdoDrive/Xhci/`](lean/OdoDrive/Xhci/), [`Usb/`](lean/OdoDrive/Usb/) | the same for USB: the driver of the controller and its judge, and what is known of devices, descriptors, reports and disks |
| [`lean/OdoDrive/Gem/`](lean/OdoDrive/Gem/), [`Ethernet/`](lean/OdoDrive/Ethernet/) | the same for Ethernet: the driver of the controller and its judge, and which frames count |
| [`lean/OdoDrive/Nvme/`](lean/OdoDrive/Nvme/) | the same for NVMe: the driver of the controller and its judge |
| [`lean/OdoDrive/Bridge/`](lean/OdoDrive/Bridge/) | which windows a bridge opens for one device |
| [`lean/OdoDrive/Smmu/`](lean/OdoDrive/Smmu/) | an SMMU: its driver, its judge, and how one is shut that firmware left open |
| [`lean/OdoDrive/Pl011/`](lean/OdoDrive/Pl011/), [`Rng200/`](lean/OdoDrive/Rng200/), [`Plain/`](lean/OdoDrive/Plain/) | a serial port with its judge, a random number generator, and what the cores of both share |
| [`lean/OdoDriveAudit/`](lean/OdoDriveAudit/) | the audits, the promises that are kept, and checks of the definitions |
| [`crates/odo-drive-core/`](crates/odo-drive-core/) | registers, shared memory, barriers, and the loop that carries out a core's actions |
| [`crates/odo-drive-sd/`](crates/odo-drive-sd/) | the SD card driver: its registers, its board parts, and the loop around its core |
| [`crates/odo-drive-usb/`](crates/odo-drive-usb/) | the same for USB |
| [`crates/odo-drive-net/`](crates/odo-drive-net/) | the same for Ethernet |
| [`crates/odo-drive-nvme/`](crates/odo-drive-nvme/) | the same for NVMe |
| [`crates/odo-drive-bridge/`](crates/odo-drive-bridge/) | opens and shuts the windows of a bridge |
| [`crates/odo-drive-smmu/`](crates/odo-drive-smmu/) | lends memory to the devices behind an SMMU, and cuts them off |
| [`crates/odo-drive-serial/`](crates/odo-drive-serial/) | the driver for a serial port |
| [`crates/odo-drive-random/`](crates/odo-drive-random/) | the driver for a random number generator |
| [`crates/odo-drive-test/`](crates/odo-drive-test/) | the test program, for the host, for QEMU and for a real board |
| [`planning/PLAN.md`](planning/PLAN.md) | the order of work, and the machines for tests |
| [`planning/RASPBERRY_PI.md`](planning/RASPBERRY_PI.md) | what each Raspberry Pi has, and the steps to serve all of them |
| [`docs/THREAT_MODEL.md`](docs/THREAT_MODEL.md) | attackers, assumptions, and where the proofs stop |
| [`docs/CALLER.md`](docs/CALLER.md) | the caller's duties, and what is assumed of a Raspberry Pi 5 |
| [`docs/HANDOVER.md`](docs/HANDOVER.md) | for Odo: what to pin, which theorems to import, and what is not proved |
| [`docs/LEAN_LAYOUT.md`](docs/LEAN_LAYOUT.md) | how the Lean files are laid out, and where a new declaration goes |
| [`docs/ADDING_A_BOARD.md`](docs/ADDING_A_BOARD.md) | how to serve another board |
| [`docs/BOARD_TEST.md`](docs/BOARD_TEST.md) | the tests on a real Raspberry Pi 5 or 4 |
| [`docs/SOURCES.md`](docs/SOURCES.md) | what the models of the controllers were compared with |
| [`docs/DECISIONS.md`](docs/DECISIONS.md) | decisions and their reasons |
| [`CLAUDE.md`](CLAUDE.md) | the rules, for people and agents |

## Checks

```bash
cargo xtask setup   # install the pinned Lean toolchain
cargo xtask ci      # everything CI runs
```
