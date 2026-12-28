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
| `reach` | how many bits of an address the controller can really use: 64, or 32 for those of the [list](SOURCES.md) that lose the rest |

Whether the slot can be switched is not in it. The caller says so with a `Slot`, because it is the one that switches. A new
board needs the two switches in its caller: that for the power, and that for signals at 1.8 volts. That some
controllers take only words of 32 bits, or lose a write that comes too soon, needs no setting: the driver minds both everywhere.

If there are `writes`, the board part also names these registers, with a `Layout` of its own. They are not the
controller's registers and have another type. An action for one cannot reach the other, so no board part can give the
controller an address. What stays an assumption is that none of these registers changes where the controller
goes (A4 of the [threat model](THREAT_MODEL.md)).

For the USB driver there are three parts, all data:

| Part | Says |
|---|---|
| a `Board` of `odo-drive-usb` | which ports of the controller are served, and how many devices each may have. Those for USB 2 are enough for keyboards and mice. If there are to be disks, those for USB 3 are named, too |
| a `Chip` | how many bits of an address the controller's chip can use, and whether it keeps old ones over a reset. `Chip::STANDARD` unless it is in the [list](SOURCES.md) |
| a list of `Bits`, only for a controller inside a DWC3 | which bits of its global registers get which value, once, before the driver starts |

A list that names a register which is not in `dwc3::Global` is refused when it is used.

For the Ethernet driver it is a `Board` of `odo-drive-net`, which is data too:

| Field | Says |
|---|---|
| `chip` | the address of the link chip |
| `clock` | the clock from which the controller makes the one to the link chip, in MHz |
| `pins` | what goes into the register for the pins to the link chip |
| `fixes` | up to 4 registers of the link chip: what is written first, which bits are then kept, and which are set |

A device on PCI Express has to be confined by the board: with an SMMU, or with the windows of the bridge above it. `odo-drive-smmu` serves every SMMU of version 3 that has the second stage and pages of 4 KiB. It has no board part: the caller knows
where its registers are and which stream a device has. `odo-drive-bridge` does the windows of the BCM2712. Another bridge with
windows needs its own file in `Hardware/`, and a step of the plan.

For the NVMe driver there is one number: the `reach` in its `Board`. It is 64 with `PLAIN`, and 48 with `NITRO`. All else that differs between
boards is PCI, which is the caller's.

## How to add one

1. Look up in the board's device tree and in its Linux driver what the controller needs beside the standard. Read
   for facts and copy no code. Look also in the list of [controllers that do not follow their standard](SOURCES.md): for some
   the theorems hold only with the right setting.
2. If it needs nothing, use `PLAIN` and `BoardRegisters::none()`, and go to step 5.
3. If it needs a clock or some writes, add a module to `crates/odo-drive-sd/src/board.rs` like `bcm2712`: the layout
   of its registers and one `Board`. For USB, add one to `crates/odo-drive-usb/src/board.rs` like `rp1`,
   and for Ethernet one to that of `odo-drive-net`.
4. If it needs something else, such as another order of steps or a register that must be read first, it does not fit.
   Tell the maintainer. That is a new field in the configuration, with a promise about it, and not a second driver.
5. Add the machine to `run` in `crates/odo-drive-test/src/sd_machine.rs`, `usb_machine.rs`, `net_machine.rs` or `nvme_machine.rs`,
   and to `xtask/src/machines.rs`, `user.rs`, `usb_disks.rs`, `network.rs` or `disks.rs` if QEMU has it.
6. Name it in [`HANDOVER.md`](HANDOVER.md), with how it was tested.

## Shown on several machines

| | Raspberry Pi 5 | Raspberry Pi 4 | Xilinx Versal |
|---|---|---|---|
| Controller | `brcm,bcm2712-sdhci` | `brcm,bcm2711-emmc2` | `xlnx,versal-8.9a`, by Arasan |
| Board part | the module `bcm2712`: a clock and two registers | the module `bcm2711`: addresses of 32 bits | `PLAIN` |
| Lines of code for it | 40 | 7 | 0 |
| Lines of proof for it | 0 | 0 | 0 |
| In the test program | its addresses, its interrupt and the two pins of its slot | the same, with the firmware between it and the pins | its addresses and its interrupt: the controller switches the slot |

All run the same program, byte for byte, with the same driver in it: `cargo xtask machines`.

| USB | QEMU's `virt` | Xilinx Versal | Raspberry Pi 5 |
|---|---|---|---|
| Controller | `qemu-xhci`, on PCI | a DWC3 | two DWC3 in RP1 |
| Board part | none | `dwc3::PLAIN`: one register | the module `rp1`: four registers |
| Lines of code for it | 0 | 1 | 40 |
| Lines of proof for it | 0 | 0 | 0 |
| Run | yes, emulated | yes, emulated | yes, emulated |

Disks on USB need nothing more from a board than the numbers of its ports. They run on the same four controllers.

| Ethernet | Xilinx Versal | Xilinx ZynqMP | Raspberry Pi 5 |
|---|---|---|---|
| Controller | a GEM with 2 queues | another revision of it | `raspberrypi,rp1-gem` |
| Board part | four values | the same | the module `rp1`: four values and two fixes |
| Lines of code for it | 6 | 0 | 30 |
| Lines of proof for it | 0 | 0 | 0 |
| Run | yes, emulated | yes, emulated | yes, emulated |

| NVMe | QEMU's `virt` | Raspberry Pi 5 |
|---|---|---|
| Controller | QEMU's `nvme`, on PCI | the same, in the PCI Express connector |
| Board part | `PLAIN` | `PLAIN` |
| Lines of code for it | 0 | 0 |
| Lines of proof for it | 0 | 0 |
| In the test program | its address and its interrupt | the same, and 150 lines that turn on the connector |
| Run | yes, emulated | yes, emulated |

| SMMU | QEMU's `virt` | QEMU's `sbsa-ref` |
|---|---|---|
| Main memory | from 1 GiB on, addresses of 32 bits | from 1 TiB on, addresses of 41 bits |
| Board part | none | none |
| Lines of proof for it | 0 | 0 |
| In the test program | its address, and the stream of the disk | the same |
| Run | yes, emulated | yes, emulated |

| Serial port | QEMU's `virt` | Raspberry Pi 5, its debug port |
|---|---|---|
| Controller | a PL011, revision r1p4 | the same model. The caller says that it is an r1p5 |
| Board part | none | none |
| Lines of proof for it | 0 | 0 |
| In the test program | its address, its interrupt and its clock | the same, and its identity |

| Random numbers | Raspberry Pi 4 | Raspberry Pi 5 |
|---|---|---|
| Controller | QEMU's model of an RNG200 | that of `rpi5_machine` |
| Board part | none | none |
| Lines of proof for it | 0 | 0 |
| In the test program | its address | its address |

On a real Versal board, high speed may need delays that its platform controller sets. That was not looked at.
