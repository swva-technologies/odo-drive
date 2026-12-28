<!-- SPDX-License-Identifier: MIT -->
# The Raspberry Pi family

**The maintainer paused steps 12 to 16 on 28 December 2026.** Other kinds of controllers come first: [`PLAN.md`](PLAN.md).

Which Raspberry Pis the drivers serve, what each still needs, and how that is built. The steps are numbered on from
[the plan](PLAN.md), which has their status. The maintainer asked on 27 December 2026 for the Pi 4 next, and then the whole family.
The rules of the plan hold: a driver is for a kind of controller, no theorem names a board, and a step starts when the one
before is merged.

## What each board has

From the device trees and drivers of Linux 7.4. "Served" means by a driver that exists. No driver has run on a real board.

| Board | Processor | SD card slot | USB sockets | Wired network |
|---|---|---|---|---|
| Pi 5 | BCM2712, Cortex-A76 | SDHCI: served | two DWC3 with xHCI, in RP1: served | GEM, in RP1: served |
| Pi 4 B, Pi 400 | BCM2711, Cortex-A72 | SDHCI (`bcm2711-emmc2`): served | xHCI (VIA VL805, on PCIe): step 12 | GENET version 5: step 13 |
| Compute Module 4 | the same | the same, if it has no soldered memory | an xHCI in the chip (step 12), or a DWC2 (step 15) | GENET: step 13 |
| Pi 3 B, Pi 2 B version 1.2 | BCM2837, Cortex-A53 | SDHCI without DMA (`bcm2835-sdhci`): step 14 | DWC2: step 15 | LAN9514, a USB device: step 16 |
| Pi 3 B+ | the same | the same | the same | LAN7515, a USB device: step 16 |
| Pi 3 A+, Zero 2 W, Compute Module 3 | the same | the same | the same | none |
| Pi 1, Zero, Zero W, Pi 2 B before version 1.2 | BCM2835 and BCM2836, 32 bits | the same | the same | LAN9512 or LAN9514, or none |

The Pi 500 and the Compute Module 5 have the Pi 5's chips, by Raspberry Pi's own description. Linux 7.4 has no device tree for them, so
their link chip, clocks and pins have to be looked up before they are called served.

**The 32-bit boards are not planned** (decision D63). Odo and seLe4n run on 64-bit processors only. Their controllers are those of the Pi 3, so
steps 14 to 16 would carry over. They need a second target for the build and for the tests.

**Not planned either, unless the maintainer asks:** the soldered memory of the Compute Modules, which is eMMC and takes other
commands than an SD card; Wi-Fi; NVMe on PCIe; and the Pi 5's own USB-C port.

**The drivers are not all that Odo needs on a Pi 4.** seLe4n supports only the Pi 5 so far, and has to learn the board first.

## What was found

| Finding | Source | What it means |
|---|---|---|
| The Pi 4's SDHCI takes only accesses of 32 bits. The driver uses 8 and 16 bits for most registers | `sdhci-iproc.c` | One write then hits two registers at once, such as Transfer Mode and Command, and the model has to say so. Step 11 settled it: the driver uses only such words, on every controller (decision D68) |
| It can lose the second of two writes to one word that follow each other within a few clocks of the card | the same | Block Size with Block Count, and Transfer Mode with Command, are written together, and a pause follows each write while the clock is slow (decision D69) |
| It says version 3.00, ADMA2, addresses of 32 bits, 100 MHz, SDR50 and DDR50, but not SDR104 | Capabilities `0x45ee6432` and `0x0000a525`, from the log of a user's Pi 4 | The judge accepts it. Up to 0.1.14 the driver tried 1.8 volts only where there is SDR104, so it would have stayed at 50 MHz. Now it takes SDR50 there (decision D70) |
| On some revisions it reaches only the first 1 GiB of memory, at the bus addresses from `0xc0000000` on | `bcm2711.dtsi` | The caller's to keep (duty C2). The firmware writes the true range into the device tree |
| What is behind the Pi 4's PCIe reaches only the first 3 GiB | the same | The same |
| The VL805 reads up to four entries past the end of a ring, and cannot use addresses from 64 GiB on although it says that it can | `xhci-pci.c`, the second since after Linux 6.18 | Step 10 settled both: every xHCI may read ahead in the model, and `Chip::VL805` says how far it reaches. The Pi 4 has at most 8 GiB, so the second matters on other boards |
| After a reset of PCIe, the VL805 may need its firmware loaded, which the Pi's own firmware does when asked | `reset-raspberrypi.c` | The caller's, before the driver starts |
| GENET has its descriptors in its own registers, 256 for each direction, and not in main memory | `bcmgenet.h` | No ring in shared memory, so no cache care for one, and no descriptor that changes under the driver. Each descriptor costs accesses to registers |
| The SDHCI of the Pi 3 and older has no DMA, and its Capabilities register reads as zero | `sdhci-iproc.c`, and the notes of the UEFI firmware for the Pi | The processor moves each word. The device gets no address at all, so nothing can go astray. The board part has to say what the controller can do |
| The same slot can be switched to a second controller, SDHOST, which follows no standard. Linux uses that one, to keep the SDHCI for Wi-Fi | `bcm2835.c` in `drivers/mmc/host` | Not needed. It would be needed for Wi-Fi beside the card |
| In the way that Linux uses a DWC2 on these boards, it has no list of work in memory. Each of its channels has one address in a register, and the driver starts every single transfer | `dwc2/hw.h`, `hcd.c` | The main theorem is simple there, and the timing is not |
| A keyboard behind a fast hub needs split transfers, whose second half has to follow within a few steps of 125 microseconds. The sockets of the Pi 2 B, 3 B and 3 B+ are all behind such a hub | `dwc2/hcd_queue.c` | A program under a virtual machine monitor may be too late. This is the largest risk in the family |

## Machines for the tests

QEMU 11.2 has a Pi 4 and a Pi 3, and `rpi5_machine` builds that QEMU. On 27 December 2026 Debian's kernel 6.12 ran on both with
QEMU 11.2.0 as released. "Seen" is what Linux did there. None of our drivers had run on either then. Since step 11 the one for SD cards runs on `raspi4b`.

| Controller | First machine | Second machine | Seen | What is missing |
|---|---|---|---|---|
| SDHCI of the Pi 4 | `raspi4b` | those of step 3 | Linux read a card, without DMA. This driver runs, with it | In QEMU as released, this SDHCI has no ADMA2, says other capabilities than the real one, takes any width of access, and gets no card from `-drive if=sd`. `rpi5_machine` has had all of it since commit `38a9344` |
| xHCI behind the Pi 4's PCIe | `raspi4b` with `qemu-xhci` | those of step 4 | Linux found a keyboard | QEMU has no VL805. Its PCIe has one fixed window, at PCI address `0xc0000000`, and no MSI |
| GENET | `raspi4b` | **none** | Linux got an address by DHCP | The model always writes the whole buffer, with a status block of 64 bytes and 2 more in front of the frame |
| SDHCI without DMA | `raspi3b` | `raspi4b` as it is | on `raspi4b` as above. On `raspi3b` Linux used SDHOST | On `raspi3b` the pins of the slot have to be switched first |
| DWC2 | `raspi3b` | `raspi4b`, at another address | Linux found a hub, a keyboard and a network device on `raspi3b`. On `raspi4b` it started the controller | The model ignores split transfers, and its hub is a slow one, so that nothing needs them |
| LAN9514, LAN7515 | **none** | **none** | | QEMU has neither. Its own USB network device speaks another protocol |

**GENET breaks the rule of two machines.** Only the BCM2711 has one among the boards that QEMU knows. Step 13 therefore uses
`raspi4b` twice: as a Pi 4 and as a Compute Module 4, whose link chip has another address. The hostile stand-in and a real Pi 4 have to
show the rest.

The changes to `raspi4b` and `raspi3b` go into `rpi5_machine`, each as a pull request of its own, as in step 7.

## Step 10 comes first

It is not part of this plan: the chips of [`SOURCES.md`](../docs/SOURCES.md) as proved settings. Step 12 needs what it says of the VL805:
how many bits of an address it can use, which is `Chip::VL805`, and that it reads past the end of a ring, which now every xHCI may do.

## Step 11: SD card on the Pi 4

| Row | Work | Needs |
|---|---|---|
| 11.1 | `rpi5_machine`: the Pi 4's SDHCI with a card, ADMA2, the real capabilities, and only accesses of 32 bits | |
| 11.2 | The model: one write to a word that holds two or more registers. The promise `writes_known` speaks of whole words. Planned was a field of the configuration for the way of access. It was not needed (decision D68) | |
| 11.3 | The driver and its core: registers that share a word are written together, and a pause after a write while the card's clock is slow, with proof | 11.2 |
| 11.4 | SDR50 where a controller has no SDR104. This changes decision D50 | 11.3 |
| 11.5 | The board part `bcm2711`, and in `docs/CALLER.md` how a Pi 4 switches its slot: by its firmware | 11.3 |
| 11.6 | Tests on `raspi4b`, and again on the Pi 5 and Versal. Instruction counts for the Pi 5 must not grow by more than 3 in 100 | 11.1, 11.4, 11.5 |
| 11.7 | The board test for a Pi 4: the program starts on both boards, and the SD card's part runs | 11.6 |

All of it is built. The test on a real Pi 4 ([`BOARD_TEST.md`](../docs/BOARD_TEST.md)) has not been run.

**What it costs.** Instructions under QEMU, `cargo xtask image`, on 28 December 2026. They are no times.

| | Before | After |
|---|---|---|
| Judge the controller, once at the start, with its accesses | 4,722 | 4,747 |
| Take a read or write in 1 buffer, by the core, with care for the cache | 310 | 310 |
| From the interrupt to the end of such a read | 306 | 304 |
| Read 4 KiB, by the whole driver | 1,845 | 1,564 |
| The bare accesses in that | 432 | 112 |

A request takes one register write less, and all registers have one width now, so finding a register costs less. The start of
a card has 57 writes at 3.3 volts and about 65 at 1.8, each with a pause of 10 microseconds. Beside that a start takes 10 milliseconds or more at 3.3 volts, and
70 or more where the slot is switched.

The Rust versions of the cores that are measured beside them are no longer inlined, as the cores are not. Before, a change in one file
moved the counts of others by a tenth.

## Step 12: USB on the Pi 4

No new driver. The one for xHCI serves the VL805 with the setting of step 10.

| Row | Work | Needs |
|---|---|---|
| 12.1 | The board part for the VL805, with `Chip::VL805` of step 10 | step 10 |
| 12.2 | A start for the test program on `raspi4b`: the PCIe window, and an interrupt by a wire | |
| 12.3 | Tests there: keyboard, mouse, hub, plugging in and out | 12.1, 12.2 |
| 12.4 | In `docs/CALLER.md`: the firmware of the VL805, the first 3 GiB, and what is assumed of the PCIe link | |
| 12.5 | A board part for the xHCI in the BCM2711 itself, for the Compute Module 4. It shares its wires with the DWC2, and the caller chooses one. Nothing emulates it, so only a board shows whether it works | 12.1 |
| 12.6 | The board test for USB on a Pi 4 | 12.3 |

## Step 13: Ethernet on the Pi 4

A new controller, with its own model, judge, driver, core and proofs. It is as large as step 5, less the rings in shared memory.

| Row | Work | Needs |
|---|---|---|
| 13.1 | The small interface to the caller, which only the GEM has so far, becomes one that two families meet: what is promised of a port moves from `Gem` to `Ethernet`, unchanged in meaning | |
| 13.2 | What a GENET follows: descriptors in registers, 17 rings of which one is used, addresses of 40 bits, what is written in front of a frame, and when it has stopped. What its registers hold at the start counts as anything | |
| 13.3 | The core that judges it. Only version 5 is served: nobody asked for others | 13.2 |
| 13.4 | The driver as a specification, with proof of `Driver.Promise` and the promises of 13.1 | 13.1, 13.2 |
| 13.5 | Its core and proof | 13.4 |
| 13.6 | The crate for it, with the board parts of the Pi 4 and the Compute Module 4: the link chip and the delay of its clock | 13.5 |
| 13.7 | Tests on `raspi4b` as both boards, and a hostile stand-in | 13.6 |
| 13.8 | Measurements against a direct Rust version and against the GEM. Accesses to registers are counted apart, because here they take the place of memory | 13.7 |
| 13.9 | The board test, with a search for frames that are written after the controller says that it has stopped. Linux waits 10 milliseconds between stopping to send and stopping to receive | 13.7 |

**After this step the Pi 4 is whole,** and Odo gets a new commit to pin.

## Step 14: SD card without DMA

For the Pi 3, the Zero 2 W and every other SDHCI controller without ADMA2. It is the same driver with another way to move blocks.

| Row | Work | Needs |
|---|---|---|
| 14.1 | Two new actions: move words from the data register into a lent buffer, and back. The promise beside them: only inside a buffer of an open request, and never more than it holds. This adds to `Promises/Spec.lean` and takes nothing away | |
| 14.2 | In the model, a command without DMA touches no memory. The promise `confined` then says that the controller reaches nothing | |
| 14.3 | What the board part says stands in for a Capabilities register that reads as zero | |
| 14.4 | The driver, its core and proof | 14.1 to 14.3 |
| 14.5 | Tests on `raspi3b` and on `raspi4b`, where ADMA2 is turned off | 14.4 |
| 14.6 | Measurements: the processor's work for each block, beside that with ADMA2. The maintainer decides whether it is good enough | 14.5 |

## Step 15: USB on a DWC2

For all sockets of the Pi 3 and older. A new controller under the same devices, hubs, keyboards and mice.

| Row | Work | Needs |
|---|---|---|
| 15.1 | **First, whether it can work.** A small test program on a real Pi 3 B, not proved, that measures how late a transfer may be and how many interrupts a second a keyboard behind the board's own hub needs. The maintainer sees the result before anything else of this step is built | |
| 15.2 | `rpi5_machine`: a fast hub, and split transfers in the DWC2 with their limits of time | 15.1 |
| 15.3 | The orders between the two USB cores (decision D34) lose what is only xHCI's, such as slots and contexts. The proofs of `Usb.Machine.Promise` stay | |
| 15.4 | What a DWC2 follows: an address and a length for each channel, and when a channel has stopped | |
| 15.5 | The judge, the driver, its core and proof | 15.3, 15.4 |
| 15.6 | Tests on `raspi3b` and `raspi4b`, and hostile devices | 15.2, 15.5 |
| 15.7 | Measurements, with the interrupts for each second, and the board test | 15.6 |

If 15.1 shows that split transfers come too late, the ways on are fewer promises to slow devices, help from the kernel, or an end here. That is the
maintainer's to choose.

## Step 16: the wired network of the Pi 2 and Pi 3

It widens the brief, which has USB for hubs, keyboards and mice only (decision D64).

| Row | Work | Needs |
|---|---|---|
| 16.1 | `rpi5_machine`: a LAN9514 and a LAN7515 as USB devices | |
| 16.2 | Bulk transfers in both USB controllers. The device can then also be tried on xHCI | step 15 |
| 16.3 | The reader of what the LAN9514 packs into a transfer: several frames, each with a header that is hostile input. It meets the interface of 13.1 | 13.1 |
| 16.4 | The device's start, link state, and sending, with proof | 16.2, 16.3 |
| 16.5 | The same for the LAN7515, whose packing and registers are others | 16.4 |
| 16.6 | Tests, measurements and the board test | 16.1, 16.5 |

## What only real boards can show

A Pi 4 is needed from step 11 on, and a Pi 3 B for step 15.1, before that step is built. No emulator shows the
timing of the card, a write that comes late, the caches, the delay of the link chip's clock, or whether a split transfer comes in time.
