<!-- SPDX-License-Identifier: MIT -->
# What the models were compared with

A proof says what follows from the model of a controller. If a number is wrong in the model, the driver and the hostile test
alike, nothing in this repository shows it. That happened once (decision D61). So on 27 December 2026 every number was compared
with sources that this project did not write.

## Sources

| Source | Used for |
|---|---|
| Linux 6.18: `sdhci.h`, `sdhci.c`, `sd.c`, `mmc.h`, `sd.h`, the drivers `sdhci-of-*`; `macb.h`, `macb_main.c`; `xhci*.h`, `xhci*.c`, `core.h` of `dwc3`; `ch9.h`, `ch11.h`, `hid.h` | all three controllers, the card's commands and USB's requests |
| Linux 7.4: `xhci*.c`, `xhci*.h`, `sdhci*.c`, `sdhci*.h` | the list of controllers at the end |
| Linux 6.18: `sdhci-iproc.c`, `gpio-raspberrypi-exp.c`, `bcm2835-mailbox.c`, `bcm2711*.dts*` | the Raspberry Pi 4, on 28 December 2026 |
| Arm's manual DDI 0183G; Linux 6.18: `amba-pl011.c`, `iproc-rng200.c`; QEMU: `pl011.c`, `bcm2838_rng200.c` | serial ports and random numbers, on 28 December 2026 |
| Raspberry Pi's Linux, branch `rpi-6.18.y`: `sdhci-brcmstb.c`, `rp1.dtsi` and what they use | the board parts |
| QEMU at the commit that `rpi5_machine` pins: `sdhci.c`, `sd.c`, `cadence_gem.c`, `hcd-xhci.c`, `dev-hub.c`, `dev-hid.c` | in what order a controller reads, and what it writes back |
| Linux: `include/linux/nvme.h`, `drivers/nvme/host/core.c`, `pci.c`, `nvme.h`, and for the connector of the Raspberry Pi 5 `pcie-brcmstb.c`, `reset-brcmstb.c`, `reset-brcmstb-rescal.c` and `bcm2712.dtsi` of 6.18 | NVMe, on 28 December 2026 |
| QEMU at the commit that `rpi5_machine` pins, and 8.2.2: `hw/nvme/ctrl.c`, `include/block/nvme.h` | the same: when a controller takes a command, what it does with a doorbell, and what a reset clears |
| NVM Express: the base specification 2.0e in part, and the transport over PCI Express 1.0d | the same. Only the first 120,000 characters of the first could be read, so what comes later is known from Linux and QEMU |
| Linux 6.18: `arm-smmu-v3.c`, `arm-smmu-v3.h`, and QEMU at the commit that `rpi5_machine` pins: `hw/arm/smmuv3.c`, `smmu-common.c`, `smmuv3-internal.h` | the SMMU, on 28 December 2026 |
| Arm's standard of the SMMU, IHI 0070, edition H.a of 9 March 2026 | the same: the whole model, the driver and how an SMMU is shut |
| The xHCI standard, version 1.2 of May 2019, by Intel | what was added to the USB driver for disks, on 28 December 2026: Stop Endpoint and Disable Slot (4.6.4, 4.6.9), contexts of endpoints (6.2.3), transfers in bulk (4.11, 6.4.1) and the speeds of USB 3 |
| Universal Serial Bus Mass Storage Class, Bulk-Only Transport 1.0, of the USB Implementers Forum | the protocol of USB disks, whole |
| Linux 6.18: `include/scsi/scsi_proto.h`, `drivers/scsi/sd.c`, `include/linux/usb/storage.h`, `drivers/usb/storage/transport.c`. QEMU at the commit that `rpi5_machine` pins: `hw/usb/dev-storage.c`, `hw/scsi/scsi-disk.c`, `scsi/utils.c` | the same, and the SCSI commands in it |
| AMD's list of registers for the Zynq UltraScale+ | the design register of the GEM |
| The SD Host Controller Simplified Specification 3.00 and 4.20, in part | Transfer Mode, Command and the map of the registers |

Linux was read for facts, and none of its code is here. The card at 1.8 volts in `rpi5_machine` was written for this project, so it
was not taken as a source. A full manual of the GEM could not be read. The xHCI standard could not be read at first either, and was on 28 December 2026.

## Result

- **318 values are equal.** A script worked out each one twice, from Linux's own definitions and by running the specifications in Lean:
  registers, bits, commands, codes of events, descriptors, contexts, dividers and the board parts. No number was wrong.
- **One rule was missing in the model of the SD card's controller:** the multiple of 128 MiB, decision D62.
- **The hostile tests** have their own copy of many numbers. These were compared by reading.
- **Bit 26 of a GEM's transmit descriptor,** a late collision, is in neither Linux nor QEMU. It ends a request with a failure and leads to no
  address.

- **NVMe, added later:** its registers, commands, bits and orders were compared by reading, not by a script. The driver, the model and the stand-in share the author, so
  QEMU's disk is the only check from outside. It found one fault (decision D77). What a controller does when it is told to run while it is not yet
  stopped is not defined. The driver waits first, as Linux does.

- **The bridge of the BCM2712, added later:** the numbers of its registers and the codes of its sizes are those of `pcie-brcmstb.c` (`set_inbound_win_registers`, `brcm_pcie_encode_ibar_size`). They were
  compared by reading, and with the emulated bridge of `rpi5_machine`, which was built from the same file. No manual was found.

- **The SMMU, added later:** its registers, the fields of an entry, the orders and the order of the start were compared by reading. No number differs from Linux. Two things are done otherwise on purpose: Linux
  has a queue for events, and it forgets one entry at a time (decisions D86 and D89). For some of Arm's own SMMUs Linux works around faults (the MMU-600 before r2p0, the MMU-700). They are about translating in both stages, sharing
  tables with a processor, waking a processor and more than 64 orders in a row, and the driver does none of these. QEMU's SMMU has a fault of its own (decision D88).
- **The SMMU and Arm's standard.** The model was then compared with the standard itself, section by section: registers, entries, tables, orders, flushes, and what an SMMU may keep. Two things were
  wrong in version 0.1.18, in the model, the driver and the tests at once, and the comparison with Linux and QEMU had not shown them:
  - *An SMMU that says that it is off is not done* (sections 3.11 and 6.3.9.6). What it took in before goes on by the old tables. Only a flush ends that. The model took the word "off" for the end, so after a failure
    memory came back too early.
  - *What runs must not be changed again before the last change has taken effect* (section 6.3.9). Otherwise any of the values can be the one that counts. The driver told an SMMU to stop that had not begun yet, and
    `shut` did not look whether firmware's last change was over.
- **The SMMU, from 0.1.22, in a package of its own.** The model of the SMMU and of the bus moved to
  [`dma-isolation`](https://github.com/swva-technologies/arm-smmu-model), which seLe4n uses too (decision D105). There it was
  checked a second time against IHI 0070 H.a, fact by fact, with a table that an independent reader went over: its
  `docs/SOURCES.md`. Edition H.a is dated 6 March 2026, not 9 March as the row above says.

  Both are corrected (decision D91), and the model is stricter now. One smaller thing is, too: an entry has to say no shorter address than the SMMU can use, because older SMMUs may cut the size off there.

- **USB disks, added later:** the 31 and 13 bytes of the protocol were compared with its standard and with Linux and QEMU, by reading. The numbers of the eight SCSI commands, where their blocks and counts stand, and what the two questions
  about the size answer were compared with Linux and QEMU. No difference was found. The SCSI standards themselves cost money and were not read.
- **The xHCI standard showed a fault that Linux and QEMU had not** (decision D92): a slot was given back while its endpoints could still be at work. The model, the driver and the tests all lacked the rule. Only the parts of the standard that
  the list above names were compared with the model. The rest rests on Linux and QEMU, as before.

- **The PL011, added later:** its registers, the bits of a character, the order of the start, the levels of its queues, the formula for its speed and the length of its queues by revision were compared with Arm's manual DDI 0183 (issue G), by reading, and then with Linux and QEMU. No difference was found.
  Linux looks at the flag "full" before each byte. The driver counts instead (decision D101).
- **The RNG200, added later: there is no manual to compare it with.** Its registers, the order of the start and the bits for a failure are those of `iproc-rng200.c` in Linux 6.18, and the warm-up is that of the version in Raspberry Pi's Linux. There are two models of the chip, QEMU's own and one in `rpi5_machine`, which follows
  the same Linux driver. Both agree with that. What the register for the count of bits says, and that a word is gone after it was read, is known from there only.

## Controllers that do not follow their standard

Linux has special cases for some controllers. For those that concern memory, `lean/OdoDrive/Hardware/` says what they do, and the main
theorem holds for them with the right setting (decisions D65 to D69 and D78). **Only the BCM2711 is on a board that has a board part here,** and none was tested on
real hardware: only stand-ins that do the same. The drivers cannot tell them apart by their registers, so whoever adds a board has to
look. This list is what was found in Linux 6.18 and 7.4, and it is not complete.

| Controller | What it does | What a caller has to do |
|---|---|---|
| SDHCI by Synopsys: Rockchip, Sophgo, T-Head, Nuvoton MA35D1, Microchip Sparx5, the two in RP1 that do not serve the card slot of the Raspberry Pi 5 | does not go across a multiple of 128 MiB with one entry | nothing beside cutting such buffers: the driver refuses them |
| SDHCI: some by Arasan, SpacemiT K1, Qualcomm MSM8916, Marvell Xenon AC5, AMD's for eMMC, Realtek's on PCI | says that it has long addresses, and Linux does not use them | say `reach: 32` in the `Board`. The driver then takes only memory below 4 GiB. Xenon AC5 has main memory from 8 GiB on, so it cannot be served |
| xHCI: ASMedia 1042A, 1142, 2142 and 3242, Renesas R-Car | the same | say `Chip::SHORT`. The rest is the same |
| xHCI: VIA VL805, as on the Raspberry Pi 4 | uses 36 bits of an address, and says that it takes 64 (Linux 7.4; 6.18 does not have it) | say `Chip::VL805`. The driver then takes only memory below 64 GiB |
| xHCI: Renesas uPD720201 and uPD720202 (PCI devices 0014 and 0015) | keeps the upper halves of addresses over a reset, and mixes them with new ones | say `Chip::UPD72020X`, and keep duty C12 of [`CALLER.md`](CALLER.md): nobody gave it an address of 4 GiB or above since it last had no power |
| xHCI: the VL805 again, and Zhaoxin 9202 and 9203 | reads up to 4 entries ahead, past the end of a ring | nothing. Every controller may do that in the model, up to 256 entries |
| SDHCI: Broadcom BCM2711, the Raspberry Pi 4 | takes only accesses of 32 bits, and loses a write that comes within two periods of the card's clock after another to the same register | nothing beside a pause (duty C14): the driver does so on every controller (decisions D68 and D69) |
| SDHCI: NXP eSDHC on i.MX, Samsung S3C, TI OMAP, Nvidia Tegra | some take the length zero for nothing, where the standard has 65,536 bytes | use buffers shorter than 64 KiB, or requests fail |
| NVMe: Amazon's, PCI vendor `1d0f`, devices `0061`, `0065`, `8061`, `cd00`, `cd01` and `cd02` | uses 48 bits of an address | say `NITRO`. The driver then takes only memory below 256 TiB |
| NVMe: O2 Micro, PCI `1217:8760`, as in some Steam Decks | seems to take the last address in a page of a list for that of another list, also when it is not | nothing: the driver's lists never reach that place (decision D78). Only a real disk can show that this is all |

**What the settings do not cover.** Linux notes that the uPD72020x can make further accesses when its registers are changed while it
stands still, and does not say where they go. The model has no such accesses. Below 4 GiB with duty C12 they should reach nothing that
the chip was not given, but that is a guess and not proved.

If another such controller is to be served, its rule goes into the model first, and then into the driver and the proof, as in decision D62.
