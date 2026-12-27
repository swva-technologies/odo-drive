<!-- SPDX-License-Identifier: MIT -->
# What the models were compared with

A proof says what follows from the model of a controller. If a number is wrong in the model, the driver and the hostile test
alike, nothing in this repository shows it. That happened once (decision D61). So on 27 December 2026 every number was compared
with sources that this project did not write.

## Sources

| Source | Used for |
|---|---|
| Linux 6.18: `sdhci.h`, `sdhci.c`, `sd.c`, `mmc.h`, `sd.h`, the drivers `sdhci-of-*`; `macb.h`, `macb_main.c`; `xhci*.h`, `xhci*.c`, `core.h` of `dwc3`; `ch9.h`, `ch11.h`, `hid.h` | all three controllers, the card's commands and USB's requests |
| Raspberry Pi's Linux, branch `rpi-6.18.y`: `sdhci-brcmstb.c`, `rp1.dtsi` and what they use | the board parts |
| QEMU at the commit that `rpi5_machine` pins: `sdhci.c`, `sd.c`, `cadence_gem.c`, `hcd-xhci.c`, `dev-hub.c`, `dev-hid.c` | in what order a controller reads, and what it writes back |
| AMD's list of registers for the Zynq UltraScale+ | the design register of the GEM |
| The SD Host Controller Simplified Specification 3.00 and 4.20, in part | Transfer Mode, Command and the map of the registers |

Linux was read for facts, and none of its code is here. The card at 1.8 volts in `rpi5_machine` was written for this project, so it
was not taken as a source. Neither the xHCI standard nor a full manual of the GEM could be read.

## Result

- **318 values are equal.** A script worked out each one twice, from Linux's own definitions and by running the specifications in Lean:
  registers, bits, commands, codes of events, descriptors, contexts, dividers and the board parts. No number was wrong.
- **One rule was missing in the model of the SD card's controller:** the multiple of 128 MiB, decision D62.
- **The hostile tests** have their own copy of many numbers. These were compared by reading.
- **Bit 26 of a GEM's transmit descriptor,** a late collision, is in neither Linux nor QEMU. It ends a request with a failure and leads to no
  address.

## Controllers that do not follow their standard

The main theorem holds for a controller that does what `lean/OdoDrive/Hardware/` says (assumption A1). Linux has special cases for some that do
not. **None is on a board that has a board part here,** and none was tested. A driver cannot tell them apart by their registers, so
whoever adds a board has to look. This list is what was found in Linux 6.18, and it is not complete.

| Controller | What it does | What a caller has to do |
|---|---|---|
| SDHCI by Synopsys: Rockchip, Sophgo, T-Head, Nuvoton MA35D1, Microchip Sparx5, the two in RP1 that do not serve the card slot of the Raspberry Pi 5 | does not go across a multiple of 128 MiB with one entry | nothing beside cutting such buffers: the driver refuses them |
| SDHCI: some by Arasan, SpacemiT K1, Qualcomm MSM8916, Marvell Xenon AC5, some on PCI | says that it has long addresses, and Linux does not use them | hand over memory below 4 GiB only. Xenon AC5 has main memory from 8 GiB on, so it cannot be served |
| xHCI: ASMedia 1042A, 1142, 2142 and 3242, Renesas R-Car | the same | the same |
| xHCI: Renesas uPD720201 and uPD720202 (PCI devices 0014 and 0015) | keeps the upper halves of addresses that firmware wrote, over a reset, and mixes them with new ones | make sure that firmware never gave it an address above 4 GiB, or do not use it |
| xHCI: VIA VL805, as on the Raspberry Pi 4, and Zhaoxin 9202 and 9203 | reads ahead, past the end of a ring | not looked at closely. Behind each ring lies more of the memory for rings, but no theorem speaks of such a read |
| SDHCI: NXP eSDHC on i.MX, Samsung S3C, TI OMAP, Nvidia Tegra | some take the length zero for nothing, where the standard has 65,536 bytes | use buffers shorter than 64 KiB, or requests fail |

If such a controller is to be served, its rule goes into the model first, and then into the driver and the proof, as in decision D62.
