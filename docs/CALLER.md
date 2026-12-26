<!-- SPDX-License-Identifier: MIT -->
# The caller's side

What a program has to do that uses these drivers, and what is taken for granted on the first board. The
theorems hold only if the duties are kept.

## Duties

| | Duty |
|---|---|
| C1 | Hand over a controller that is quiet: GEM with receiving and sending off, xHCI standing still, SDHCI with no command running. The first thing a driver can do comes too late for a transfer that firmware left running |
| C2 | Give each device memory that nothing else uses, with its bus addresses. The bus address may differ from the processor's |
| C3 | Say truthfully whether the device snoops the caches, and what the cache line size is |
| C4 | Give access to that memory in the way the configuration states. See "Caches" |
| C5 | Hand over the registers of the controller, and apart from them those of the board part, both mapped as device memory |
| C6 | Tell the time, never backwards, in microseconds, and call when the time is due that the driver names. Without that no limit on time holds |
| C7 | Do not touch a buffer between giving it to a driver and getting it back |
| C8 | Treat what is in a buffer as hostile |
| C9 | When a driver says that its controller did not stop, cut the controller's power or reset it by other means before that memory is used for anything else |
| C10 | When a driver answers with a `Fault`, stop the device by other means and start the driver again. The proofs rule a fault out, so one means that a duty was not kept or that the Rust part has a bug |

## The SD card driver

`odo_drive_sd::Driver` is the whole interface. All times are in microseconds, from a clock of the caller's.

1. Make a `Device` of `odo-drive-core`: the registers with the layout `Sdhci`, those of the board part, the memory
   for descriptors and up to 15 ranges for buffers, each with its `Cache`. Memory for descriptors of 1,536 bytes is
   enough for the most buffers that a request can have.
2. `Driver::new` reads two registers and says whether the controller can be served, or why not. Its `Memory`
   of 1,432 words is the caller's, and no device may reach it.
3. Call `poll` at once, then at every interrupt and at the time that `wake` names. A new card is found
   by itself, and `card` says when it is ready. Without a card the driver looks again every second.
4. `submit` hands over a request. `Heard::finished` says how it ended. Its buffers belong to the
   device until `Heard::returned`, which can be later after a failure.

- **The interrupt can stay raised** after a call, while the card is at work. Leave it masked until the time that `wake`
  names, or until the next call, whichever the caller likes. Nothing is lost: the driver looks at the controller itself.
- **A card that is pulled out** is noticed at the next request, which fails. A caller that hears of it earlier, from
  the slot's own pin, can send a flush.
- **After a failure** the driver starts the card again. `Card::number` tells whether it is still the same one. What a
  failed write left on the card is not known.
- **Not the driver's:** the slot's power, the pin that detects a card, and who may read or write which block.

## Caches

Descriptors ("rings") and data buffers are separate, because they need different care on a machine whose
devices do not snoop the caches:

| Memory | Uncached works | Cached, with clean and invalidate, works |
|---|---|---|
| Data buffers, all drivers | yes | yes, in whole cache lines |
| Rings of SDHCI and xHCI | yes | yes. The driver's words and the device's never share a line |
| Rings of the GEM | yes | **no**, with lines of 64 bytes |

The caller implements `Cache` of `odo-drive-core` for the kind of memory it gives: clean, and refresh, which
invalidates. `Same` is for memory that needs neither.

A GEM descriptor has 8 or 16 bytes, and the driver and the device both write it. Several share a cache
line. When the driver cleans the line to hand over one, it writes back its old copy of the others, and
can undo the device's mark that a frame came in. `Gem.Config.Valid` refuses such a configuration.

**For Odo's need X18 this means:** cleaning and invalidating the cache would be enough for the SD card and
USB. Ethernet needs uncached memory for its rings.

This follows from the layout of the descriptors. It was not seen on a board.

## What is assumed of a Raspberry Pi 5

Read on 26 December 2026 in Raspberry Pi's Linux 6.18 (its device tree files and drivers) and RP1's data
sheet. None of it was checked on a board.

- **PCIe.** USB and Ethernet sit in the chip RP1, behind the root complex that the device tree calls
  `pcie2`. Its firmware has brought up the link, given RP1's registers their addresses, enabled RP1 to
  write to memory, and left it so. For the firmware this is `pciex4_reset=0` in `config.txt`.
- **Addresses.** `pcie2` maps bus address `0x10_0000_0000` to RAM at 0, for 64 GiB. So RP1's devices need
  addresses of more than 32 bits. Bus addresses 0 to 4 MiB lead to RP1 itself.
- **Interrupts** of RP1 come as MSI-X. The caller sets them up and passes them on.
- **Caches.** No device tree file for the board says `dma-coherent`, so no device is taken to snoop.
- **SD card.** `brcm,bcm2712-sdhci` has its standard registers and, apart from them, a block of the
  board's own. Linux keeps the card's clock at 400 kHz or above, because register writes may get lost
  below that. The slot's power, its 1.8 V supply and the pin that detects a card are outside of the
  controller: the caller's.
- **USB.** Two Synopsys DWC3 controllers. RP1's data sheet gives each two ports, 64 device slots
  and four interrupters. The registers that select host mode lie behind the standard ones.
- **Ethernet.** `raspberrypi,rp1-gem` with a separate link chip at address 1 of its management bus. A GPIO of
  RP1 holds the link chip in reset; releasing it is the caller's. How many queues this GEM has, and
  whether it reports long addresses, has to be read from the board before step 5.
