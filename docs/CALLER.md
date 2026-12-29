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
| C11 | If an SD card's slot was called `Switched`: after `Driver::new` and after each call, give the slot what `Driver::supply` says, before the next call. `Off` is no power and signals at 3.3 volts. If the slot is `Fixed`, hand over a card whose signals are at 3.3 volts |
| C12 | If an xHCI controller is a `Chip` that `keeps` upper halves, such as the uPD72020x: make sure that nobody, firmware included, gave it an address of 4 GiB or above since it last had no power |
| C13 | Say truthfully which chip a controller is: `Chip` for USB, `reach` in the `Board` for an SD card. Look in [`SOURCES.md`](SOURCES.md). The controller does not say it |
| C14 | Give the registers of an SD card's controller a way to pause: `Registers::with_pause`. It returns after at least as many microseconds as it is told, by a clock that runs whatever the device does. On Arm, put a `dsb` before looking at the clock |
| C15 | For a controller on PCI, such as NVMe: bring up the bridge and the link, give the controller's registers an address, and let it reach the memory (bits 1 and 2 of the Command register of its PCI configuration). Send its interrupt to where the driver is called: the pin, or one message for all queues. If it is a message, its address is the caller's, and no theorem covers it |
| C16 | If the bridge above such a controller has windows, as the Raspberry Pi 5's has, use them: `odo_drive_bridge::Windows::shut` before the link comes up, `open` for exactly the driver's memory before `Driver::new`, and `close` when the driver is done, when its controller did not stop (C9), and before the memory is used for anything else. Nobody else writes these registers. Without this a hostile device reaches all that the bridge lets through |
| C17 | If there is an SMMU of version 3 above a device, use it. Nobody else has its registers or the memory for its tables. Nothing behind it is at work when `odo_drive_smmu::shut` is called, and nothing is still on its way. Name each device by the number that the SMMU sees: the board's tables say how a PCI device's number becomes a stream. Have the port above each device check that number, and send requests between devices upwards (Access Control Services of PCI Express). Start a device's driver only when `opened` says so, and stop it before the device is cut off. Give the memory to nobody else before `Returned`. `shut` alone brings no memory back: what was on its way goes on |
| C18 | Give the registers of a serial port or of a random number generator to one driver and nobody else. **seLe4n itself prints on the debug port of a Raspberry Pi 5,** so either the kernel has it or this driver, never both. A program that prints from an error handler counts, too |

## The SD card driver

`odo_drive_sd::Driver` is the whole interface. All times are in microseconds, from a clock of the caller's.

1. Make a `Device` of `odo-drive-core`: the registers with the layout `Sdhci` and a pause (duty C14), those of the board part, the memory
   for descriptors and up to 15 ranges for buffers, each with its `Cache`. Memory for descriptors of 1,536 bytes is
   enough for the most buffers that a request can have.
2. `Driver::new` reads three registers and says whether the controller can be served, or why not. It takes a `Slot`,
   which says whether the slot can be switched. Its `Memory` of 1,432 words is the caller's, and no device may reach it.
3. Call `poll` at once, then at every interrupt and at the time that `wake` names. A new card is found
   by itself, and `card` says when it is ready. Without a card the driver looks again every second.
4. `submit` hands over a request. `Heard::finished` says how it ended. Its buffers belong to the
   device until `Heard::returned`, which can be later after a failure.

- **No buffer may lie across a multiple of 128 MiB,** by the addresses that the device uses. The driver refuses such a request.
  Cut the buffer there in two: the controllers of Synopsys do not go across it with one entry of their table (decision D62).
- **The interrupt can stay raised** after a call, while the card is at work. Leave it masked until the time that `wake`
  names, or until the next call, whichever the caller likes. Nothing is lost: the driver looks at the controller itself.
- **A card that is pulled out** is noticed at the next request, which fails. A caller that hears of it earlier, from
  the slot's own pin, can send a flush.
- **All registers are used as words of 32 bits,** because some controllers take nothing else. A caller that hands the accesses on, such as
  a program that stands between, has to let them through whole.
- **The driver pauses** for 10 microseconds after each write while a card starts, a few times in one call at most. It does not pause
  while requests run.
- **Signals at 1.8 volts** (`Slot::Switched`). A card that can runs in SDR104, at up to 208 MHz, or in SDR50, at up to
  100 MHz. A controller without SDR104, such as the Raspberry Pi 4's, runs it in SDR50. Every start of a card then begins without power for 50 milliseconds. The card gets power and signals of the right
  level by duty C11, and has up to 10 milliseconds to settle each time. If that is not kept, or the card or the wires
  do not bear it, the driver goes back to 3.3 volts after three tries. A controller that switches the slot by its own
  Power Control and Host Control 2 needs no help: then C11 is kept by doing nothing.
- **A card that firmware left at 1.8 volts** does not answer at 3.3. With a `Fixed` slot, cut its power before the first
  call. With a `Switched` one the driver asks for that itself.
- **After a failure** the driver starts the card again. `Card::number` tells whether it is still the same one. What a
  failed write left on the card is not known.
- **Not the driver's:** the switches of the slot, the pin that detects a card, and who may read or write which block.

## The USB driver

`odo_drive_usb::Driver` is the whole interface. All times are in microseconds, from a clock of the caller's.

1. If the controller is inside a DWC3, call `dwc3::prepare` once with the board's `Bits`. It makes the controller a host.
2. `registers` reads where the controller says that its registers are. Hand over only those of the xHCI standard: for a
   DWC3, the first `dwc3::START` bytes.
3. Make a `Device` of `odo-drive-core`: those registers, memory for rings of `rings_length` bytes, and one range for
   buffers of `data_length` bytes. The first begins at a page of the controller, the second at a multiple of 1,024. With disks the second has
   `data_length_with_disks` bytes and begins at a multiple of 65,536. If
   they need care for the cache, its lines divide 256 bytes.
4. `Driver::new` reads four registers and says whether the controller can be served, or why not. It takes a place of 80 words for each disk that is to be
   used at the same time, or none, the
   `Chip`, which is `Chip::STANDARD` for all that are not listed there, the ports to
   serve and how many devices each may have, hubs included: at most 32 together. Its `Memory` of 1,936 words is the
   caller's, and no device may reach it.
5. Call `poll` at once, then at every interrupt and at the time that `wake` names. Each act of a user goes to the
   function that is handed to `poll`, with the number of its device.

- **When a device goes away,** what it held goes up. A device that is plugged in again has a new number.
- **Disks.** `Act::Disk` has news of one, with the number of its device:
  1. `Ready` says how large its blocks are, how many it has, and where its buffer of 64 KiB is. Blocks have 512 to 4,096 bytes.
  2. Put the data of a write at the start of that buffer, and hand over a `Job` with `submit`. When it is `Accepted`, call `poll` at once. One request at a time can be open for each disk.
  3. `Done` or `Failed` says how it ended, and the buffer is the caller's again. The data of a read is at its start. After a failure the disk may have done a part.
  4. `NotReady` says that the disk is gone, or that its medium may be another one. Refuse nothing yourself: `submit` does, until the next `Ready`. Everything that was read before may be out of date then.
- **`Done` for a write** says that the disk has the data, not that they outlast a loss of power. That takes a `Flush`.
- **Name the ports for USB 3, too,** if there are to be disks: a disk of USB 3 answers only there. For the Raspberry Pi 5 that is `BOARD_WITH_DISKS`. A keyboard or a hub at the speed of USB 3 is left alone.
- **More disks than places:** the others are left alone until they are plugged in again.
- **The power of a port:** a disk that turns can take more than a port gives, and then comes and goes. The driver cannot see why.
- **A call returns after a fixed number of steps.** If there is more to do, `wake` says that the time is over already.
- **Interrupts.** The driver uses the first interrupter, and acknowledges it in `poll`.
- **After an error of the controller** the driver starts it again by itself. All devices get new numbers.
- **Not the driver's:** the power of the sockets, the way to the controller such as PCI, the layout of the keyboard,
  the repeating of a key that is held, the lights of a keyboard, who may hear a key, and who may read or write which block of a disk.

## The Ethernet driver

`odo_drive_net::Driver` is the whole interface. All times are in microseconds, from a clock of the caller's.

1. Turn the controller off (duty C1): write 0 to Network Control, and wait until bit 3 of Transmit Status is clear. Release
   the link chip from its reset, and let its clocks run.
2. Make a `Device` of `odo-drive-core`: the registers with the layout `Gem`, memory for rings of `rings_length` bytes,
   and one range for frames. The rings begin at a multiple of 16 and the frames at one of 64. Neither goes over a multiple
   of 4 GiB. The memory for rings is uncached unless the device snoops, see "Caches".
3. `Driver::new` reads three registers and says whether the controller can be served, or why not. It takes the board part
   and the `Settings`: how many requests can wait in each direction, the size of a buffer, and how long sending may
   take. Its `Memory` of 3,232 words is the caller's, and no device may reach it.
4. Call `poll` at once, then at every interrupt and at the time that `wake` names. `link` says when there is a link.
5. While there is one, `submit` hands over buffers. The memory for frames is divided into shares of the size of a buffer. One
   to receive is a whole share. A frame to send lies in one share, has 14 to 1,514 bytes and no checksum. `Finished` says how
   it ended, with the length, and `Returned` gives the buffer back.

- **When the link goes or something fails,** every request ends as failed, and the buffers come back once the controller has
  stopped. The driver then looks for a link by itself. Hand over buffers again when `link` names one.
- **A buffer can be used at once** when `Returned` names it, also within the function that hears it: it is refreshed before.
  After a `Fault` nothing more is said of the requests that are open, and all of them are over once duty C10 is done.
- **A frame that is sent well** has left the controller. Whether anybody got it is not known.
- **A link that goes** is noticed within about a second.
- **Everything is received,** also what is for others. The caller looks at the addresses. A frame with a wrong checksum
  is dropped by the controller.
- **Without buffers for receiving** frames are lost, as on any network.
- **Not the driver's:** the network addresses, the reset of the link chip, its clocks and its power, and who may send what.

**Not served:** the GEM in AMD's Zynq-7000 and in Microchip's older chips, if receiving has to be turned off and on again
when no buffer was left. Linux does that for them. Boards whose clock for sending has to be changed for each speed work only
at the speed for which the clock is set.

## The NVMe driver

`odo_drive_nvme::Driver` is the whole interface. All times are in microseconds, from a clock of the caller's.

1. Find the controller on PCI and get it ready (duty C15). It is quiet after its power came or after a reset of its function. If firmware used it, write 0
   to bit 0 of Controller Configuration at `0x14`, and wait until bit 0 of Controller Status at `0x1c` is clear.
2. Make a `Device` of `odo-drive-core`: the registers with the layout `Nvme`, as many as `registers_length` says for the word at 4, memory
   for rings of `rings_length` bytes, and one range for buffers. Both begin at a multiple of 4,096. Neither lies in the last 512 MiB of all
   64 bits of addresses. If they need care for the cache, its lines divide 256 bytes. It has no board registers.
3. `Driver::new` reads two registers and says whether the controller can be served, or why not. It takes a `Board`, which is `PLAIN` for all that are not in
   [`SOURCES.md`](SOURCES.md), and the `Settings`: the size of a block, how many entries the queue has, and how long a request may take. Its
   `Memory` of 640 words is the caller's, and no device may reach it.
4. Call `poll` at once, then at every interrupt and at the time that `wake` names. `blocks` says when the disk is ready, and how many blocks it has. `most`
   says how many bytes a request can move: 1 MiB, or less if the controller says so.
5. If `unfit` answers, the disk has blocks of another size, or keeps other bytes beside them. Begin again at 3 with the size that it names, or
   leave the disk alone.
6. `submit` hands over a request. Its buffer lies in the memory for buffers, begins at a multiple of 512, is as long as the blocks and shares nothing with one that is
   out. If the cache needs care, it is made of whole lines. `Finished` says how it ended, and `Returned` gives the buffer back.

- **Up to one request less than the queue has entries** can be open, in no order. A caller that needs one waits for the end of the first.
- **A flush** covers what was written by requests that were over when it was handed over (decision D76).
- **After a failure of the controller,** or when a request takes too long, all requests fail. The driver starts the controller again by itself, and
  the disk may be another one then: look at `blocks`. A single request that the disk refuses fails alone.
- **What a failed write left on the disk** is not known.
- **The interrupt** can come once more than needed. The driver lowers it by telling the controller how far it read the queue, and uses no register to mask it.
- **Not the driver's:** PCI, the power of the disk, partitions, who may read or write which block, and a normal shutdown.

## The windows of a bridge

`odo_drive_bridge::Windows` says what a device behind the bridge `pcie1` of a Raspberry Pi 5 reaches. It is proved that this is the memory of its driver and nothing else
(`Bridge.Promise`), if the bridge does what its registers say (assumption A10).

1. Hold the device in reset. Make a machine of the bridge's registers: `Alone(Registers::new(bridge, length, Bcm2712))`.
2. `Windows::shut` shuts all ten windows, whatever firmware had left there. Now bring up the link. The device reaches no memory.
3. `open` gets the memory for rings and the memory for buffers, by their bus addresses, as `Machine::rings` and `Machine::buffers` give them. All other memory is shut in the same call.
   A window has a power of two of bytes and begins at a multiple of that, and there are ten. If they do not suffice, the answer is `Refused::Windows` and
   all are shut. **Memory that begins at a multiple of its length, which is a power of two, takes one window.** 1.5 MiB at a multiple of 512 KiB takes two.
4. `close` cuts the device off. When it returns, the bridge has heard of it. What the device sent before may still be on its way to the memory: stop the driver first where that
   can be, and reset the link where it cannot, before the memory is used again.

- **Use the pin for the interrupt.** A message needs one more window, to a register of the processor's, and this opens none.
- **One device for each bridge.** Two behind one switch share its windows.
- **Give a disk nothing else in those pages.** Whatever lies in a range that is opened, the disk can read and change at any time.
- **On a board with an SMMU,** use that in place of the windows, or beside them: see "An SMMU".

## An SMMU

`odo_drive_smmu::Driver` is the whole interface, for a program that does nothing else (decision D84, duty C17). All times are in microseconds, from a clock of the caller's.

1. Make a `Device` of `odo-drive-core`: the first 4 KiB of the SMMU's registers with the layout `Smmu`, and memory for its tables of `rings_length` bytes, which begins at a multiple of `rings_alignment`.
2. Call `shut` until it says `true`. Now no device behind the SMMU reaches anything. Give up after a second.
3. `Driver::new` says whether the SMMU can be served, or why not. It takes the one range out of which devices are lent memory, how many bits an address has there, and the `Settings`. Its `Memory` of 264 words is the
   caller's, and no device may reach it.
4. Call `poll` at once, then whenever the time is over that `wake` names. There is no interrupt. With nothing to do, that time never comes.
5. When it is `ready`, `submit` a `Job::Lend` with a device's stream, the memory for its driver's rings and that for its buffers. When `opened` says so, that driver can start.
6. To take the memory back, stop the device's driver, then `submit` a `Job::Cut`. The memory is the caller's again at `Event::Returned`, for the ticket of the lending.

- **Whole pages.** Both ranges begin at a multiple of 4 KiB and have whole pages. Memory at multiples of 2 MiB or 1 GiB makes the SMMU look up less, and changes nothing else.
- **One thing at a time.** While memory is lent or taken back, a second request is refused. Ask `ready`.
- **Lending takes some hundred short calls,** 577 with the shortest first table, because the tables are written in small pieces.
- **If an SMMU does not answer in time,** all requests fail, also those that lent memory. Stop the drivers of all devices. The memory comes back later, when the SMMU has stopped and then shown that nothing is on its way any more. The driver starts it again by itself. Memory that never comes back stays the device's until the board is reset.
- **The depth.** The table takes 64 bytes for each stream, so 16 bits take 4 MiB. Streams beyond it are refused by the SMMU.
- **Use a device's pin for its interrupt.** A message would need a register's address, which is not memory that can be lent.

## A serial port

`odo_drive_serial::Driver` is the whole interface. All times are in microseconds, from a clock of the caller's.

1. Make an `Alone` of `odo-drive-core`: the 4 KiB of the port's registers with the layout `Pl011`. There is no memory to share.
2. `Driver::new` says whether the port can be served, or why not. `Wishes` has the port's clock in Hz, the speed, and what the port is, if the board's device tree says so (`arm,primecell-periphid`). Its `Memory` of 200 words is the caller's.
3. Call `poll` at once, then at every interrupt of the port, at the time that `wake` names, and when there is something new to send. At first the port sends what firmware left there, and then it is set up. `ready` says when.
4. `poll` takes the bytes that are to be sent, and answers how many of them the port has now. It takes 32 at most. Offer the others again with the next call. The characters that came go to `hear`, in order.

- **The format** is 8 bits without parity and one stop bit, without control of the flow.
- **Give the port's interrupt back after each call.** While nothing is offered it comes only for characters. The driver ends it itself.
- **Come in time.** After the interrupt there is room for 16 more characters, and for 8 in a port with short queues. What comes after that is lost, and `lost` of the next character says so.
- **The answer 0** is no error: there is no room yet. `wake` has a time for that case, too, because a port does not interrupt for room if its queue was hardly used.
- **What came before the port was set up** is thrown away.

## Random numbers

`odo_drive_random::Driver` is the whole interface.

1. Make an `Alone` of `odo-drive-core`: the 40 bytes of the chip's registers with the layout `Rng200`. `Driver::new` cannot fail. Its `Memory` of 88 words is the caller's, and it is secret.
2. `draw` puts up to 16 words into the caller's memory, and says how many. The chip has none in the first moments: it makes and throws away 262,144 bits. `wake` says when it is worth to ask again. There is no interrupt. A caller that wants
   nothing does not have to call.
3. `Drawn::Failed` says that the chip failed. The driver starts it again by itself, once in a second at most. If this happens again and again, tell somebody, and go on with the other sources.

- **Never use these words as they are.** Mix them with what other sources give, by a hash, and feed a generator that is made for keys. NIST's SP 800-90B and 90C say how. No theorem here says how much surprise a word has.
- **Take enough at the start.** What is drawn once can be used to seed a generator for each guest. Then no guest can empty the chip for the others.
- **Erase the words** after use. The driver has done so on its side.

## Caches

Descriptors ("rings") and data buffers are separate, because they need different care on a machine whose
devices do not snoop the caches:

| Memory | Uncached works | Cached, with clean and invalidate, works |
|---|---|---|
| Data buffers, all drivers | yes | yes, in whole cache lines |
| Rings of SDHCI, xHCI and NVMe | yes | yes. The driver's words and the device's never share a line |
| Tables of an SMMU | yes | yes. The SMMU writes nothing there. With `cached: true` it looks into the caches itself, and nothing has to be cleaned |
| Rings of the GEM | yes | **no**, with lines of 64 bytes |

The caller implements `Cache` of `odo-drive-core` for the kind of memory it gives: clean, and refresh, which
invalidates. `Same` is for memory that needs neither.

A GEM descriptor has 8 or 16 bytes, and the driver and the device both write it. Several share a cache
line. When the driver cleans the line to hand over one, it writes back its old copy of the others, and
can undo the device's mark that a frame came in. `Gem.Config.Valid` refuses such a configuration.

**For Odo's need X18 this means:** cleaning and invalidating the cache would be enough for the SD card, USB
and NVMe. Ethernet needs uncached memory for its rings.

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
  below that. The slot's power, the level of its signals and the pin that detects a card are outside of the
  controller: the caller's. They are pins 4, 3 and 5 of the block that the device tree calls `gio_aon`, with registers at
  `0x107d517c00`. Pin 4 is high for power, and pin 3 is high for 1.8 volts, which Linux gives 5 milliseconds to settle.
- **USB.** Two Synopsys DWC3 controllers. The board's four sockets hang from them without a hub between, so each has two
  ports for USB 2, and one for USB 3. The board part says that this one comes last, but in the emulated board it comes
  first. So take the numbers from the controller: its Supported Protocol capabilities, section 7.2 of the xHCI standard. A
  wrong number costs only that nothing is heard at a port. RP1's data sheet gives each 64 device slots
  and four interrupters. The registers that select host mode lie behind the standard ones.
- **Ethernet.** `raspberrypi,rp1-gem` with a separate link chip at address 1 of its management bus. A GPIO of
  RP1 holds the link chip in reset; releasing it is the caller's: GPIO 32, low for 5 milliseconds, then high. The
  registers are at `0x40100000` in RP1, and the interrupt is number 6. The controller's clock is RP1's system clock of 200 MHz,
  the one for sending has 125 MHz and follows the speed by itself, and the link chip offers all its speeds by itself after
  a reset. RP1's data sheet, read on 27 December 2026, says the same of the address and both clocks. It names the
  controller: GEM_GXL 1p09 with 64-bit addresses. Beside it, at `0x40104000`, is a block of RP1's own. After a reset its
  clock runs and follows the speed. It also has a mask for interrupts, which is 0 then. Linux does not use that block, so
  the driver does not either. If no interrupt comes, look at that mask. How many queues this GEM has, how far it reads ahead and whether it takes long addresses, the driver reads
  itself, and refuses what it cannot serve.

- **NVMe.** The disk is in the PCI Express connector, which the device tree calls `pcie1`. Its registers in the bridge are at `0x1000110000`. Bus address
  `0x10_0000_0000` leads to the RAM at 0, as with RP1, so take 40 bits for the addresses. The bridge's first interrupt line is 219 of the devices (251
  counted from 0). The firmware leaves this connector off unless it starts from it. `crates/odo-drive-test/src/pcie1.rs` turns it on, from what Linux does.
  Linux and the firmware open a window to all of the memory there. Shut it (duty C16).

## What is assumed of a Raspberry Pi 4

Read on 28 December 2026 in Linux 6.18: its device tree files, `sdhci-iproc.c`, `gpio-raspberrypi-exp.c` and `bcm2835-mailbox.c`. None
of it was checked on a board. Only the SD card is served so far.

- **The controller** is `brcm,bcm2711-emmc2`, with registers at `0xfe340000` and interrupt 126 of the devices (158 counted from
  0). It needs no board registers: use `bcm2711::BOARD` with `BoardRegisters::none()`, and 32 bits for the addresses.
- **Addresses.** On most of these chips the controller finds the memory at `0xc0000000`, and only the first GiB of it. So the
  device's address is the processor's with `0xc0000000` added (duty C2), and all memory for this device has to lie in that GiB. The later stepping
  C0 has the processor's addresses. The firmware writes into the device tree which it is: read `dma-ranges` of the
  node `emmc2bus`, and do not guess.
- **The slot** is switched by the firmware. The two pins belong to a chip that only the firmware reaches. Pin 6 of that chip is high for
  power, and pin 4 is high for signals at 1.8 volts, which Linux gives 5 milliseconds to settle. The caller asks through
  the mailbox at `0xfe00b880`, channel 8, with the tag `0x00038043` (set up a pin and its level) or `0x00038041` (its level only). The
  firmware counts these pins from 128 on, so they are 134 and 132. Its answer has 0 in place of the pin if all went
  well. `crates/odo-drive-test/src/pi4.rs` does it. A caller that must not reach the mailbox uses `Slot::Fixed`.
- **A card in the slot** is not reported: the board's device tree says that the pin for it cannot be used. The driver looks once a second.
- **Caches.** The controller does not snoop.
