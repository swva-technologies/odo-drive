<!-- SPDX-License-Identifier: MIT -->
# The tests on a real board

QEMU shows that the driver talks to a controller as the standard says. It cannot show timing, the electrical
side, caches, or a write that comes late. These tests are for a Raspberry Pi 5, and nobody has run them yet.
There is one for the SD card, one for USB, one for Ethernet and one for an NVMe disk. That for the SD card also runs on a Raspberry Pi 4: see
[below](#the-sd-card-on-a-raspberry-pi-4).

## The SD card

**The card in the slot loses its first 4 GiB.** Use one with nothing on it that matters.

### What is needed

- a Raspberry Pi 5 that can start from a USB stick;
- a serial cable for its three-pin debug connector, at 115,200 baud;
- an SD card of 8 GB to 2 TB, and a USB stick with a FAT partition that holds the Pi's firmware files.

### Prepare

1. `cargo xtask board` makes `target/board/kernel_2712.img` and `target/board/card.img`, among others.
2. Write the second to the card with `dd`, as it is. It has no partitions, so the Pi goes on to the USB stick.
3. Copy the first to the USB stick, beside a `config.txt` with these lines:

   ```text
   arm_64bit=1
   kernel=kernel_2712.img
   kernel_address=0x200000
   os_check=0
   enable_uart=1
   uart_2ndstage=1
   ```

Before the first run, note what the two registers of the board part hold: `0x1000fff444` and `0x1000fff5ac`, with
`devmem` or a debugger under Raspberry Pi OS. Linux changes single bits of them. The driver writes the whole words `2`
and `0x80000000`. **If other bits are set there, stop** and add what was found to
[the board part](../crates/odo-drive-sd/src/board.rs).

### Run

Turn the Pi on. The serial port says:

| Line | Means |
|---|---|
| `lists of actions: … vectors agree` and `SD card driver: … vectors agree` | the cores do on this processor what the specification says |
| `hostile devices, …` | so does the rest |
| `a card with … blocks, with addresses of 40 bits` | the card started, and its size is right. Compare it with the label |
| `its signals are at 3.3 volts` | the first round does not use the switches of the slot |
| `… with addresses of 32 bits` | every read, write, flush and refusal was right with long addresses, and the card started again |
| `its signals are at 1.8 volts, tuned for SDR104` | the card changed its signals, and the controller was tuned. `SDR50` is right for a slower card. **`High` or 3.3 volts here means** that the card cannot, or that it failed three times: try another card, and write it down |
| `take the card out` | the same with short addresses, at 1.8 volts. **Pull the card within a minute** |
| `put the card back` | the driver noticed. **Put it back within three minutes** |
| `the card was found again, Low` | and is at 1.8 volts again. `High` is 3.3 |
| `50 requests were stopped, … and none wrote later` | see below |
| `all is well` | the end |

Any other line that ends the run names what went wrong. Then put the card into a computer and run
`cargo xtask card /dev/…`. It compares the card with what must be on it, and only reads.

**At 1.8 volts** no emulator can show whether the pins switch the slot, whether the times suffice, whether the controller
finds the right moment to listen, and whether the wires carry 200 MHz. If blocks are read wrongly in this round and not in
the first, the mode must not be used on this board: `Slot::Fixed` turns it off.

**The late write** is assumption A3 of the [threat model](THREAT_MODEL.md): when the controller says that it has
stopped, it no longer writes. The program stops 50 reads by a reset, each a little later than the one before. When the
buffers are back, it looks at them, waits 2 milliseconds and looks again. The line says how many reads had moved
something. If that is 0, the test showed nothing. If a write came late, the driver must not be used on this
board, and the maintainer has to know.

### Still to measure on the board

The program does not do these. They need the caches on, and a caller.

- the time and the processor load of reads and writes of 4 KiB, 64 KiB and 1 MiB;
- the cache operations, with the memory cached and with it uncached;
- a day of requests without an error, also at 1.8 volts, with the board getting warm: the driver tunes the controller only
  when a card starts;
- how often the driver falls back to 3.3 volts;
- a card of each kind at hand, one of them older than 2010, which must be refused or work.

Write what was seen into [`HANDOVER.md`](HANDOVER.md), with the board's revision, the firmware's version and the
card's name.

## The SD card on a Raspberry Pi 4

The same program, and the same loss of the card's first 4 GiB. It finds out by itself on which board it runs.

What is needed is a Raspberry Pi 4 B that can start from a USB stick, and a serial cable for the pins 8 (it sends) and 10 (it
hears) of the header, with 3.3 volts and never 5, and pin 6 for ground.

1. Prepare the card and the stick as above. On the stick there also have to be `start4.elf`, `fixup4.dat`, the board's device tree `bcm2711-rpi-4-b.dtb`
   and `overlays/disable-bt.dtbo` of the firmware's files.
2. Add one line to the `config.txt`: `dtoverlay=disable-bt`. It puts the serial port that the program uses on the pins. Without it that port belongs to
   Bluetooth, and nothing is seen.
3. Turn the Pi on. The lines are those of the table above, but for these:

| Line | Means |
|---|---|
| `the controller finds the memory at 0xc0000000` | an older stepping of the chip. On the newest it is `0x0`. The firmware's device tree says which. **Write it down** |
| `no device tree says where …` | the file is missing on the stick, or the firmware did not hand it over. The program stops |
| `the firmware does not answer`, `the firmware refused a pin` | the slot cannot be switched in this way. Everything about 1.8 volts then waits for the maintainer |
| `a card with …, with addresses of 32 bits`, in every round | this controller has no longer ones |
| `its signals are at 1.8 volts, tuned for SDR50` | right for this board, which has no SDR104. **`High` or 3.3 volts here** means the same as above |

A real Raspberry Pi 4 is the only one that can show whether the pauses suffice (decision D69). If they do not, the card does not start, or starts
only at times. On either board it also shows whether the controller takes words of 32 bits everywhere (decision D68). The Raspberry Pi 5's Linux
does not use it so.

The programs for USB, Ethernet and NVMe refuse to run on a Raspberry Pi 4.

## USB

This one loses nothing. It needs the serial cable, a USB keyboard, a USB mouse, and one or two hubs. The Pi has to start
from its own SD slot, because the USB sockets are part of the test.

1. `cargo xtask board` makes `target/board/usb/kernel_2712.img`. Put it on an SD card with a FAT partition that holds the
   Pi's firmware files, beside the `config.txt` from above with one more line: `pciex4_reset=0`. With it the firmware
   leaves the way to the chip RP1 open.
2. The test uses the first of the two controllers only. Plug the keyboard into any socket. If the program asks for a key
   four times and hears none, the socket may belong to the other controller: try the next one.
3. Turn the Pi on, and do what the serial port asks for. It waits a minute for each. For shift and 5, press shift first.

| Line | Means |
|---|---|
| `the registers are nowhere` or `no global registers` | the way to RP1 is not open |
| `the controller was refused`, after a reason | the controller says something of itself that was not expected |
| `the ports for USB 2: …` | the numbers that the controller gives its ports. **Write them down:** the board part says 1 and 2, the emulated board 2 and 3 |
| `no key was heard` | no keyboard was found at this socket, or it does not know the boot protocol |
| `another act` | something else was heard than what was asked for. It may have been the user |
| `all is well` | the end |

Try both ports of the controller, and a keyboard that is older than 2005 if there is one. Still to measure: the time from
a key to its event, and the load of a mouse that moves without a pause. Both need a caller with interrupts and caches.

## Ethernet

This one loses nothing. It needs the serial cable, a network cable, and a network with somebody who hands out addresses and
answers pings, as the router of any home does. **Use a network of your own.** The program asks for an address, sends pings to
whoever gave it, and 200 requests for an address to everybody.

1. `cargo xtask board` makes `target/board/net/kernel_2712.img`. Put it on an SD card as for USB, beside the same
   `config.txt`, with `pciex4_reset=0`.
2. Plug in the network cable and turn the Pi on.

| Line | Means |
|---|---|
| `the controller was refused`, after a reason | the controller says something of itself that was not expected. `Queues` may mean that the way to RP1 is not open |
| `there is no link` | no cable, or the link chip is still in its reset or has no clock. The firmware may leave it so. Then starting once from the network, which makes the firmware use the port, tells which |
| `nobody hands out addresses` | frames do not get through in one direction, or the network has no such service |
| `Link { … }: 300 pings …` | every byte came back as it was sent. Some may be lost, up to one in 50 |
| `take the cable out`, `put the cable back` | **do so within a minute** |
| `a ping came back as something else` | a frame was damaged. Try another cable, and tell the maintainer if it stays |
| `the controller was stopped 50 times, after … frames had come, and never wrote later` | the late write, assumption A3. If no frame had come, the test showed nothing |
| `a write came after the end` | **the driver must not be used on this board,** and the maintainer has to know |
| `all is well` | the end |

Try it at 1000, 100 and 10 Mbit/s, if there is a switch that can be set. Still to measure, with a caller that has interrupts and
caches: the time and the processor load of frames of 60 and of 1,514 bytes in each direction, and how many are lost.

## An NVMe disk

**The disk loses its first 4 GiB.** Use one with nothing on it that matters. It needs the serial cable, an adapter for the Raspberry Pi 5's PCI Express connector, and a
disk of 8 GB or more in it. The disk keeps its power during the whole test.

1. `cargo xtask board` makes `target/board/nvme/kernel_2712.img` and `target/board/card.img`. Write the second to the disk with `dd`, as it is, for example
   under Raspberry Pi OS. **The program writes only where it first read what this put there,** so it leaves a disk alone that was not prepared. Write it again before
   each run.
2. Put the first on an SD card with a FAT partition that holds the Pi's firmware files, beside the `config.txt` from above. The Pi has to start from that card.
3. Turn the Pi on.

| Line | Means |
|---|---|
| a line about the bridge or the link, and `it failed` | the connector could not be turned on. Is the adapter seated, and does the disk have power? Tell the maintainer what the line says |
| `the controller was refused`, after a reason | the controller says something of itself that was not expected. `Commands` can mean that its registers do not answer |
| `Format { block: 4096, … }` | the disk has blocks of 4,096 bytes. The program begins again with them |
| `no such disk` | it keeps other bytes beside its blocks, or has a size that is not served. It has to be formatted in another way |
| `a disk with … blocks …, … bytes at once` | it started. Compare the size with the label. **Write down both numbers** |
| `other blocks were read`, before anything else went well | the disk was not prepared. Nothing was written |
| `… calls in 2 seconds in which nothing happened` | up to 4 are right. If the run ends here with a large number, the interrupt does not go down. **Write it down** |
| `the controller was stopped 20 times, …` | the late write, assumption A3. If none of them had moved blocks, the test showed nothing |
| `a write came after the end` | **the driver must not be used with this disk,** and the maintainer has to know |
| `all is well` | the end |

The line `the disk was kept out of memory that is not its own, 2 times` comes just before the end. It says that the windows of the bridge work on real silicon, which is assumption A10
of the [threat model](THREAT_MODEL.md). **`the disk wrote to memory that is not its own` is the worst result there is: tell the maintainer, and use only disks that are trusted.** If it
stops at `the windows were refused` or `the bridge is gone`, or if nothing more is said after the disk was stopped 20 times, write that down, too: a real bridge may answer a disk that it keeps out in another way than
the emulated one.

Then run `cargo xtask disk /dev/…` on a computer with the disk in it. It compares the disk with what must be on it, and only reads.

Try disks of different makers: the emulated one says nothing about them. Still to measure, with a caller that has interrupts and caches: the time and the processor load of
requests of 4 KiB and 1 MiB, one at a time and many at once, and how long the disk takes to start again after a reset.

## What is not known of these boards

Read in Raspberry Pi's Linux and not seen: that the controller says the same of itself as in QEMU's model, that its clock
runs at 200 MHz when the firmware is done, that interrupt 273 shows as pending to a program at EL2, that the
slot has power without anybody asking for it, and that pins 3 and 4 of `gio_aon` switch it. For USB: that the firmware leaves the way
to RP1 open, that the registers are at `0x1f00200000`, that RP1 finds the main memory at `0x1000000000`, and that each
controller has its two ports for USB 2 before the one for USB 3. For Ethernet: that the registers are at `0x1f00100000`, that the link chip is out of its reset, how many
queues the controller has, and how it shows that receiving has stopped.

For the Raspberry Pi 4, read in Linux and not seen: that the clock of the controller runs at 100 MHz when the firmware is done, that interrupt 126
shows as pending to a program at EL2, that the firmware lets this program switch the slot, and that its memory at `0x100000` is free for
the questions to the firmware.

For NVMe on the Raspberry Pi 5, read in Linux and not seen: the whole way in which `crates/odo-drive-test/src/pcie1.rs` turns on the connector, with its order, its waits and the
tuning of the wires for a clock of 54 MHz; that the memory is at `0x1000000000` there; and that interrupt 251 shows as pending to a program at EL2. The emulated
board accepts an order that a real one may not.
