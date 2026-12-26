<!-- SPDX-License-Identifier: MIT -->
# The test on a real board

QEMU shows that the driver talks to a controller as the standard says. It cannot show timing, the electrical
side, caches, or a write that comes late. This test is for a Raspberry Pi 5, and nobody has run it yet.

**The card in the slot loses its first 4 GiB.** Use one with nothing on it that matters.

## What is needed

- a Raspberry Pi 5 that can start from a USB stick;
- a serial cable for its three-pin debug connector, at 115,200 baud;
- an SD card of 8 GB to 2 TB, and a USB stick with a FAT partition that holds the Pi's firmware files.

## Prepare

1. `cargo xtask board` makes `target/board/kernel_2712.img` and `target/board/card.img`.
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

## Run

Turn the Pi on. The serial port says:

| Line | Means |
|---|---|
| `lists of actions: … vectors agree` and `SD card driver: … vectors agree` | the cores do on this processor what the specification says |
| `hostile devices, …` | so does the rest |
| `a card with … blocks, with addresses of 40 bits` | the card started, and its size is right. Compare it with the label |
| `… with addresses of 32 bits` | every read, write, flush and refusal was right with long addresses, and the card started again |
| `take the card out` | the same with short addresses. **Pull the card within a minute** |
| `put the card back` | the driver noticed. **Put it back within three minutes** |
| `the card was found again` | |
| `50 requests were stopped, … and none wrote later` | see below |
| `all is well` | the end |

Any other line that ends the run names what went wrong. Then put the card into a computer and run
`cargo xtask card /dev/…`. It compares the card with what must be on it, and only reads.

**The late write** is assumption A3 of the [threat model](THREAT_MODEL.md): when the controller says that it has
stopped, it no longer writes. The program stops 50 reads by a reset, each a little later than the one before. When the
buffers are back, it looks at them, waits 2 milliseconds and looks again. The line says how many reads had moved
something. If that is 0, the test showed nothing. If a write came late, the driver must not be used on this
board, and the maintainer has to know.

## Still to measure on the board

The program does not do these. They need the caches on, and a caller.

- the time and the processor load of reads and writes of 4 KiB, 64 KiB and 1 MiB;
- the cache operations, with the memory cached and with it uncached;
- a day of requests without an error;
- a card of each kind at hand, one of them older than 2010, which must be refused or work.

Write what was seen into [`HANDOVER.md`](HANDOVER.md), with the board's revision, the firmware's version and the
card's name.

## What is not known of this board

Read in Raspberry Pi's Linux and not seen: that the controller says the same of itself as in QEMU's model, that its clock
runs at 200 MHz when the firmware is done, that interrupt 273 shows as pending to a program at EL2, and that the
slot has power without anybody asking for it.
