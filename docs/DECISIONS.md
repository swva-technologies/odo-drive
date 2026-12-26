<!-- SPDX-License-Identifier: MIT -->
# Decisions

"Maintainer" marks what the maintainer decided in the brief of 26 December 2026 or since. "Default" marks a
technical choice made while planning; the maintainer can change any of them. Numbers are never reused.

| ID | Decision | By |
|----|----------|----|
| D1 | The drivers are libraries in a repository of their own, for kinds of controller and not for boards. They know neither Odo nor seLe4n | Maintainer |
| D2 | Cores are written and proved in Lean, compiled to C and linked into Rust without Lean's runtime, as in Cada | Maintainer |
| D3 | No third-party code. MIT license | Maintainer |
| D4 | The order is: shared part, SD card, USB, Ethernet. The SD card is measured before USB begins | Maintainer |
| D5 | The names are `odo-drive-` for crates, `OdoDrive` in Lean and `odo_drive_` in C | Maintainer |
| D6 | Repository layout and gates follow Cada; the way to state promises before their proofs follows lean-boot | Maintainer; the second part is a default |
| D7 | A driver is one core that answers with a list of actions. Rust carries them out and adds none | Default |
| D8 | What a controller follows in memory is written down in Lean for each kind of controller, and the main theorem is about that | Default |
| D9 | The answer to a request and the return of its buffers are separate | Default |
| D10 | Descriptors and data have separate memory, and each can be cached or not | Default |
| D11 | Where devices do not snoop, the GEM takes only uncached memory for its rings | Default |
| D12 | SDHCI is used in the way of version 3 with ADMA2 descriptors. SDMA is not used | Default |
| D13 | Cards of the kinds SDHC and SDXC are served. Older ones of up to 2 GB, and those above 2 TB, are refused | Default |
| D14 | The write cache that newer SD cards may have stays off. A flush waits for all writes | Default |
| D15 | USB serves the ports that the caller lists, each with a fixed share of the device slots. SuperSpeed links are not used | Default |
| D16 | Each USB controller sets up one device at a time, and forgets a device by disabling its slot | Default |
| D17 | GEM uses one queue. Each other queue it has gets a ring of one descriptor that is marked as not the device's | Default |
| D18 | One frame uses one buffer. Frames have no tag and at most 1,514 bytes without the checksum | Default |
| D19 | The SD card pilot stays at 3.3 volts, up to 50 MHz and four wires. The modes at 1.8 volts are not part of it. They get a step of their own after the pilot is measured | Maintainer |
| D20 | A list of actions lies in the core's own memory as 64-bit words, three for each action. One proved reader turns any memory into actions or refuses it | Default |
| D21 | An action that asks the device for something is the last of its list. The promise `asks_last` says so | Default |
| D22 | The caller brings the cache operations, behind the trait `Cache`. The barriers are `dmb oshst` and `dmb oshld` | Default |
| D23 | A device that changes its memory is tested in two layers: a machine in the program that answers each read with another value, and a real register of QEMU's machine that does so | Default |

## D7: a core that lists actions

The brief lets Rust hold "register access and the order in which cores are called". If Rust also chose
what to write to a register, the main theorem would say nothing about that write. So the core decides
each register write and each descriptor, and answers with a short list of them. The list ends where the
core needs to know what a register holds. Rust does what the list says and comes back with the values.

The theorem then covers everything the device is ever told, in the order it is told. What stays trusted
in Rust is a handful of actions, such as "write this descriptor, this word last".

The price is a core call at every point where the driver waits for a value. Row 3.7 of the plan measures it.
If it is too high, the maintainer hears it before another driver is written.

The first counts are in step 2 of the plan.

## D8: what a controller follows

"Every address that the driver gives" could be read as "every address in a register or descriptor that the
core meant as one". That would miss what a driver forgets. A GEM reads the ring of every queue that
it has, also of those nobody uses, and a queue whose register was never set points at address 0 or at
what the firmware left there. So `lean/OdoDrive/Hardware/` describes where a controller goes
from its registers on, and what the driver never wrote counts as able to hold anything.

`lean/OdoDriveAudit/Examples.lean` shows both sides: one correct transfer keeps the theorem, and a forgotten
queue, an address outside, a length of zero and a start without a setup break it.

## D13: which cards

Cards of up to 2 GB count in bytes where newer ones count in blocks. A driver that mixes the two up reads
and writes the wrong place. Serving one kind only rules that out.

## D15: SuperSpeed

Keyboards and mice use the USB 2 wires, and a USB 3 hub is a USB 2 hub as well. So SuperSpeed would add
code and gain nothing for the devices that are asked for.

## D21: one question at the end of a list

The trace that the main theorem is about has each event in its place. A value that was read is put there when
the core hears it. If the list went on after the read, later writes would already have happened, and the
trace would have them in the wrong order. A theorem about that trace would then say nothing true about the
device. So a list ends with its question, and Rust gives the answer to the core first.

This adds a promise that each driver has to keep. It takes none away.

## D23: two layers of tests

The machine in the program notes every step. It sees a word that is read twice, a missing barrier and a
wrong order in `carry.rs`. But it stands in for `registers.rs` and `shared.rs`, so it cannot see what
they do. For those, the program reads the data register of QEMU's `fw_cfg` device, which gives the next
byte of a text at each read. A second read loses a letter.
