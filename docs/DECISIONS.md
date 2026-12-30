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
| D24 | The SD card driver has one request open at a time. A caller that wants more keeps its own queue | Default |
| D25 | Whatever goes wrong with a card leads to a reset of the controller and a new start of the card. There is no other way to handle an error | Default |
| D26 | A request has up to 128 buffers of up to 64 KiB each, so at most 8 MiB | Default |
| D27 | Only controllers of version 3.00 or later with ADMA2 and 3.3 volts are served | Default |
| D28 | A flush asks the card until it has stored everything. It fails if anything went wrong since the last flush, even if the request that it hit has said so | Default |
| D29 | The driver counts the cards that it saw, by what they say of themselves. So a caller can tell that the card is another one | Default |
| D30 | The driver takes its grant from the machine that carries out its actions. `Machine` and `Cache` say what memory there is and how large a cache line is, so the two cannot differ | Default |
| D31 | The emulated Raspberry Pi 5 is built from source, from one pinned commit of `rpi5_machine`. Its build may use Git, Make, Ninja, a C compiler, Python 3 and the headers of GLib, Pixman, libfdt and libslirp | Default |
| D32 | After the SD card pilot, USB is next and is built in the same way. The modes of SD cards at 1.8 volts come after Ethernet | Maintainer |
| D33 | Every Lean file is the `Spec`, `Impl`, `Refinement` or `Theorems` file of a unit, as in all of the maintainer's Lean projects. Specifications can still be run | Maintainer |
| D34 | The USB driver has two cores. One drives the controller, the other knows the devices and gives it orders that have no address in them | Default |
| D35 | A USB controller serves at most 32 devices, hubs included, and may want at most 128 scratchpad pages. Each device gets 6 KiB of memory for rings and 1 KiB for buffers | Default |
| D36 | Each endpoint has one transfer open at a time, and the controller one command | Default |
| D37 | A device that fails is forgotten and set up again from the start, at most three times without a report in between. After an error of the controller, everything is | Default |
| D38 | The register numbers in the proofs name a part and a place in it. Rust reads once where the controller has its parts | Default |
| D39 | The hostile test holds good devices to be heard only while the controller tells the truth. Memory is checked always | Default |
| D40 | What makes a DWC3 a host is a list of bits that Rust changes once, before the driver starts. No core decides it, because no register of it leads to memory | Default |
| D41 | The memory for frames is one range, divided into shares of one size. A frame that comes in gets a whole share, and one that goes out lies in one | Default |
| D42 | The GEM's rings and its frames each lie within one block of 4 GiB, and behind the rings there is room for all that the controller reads ahead | Default |
| D43 | GEM controllers with up to 8 queues are served. Where the registers of further ones are is not known | Default |
| D44 | After a failure, a frame that is not sent in time or a link that goes, every request ends, the controller is stopped, and the driver starts it again by itself | Default |
| D45 | While frames wait to be sent, the driver tells the controller again each millisecond. It looks at the descriptors at each call and does not rely on what an interrupt says | Default |
| D46 | The driver asks the link chip once a second whether there is a link, by the registers that every such chip has. What one chip needs beside them is data of the board part: up to four fixes, done before each new link | Default |
| D47 | The Ethernet driver is tested in QEMU's own network, by addresses that it hands out and pings that it answers. The same program works at any home network with a real board | Default |
| D48 | The xHCI driver writes the address of its table of events twice: before the table has a segment, and after. This one order is right for every controller, so the configuration has no field for a DWC3 | Default |
| D49 | The modes of SD cards at 1.8 volts are tested in QEMU, whose card learns them in `rpi5_machine`. The whole driver then runs in them on two machines. A real board shows the rest | Maintainer |
| D50 | The caller says whether its slot can be switched (`Slot`). Without that, or if the controller has neither SDR104 nor SDR50, all stays as before: 3.3 volts, up to 50 MHz (until D70, a controller had to have SDR104) | Default |
| D51 | The driver says after each call what the slot has to give (`supply`), and the caller switches. The switches are no part of the controller, and which they are depends on the board | Default |
| D52 | With such a slot, every start of a card begins with 50 milliseconds without power. A card leaves 1.8 volts in no other way | Default |
| D53 | Of the modes at 1.8 volts, the driver takes SDR104, and SDR50 if the card has no SDR104. Not DDR50, and it asks for no more than the current that every card may draw | Default |
| D54 | If the way to 1.8 volts, or something there, fails three times, the card runs at 3.3 volts until no card is found | Default |
| D55 | The controller is tuned once for each start of a card, and not again while it runs. If the right moment to listen drifts away, a request fails, and the card starts again | Default |
| D56 | A driver stores nothing where its controller may be at work: `stores_free`. What the controller showed is the only sign that it has left | Default |
| D57 | A driver writes only registers that its `Hardware` names, with what they do to memory: `writes_known` | Default |
| D58 | An xHCI takes a zero in its array of contexts for an address like any other. The context that a command gave to a device is a place of its own | Default |
| D59 | A device that got no address keeps its slot closed until the slot is given back. The controller may still use what the command named | Default |
| D60 | An event that says that the command ring stands still, when nobody asked for that, is a failure of the controller | Default |
| D61 | After the driver stopped a command, it waits for Command Ring Stopped (code 24) before it says where the ring goes on. Command Aborted (code 25) only ends the command | Default |
| D62 | The SD card driver refuses a buffer that lies across a multiple of 128 MiB, for every controller. The caller cuts it | Maintainer |
| D63 | After the Raspberry Pi 5 come the Pi 4 and then every other 64-bit Raspberry Pi, in the order of [the plan for the family](../planning/RASPBERRY_PI.md). The 32-bit ones are not served | Maintainer |
| D64 | The wired network of the Pi 2 and Pi 3, which is a USB device, is served as the last of these steps. USB then has more than hubs, keyboards and mice | Maintainer |
| D65 | How many bits of an address a chip can really use is a setting of the SD card and USB drivers | Default |
| D66 | That a USB controller's chip keeps the upper halves of old addresses is a setting, with a duty of the caller | Default |
| D67 | In the model every xHCI may read a page past the end of a ring. That needs no setting | Default |
| D68 | The SD card driver writes and reads registers only as words of 32 bits, on every controller. Registers that share a word are written together. The configuration has no field for it | Default |
| D69 | While the card's clock is off or at most 400 kHz, a pause of 10 microseconds follows each write to a register, on every controller. The caller supplies the pause (duty C14) | Default |
| D70 | Where a controller has SDR50 and no SDR104, the card is asked for SDR50. This changes D50 | Default |
| D71 | NVMe uses one queue of 16, 32, 48 or 64 entries for requests, beside the admin queue, and the first namespace only | Default |
| D72 | The addresses of all pages for buffers are written into lists once, when the driver starts. A request points into them | Default |
| D73 | The caller says how large a block of the disk is, and the driver checks it before it takes a request. The caller can ask again with the size that the disk gave | Default |
| D74 | If one request takes too long, all of them end and the controller is started again. The command to give up one request is not used | Default |
| D75 | The driver sets up no interrupt. It looks at the queue at each call, and asks to be called once a second when nothing is open | Default |
| D76 | A flush is about the writes that were over when it was handed over. Requests that are open at one time have no order | Default |
| D77 | A doorbell gets only values that it does not have | Default |
| D78 | A list of pages that reaches the last place of its page may lead anywhere in the model. The driver never makes one | Default |
| D79 | Both machines for NVMe are run by the QEMU that is built from source, which got `virt` for it | Default |
| D80 | On a Raspberry Pi 5 a device behind PCI Express gets windows for its driver's memory only, by a proved core. All five ways to lessen the danger of a hostile disk are to be built: see steps 18 to 20 of the plan | Maintainer |
| D81 | A range is cut into exact windows. None is ever wider than the memory, and a range that ten windows cannot have is refused | Default |
| D82 | All ten windows are shut before one is opened, also those that nobody used | Default |
| D83 | The windows are a crate of their own, which needs no driver, and which no driver needs | Default |
| D84 | An SMMU belongs to a small program of its own for now, not to the kernel and not to the disk's driver. The library knows neither, so the kernel can take over the same core later | Maintainer |
| D85 | The SMMU gives devices the second stage of translation only, and an address leads to itself or nowhere | Default |
| D86 | An entry becomes valid in two steps with a flush between, a flush always forgets everything, and its orders are written once | Default |
| D87 | The driver takes only an SMMU that is shut. A proved function shuts one that firmware left at work | Default |
| D88 | The tests behind an SMMU run on `virt` and on `sbsa-ref`, by the QEMU that is built from source, in which one line is corrected. The program for `sbsa-ref` is linked at 1 TiB | Default |
| D89 | The driver has no queue for events and no interrupt. It is called by the clock while it has work, and never otherwise | Default |
| D90 | At most 16 devices have memory at a time, at addresses of up to 43 bits, and the table is for up to 2^20 streams. All other streams are refused | Default |
| D91 | Memory comes back after a failure only when the SMMU has carried out a flush, not when it says that it is off. What runs is never changed before the last change has taken effect | Default |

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

## D25: one way to handle an error

After an error, the standard lets a driver reset only a part of the controller, stop the card and go on. That is
quicker, and it adds states in which nobody knows for sure whether the controller still writes to a buffer. A reset
of everything ends each transfer, and the standard says when it is over. The card then starts as after power on,
which takes a moment. Errors are rare, so this costs little.

## D28: what a flush says

A write that failed is known to whoever asked for it. The next flush says so once more, because the one who
flushes may be another: Odo's guest may flush what an earlier request of its own lost.

## D31: a machine from source

No package has a QEMU with a Raspberry Pi 5. `cargo xtask emulator` fetches the commit that `xtask/src/machines.rs`
names and builds only what the test needs. Nothing of it is part of a driver or of this repository.

## D33: one layout for Lean files

The files are laid out by what a reader looks for: what something does, the code that runs, the proof that they agree,
and everything else that is proved. [LEAN_LAYOUT.md](LEAN_LAYOUT.md) has the rules.

The layout elsewhere makes specifications `noncomputable`, so that nobody runs the slow form by mistake. Here the
test vectors are made by running the specification, and Lean refuses to run such a definition. So specifications
stay runnable, and the audit holds the other side: nothing that is linked, or that an `Impl` file runs, may come from
anywhere but an `Impl` file.

## D34: two cores for USB

Descriptors and reports are what a hostile device writes. The core that reads them hands the other one an order: which
slot, which kind of transfer, how the device is reached. The other one checks each order and makes the addresses from its
own configuration. So the main theorem is about the second core alone, and holds for any order at all.

## D36: one at a time

A keyboard sends a report every few milliseconds, and a hub is asked seldom. More transfers at once would make the driver
faster where nobody waits, and the proof of who owns a buffer much longer.

## D39: after a controller has lied

A controller that said something that was not so can have another idea of its rings than the driver, also when it tells
the truth from then on. The driver can only notice this by a limit of time. What is held in every case is what the
promises say: no address outside, no buffer read early or lent twice, no key that goes up without having gone down.

## D41: shares

Two buffers of one ring must not overlap. The SD card driver compares each buffer with every other, which is dear. With
shares one look tells whether a buffer is free, and the core has no loop. The price is that a caller cannot hand over a
buffer from anywhere: Odo copies frames between its own shares and a guest anyway.

## D42: blocks of 4 GiB

A GEM has one register for the upper half of the addresses of all rings of one direction. Nothing says whether it counts
on into the upper half at the end of a block. So the model of the hardware lets it do either, and memory within one block
makes both the same.

## D45: a kick can be lost

The driver tells the controller that there is something to send by a bit. If the controller has just found nothing more
to send, it may miss that. Linux has such a rule for some of these controllers. Telling again costs one write each
millisecond, and only while frames wait. So it is done for all, and no list of faulty versions is needed.

## D51: who switches the slot

On a Raspberry Pi 5 two pins of the chip switch the slot, and they belong to no SDHCI controller. On other boards the
controller does it, or a chip on another bus. A list of actions for all of these would bring the board into the driver.
So the driver only says what is needed, and its own part waits as long as the standard asks for. The promises
`supply_fixed`, `supply_cut` and `supply_seen` say when that changes: the signals never go back to 3.3 volts without a cut,
and a caller that looks after each call misses no cut.

A caller that does not switch harms nobody. The card does not answer, and after three times it runs at 3.3 volts.

## D55: tuned once

The standard has a timer and a sign of the controller for tuning again. The controller of the Raspberry Pi 5 says that it
needs no timer. Tuning again while requests run is a second way through the driver that no emulator can test, because its
signals do not drift. A real board has to show whether it is needed.

## D56: a store is not one step

In the model a store puts all its words into memory at once. A device that reads meanwhile can find some old words and
some new ones. The model could let the device see any mix of the two. Then each proof about a descriptor would have to
speak about all mixes. Instead the driver promises not to store there at all while the controller may be reading. So no
mix is ever seen, and the model with one step is exact.

When a controller has left a place is said in `Leaves`, for each kind of controller, and only by what it showed. One
case is left: a descriptor that says that it is the driver's. The controller may look at it at any time, and finds the word that
hands it over last. That it does not act on the other words before is assumption A8 of the [threat model](THREAT_MODEL.md).

## D57: known registers

A register that the model does not name could hold an address. The address for SDMA of an SDHCI controller is one. The
main theorem says nothing of a write there, because the model does not know of it. So the driver may only write what is in
the list of its controller, and whoever adds a register to the list has to say what it does.

## D59 and D60: found by the proof

If Address Device failed, the USB driver left the slot as it was, and would have taken a second attempt in the same slot. That
one clears the context first, and the controller may still use it. The part that knows the devices never
asks for that: it gives the slot back. So the running driver did not do it, but the promise is about any order.

In the same way, the driver took an unasked "stopped" for the end of its command. It then went on to use the memory of a command
that the controller could still carry out. A controller that read half of a new address there could have gone outside of its memory.

## D61: two events for one stop

A controller that is told to stop a command says first that the command was aborted, with code 25, and then that the ring stands
still, with code 24. Until the second it takes no new address for the ring. The driver up to 0.1.10 had the two mixed up. It moved
the ring too early, and took code 24 for the end of any command. The model and the test's stand-in had the same mistake, so
neither showed it. A review found it. The codes are those of Linux and QEMU, which agree.

## D62: the multiple of 128 MiB

The standard lets one entry of the table name any 64 KiB. Linux cuts an entry at each multiple of 128 MiB for the controllers of
Synopsys (`sdhci-of-dwcmshc.c`, also for those of Nuvoton and Microchip), because they do not go across it. It does not say what such a
controller does instead. The model had left this out, so the main theorem promised more there than is known. Now the
model lets a controller touch anything after such an entry, and the driver never writes one.

The rule holds for every controller and not by a field of the configuration, because nothing in the registers tells which ones need it.
Among them are the two controllers in the Raspberry Pi 5's RP1 that do not serve its card slot, and those of several Rockchip
chips. No such rule was found for the Raspberry Pi 5's card slot. The driver refuses and does not cut by itself: a request that
is cut could need more entries than there are.

## D65: how far a chip reaches is a setting

Some controllers say that they take addresses of 64 bits and lose the upper ones. A driver that believes them sends the device to other
memory. So the configuration of the SDHCI and xHCI drivers has a `reach`: how many bits of an address the chip can really use. The model
lets a controller touch anything once it was led beyond its reach, and lets an SDHCI that has only short addresses begin anywhere
when it is told to use long ones. The judge refuses memory with longer addresses, with the reason `Reach`. It decides once, when the driver is made. No
request pays for it: the measurements are in step 10 of the plan.

`Driver.hardware` now depends on the configuration, so every promise is about the chip that is there and not about one that keeps the
standard. For a chip that keeps it, the promises say what they said before, and a little more (decision D67).

The caller says which chip it is, because no register does. The chips are data in Rust, `Chip` for USB and `reach` in the `Board`
of an SD controller. No theorem names one. The Ethernet driver has no such setting: no chip that would need it was found.

## D66: a chip that keeps old addresses

Renesas' uPD720201 and uPD720202 keep the upper halves of addresses over a reset, where no register shows them. No driver can undo that: Linux
tries only behind a hardware guard. So the setting `keeps` says it, the judge then takes only addresses of 32 bits, and the caller
owes duty C12: since the chip last had no power, nobody gave it an address of 4 GiB or above. In the model such a chip puts any upper half that it
was ever given before a new lower one, or a zero. Without the duty nothing is promised.

## D67: every xHCI may read ahead

The VL805 and two chips of Zhaoxin read up to 4 entries past the end of a ring. This needed no setting. In the model every xHCI now reads
up to 256 entries, which is a page, after the one where it is. Behind each ring of the driver lies at least that much of the memory for
rings already, so nothing changed in the driver, and a caller cannot forget it. It is as with the GEM (decision D48).

## D68: whole words

The controller of the Raspberry Pi 4 takes only accesses of 32 bits. The plan had a field of the configuration that says so, set by the
board part. Then the driver would have had two ways to write each register, with a proof for each, and a wrong field would show only
on the board. With words everywhere there is one way, one proof, and nothing that a caller can forget. A request also has one write less.

One write now sets two registers, such as Transfer Mode and Command. The model says what each half does. `writes_known` speaks of
words, and `commands_inside` takes the kind of a transfer from the same word as its command. The main theorem and all other promises say what they
said before.

Linux drives the Raspberry Pi 4's controller in this way, and some others. **It does not do so with the one of the
Raspberry Pi 5,** for which it uses the width of each register. Both emulated controllers take the words. Only the
[test on the board](BOARD_TEST.md) can show that a real Raspberry Pi 5 does. What the standard says of the width of an access was not found
in the parts of it that could be read.

## D69: a pause after a write

The same controller can lose a write that follows another to the same register within two periods of the card's clock. Linux then waits for four, 10
microseconds at 400 kHz, after each write while the clock is that slow. A lost write is no small matter: the
driver would believe that the controller has an address or a kind of descriptors that it does not have. The model assumes that a write
arrives, which is A9 of the [threat model](THREAT_MODEL.md), and the promise `writes_paced` says that the driver does its part.

So `Action` has a new kind, a write and then a pause. All writes of a card's start are of that kind, and no write of a request is, because
the clock is fast then. It holds for every controller, for the reasons of D68. The Raspberry Pi 5's Linux also avoids a clock below 400 kHz, because
writes may get lost there.

**The pause is a wait without an interrupt,** which the rules allow only with a limit. This one has a fixed length, and a call of the driver has
a few of them at most, so it stays below a tenth of a millisecond. Going back to the caller for each would have made the start of a card a list of 60
more states. The caller supplies the pause, because only it has a clock. A driver without one is refused when it is made, and not later.

## D70: SDR50 alone

The way to 1.8 volts is the same for SDR50 and SDR104: only the speed that the card is asked for first differs. Up to 0.1.14 the driver
went that way only for SDR104. Now it reads both bits, and asks for the faster one that the controller has. The controller is tuned for SDR50 also
where it says that this is not needed, which does no harm.

## D72: lists that are written once

A command names two addresses. If a request has more pages than that, the second is the address of a list of the others. Most drivers write a
list for each request. Here the memory for buffers is one range, so its pages follow each other, and one list of them all serves every request: the command
points to the place in it where the request goes on. Then nothing that a controller may be reading is ever written again, the
proof has one fact about lists and not one for each request, and a request of 1 MiB costs what one of 4 KiB does.

A list may not go on in another page (decision D78). So each page of lists holds the addresses of 512 pages, and the next one begins 256 pages later. Any
1 MiB lies whole in one of them. This takes 4 KiB for each MiB of buffers, written in small pieces so that no call takes long.

## D73: the size of a block

The controller moves as many bytes as the blocks of the disk have. If the driver took them for smaller, the device would go past the end of a buffer. So
the size is part of the main theorem, and `format_checked` promises that no request is taken before the disk has said the same. A disk that says
otherwise, or that keeps other bytes beside its blocks, is `unfit`: the controller is stopped, and the caller hears the size. A controller that lies about it is
outside of what any driver can check (assumption A1).

## D74: one way to handle an error, again

The standard has a command that asks a controller to give up another one. It need not do so, and its answer does not end the first. A reset ends everything
for certain. The price is that one slow request costs all others that are open. They fail, and the disk is back after the reset. Any answer that
the driver did not expect ends in the same way.

## D77: a doorbell with an old value

The standard lists it among the errors of a doorbell that the value is the one written before. A doorbell is 0 after a reset, and the driver wrote 0 to
the one for answers at each start. QEMU 8.2.2 then counted its interrupts wrongly and never lowered the line. Newer ones do not mind. Linux writes a doorbell only when there
is something new. Now the driver does so too, and the stand-in for the controller refuses the other. This is not among the promises, because
it is not about memory.

## D78: the last place of a list

By the standard, the last address in a page of a list is that of another list only if there are more pages than places. Some controllers take it for
one in any case: Linux keeps lists away from the end of a page for one by O2 Micro (`NVME_QUIRK_DMAPOOL_ALIGN_512`). So
the model lets a controller go anywhere from such a list. The driver's lists never reach that place, and this needs no setting.

## D81: exact windows

A window of the next power of two would take one for each range, and would let the disk reach what lies beside its memory. So a range is cut from both ends into blocks that a
window can have, the smallest first. This takes as few windows as there can be for one range. That was compared with a search over all ways to cut, for every range of up to 89 pages at every
start of up to 39 pages. It is not promised. What is promised is that the windows are the range, no byte more or less.

## D82: shut first

A window that firmware or an earlier owner left open is as bad as none. So nothing that the registers held before counts: the theorem is about any content. Older chips of this
family come out of a reset with one of the ten open. In the first ten writes only the size of each window becomes 0. A new window gets its
size last, when the addresses are there. So it is never open with half of an address.

A plan that is refused shuts everything, too. A caller that overlooks the answer has a disk that does not work, and not one that reaches everything.

## D84: who holds the SMMU

Whoever holds the registers of an SMMU decides what every device behind it reaches. If the disk's driver had them, then a fault in that program would free all devices, and
two drivers could not share one SMMU. The kernel would be the best place in the end, because it hands out memory. seLe4n has nothing for it today, only a plan.

So it is a program that does nothing else. It never reads what a device wrote, it has two requests, and its tables lie in memory that no device is ever lent. That last
part is proved: the memory for the tables and the memory for devices share nothing.

## D85: one stage, and addresses that lead to themselves

An SMMU can translate twice. The first stage is meant for a program that has addresses of its own, the second for whoever confines it. Only confining is needed here.

An address that leads to itself lets the drivers stay as they are: what they hand to a device is a bus address before and after. It also makes the
promise short, `to = from_`. The tables are then a function of two ranges. A range has two ends, and a smaller table is needed only where an end
lies inside of a block. So four tables of 2 MiB blocks and four of pages are enough for any two ranges, and no memory has to be handed out for tables.

## D86: how an entry changes

An SMMU may read the words of an entry at different times, and keep any of them until it is told to forget. If the driver wrote all of them at once, the SMMU could join the first
word of the new entry with a table from the old one. So all is written while the entry is not valid, the SMMU forgets, and then one word makes it valid. To cut a device off
takes that one word and a flush. Linux goes the same way when more than one part changes.

A flush for one device alone would cost the others less. It needs other orders each time, so the queue would be written while the SMMU may read it. Memory is lent
when a driver starts and taken back when it ends, which is seldom. So every flush is the same four orders, and they are never written again.

## D87: an SMMU that firmware used

Firmware may leave an SMMU at work, or off in such a way that every request passes. The driver's theorem begins with one that is shut. `shut` leads there, and what it
promises is `guarded`: the SMMU is told to stop only after it has taken in that it has to refuse every request then. So no device gets free on the way.

## D88: a fault of the emulator

The first table of a device can be up to 16 pages side by side. QEMU's SMMU finds the right one of them and then clears just those bits of its address again, so
from 512 GiB on it looks in the first page. Its main branch did the same on 28 December 2026. The memory of `virt` begins at 1 GiB, so nothing
shows there. That of `sbsa-ref` begins at 1 TiB, and there no address led anywhere.

The driver follows Arm's layout, as Linux does. So the emulator is corrected, in one line and when it is built, and not the driver. The line is in
`xtask/src/machines.rs`, and the build fails if QEMU's source is not as expected there.

## D89: no events

An SMMU can write a report of each refused request into a queue. That would be useful to find a fault, but it is one more range that the SMMU writes to, and a device that
is refused all the time would fill it and keep the program busy. A refused device gets an error or silence, and its own driver notices.

## D91: how an SMMU is stopped

When an SMMU does not carry out a flush in time, the driver stops it and begins again. Arm's standard says that the sign for "off" is about new requests only. Those that the SMMU took in before go on,
by the tables that it had. So "off" is not enough to give the memory to somebody else. The driver goes on in five steps:

1. It tells the SMMU to stop, waits until that has taken effect, and all requests have failed by then.
2. It sets the queue of orders to its beginning and lets only the queue run. Nothing is translated, and every new request is refused.
3. It gives the four orders of a flush. The standard says that whatever used the old tables has arrived when these are done.
4. Now the memory comes back.
5. It stops the queue, and fills all tables anew.

An SMMU that hangs at step 3 is stopped once more, and the memory stays lent meanwhile. If the SMMU never answers, it never comes back, and only a reset of the board helps.

The standard also forbids to change what runs before the last change has taken effect. So in the steps in which such a change is under way, the driver has no limit: it asks every 10 microseconds, and
after the limit every millisecond. Nothing is lost by that. Either no memory is lent then, or it could not come back in another way. No device is being cut off then, so no limit is broken that was promised.

`odo_drive_smmu::shut` keeps the second rule too: what firmware changed last has to take effect before it writes to the same register. `Closing.Promise` says so now. The standard has the same rule for the
register that lets the SMMU send interrupts (section 6.3.17). A register whose sign never agrees with it is never written, so such an SMMU counts as not shut.

Both rules are in the model (`Streams` and `Hasty` in `Hardware/Smmu/Spec.lean`), so a driver that breaks one of them has no proof.

## D92: endpoints stop before a slot is given back

The xHCI standard says in section 4.6.4 that every endpoint of a device has to be stopped before Disable Slot, and that a controller may do anything otherwise. Up to version 0.1.19 the
driver gave a slot back while a transfer could still wait there: that of a keyboard, a mouse or a hub, which waits for the next report all the time. The model did not have this rule, so the proofs did not show it.

No address outside of the lent memory was ever in such a transfer. But what a controller does when the standard sets it free, no theorem can say. Now the driver sends Stop Endpoint for each endpoint that it ever rang the bell of, waits for
each answer, and then gives the slot back. If the controller refuses for another reason than that the endpoint does not run, it is started again. The rule is in `Hardware/Xhci/Spec.lean` (`Busy`, `Disables`), and that the
driver keeps it is `Host.Promise.disables_idle`. The hostile controllers watch for it too.

## D93: transfers in bulk

A disk moves its data over two more endpoints, one in each direction. Each slot gets one buffer of 64 KiB for both, after the small buffers for reports and descriptors. It begins at a multiple of 64 KiB, because no entry of a ring
may go across one. So every transfer is one entry, and what the caller gets back is a whole buffer.

The buffers lie at fixed places, and the caller works in them. A caller that has its data elsewhere has to copy it. For that no address of a caller is ever checked while requests run,
and the proof of the main theorem stays as it was: an order has a slot, an endpoint and a length, and no address.

The driver of the controller sets no limit for such a transfer. It cannot know how long a disk may take. The driver of the disk knows, and has one (`Store.Promise.gives_up`).

A caller without disks gives no place for one. Then the memory for buffers is as small as before, and disks are left alone.

## D94: a core for each disk

What is said to a disk is a third core, with 80 words for each disk. The caller hands over as many as there are to be disks at once. The core knows no address, just like the one for the devices, and gives its orders to the driver
of the controller in the same words. So the three cores have one theorem about memory, and it does not depend on what a disk says.

## D95: one transfer at a time

A command is up to three transfers: the command, its data and the answer. Each waits for the end of the one before. A driver could hand over all three at once and would be called once for a request, not three times.

Then two or three buffers would be with the controller while a disk may already have broken the rules, and a disk that answers too early would have to be told apart from one that sent too little data. One after the other, the driver
knows at each moment what the next bytes are. The price is measured in instructions and accesses ([the plan](../planning/PLAN.md), step 20). What it costs in time only a real board can say. If it is too
much, handing over the answer's transfer together with the data comes first.

For the same reason there is one request at a time for each disk. The protocol allows no more anyway. USB Attached SCSI does, but many sticks do not have it, and its bytes are harder to judge.

## D96: what is said to a disk

`Hardware/Storage/Spec.lean` says what 31 bytes mean to a disk. The promises are about these bytes and not about the driver's own words for them: a write goes to a disk only while the caller waits for just this write, with this place and
this number of blocks, and nothing but eight kinds of commands is ever sent. A disk's size is what it said in this very answer.

**Done means that the disk said so and that all of the data moved.** A disk reports by two ways how much is missing: by the length of the transfer, and by a number in its answer. Either is enough to call the request failed.

Blocks of 512, 1,024, 2,048 and 4,096 bytes are served. A block whose number fits in 32 bits is asked for with a command of 10 bytes, which every disk knows, and others with one of 16.

## D97: a disk that breaks the rules

After a wrong answer nobody knows where in the protocol a disk is. The standard has a way to bring it back in order, with a request and two endpoints to clear. The driver resets the port instead and sets the device up again: that is there
already for all devices, works also if the disk does not listen, and leaves one way less to prove. It is slower, and it happens only after a fault. The caller hears `Failed` and then `NotReady`, and `Ready` with
a new number if the disk came back. A device gets three tries, and then it is left alone until it is plugged in again.

A disk that stops an endpoint (a stall) is treated the same way. The standard lets a disk do that also in good order, when it has less data than was asked for. The driver's own questions ask for no more than disks have. But a
read that fails can end so on some disks. Then it costs a new start of the disk, and the caller hears `Lost` and not the reason.

**A replug could be missed.** Working on this showed an old weakness: when a device had failed and was changed for another before the driver looked at the port again, the driver could take the new one for the old, and
leave it alone. It now looks at the sign for "something changed" before it gives a port up. No promise was broken, because none says that a device is found.

## D98: what is not served

- The second and further units of a device, such as the slots of a card reader. The first one is used.
- A device that is a keyboard and a disk: only the keyboard is used.
- USB Attached SCSI (D95), and the older ways without bulk endpoints.
- Hubs of USB 3. Behind a hub a disk of USB 3 runs at the speed of USB 2, over the hub's other half.
- A disk that says it is protected against writing gets the write, and refuses it.

## D99: drivers of devices that reach no memory

A serial port and a random number generator are registers and nothing else. For them the main theorem would say nothing, and tickets, grants and a second memory for rings would only be in the way. So section 10 of the promises has a
kind of driver of its own, `Plain`: it is called, it asks for registers one after the other, and it stops after a stated number of answers, whatever they are. **That the device gets no address is still a theorem** (`Plain.Promise.registers_only`): the driver
writes only the registers of its list, and none of them takes one.

What these drivers promise is about the caller's data instead. `Alone` of `odo-drive-core`, made for the bridge, carries out their actions.

## D100: a serial port without DMA

A PL011 can ask a DMA controller to move its characters. The driver turns that off. A DMA controller would bring a second device that writes to memory, with a driver and a proof of its own, to save a few reads of registers on a line that carries 11,520
characters in a second. Nothing here is worth that.

The port interrupts when its queue for what comes is half full, or when nothing more came for a short while. For sending it interrupts when its queue is down to an eighth, and only while bytes wait. A driver that fills an empty queue writes 32 bytes after one look.

**The interrupt for room is not enough.** It comes when the queue falls to its level, so never if it was not above it. While bytes wait, the driver also asks to be called after the time that a full queue takes. The tests call the driver only for a reason, so
that a lost interrupt shows.

## D101: how much room there is

A full queue drops what is written to it, and says nothing. Two signs give proof of room: the flag "empty", and the state "down to an eighth", which counts only while that is the level that the driver set. The driver uses no other sign, and never writes more than they
allow (`Line.Promise.room`). It could look at the flag "full" before each byte, as Linux does. That is a read of a register for each byte, and reads are slow.

How long the queues are, the port says by its revision. Some boards know it better: the Raspberry Pi 5's port is an r1p5 by its device tree. Then the caller says so, and the port is not believed.

## D102: a port that firmware used

Firmware prints until the last moment. The driver first lets the port send what is in its queue, for as long as that can take at most, then switches it off, and waits for a character more, because one can be under way without a sign. Only then does it change the
speed. Arm's manual asks for that. If the port says for ever that it is busy, it is set up all the same (`Line.Promise.soon`).

## D103: what counts as a random word

The driver starts the chip as Linux does, with the longer warm-up of Raspberry Pi's version, and then adds this:

- the first 32 words after each start are thrown away;
- a word is given out only after the next one was read, and only if they differ;
- the chip's own verdict is read before words are taken and again after, and words are given only if both are good.

After a failure the driver throws away what it had, says so, and starts the chip again, once in a second at most. It never gives up, because a caller without other sources would wait for ever. It also never hides it: `Failed` is news.

**The test for equal words is a weak one,** and meant to be. It finds a chip that hangs or a bus that is dead, and costs one comparison. A better test needs to know how the noise is made, and Broadcom does not say. The words that the chip gives are already
worked on by it, so a test on them would show little.

## D104: no hash here

The driver gives raw words and says so. To mix them with other sources, by a hash and a generator that is made for keys, is the caller's part, for three reasons: only the caller has other sources, Odo has a proved SHA-256 already (`lean-sha256`), and
a driver that gave "good" numbers would invite its caller to rely on one chip.

## D105: the model of the SMMU is a package of its own

seLe4n will own an SMMU itself, for the devices of its guests. Two models of one piece of hardware would drift apart, so the
maintainer decided on 29 December 2026 that the model lives in a small package of its own,
[`dma-isolation`](https://github.com/swva-technologies/arm-smmu-model), and that seLe4n and odo-drive both use it. It is written for any
hardware that limits which memory a device reaches by DMA, with one shared part and one folder for each hardware; today it describes the
Arm SMMU of version 3 (`DmaIsolation.Arm.SmmuV3`). Its repository is to be renamed `dma-isolation`; the pinned URL follows then. It is MIT,
in Lean's core only, holds no code that runs, and its every fact cites its section of IHI 0070.

- **Pinned to one commit** in `lakefile.toml`. `cargo xtask lint` refuses any other package, another commit in the manifest, and
  a package that comes in through it. The audit lets `OdoDrive` reach the package's modules, and only `Hardware/` import them.
- **What moved:** `Hardware/Bus/Spec.lean` and `Hardware/Smmu/Spec.lean`, which now only pass the package's names on, and the
  lemmas the driver uses about what an SMMU keeps (`Hardware/Smmu/Theorems.lean`). **What stays:** the driver, its judge, its
  cores, `odo_drive_smmu::shut` and every promise. seLe4n writes its own shutdown.
- **The package is stricter than the old model,** in what the standard says and the old model did not: an order in any of the
  four places of a running queue must be one that is described; a write to a register that the standard guards, to GBPA, or
  of an end of the queue that adds nothing or too much, is strange; the number of streams and the size of the queue come from
  the SMMU's own registers; a page carries whether it may be written; and a stale table that the SMMU walked can no longer be
  followed through memory that was written since (version 0.1.1 of the package). The driver keeps all its promises against
  it, with its linked code unchanged.
- **Two promises say more** (section 9 of `Promises/Spec.lean`): `Config.Valid` holds that the chip has no preset, a queue of
  at least four orders and no fewer streams than the driver uses, and `Config.Agrees` that the SMMU's registers say at least
  as many. The judge already refused an SMMU that says less; now the statement says it too.
