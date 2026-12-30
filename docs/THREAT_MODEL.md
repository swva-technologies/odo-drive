<!-- SPDX-License-Identifier: MIT -->
# Threat model

The shared part, the four drivers with the disks on USB, the windows of a bridge, the driver of an SMMU, and those of a serial port and a random number generator are built. This says what the drivers protect, from whom, and where
the proofs stop.

## What is protected

**All memory outside the part that a driver was given for its device.** The devices read and write main
memory by themselves. On a board without a hardware guard for them (an SMMU), a wrong address given to a
device can overwrite any program, the kernel included. The Raspberry Pi 5 is such a board.

Next, the driver's own state, and the caller: no input may make a driver panic, run for ever, or answer
for a request that was not made.

## Attackers

| Attacker | Controls | Wants | Answer |
|---|---|---|---|
| A USB device | every descriptor, report and answer; its silence; when it is plugged in and out | memory; another device's keys; a driver that hangs | proved readers, limits on time and on devices per port. It costs itself and what is plugged into it |
| A USB disk | its answers, its size, its data, its silence, and all that any USB device controls | the same; a request that is called done and was not, a write that nobody asked for in another place | the same. It has no way to memory of its own: the board's controller moves the bytes, into one buffer of 64 KiB. Proved: what is said to it, that done means that it said so and all data moved, and that every command has a limit |
| An SD card | its registers, its data, its silence | requests outside the card, a request that never ends | a proved reader of its size; every request has a limit |
| An NVMe disk | every answer, its size, its silence. It is its own controller: see below | memory; requests outside the disk, a request that never ends, a wrong size of its blocks | behind the Raspberry Pi 5's bridge, windows that are proved to lead to its own memory only (A10). Behind an SMMU, tables that are proved to do the same (A11). A proved check of its size and of the size of its blocks; every request has a limit |
| Whoever sends frames | every byte and length on the wire | a frame longer than its buffer | a proved check of the length that the controller reports |
| Whoever is at the other end of a serial line | every character, how many come and how fast, breaks | a driver that is busy for ever, bytes that are believed though the line spoiled them, characters that vanish unseen | at most 64 characters are taken in a call. Each is told with what the port says of it, and the first one after a loss says that others are missing |
| A random number generator that is broken or was made to be | every word and all that it says of itself | the same word twice, words that are no surprise | see below. What the chip or the driver can notice is noticed. What cannot be noticed is the reason for more than one source |
| Shared memory that changes | every word, at any time | a check of one value and the use of another | each word is read once, copied, and then checked. Double reads of a word and of a register are planted, and the tests have to catch them |
| A controller that reports nonsense | every register and every completion | memory; confusion between requests | the proofs take any value as an answer. A completion counts only for an open request, once |

**The controller itself** is trusted for one thing: which memory it touches (A1 to A3 below). Hardware
that writes where it was not told to cannot be stopped by any driver.

## What is assumed

Each is a named assumption and a part of the statements' meaning. None is an axiom in Lean.

| | Assumption | What would show it false |
|---|---|---|
| A1 | The controller touches only what `lean/OdoDrive/Hardware/` says for its kind, in the sizes that its own registers state. The registers listed there as `Known` do no more to memory than it says | a controller that follows a pointer the file does not name. [`SOURCES.md`](SOURCES.md) says what the files were compared with. For a chip that does otherwise than it says, this holds with the setting for that chip (duties C12 and C13 of [`CALLER.md`](CALLER.md)) |
| A2 | It follows addresses as the driver wrote them. It does not follow one that it wrote into shared memory itself | the same |
| A3 | When it says that it finished with a buffer or has stopped, it no longer touches that memory. A write that was on its way has arrived before the word that reports it | a late write, for which `docs/BOARD_TEST.md` has a test |
| A4 | A board's own registers do not change what the controller follows | a board part that writes such a register |
| A5 | The Rust part, `carry.rs` and what it calls in `odo-drive-core`, carries out each action as `Action` in `Promises/Spec.lean` describes it: in order, words of a descriptor whole and in the stated order, with the barriers and cache operations that the configuration asks for. It gives an answer to the core before it does anything else | the tests of the order, the barriers and the single reads. Whether the cache operations suffice needs a machine that does not snoop, and QEMU has none |
| A6 | A bus address in the grant leads to the memory that the caller means, and to nothing else | the caller, or the firmware that set up the bridge |
| A7 | Lean's kernel and its three standard axioms, its compiler to C, the C compiler, the linker and Rust | |
| A8 | A controller that finds a descriptor to be the driver's does not use its other words. Before it uses them it reads the word that says whose it is again, or reads it first. An NVMe controller reads no entry of a queue that its doorbell has not handed over | a controller that reads the words of a descriptor in another order and does not look again |
| A9 | An SD card's controller takes every write to a register. Some lose one that follows another too soon while the card's clock is slow. Ten microseconds after the one before, or with a fast clock, none is lost | a register that does not hold what was written. The driver does not read them back |
| A10 | The bridge of the BCM2712 lets a device reach only what `lean/OdoDrive/Hardware/Bridge/Spec.lean` says. What lies in none of its ten windows leads nowhere | a device that reaches memory outside of the windows. `docs/BOARD_TEST.md` has a test. Broadcom has published no manual, and the registers are Linux's |
| A11 | An SMMU of version 3 lets a device reach only what `DmaIsolation/Arm/SmmuV3/Spec.lean` of the package `dma-isolation` says, at the commit that `lakefile.toml` pins (decision D105), and forgets what it kept when it says that it carried out the orders for that. A device's stream is the one that the caller names, and no other device can use it (duty C17) | a device that reaches memory that it was not lent, or that still reaches it after it was cut off |
| A12 | A USB disk takes 31 bytes for the command that `lean/OdoDrive/Hardware/Storage/Spec.lean` says. Memory does not depend on this, only what is done to the disk | a disk that writes when it is asked to read |
| A13 | A PL011 whose identity says r1p5 or later has queues of 32 characters, and an older one of 16. It says truthfully that its queue is empty or down to its level | a character that is lost on the way out. Memory does not depend on this |

**A8 is all that is left to assume about descriptors that change.** The drivers store nothing where the controller may be
at work (`Driver.Promise.stores_free`), so it never finds a mix of old and new words in a descriptor that is its own. What it
can find is a descriptor that still says that it is the driver's, while the driver fills it. The word that hands it over is
stored last, after a barrier (A5). The SD card driver does not need A8: it writes its table only while no data move.

A3 has one weak point known now. The Cadence GEM has a bit that says whether sending goes on, and this
project has found none for receiving. `Gem.hardware` takes a switch that reads back as off
for the end of receiving. The driver waits for that, and then for the bit that says that nothing is sent any more. The
[test on the board](BOARD_TEST.md) looks for a late write. If there is one, this driver must not be used there.

## Two promises are a little less than the brief asked

- **"A device that lies, stalls or is unplugged costs only itself."** A hub costs what is plugged into
  it, too. So the promise is about the device and everything behind it (`Usb.Machine.Promise`). A device
  that is slow to set up also delays others, for a limited time. And a hub that claims many devices would
  use up the controller's slots, so each port has a fixed share of them.
- **"No error leaves a request open for ever"** and **"a buffer is never handed back while the device may
  still write it"** conflict when a controller never says that it stopped. So the answer and the buffers
  are separate news: the request fails in time, and its buffers stay lent until the controller stops.
  They may be lost until the board cuts its power.

## The SD card driver

- **One word is trusted to end a transfer:** Transfer Complete, or the end of a reset (A3). A controller that lies
  there writes to a buffer that its caller has back. Nothing in a driver can see that.
- **A card that is changed in silence.** The driver learns of another card only when a request fails. A request never
  goes to another card than the one that was started, because a new card answers nothing before a new start.
- **A card that says it is larger than it is** gets requests that it cannot carry out. They fail.
- **An error that a card may say after its last block** is not an error: the standard has a host ignore bit 31 of the
  answer there. For any other place it ends the request with a failure.
- **A card can keep a caller busy.** While it says that it is at work, the driver looks again every 100
  microseconds or every millisecond, until the limit of the request.

## The USB driver

- **Nothing that a device says becomes an address.** The core that reads descriptors and reports gives orders to the
  other one, and an order has no address in it. The device's data are copied out of the shared memory once, and only
  the copy is read.
- **The controller says where its registers are.** Rust reads three such words once, when the driver is made. An access
  outside of the registers that the caller handed over is a `Fault`. A controller that lies about them could make the
  driver write to another register of its own, which no theorem covers. That it says the truth here is part of A1.
- **The controller may read ahead.** Some read a few entries past the end of a ring. The model lets every one read a page more, and all of that is
  memory for rings (decision D67).
- **The controller's memory for a device** stays untouched until the controller said that it gave up the slot, also when the
  device got no address. A ring serves one endpoint, so an event about an entry says that all entries before it are done.
- **One event is trusted to end a transfer** (A3). A controller that lies there writes to a buffer that the driver is
  reading. The driver reads each word once, so it sees some report, and no more.
- **A controller that lies and then stops lying** can be out of step with the driver until it is started again. That can
  cost all of its devices, and nothing else.
- **A hostile hub** can say that devices come and go for ever. Each port of the controller has a fixed number of devices
  and gets its turn, so the devices at other ports go on. Those at the same port may not get in.
- **A device can always pretend to be a keyboard** and type. Who hears a key is not decided here. Each event has the
  number of its device, and the number is never used again.
- **A slot is given back only when nothing of it is at work** (decision D92). Up to version 0.1.19 a transfer could still wait then, and the standard says nothing about what a controller does in that case. The model has the rule now.
- **Set-up takes turns.** One device is set up at a time, and one that does not answer is given up after a limit of the
  caller's. Until then others wait.

## USB disks

- **This is the way to use a disk that one does not trust.** The disk has no access to memory. What it sends goes through a controller that belongs to the board, into the buffer of its slot. An NVMe disk is its own controller, and
  needs a bridge or an SMMU that confines it.
- **What a hostile disk can still do:** give wrong data, keep what was written, say another size than it has, or fail. So data that matter are encrypted and authenticated by the guest that owns them, as for NVMe. It can also
  say that it is a keyboard, or a keyboard as well: who hears a key is the caller's to decide.
- **Its bytes are read by a proved core,** and only a copy of them. That core gives orders without addresses to the driver of the controller, like the one for the devices.
- **Done is what the disk said.** The driver believes it if its answer has the right number and all data moved. Whether it is so, nobody can see from outside.
- **After a failed request** the disk may have done all of it, a part or nothing. If a transfer had to be broken off, the buffer comes back only when the controller has stopped it.
- **A size that changes** is heard only when the disk says that its medium may be another one, and then a new start of the disk's part is announced (`NotReady`, `Ready`). Requests are checked against the size that was
  announced last.
- **A disk that is slow on purpose** costs up to the limit for each command (30 seconds unless the caller says otherwise), and only itself: other devices are served meanwhile.
- **A device that says that it is a disk and never gets ready** keeps one of the caller's places for disks until it is unplugged. There are only as many as the caller gave.

## The SD card's supply

- **The slot is switched by the caller.** A caller that does not follow the driver loses the card and nothing else. No promise
  about memory depends on the slot.
- **A card or controller that lies about 1.8 volts** is started again, and after three times it gets 3.3. One that works
  for a while and then fails can make the driver try again and again, each time with a cut of the power. That costs its own
  requests, which all end in time.
- **What the driver may send** grew by two commands, 11 and 19. Neither writes to the card.

## The Ethernet driver

- **The length of a frame** comes from the controller, in 13 bits. A frame counts only if it is whole, has at least a header
  and is no longer than its buffer. The controller was told the size of the buffers, too.
- **One bit is trusted to end a transfer** (A3): the one in the descriptor. A controller that lies there writes to a buffer
  that the caller has back.
- **The controller reads more than it needs.** Newer ones fetch some descriptors ahead, past the end of a ring. They say in
  a register how many, and the driver keeps so much room behind its rings. A controller that says less than it does reads what
  follows the memory for rings: this is part of A1. It would only read there, and what it found it would not use.
- **Queues that nobody uses** each get a ring of one descriptor without a buffer. The controller says how many queues it has.
- **The link chip** can say anything. It decides about the speed and about whether there is a link, and nothing else.
- **A flood of frames** keeps the driver busy for as long as buffers for receiving are there. One call handles each buffer once
  at most, unless the caller hands over new ones. How many it hands over is the caller's to say.

## The NVMe driver

- **The disk and its controller are one device.** What a USB device or a card says goes through a controller that is trusted for A1 to A3.
  Here the one that is trusted is the device that somebody plugs in. **A hostile disk can read and write whatever its way to the memory lets it.** The main theorem says
  that the driver never sends it elsewhere, which does not stop a disk that goes by itself.
- **On a Raspberry Pi 5 the bridge stops it** (`Bridge.Promise`, decisions D80 to D83). With `odo-drive-bridge` its windows lead to the driver's memory and nowhere else, at every moment, whatever
  firmware had left there. That rests on A10 and on duty C16. On a board with an SMMU, `odo-drive-smmu` does it (`Smmu.Guard.Promise`), which rests on A11 and C17. On any other board it takes a bridge with windows of its own. Without either, use only disks
  that are trusted.
- **What a confined disk can still do:** read and change its own rings and buffers at any time, return wrong data, keep what was written, or stop working. So data that matter
  are encrypted and authenticated by the guest that owns them. That does not find an old copy that the disk gives back as new: a guest that has to know keeps a count or a
  hash of its own elsewhere.
- **A write that the bridge refuses is not reported.** No write on PCI Express is answered, so a disk can say in good faith that it filled a buffer that no window leads to. The
  buffer then holds what it held before.
- **One answer is trusted to end a request** (A3): a new entry with its number in the queue of answers, or the sign that the controller stands
  still. A disk that lies there writes to a buffer that its caller has back.
- **An answer to no open request** stops the controller and starts it again. So does an answer that is not as the standard says.
- **The size of a block** is what the disk says (decision D73). One that says a smaller size than it uses goes past the end of a buffer. This is
  part of A1.
- **A disk that lies while it starts** can be called `unfit` when it is not. The driver then does nothing more, and the caller has to begin
  again. That is meant: a disk that changes its mind about its blocks must not be used.
- **One slow request costs all that are open** (decision D74). Who shares a disk between guests has to know that.
- **There is no normal shutdown.** Before the power goes, hand over a flush and wait for it. Some disks take longer to start after that, and count an unsafe
  shutdown.

## The driver of an SMMU

- **It confines devices, so it is trusted more than they are.** Whoever has its registers or its tables can free every device. It belongs to a program of its own (decision D84) that
  shares neither with anybody.
- **No device can change the tables.** They lie in the memory for rings, which shares nothing with the memory that devices can be lent. That is a part of every configuration that is accepted.
- **A device is known by its number only.** On PCI Express that is the number that the device puts into each request, and a hostile one can put in another's. What stops that is
  the port above it, if it checks the numbers (Access Control Services). The driver cannot see whether it does: duty C17.
- **A device can say that it has translated an address already.** If the SMMU knows that kind of request, the driver has it checked, and no entry allows any (`Strange` in the model
  leads anywhere otherwise).
- **Each device reaches its own memory only,** also when several are behind one SMMU: ranges that share something are refused, and each device's addresses are kept under a name of its own.
- **Between two devices there is no wall behind the SMMU.** Requests from one to the other that never pass the SMMU are the port's to stop, again by Access Control Services.
- **What was on its way when a device was cut off** has arrived when the driver says so: the SMMU's sign is trusted for that (A11).
- **An SMMU that stalls** ends every request. It is told to stop. All devices lose their memory then, but it comes back only later: "off" is about new requests, and those that the SMMU took in before go on. So it has to
  carry out a flush first, while it translates nothing (decision D91).
- **The part of the SMMU that belongs to the secure world** is not the driver's. Devices whose requests are secure do not pass these tables, and whoever runs there decides about them.
- **An error that firmware left in the queue of orders** and never acknowledged can keep the queue from running. Then no device gets memory, and none gets free.
- **Interrupts that are messages** are writes to a register, and nothing here lets a device reach one. Use the pin.

## The driver of a serial port

- **The port reaches no memory.** It can only ask a DMA controller beside it to move its characters. The driver turns that off and never on (`Plain.Promise`, `SetUp`), so whoever sends characters gets no further than the caller.
- **What comes is hostile text.** The driver says what the port says: whether a character is whole, and whether others were lost around it. What the text means, and what a terminal does with it, is the caller's to judge. Take care with text of a
  guest that goes to a real terminal: such text can give the terminal orders.
- **Nobody is asked who they are.** Whoever holds the cable reads all that is sent and can type. A console on it has to ask for a password itself, or be trusted like the board.
- **A sender who never stops** keeps the caller busy, 64 characters in each call. At 115,200 bits a second about 11,520 characters come in a second.
- **A caller who comes too late loses characters,** and hears so with the next one. The port has room for 16 more after its interrupt, or 8 in an old one: at 115,200 bits a second that is 1.4 milliseconds, or 0.7.
- **If the kernel prints on the same port,** neither knows of the other. Bytes get lost or mixed, and the promises here do not hold: duty C18.

## The driver of a random number generator

- **A proof cannot say that a number is random.** What is proved: each word of the chip is given out once at most, none before the chip and the driver have looked at it, and none from a chip that failed since it was last switched on.
- **What the chip notices:** its own tests of its noise. When one fails, all words since the last answer are thrown away, and the caller hears it. Broadcom has not published how strong these tests are.
- **What the driver notices:** two equal words in a row, and a chip that makes nothing for a second. A good chip does the first once in four billion words, and then loses at most 16 words.
- **What nobody notices:** a chip that was made to give numbers that its maker knows, or one that somebody outside influences. So one chip must not be the only source. The caller mixes it with others, by a hash or a generator that is made for it, and uses no
  word as a key by itself. If any one of the sources is good, the result is.
- **Words are secret until they are used.** The driver keeps no copy of what it gave. One word that was read and not given yet stays in its memory. The registers belong to nobody else: another reader would take words, and could see none that was given here, but could switch the chip off.

## What is not covered

- **Whether data are right.** A card can return other data than were written, a keyboard can type by itself,
  and the network can send anything. A caller that needs more has to encrypt or authenticate.
- **Whether a completed read wrote anything.** A controller can report more bytes than it wrote. What
  shows through is what the buffer held before. The caller clears a buffer that held a secret.
- **Whether real devices work.** The proofs allow a driver that refuses everything. Tests show the rest.
- **Rust that is taken over.** An attacker who runs code in the driver's program can write registers
  directly. Odo's plan names this in its desktop plan, section 4.
- **Time and side channels.** Work is counted, and does not take the same time for every input.
- **Availability.** A device can always make its own requests fail.

## What is trusted or unproved

The assumptions above; that the files in `Hardware/` and the specifications say what the standards mean;
and all Rust. Each step lists its Rust that touches registers or shared memory in the hand-back.
