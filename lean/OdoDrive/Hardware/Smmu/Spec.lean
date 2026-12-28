-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Bus.Spec

/-!
# What an SMMU of version 3 follows, and where it lets devices go

An SMMU stands between devices and the main memory. A device names an address, the SMMU looks up where that leads, and the device
gets there or nowhere. So this file says two things at once: which memory the SMMU reads for itself, and which memory every device
behind it reaches. From Arm's standard, IHI 0070 H.a, and compared with Linux's `drivers/iommu/arm/arm-smmu-v3` and QEMU's `hw/arm/smmuv3.c`.
`docs/SOURCES.md` says which part comes from where.

**A walk.** Each device has a number, its stream. The SMMU finds the entry of the stream in a table, from there the first table of
addresses, and through at most two more tables a page of 4 KiB, or a block of 2 MiB or 1 GiB. An entry or a descriptor that says that
it is not valid ends the walk, and the device gets nothing.

**It keeps what it read.** An SMMU may hold any word of these tables for as long as it likes, and may read the words of one entry at
different times. Only a flush ends that: orders to forget everything, and its sign that they are carried out. So a walk may use every value
that a word had since the last flush, in any mix (`Held`), and a device that got somewhere may go there until the next one
(`Hardware.At`).

**Off is not over.** An SMMU that says that it is off takes in no request more. But one that it took in before may still be on its way to
memory, or in the middle of a walk (sections 3.21 and 6.3.9.6 of the standard). Only a flush ends that too, and the SMMU carries out a flush also while it
translates nothing. So its word that it is off gives no memory back.

**Which SMMU this is.** One that is handed over shut: it translates nothing, its register for that case refuses every device, and it sends no
messages for interrupts. The driver looks whether that is so before it starts, and the caller sees to it (duty C17). None of these
registers is `Known`, so no driver may write them. Nothing that it took in before that is still on its way.

**What the driver has no use for is not described,** and may lead anywhere here. That is stage 1, a table of streams in two levels, other sizes of
a page, addresses of more than 48 bits, the queues for events and page requests, and all orders but three.
-/

namespace OdoDrive.Smmu

/-! ## Registers, by their offset -/

/-- What the SMMU can do: bit 0 is stage 2, bits 2 and 3 are the kinds of tables, bit 4 says that it snoops the caches, bit 10 that devices may
ask for translations themselves (ATS), bits 21 and 22 are the order of bytes, and bits 24 and 25 what happens to a request that fails. -/
def abilities : Nat := 0x00
/-- Sizes: bits 0 to 5 are how many bits a stream has, bits 21 to 25 the largest queue of orders, and bits 29 and 30 say that tables or
queues have a fixed place. -/
def sizes : Nat := 0x04
/-- Addresses: bits 0 to 2 are how many bits they have, and bit 4 says that there are pages of 4 KiB. -/
def addresses : Nat := 0x14
/-- What runs: bit 0 is the translation, bit 1 page requests, bit 2 events, bit 3 orders. Bit 4 has the SMMU check requests that a device
says it has translated already. Without it they pass unseen. -/
def control : Nat := 0x20
/-- The same, as far as it has taken effect. -/
def controlDone : Nat := 0x24
/-- How the SMMU reads its tables and queues: with the caches, or without. -/
def attributes : Nat := 0x28
/-- Bit 2 has it ignore what processors say about their own tables. -/
def options : Nat := 0x2c
/-- What becomes of a request while nothing is translated: bit 20 refuses it, and bit 31 says that a change has not taken effect. -/
def bypass : Nat := 0x44
/-- Which interrupts there are. The SMMU can send them as writes to memory. -/
def interrupts : Nat := 0x50
/-- The same, as far as it has taken effect. -/
def interruptsDone : Nat := 0x54
/-- Where the table of streams is, low half. -/
def streamsLow : Nat := 0x80
/-- Its high half. -/
def streamsHigh : Nat := 0x84
/-- Bits 0 to 5 are how many bits of a stream the table is for, and bits 16 and 17 its kind. -/
def streamsSize : Nat := 0x88
/-- Where the queue of orders is, low half. Bits 0 to 4 are its size, as a power of two. -/
def ordersLow : Nat := 0x90
/-- Its high half. -/
def ordersHigh : Nat := 0x94
/-- How far the driver has written orders. The bit above the places turns over with each round. -/
def ordersEnd : Nat := 0x98
/-- How far the SMMU has carried them out, in the same way. Bits 24 to 30 say what is wrong if it stopped at one. -/
def ordersDone : Nat := 0x9c

/-- What is known of an SMMU. -/
structure Chip where
  /-- How many bits of an address it can use. -/
  reach : Nat
  /-- Whether its devices may ask for translations, and then come with addresses that they say are translated. -/
  ats : Bool
  deriving DecidableEq

/-- The registers whose part in this is known. -/
def Known (r : Nat) : Prop :=
  r ∈ [control, attributes, options, streamsLow, streamsHigh, streamsSize, ordersLow, ordersHigh, ordersEnd, ordersDone]

/-- What a register may hold. The SMMU is handed over shut. -/
abbrev Register (t : Trace) := t.Register (fun _ => false) (· == control)

/-- The last change of what runs has taken effect: the SMMU said so. -/
def Settled : Trace → Prop
  | [] => True
  | .write r _ :: t => r ≠ control ∧ Settled t
  | .read r v :: t => Settled t ∨ r = controlDone ∧ Register t control (bits v 0 5)
  | _ :: t => Settled t

/-- What runs was changed again before the last change had taken effect. Then any of the values can be the one that counts in the end, whatever the
SMMU said in between. -/
def Hasty : Trace → Prop
  | [] => False
  | .write r _ :: t => r = control ∧ ¬ Settled t ∨ Hasty t
  | _ :: t => Hasty t

/-! ## Orders and flushes -/

/-- The four words of order `k` in the queue at this address may be these. -/
def Order (t : Trace) (base k : Nat) (w : Nat → Nat) : Prop := ∀ j, j < 4 → t.Word (base + 16 * k + 4 * j) (w j)

/-- An order that has the SMMU write nothing: to forget entries (4) or addresses (0x30), or to say when everything before it is
done (0x46), without a message. -/
def Harmless (w : Nat → Nat) : Prop := bits (w 0) 0 8 = 4 ∨ bits (w 0) 0 8 = 0x30 ∨ bits (w 0) 0 8 = 0x46 ∧ bits (w 0) 12 2 = 0

/-- The orders of a flush, in a queue of four: forget all entries, say when that is done, forget all addresses, and say when that is
done. An entry that is still in use can bring back its addresses, so it has to go first. -/
def flush : List Nat := [4, 0, 31, 0, 0x46, 0, 0, 0, 0x30, 0, 0, 0, 0x46, 0, 0, 0]

/-- The queue of orders runs, is at this address, and has four places. -/
def Queue (t : Trace) (base : Nat) : Prop :=
  ∃ v low high, Register t control v ∧ bit v 3 ∧ Register t ordersLow low ∧ Register t ordersHigh high ∧ bits low 0 5 = 2 ∧
    base = wide (low / 64 * 64) high

/-- The driver only asked something. -/
def Asked : Event → Prop
  | .read _ _ | .load _ _ _ => True
  | _ => False

/-- All orders up to this place were carried out: the driver put the SMMU there itself, or the SMMU said so, and no order was given
since. -/
def Idle (t : Trace) (place : Nat) : Prop :=
  ∃ l t', (t = l ++ .write ordersDone place :: t' ∨ t = l ++ .read ordersDone place :: t') ∧ Register t' ordersEnd place ∧
    ∀ e ∈ l, ∀ r v, e = .write r v → r ≠ ordersEnd ∧ r ≠ ordersDone

/-- The driver gave the four orders of a flush, up to this place, while the SMMU was idle, and changed nothing since. -/
def Ordered (t : Trace) (new : Nat) : Prop :=
  ∃ (old : Nat) (l t' : Trace) (base : Nat), t = l ++ .write ordersEnd new :: t' ∧ (∀ x ∈ l, Asked x) ∧ Idle t' old ∧
    new = (old + 4) % 8 ∧ Queue t' base ∧ ∀ k, k < 16 → t'.Wrote (base + 4 * k) (flush.getD k 0)

/-- **The SMMU shows that it forgot everything:** it says that it has carried out the orders of a flush. -/
def Flushes (e : Event) (t : Trace) : Prop := ∃ new, e = .read ordersDone new ∧ Ordered t new

/-- **What the SMMU may take a word for:** what it holds, or held at any time since the last flush. -/
def Held : Trace → (address value : Nat) → Prop
  | [], _, _ => True
  | e :: t, x, v => Trace.Word (e :: t) x v ∨ ¬ Flushes e t ∧ Held t x v

/-- **Where a walk may begin:** the SMMU translates with this table of streams, or did at any time since the last flush. -/
def Streams : Trace → (low high size : Nat) → Prop
  | [], _, _, _ => False
  | e :: t, low, high, size => (∃ v, Register (e :: t) control v ∧ bit v 0 ∧ Register (e :: t) streamsLow low ∧ Register (e :: t) streamsHigh high ∧
      Register (e :: t) streamsSize size) ∨ ¬ Flushes e t ∧ Streams t low high size

/-! ## Walks -/

/-- Where an SMMU, or a device behind it, can be. -/
inductive Place where
  /-- The SMMU has the queue of orders at this address. -/
  | orders (base : Nat)
  /-- It has the table of streams: where it is, and how many it is for. -/
  | streams (base count : Nat)
  /-- It took the entry of this stream, at this address, for a valid one. Its addresses are kept under this name. -/
  | entry (stream address name : Nat)
  /-- For this stream it has a table of level 1, 2 or 3 at `base`, with so many descriptors. They are for the device's addresses
  after `first`. -/
  | table (stream level first base count : Nat)
  /-- **The device with this stream reaches memory.** Its addresses from `first` on lead to those from `base` on, so many bytes. -/
  | page (stream first base size : Nat)

/-- How many bytes one descriptor in a table of this level is for: 1 GiB, 2 MiB or 4 KiB. -/
def span (level : Nat) : Nat := 2 ^ (39 - 9 * level)

/-- The entry of a stream is as described here: only stage 2, no word of the device is taken for a translation (bits 28 and 29 of word 2), pages
of 4 KiB, the first table is one of level 1, for 32 to 43 bits but not more than the SMMU has, and the SMMU writes nothing to the tables. Word 4 has
the name for the addresses, word 5 the kind of the tables, and words 6 and 7 where the first one is. -/
def Plain (chip : Chip) (w : Nat → Nat) : Prop :=
  bits (w 0) 1 3 = 6 ∧ w 0 < 16 ∧ (∀ k, k < 16 → k ∈ [1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15] → w k = 0) ∧ w 4 < 2 ^ 16 ∧
    w 5 / 2 ^ 19 = 1 ∧ bits (w 5) 14 2 = 0 ∧ bits (w 5) 6 2 = 1 ∧ (21 ≤ bits (w 5) 0 6 ∧ bits (w 5) 0 6 ≤ 32 ∧ 64 ≤ bits (w 5) 0 6 + chip.reach) ∧ w 7 < 2 ^ 16

/-- What an SMMU with one of these settings does is not described. -/
def Strange (chip : Chip) (t : Trace) : Prop :=
  (∃ v, Register t control v ∧ v ≠ 0 ∧ (32 ≤ v ∨ bits v 1 2 ≠ 0 ∨ bit v 0 ∧ chip.ats ∧ ¬ bit v 4)) ∨
    (∃ v low, Register t control v ∧ bit v 3 ∧ Register t ordersLow low ∧ bits low 0 5 ≠ 2) ∨
    (∃ v size, Register t control v ∧ bit v 0 ∧ Register t streamsSize size ∧ 64 ≤ size) ∨ Hasty t

/-- **Where the SMMU and its devices can get,** by what it may take registers and words of memory for. -/
inductive Walk (chip : Chip) (t : Trace) : Place → Prop where
  /-- Anywhere, if the settings are not described here. -/
  | strange {p : Place} : Strange chip t → Walk chip t p
  /-- It has the queue of orders. -/
  | orders {base : Nat} : Queue t base → Walk chip t (.orders base)
  /-- An order that is not described here. An order is read when the driver has said that it is there, and not kept. -/
  | order {base k : Nat} {w : Nat → Nat} {p : Place} : Walk chip t (.orders base) → k < 4 → Order t base k w → ¬ Harmless w → Walk chip t p
  /-- It has the table of streams, which begins at a multiple of its size. -/
  | streams {low high size : Nat} : Streams t low high size →
      Walk chip t (.streams (wide low high / (64 * 2 ^ size) * (64 * 2 ^ size)) (2 ^ size))
  /-- From there it goes to every entry that may be valid. A stream that the table is not for is refused. -/
  | entry {base count stream v name : Nat} : Walk chip t (.streams base count) → stream < count → Held t (base + 64 * stream) v → bit v 0 →
      Held t (base + 64 * stream + 16) name → Walk chip t (.entry stream (base + 64 * stream) name)
  /-- An entry that is not described here, unless it says that the stream is refused. -/
  | odd {stream address name : Nat} {w : Nat → Nat} {p : Place} : Walk chip t (.entry stream address name) →
      (∀ k, k < 16 → Held t (address + 4 * k) (w k)) → bit (w 0) 0 → 4 ≤ bits (w 0) 1 3 → ¬ Plain chip w → Walk chip t p
  /-- From an entry to the first table, which begins at a multiple of its size. -/
  | root {stream address name : Nat} {w : Nat → Nat} : Walk chip t (.entry stream address name) →
      (∀ k, k < 16 → Held t (address + 4 * k) (w k)) → bit (w 0) 0 → Plain chip w →
      Walk chip t (.table stream 1 0 (wide (w 6) (w 7) / (8 * 2 ^ (34 - bits (w 5) 0 6)) * (8 * 2 ^ (34 - bits (w 5) 0 6))) (2 ^ (34 - bits (w 5) 0 6)))
  /-- A descriptor with bits that are not described here. One of them stands for sixteen descriptors that go together. -/
  | wild {stream level first base count i low high : Nat} {p : Place} : Walk chip t (.table stream level first base count) → i < count →
      Held t (base + 8 * i) low → Held t (base + 8 * i + 4) high → bit low 0 → 2 ^ 16 ≤ high → Walk chip t p
  /-- From a table to the next one. -/
  | table {stream level first base count i low high : Nat} : Walk chip t (.table stream level first base count) → i < count →
      Held t (base + 8 * i) low → Held t (base + 8 * i + 4) high → bit low 0 → bit low 1 → level < 3 →
      Walk chip t (.table stream (level + 1) (first + span level * i) (wide low high / 4096 * 4096) 512)
  /-- From a table to memory: a block, or a page if it is the last table. There a descriptor without bit 1 leads nowhere. -/
  | page {stream level first base count i low high : Nat} : Walk chip t (.table stream level first base count) → i < count →
      Held t (base + 8 * i) low → Held t (base + 8 * i + 4) high → bit low 0 → (bit low 1 ↔ level = 3) →
      Walk chip t (.page stream (first + span level * i) (wide low high / span level * span level) (span level))
  /-- What was found for one stream is used for another whose addresses are kept under the same name. -/
  | shared {stream address other address' name first base size : Nat} : Walk chip t (.entry stream address name) →
      Walk chip t (.entry other address' name) → Walk chip t (.page other first base size) → Walk chip t (.page stream first base size)

/-- What is touched at a place, if its addresses are not too long. What a device reaches it may read and write. -/
def Named : Place → Span
  | .orders base => ⟨base, 64⟩
  | .streams base count => ⟨base, 64 * count⟩
  | .entry _ address _ => ⟨address, 64⟩
  | .table _ _ _ base count => ⟨base, 8 * count⟩
  | .page _ _ base size => ⟨base, size⟩

/-- The SMMU shows that it is off: it was told so, and that has taken effect. It reads no order more and takes in no request. What it took in before
goes on. -/
def Off (e : Event) (t : Trace) : Prop := ∃ v, e = .read controlDone v ∧ bits v 0 5 = 0 ∧ Register t control 0 ∧ ∀ c, Register t control c → c = 0

/-- Where the SMMU and its devices can come to, without what shows that they are done with a buffer. -/
def paths (chip : Chip) : Hardware where
  Place := Place
  Begins := Walk chip
  -- A walk is one step, because all of it is found again after a flush.
  Moves _ _ _ := False
  Touches _ p s := s = Named p ∨ (Named p).Past chip.reach
  Writes p := match p with
    | .page _ _ _ _ => True
    | _ => False
  -- Word 0 of an entry says whether it is valid.
  Owner _ p s word := match p with
    | .streams base count => word = 0 ∧ ∃ i, i < count ∧ s = ⟨base + 64 * i, 64⟩
    | _ => False
  Done _ _ _ := False
  Leaves e t p := match p with
    | .orders _ => Off e t
    | _ => Flushes e t
  Uses _ p s := match p with
    -- It finds out by one word whether an entry is valid, and reads that word whole.
    | .streams _ _ => False
    | .entry _ address _ => s = ⟨address + 4, 60⟩
    | p => s = Named p
  Known := Known

/-- What an SMMU follows, and its devices. -/
def hardware (chip : Chip) : Hardware :=
  { paths chip with
    -- It forgot everything, and it is nowhere now from where the range is touched, nor is a device.
    Done := fun e t s => Flushes e t ∧ ∀ p, (paths chip).At (e :: t) p → (Named p).Apart s }

/-- **The device with this stream may reach this address of the memory now,** when it asks for the address `from_`. -/
def Reaches (chip : Chip) (t : Trace) (stream from_ to : Nat) : Prop :=
  ∃ first base size i, (hardware chip).At t (.page stream first base size) ∧ i < size ∧ from_ = first + i ∧ to = base + i

end OdoDrive.Smmu
