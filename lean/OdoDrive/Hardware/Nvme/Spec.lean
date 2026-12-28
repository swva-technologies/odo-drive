-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Bus.Spec

/-!
# What an NVM Express controller follows

From the NVM Express standard as far as it can be read freely, checked against the names and numbers in Linux's
`include/linux/nvme.h` and QEMU's `hw/nvme`. `docs/SOURCES.md` says which part comes from where.

The driver gives commands in submission queues, 64 bytes each, and the controller answers in completion queues, 16
bytes each. The first pair of queues, the admin queues, is in registers. The others are named by commands in it.

**A command is taken only when its queue's doorbell is rung.** The driver writes a queue's new end to a register, and
the controller may then read the entries up to it. So an entry counts from that write on, and it counts until the
controller answers it.

**An answer is new if its phase bit changed.** The controller turns that bit over each time it goes round the queue. So
an entry of a completion queue says something new only if the bit differs from what was last seen in that place.

**The data of a command** are pages. The first two addresses are in the command. If there are more pages, the second is
the address of a list of the others. A list could go on in another page. Here one that reaches the last place of its page
may lead anywhere: some controllers take the address there for that of another list, also when it is not (Linux has
`NVME_QUIRK_DMAPOOL_ALIGN_512` for one).

**What the driver has no use for is not described.** A controller that is asked for it may touch anything here. These are
other sizes of a page, queues in pieces, metadata, scatter-gather lists, fused commands and all commands but eight.
-/

namespace OdoDrive.Nvme

/-! ## Registers, by their offset -/

/-- Controller Capabilities, low half: bits 0 to 15 are the largest queue less one, bit 16 asks for queues in one
piece, and bits 24 to 31 are the longest time to get ready, in units of 500 ms. -/
def capabilitiesLow : Nat := 0x00
/-- Its high half: bits 0 to 3 are the distance of the doorbells, bit 5 says that there are NVM commands, and bits
16 to 19 are the smallest page. -/
def capabilitiesHigh : Nat := 0x04
/-- Controller Configuration: bit 0 lets the controller run. Bits 4 to 6 choose the commands, 7 to 10 the size of a
page, and 16 to 23 the sizes of the entries of the queues. -/
def control : Nat := 0x14
/-- Controller Status: bit 0 says that it is ready, bit 1 that it failed. -/
def status : Nat := 0x1c
/-- Admin Queue Attributes: how many entries the admin queues have less one, bits 0 to 11 for commands and 16 to 27 for
answers. -/
def adminSizes : Nat := 0x24
/-- Where the admin submission queue is, low half. -/
def adminQueueLow : Nat := 0x28
/-- Its high half. -/
def adminQueueHigh : Nat := 0x2c
/-- Where the admin completion queue is, low half. -/
def adminDoneLow : Nat := 0x30
/-- Its high half. -/
def adminDoneHigh : Nat := 0x34

/-- What is known of a controller and its disk. A driver has to check the last one before it reads or writes. -/
structure Chip where
  /-- How many bits of an address it can use. -/
  reach : Nat
  /-- How far its doorbells are apart: `4 * 2 ^ stride` bytes. -/
  stride : Nat
  /-- A block of the disk has `2 ^ shift` bytes, and nothing beside them. -/
  shift : Nat

/-- The doorbell of a submission queue: how far the driver has written it. -/
def Chip.tail (chip : Chip) (queue : Nat) : Nat := 0x1000 + 2 * queue * (4 * 2 ^ chip.stride)
/-- The doorbell of a completion queue: how far the driver has read it. -/
def Chip.head (chip : Chip) (queue : Nat) : Nat := 0x1000 + (2 * queue + 1) * (4 * 2 ^ chip.stride)

/-- The registers whose part in this is known. -/
def Known (chip : Chip) (r : Nat) : Prop :=
  r ∈ [control, adminSizes, adminQueueLow, adminQueueHigh, adminDoneLow, adminDoneHigh] ∨
    ∃ queue, r = chip.tail queue ∨ r = chip.head queue

/-- What a register may hold. The caller hands the controller over standing still (duty C1), and the addresses of the
admin queues outlast a reset. -/
abbrev Register (t : Trace) := t.Register (fun _ => false) (· == control)

/-- The driver stops the controller. -/
def stops : Event → Bool
  | .write r v => r == control && !bit v 0
  | _ => false

/-- What a doorbell holds: what was written last, or 0 if the controller was stopped since. -/
abbrev Bell (t : Trace) := t.Register stops (fun _ => true)

/-- What the driver last wrote to a word of memory or read there. -/
def Seen : Trace → (address value : Nat) → Prop
  | [], _, _ => False
  | .store a words _ :: t, x, v | .load a words _ :: t, x, v =>
    if a ≤ x ∧ x < a + 4 * words.length ∧ (x - a) % 4 = 0 then words[(x - a) / 4]? = some v
    else Seen t x v
  | _ :: t, x, v => Seen t x v

/-! ## Commands -/

/-- These may be the words of the command at this address. -/
def Command (t : Trace) (a : Nat) (w : Nat → Nat) : Prop := ∀ k, k < 16 → t.Word (a + 4 * k) (w k)

/-- The driver did write them. -/
def Sent (t : Trace) (a : Nat) (w : Nat → Nat) : Prop := ∀ k, k < 16 → t.Wrote (a + 4 * k) (w k)

/-- What a command is. The numbers of admin commands and of others mean different things. -/
def kind (w : Nat → Nat) : Nat := bits (w 0) 0 8

/-- The first address in a command. -/
def one (w : Nat → Nat) : Nat := OdoDrive.wide (w 6) (w 7)
/-- The second. -/
def two (w : Nat → Nat) : Nat := OdoDrive.wide (w 8) (w 9)

/-- How many bytes a command moves that reads or writes. -/
def Chip.size (chip : Chip) (w : Nat → Nat) : Nat := (bits (w 12) 0 16 + 1) * 2 ^ chip.shift

/-- How many bytes from an address on lie in its page. -/
def upTo (a : Nat) : Nat := 4096 - a % 4096

/-- One range of the `n` bytes that a command names. `word` says what words of memory hold. -/
def Data (word : (address value : Nat) → Prop) (w : Nat → Nat) (n : Nat) (s : Span) : Prop :=
  s = ⟨one w, min n (upTo (one w))⟩ ∨
    (upTo (one w) < n ∧ n ≤ upTo (one w) + 4096 ∧ s = ⟨two w, n - upTo (one w)⟩) ∨
    ∃ i low high, upTo (one w) + 4096 < n ∧ upTo (one w) + 4096 * i < n ∧
      word (two w + 8 * i) low ∧ word (two w + 8 * i + 4) high ∧
      s = ⟨OdoDrive.wide low high, min 4096 (n - upTo (one w) - 4096 * i)⟩

/-- The command names a list of pages. -/
def Lists (w : Nat → Nat) (n : Nat) : Prop := upTo (one w) + 4096 < n

/-- The addresses in a command are not as the standard asks, or its list goes on in another page. -/
def Strange (word : (address value : Nat) → Prop) (w : Nat → Nat) (n : Nat) : Prop :=
  one w % 4 ≠ 0 ∨
    (upTo (one w) < n ∧ ¬ Lists w n ∧ two w % 4096 ≠ 0) ∨
    Lists w n ∧ (two w % 8 ≠ 0 ∨ 4088 < two w % 4096 + 8 * ((n - upTo (one w) + 4095) / 4096) ∨
      ∃ i low, upTo (one w) + 4096 * i < n ∧ word (two w + 8 * i) low ∧ low % 4096 ≠ 0)

/-! ## Places -/

/-- Where a controller can be. -/
inductive Place where
  /-- It has this submission queue: its number, where it is, and how many entries it has. -/
  | queue (number base size : Nat)
  /-- It has the command at this address, from the queue with this number. -/
  | command (number address : Nat)
  /-- It has this completion queue: where it is, and how many entries it has. -/
  | answers (base size : Nat)
  /-- It writes what a disk or a controller is to the page at this address. -/
  | page (address : Nat)

/-- What the driver writes to Controller Configuration is as described here: pages of 4 KiB, NVM commands, and entries
of 64 and 16 bytes. -/
def Plain (v : Nat) : Prop := bits v 4 3 = 0 ∧ bits v 7 4 = 0 ∧ bits v 16 4 = 6 ∧ bits v 20 4 = 4

/-- It has one of the admin queues. -/
def Begins (t : Trace) (p : Place) : Prop :=
  ∃ v sizes a a' b b', Register t control v ∧ bit v 0 ∧ Register t adminSizes sizes ∧
    Register t adminQueueLow a ∧ Register t adminQueueHigh a' ∧ Register t adminDoneLow b ∧ Register t adminDoneHigh b' ∧
    (¬ Plain v ∨ p = .queue 0 (OdoDrive.wide (a / 4096 * 4096) a') (bits sizes 0 12 + 1) ∨
      p = .answers (OdoDrive.wide (b / 4096 * 4096) b') (bits sizes 16 12 + 1))

/-- Entry `i` of a queue with so many is one of those that the driver handed over when it moved the doorbell. A doorbell
that points outside of the queue hands over everything. -/
def Handed (size old new i : Nat) : Prop :=
  if old < size ∧ new < size then (if old ≤ new then old ≤ i ∧ i < new else old ≤ i ∧ i < size ∨ i < new) else True

/-- From a queue to the commands that were just handed over, and from an admin command to what it names. -/
def Moves (chip : Chip) (t : Trace) : Place → Place → Prop
  | .queue n base size, .command n' a => n' = n ∧ ∃ new rest old i, t = .write (chip.tail n) new :: rest ∧
      Bell rest (chip.tail n) old ∧ Handed size old new i ∧ a = base + 64 * i
  | .command 0 a, .queue n base size => ∃ w, Command t a w ∧ kind w = 1 ∧ n = bits (w 10) 0 16 ∧
      base = one w ∧ size = bits (w 10) 16 16 + 1
  | .command 0 a, .answers base size => ∃ w, Command t a w ∧ kind w = 5 ∧ base = one w ∧ size = bits (w 10) 16 16 + 1
  | .command 0 a, .page x => ∃ w, Command t a w ∧ kind w = 6 ∧ x = one w
  | _, _ => False

/-- An admin command that touches no memory but by the ways in `Moves`: Create I/O Submission Queue (1) and Completion
Queue (5) in one piece, Identify (6), and Set Features (9) for the number of queues. The addresses are those of pages. Bits 8 to
15 of the first word ask for fused commands and for scatter-gather lists. -/
def Harmless (w : Nat → Nat) : Prop :=
  bits (w 0) 8 8 = 0 ∧ ((kind w = 1 ∨ kind w = 5) ∧ bit (w 11) 0 ∧ one w % 4096 = 0 ∨ kind w = 6 ∧ one w % 4096 = 0 ∨
    kind w = 9 ∧ bits (w 10) 0 8 = 7)

/-- What the controller may touch at a place, if its addresses are not too long for it. -/
def Named (chip : Chip) (t : Trace) (p : Place) (s : Span) : Prop :=
  match p with
  | .queue _ base size => s = ⟨base, 64 * size⟩
  | .answers base size => s = ⟨base, 16 * size⟩
  | .page a => s = ⟨a, 4096⟩
  | .command n a => s = ⟨a, 64⟩ ∨ ∃ w, Command t a w ∧
    if n = 0 then ¬ Harmless w
    -- Flush (0) touches nothing. Write (1) and Read (2) move data.
    else if bits (w 0) 8 8 = 0 ∧ kind w = 0 then False
    else if bits (w 0) 8 8 = 0 ∧ (kind w = 1 ∨ kind w = 2) then
      Data t.Word w (chip.size w) s ∨ Lists w (chip.size w) ∧ s = ⟨two w / 4096 * 4096, 4096⟩ ∨
        Strange t.Word w (chip.size w)
    else True

/-- Where the controller can come to, without what shows that it left. -/
def paths (chip : Chip) : Hardware where
  Place := Place
  Begins := Begins
  Moves := Moves chip
  Touches t p s := Named chip t p s ∨ ∃ s', Named chip t p s' ∧ s'.Past chip.reach
  Writes p := match p with
    | .answers _ _ | .page _ => True
    | _ => False
  Owner _ _ _ _ := False
  Done _ _ _ := False
  Leaves _ _ _ := False
  Uses t p s := match p with
    -- The entries of a submission queue that were not handed over are the driver's (assumption A8).
    | .queue _ _ _ => False
    | .answers base size => s = ⟨base, 16 * size⟩
    | .page a => s = ⟨a, 4096⟩
    | .command n a => s = ⟨a, 64⟩ ∨ n ≠ 0 ∧ ∃ w, Command t a w ∧ (kind w = 1 ∨ kind w = 2) ∧
        Lists w (chip.size w) ∧ s = ⟨two w / 4096 * 4096, 4096⟩
  Known := Known chip

/-- The controller shows that it stands still: it was told to, and it is not ready any more. All queues but the admin
queues are gone then, and it takes no command. -/
def Stands (e : Event) (t : Trace) : Prop :=
  ∃ v c, e = .read status v ∧ ¬ bit v 0 ∧ Register t control c ∧ ¬ bit c 0

/-- The controller shows that it is done with the command at this address of this queue: there is a new entry in a completion
queue, read with its last word first, that names the queue and the number of the command. No other command of the queue may
ever have had that number. -/
def Answered (chip : Chip) (e : Event) (t : Trace) (n a : Nat) : Prop :=
  ∃ base size i words old w2 w3, e = .load (base + 16 * i) words 3 ∧ (paths chip).Follows t (.answers base size) ∧
    i < size ∧ words[2]? = some w2 ∧ words[3]? = some w3 ∧ Seen t (base + 16 * i + 12) old ∧ bit w3 16 ≠ bit old 16 ∧
    bits w2 16 16 = n ∧ (∃ v, t.Wrote a v ∧ bits v 16 16 = bits w3 0 16) ∧
    ∀ a' v, (paths chip).Follows t (.command n a') → t.Word a' v → bits v 16 16 = bits w3 0 16 → a' = a

/-- What an NVM Express controller follows. -/
def hardware (chip : Chip) : Hardware :=
  { paths chip with
    Done := fun e t s => Stands e t ∨ ∃ n a w, Answered chip e t n a ∧ n ≠ 0 ∧ Sent t a w ∧ (kind w = 1 ∨ kind w = 2) ∧
      -- Every byte of the range is one that the command names.
      ∀ x, s.Holds x → ∃ s', Data t.Wrote w (chip.size w) s' ∧ s'.Holds x
    Leaves := fun e t p => Stands e t ∨ match p with
      | .command n a => Answered chip e t n a
      | _ => False }

end OdoDrive.Nvme
