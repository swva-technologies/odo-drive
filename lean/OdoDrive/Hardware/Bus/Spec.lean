-- SPDX-License-Identifier: MIT

/-!
# What passes between a driver and its device

A driver and its device share two things: the device's registers and some main memory. This
file has the words for both, and one general answer to the question "what can the device touch?".

**A trace** is everything the driver did, newest first, with every answer it got. It holds no
event for what the device writes to memory by itself, because the driver knows that only when it
loads it.

**A device follows addresses.** It starts from some that it finds in registers, and finds others in
memory. `Hardware` says how one kind of controller does this, as its standard describes it, and
`Hardware.Follows` is everywhere it can come to. These definitions err on the side of the device:

* It may be anywhere that it could ever have come to, also if it has long finished there.
* What the driver never wrote may hold anything, so a pointer the driver forgot to set
  points everywhere.

**One thing is assumed here** (A2 in `docs/THREAT_MODEL.md`): a device follows what the driver wrote.
A controller that wrote an address into its own descriptor and then followed it could as well
have used that address at once, and no driver can prevent that.

**A store is one step here, and to the device it is several.** `Trace.Word` jumps from the old words to the new ones, but
a device that reads meanwhile finds some of each. So `Hardware.At` and `Hardware.Uses` say which memory a controller may be
reading right now, and a driver promises to store nothing there (`Driver.Promise.stores_free`). They err on the side of the
device too: only what the controller showed counts as a sign that it has left.
-/

namespace OdoDrive

/-- A range: where it starts and how long it is. -/
structure Span where
  /-- Its first position. -/
  start : Nat
  /-- How many positions it has. -/
  length : Nat
  deriving DecidableEq, Repr

/-- The range holds this position. -/
def Span.Holds (s : Span) (p : Nat) : Prop := s.start ≤ p ∧ p < s.start + s.length

/-- Every position of the first range is in the second. A range that touches nothing is inside
any other. -/
def Span.Within (s t : Span) : Prop :=
  s.length = 0 ∨ t.start ≤ s.start ∧ s.start + s.length ≤ t.start + t.length

/-- Two ranges share no position. -/
def Span.Apart (s t : Span) : Prop :=
  s.length = 0 ∨ t.length = 0 ∨ s.start + s.length ≤ t.start ∨ t.start + t.length ≤ s.start

/-- Some of the range lies where addresses need more than `reach` bits. A controller that can use only so many does not come
there, whatever it says of itself, and where it goes instead is not known. -/
def Span.Past (reach : Nat) (s : Span) : Prop := s.length ≠ 0 ∧ 2 ^ reach < s.start + s.length

instance (s t : Span) : Decidable (s.Within t) := inferInstanceAs (Decidable (_ ∨ _))
instance (s t : Span) : Decidable (s.Apart t) := inferInstanceAs (Decidable (_ ∨ _))

/-- The memory that a driver is given for its device. All addresses here are bus addresses: the
ones the device uses. They need not be the processor's. -/
structure Grant where
  /-- For what the device follows: descriptors, rings, contexts. Only the driver writes here. -/
  rings : Span
  /-- For data. A buffer lies in one of these whole. -/
  buffers : List Span

/-- The range lies in the memory the driver was given. -/
def Grant.Covers (g : Grant) (s : Span) : Prop := s.Within g.rings ∨ ∃ b ∈ g.buffers, s.Within b

instance (g : Grant) (s : Span) : Decidable (g.Covers s) := inferInstanceAs (Decidable (_ ∨ _))

/-- One thing that happened. -/
inductive Event where
  /-- The driver wrote this value to a register of the controller. -/
  | write (register value : Nat)
  /-- The driver read a register, once, and got this value. -/
  | read (register value : Nat)
  /-- The driver wrote a descriptor to shared memory: 32-bit words from this address on, the word
  with the number `last` after all others. -/
  | store (address : Nat) (words : List Nat) (last : Nat)
  /-- The driver read a descriptor, each word once, the word with the number `first` before all
  others, and got these. -/
  | load (address : Nat) (words : List Nat) (first : Nat)
  /-- The driver wrote to a register of the board, which is none of the controller's. -/
  | board (register value : Nat)
  deriving DecidableEq, Repr

/-- Everything that happened so far, the newest first. -/
abbrev Trace := List Event

/-- The register may hold this value: the one last written, if any was. `reset` says which events
put every register back to zero, and `idle` which registers are known to hold zero at the start. -/
def Trace.Register (reset : Event → Bool) (idle : Nat → Bool) :
    Trace → (register value : Nat) → Prop
  | [], r, v => idle r = true → v = 0
  | e :: t, r, v =>
    if reset e then v = 0
    else match e with
      | .write r' v' => if r' = r then v = v' else Register reset idle t r v
      | _ => Register reset idle t r v

/-- The 32-bit word of shared memory at this address may hold this value: the one the driver last
wrote there, if it ever wrote one. -/
def Trace.Word : Trace → (address value : Nat) → Prop
  | [], _, _ => True
  | .store a words _ :: t, x, v =>
    if a ≤ x ∧ x < a + 4 * words.length ∧ (x - a) % 4 = 0 then words[(x - a) / 4]? = some v
    else Trace.Word t x v
  | _ :: t, x, v => Trace.Word t x v

/-- The driver did write this word at this address, and nothing else there since. -/
def Trace.Wrote : Trace → (address value : Nat) → Prop
  | [], _, _ => False
  | .store a words _ :: t, x, v =>
    if a ≤ x ∧ x < a + 4 * words.length ∧ (x - a) % 4 = 0 then words[(x - a) / 4]? = some v
    else Trace.Wrote t x v
  | _ :: t, x, v => Trace.Wrote t x v

/-- This word said so when the driver last wrote it, or when it read it since. What a device takes no more once it gave it
back stays said, whatever else is read there. -/
def Trace.Said (says : Nat → Prop) : Trace → (address : Nat) → Prop
  | [], _ => False
  | .store a words _ :: t, x =>
    if a ≤ x ∧ x < a + 4 * words.length ∧ (x - a) % 4 = 0 then ∃ v, words[(x - a) / 4]? = some v ∧ says v
    else Trace.Said says t x
  | .load a words _ :: t, x =>
    (a ≤ x ∧ x < a + 4 * words.length ∧ (x - a) % 4 = 0 ∧ ∃ v, words[(x - a) / 4]? = some v ∧ says v) ∨ Trace.Said says t x
  | _ :: t, x => Trace.Said says t x

/-- Whether bit `n` of a value is set. -/
abbrev bit (value n : Nat) : Bool := value.testBit n

/-- The `count` bits of a value from bit `low` on, as a number. -/
def bits (value low count : Nat) : Nat := value / 2 ^ low % 2 ^ count

/-- A 64-bit number from its two halves. -/
def wide (low high : Nat) : Nat := low + 2 ^ 32 * high

/-- How one kind of controller finds its way through memory, from its standard. -/
structure Hardware where
  /-- Where the controller can be: an address, and what it takes the memory there for. -/
  Place : Type
  /-- It may begin here, now. -/
  Begins : Trace → Place → Prop
  /-- From the first place it may go on to the second. -/
  Moves : Trace → Place → Place → Prop
  /-- While it is at a place it may read or write this range. -/
  Touches : Trace → Place → Span → Prop
  /-- Whether it may write to the memory at this place, and not only read it. What it does with
  the buffers that a place names does not count here. -/
  Writes : Place → Prop
  /-- The descriptor at this place may be this range and change hands by its word with this number, which
  says whose it is. False if the controller takes what is there without such a word. -/
  Owner : Trace → Place → Span → Nat → Prop
  /-- This event, after this trace, shows that the controller is done with a buffer: it says
  that it finished the work, or that it has stopped. -/
  Done : Event → Trace → Span → Prop
  /-- This event, after this trace, shows that the controller is not at this place any more. It can come there again
  only by the ways above. -/
  Leaves : Event → Trace → Place → Prop
  /-- While it is at a place it may act on what this range of descriptors holds, or write there. Not if a word of the
  descriptor says that it is the driver's: the controller then looks at that word again before it uses the others. -/
  Uses : Trace → Place → Span → Prop
  /-- What this register does to memory is described here. That is so if it says where something is, and also if it is
  known to say nothing about memory. -/
  Known : Nat → Prop

/-- Everywhere the controller can have come to. -/
inductive Hardware.Follows (h : Hardware) : Trace → h.Place → Prop where
  /-- Where it begins. -/
  | begins {t : Trace} {p : h.Place} : h.Begins t p → h.Follows t p
  /-- Where it goes from there. -/
  | moves {t : Trace} {p q : h.Place} : h.Follows t p → h.Moves t p q → h.Follows t q
  /-- It is not known to have left, whatever happened since. -/
  | stays {t : Trace} {p : h.Place} (e : Event) : h.Follows t p → h.Follows (e :: t) p

/-- Where the controller may be right now: it came there, and has not shown since that it left. -/
inductive Hardware.At (h : Hardware) : Trace → h.Place → Prop where
  /-- Where it begins. -/
  | begins {t : Trace} {p : h.Place} : h.Begins t p → h.At t p
  /-- Where it goes from there. -/
  | moves {t : Trace} {p q : h.Place} : h.At t p → h.Moves t p q → h.At t q
  /-- Where it was and still may be. -/
  | stays {t : Trace} {p : h.Place} (e : Event) : h.At t p → ¬ h.Leaves e t p → h.At (e :: t) p

/-- The controller may read or write this range. -/
def Hardware.MayTouch (h : Hardware) (t : Trace) (s : Span) : Prop :=
  ∃ p, h.Follows t p ∧ h.Touches t p s

/-- Whatever the controller may touch is in the memory the driver was given for it. -/
def Hardware.Confined (h : Hardware) (g : Grant) (t : Trace) : Prop :=
  ∀ s, h.MayTouch t s → g.Covers s

end OdoDrive
