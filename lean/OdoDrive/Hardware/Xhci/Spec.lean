-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Bus.Spec

/-!
# What a USB host controller follows

From the eXtensible Host Controller Interface specification, version 1.2 (xHCI): registers in
chapter 5, data structures in chapter 6, scratchpad buffers in section 4.20.

An xHCI controller follows the most of the three. Registers lead it to the command ring, to the table
of events and to the array of device contexts. That array leads to pages the controller keeps
for itself and to one context for each device. Commands lead to input contexts, those to the
rings of the endpoints, and the rings to the data.

The registers lie in blocks whose places the controller states itself. So a register has a number of
ours here: its block's number times 65,536, plus its offset in the block.
-/

namespace OdoDrive.Xhci

/-! ## Registers -/

/-- Structural Parameters 1, a capability: how many devices and ports the controller can have. -/
def structural1 : Nat := 0x0_0004
/-- Structural Parameters 2, a capability: how many scratchpad pages the controller wants. -/
def structural2 : Nat := 0x0_0008
/-- Capability Parameters 1: bit 2 says that contexts have 64 bytes, not 32. -/
def capabilities1 : Nat := 0x0_0010
/-- USB Command: bit 0 lets the controller run, bit 1 resets it. -/
def usbCommand : Nat := 0x1_0000
/-- USB Status: bit 0 says that the controller stands still, bit 11 that it is not ready. -/
def usbStatus : Nat := 0x1_0004
/-- Page Size: bit `n` says that a page has `2 ^ (n + 12)` bytes. -/
def pageSize : Nat := 0x1_0008
/-- Command Ring Control, low half. Bit 0 is the cycle bit. -/
def commandLow : Nat := 0x1_0018
/-- Command Ring Control, high half. -/
def commandHigh : Nat := 0x1_001c
/-- Device Context Base Address Array Pointer, low half. -/
def arrayLow : Nat := 0x1_0030
/-- Device Context Base Address Array Pointer, high half. -/
def arrayHigh : Nat := 0x1_0034
/-- Configure: bits 0 to 7 are how many devices are allowed. -/
def configure : Nat := 0x1_0038
/-- How many segments an interrupter's event ring has. -/
def segments (interrupter : Nat) : Nat := 0x2_0028 + 32 * interrupter
/-- The address of an interrupter's table of segments, low half. -/
def tableLow (interrupter : Nat) : Nat := 0x2_0030 + 32 * interrupter
/-- The address of an interrupter's table of segments, high half. -/
def tableHigh (interrupter : Nat) : Nat := 0x2_0034 + 32 * interrupter

/-! These say nothing about memory. The controller only compares the Event Ring Dequeue Pointer with where it writes, and a
doorbell only tells it to look at a ring. -/

/-- Port Status and Control of a port, from 1 on. -/
def portStatus (port : Nat) : Nat := 0x1_0400 + 16 * (port - 1)
/-- Interrupter Management of the first interrupter: bit 0 is a pending interrupt, bit 1 allows them. -/
def management : Nat := 0x2_0020
/-- Event Ring Dequeue Pointer, low half. Bit 3 says that the driver has seen the interrupt. -/
def dequeueLow : Nat := 0x2_0038
/-- Event Ring Dequeue Pointer, high half. -/
def dequeueHigh : Nat := 0x2_003c
/-- The doorbell of a slot. That of the command ring is number 0. -/
def doorbell (slot : Nat) : Nat := 0x3_0000 + 4 * slot

/-- The registers whose part in this is known. -/
def Known (r : Nat) : Prop :=
  r ∈ [usbCommand, usbStatus, commandLow, commandHigh, arrayLow, arrayHigh, configure, management, dequeueLow, dequeueHigh] ∨
    (∃ i, i < 1024 ∧ (r = segments i ∨ r = tableLow i ∨ r = tableHigh i)) ∨
    (∃ port, 1 ≤ port ∧ port ≤ 255 ∧ r = portStatus port) ∨ ∃ slot, slot ≤ 255 ∧ r = doorbell slot

/-- A reset puts every register back to zero. -/
def resets : Event → Bool
  | .write 0x1_0000 v => bit v 1
  | _ => false

/-- What a register may hold. The caller hands the controller over standing still (duty C1). -/
abbrev Register (t : Trace) := t.Register resets (· == usbCommand)

/-- The controller may be running. -/
def Runs (t : Trace) : Prop := ∃ v, Register t usbCommand v ∧ bit v 0

/-- What a chip does otherwise than the standard says. Its registers do not tell, so the caller has to know the chip. -/
structure Chip where
  /-- How many bits of an address it can use. One that follows the standard has 64 if it says that it takes long addresses,
  and the driver looks at what it says too. -/
  reach : Nat
  /-- Over a reset it keeps the upper halves of the addresses in its registers, and may put one of them before a new lower half. -/
  keeps : Bool
  deriving DecidableEq, Repr

/-- A chip that does what the standard says. -/
def Chip.standard : Chip := ⟨64, false⟩

/-- What the controller may take for the upper half of an address, from this register. A chip that keeps them may take any that
was ever written there. When the driver got it, none but zero was (duty C12). -/
def Upper (chip : Chip) (t : Trace) (register value : Nat) : Prop :=
  Register t register value ∨ chip.keeps = true ∧ (value = 0 ∨ .write register value ∈ t)

/-- How many entries a controller may read ahead of the one it is at: a page of them. The standard has it read no further than
to the link at the end of a ring. Some chips read on, and do nothing with what they find there. The driver leaves room for that
behind every ring, so no chip has to be told apart. -/
def ahead : Nat := 256

/-- A context may have this size. -/
def ContextSize (t : Trace) (size : Nat) : Prop :=
  (size = 32 ∨ size = 64) ∧
    ∀ v, .read capabilities1 v ∈ t → size = if bit v 2 then 64 else 32

/-- The controller may use a scratchpad page with this number, by what it said it wants. -/
def Scratch (t : Trace) (page : Nat) : Prop :=
  page < 1024 ∧ ∀ v, .read structural2 v ∈ t → page < 32 * bits v 21 5 + bits v 27 5

/-- A page may have this size. The controller says so in a register with one bit set. -/
def PageSize (t : Trace) (size : Nat) : Prop :=
  ∀ v, .read pageSize v ∈ t → ∃ n < 16, bit v n ∧ size = 2 ^ (n + 12)

/-- Where a controller can be, with the address there. -/
inductive Place where
  /-- The array of device contexts. -/
  | array (at_ : Nat)
  /-- The array of scratchpad pages. -/
  | scratchpads (at_ : Nat)
  /-- A scratchpad page. -/
  | page (at_ : Nat)
  /-- A context that the array names for a device. -/
  | device (at_ : Nat)
  /-- The same context, from the command on that gave its slot to a device. -/
  | context (slot at_ : Nat)
  /-- The input context of a command, and the device it is for, by its slot. -/
  | input (slot at_ : Nat)
  /-- An interrupter's table of segments. -/
  | table (interrupter at_ : Nat)
  /-- A segment of an event ring, and how many events it has. -/
  | events (at_ count : Nat)
  /-- An entry of the command ring, for a controller that looks for this cycle bit. -/
  | command (at_ : Nat) (cycle : Bool)
  /-- An entry of an endpoint's ring, likewise, and the slot of the device. -/
  | transfer (slot at_ : Nat) (cycle : Bool)

/-- An address in two words of memory from here on, without its lowest `low` bits. -/
def Points (t : Trace) (at_ low address : Nat) : Prop :=
  ∃ a b, t.Word at_ a ∧ t.Word (at_ + 4) b ∧ address = OdoDrive.wide (a / 2 ^ low * 2 ^ low) b

/-- An address in a pair of registers, likewise. -/
def Aims (chip : Chip) (t : Trace) (first second low address : Nat) : Prop :=
  ∃ a b, Register t first a ∧ Upper chip t second b ∧
    address = OdoDrive.wide (a / 2 ^ low * 2 ^ low) b

/-- The entry of a ring at this address belongs to the controller, and has this last word. -/
def Ready (t : Trace) (at_ : Nat) (cycle : Bool) (last : Nat) : Prop :=
  t.Word (at_ + 12) last ∧ bit last 0 = cycle

/-- The type of a ring's entry, from its last word. -/
def kind (last : Nat) : Nat := bits last 10 6

/-- From one entry of a ring to the next: on by 16 bytes, or where a link (type 6) leads. A
link may turn the cycle bit over. An entry of type 0 is an error, which ends the ring. -/
def Next (t : Trace) (at_ : Nat) (cycle : Bool) (at' : Nat) (cycle' : Bool) : Prop :=
  ∃ last, Ready t at_ cycle last ∧ kind last ≠ 0 ∧
    if kind last = 6 then Points t at_ 4 at' ∧ cycle' = (cycle ^^ bit last 1)
    else at' = at_ + 16 ∧ cycle' = cycle

/-- The driver loaded an event at this address and it is new: its cycle bit is not the one that was
there when the driver last loaded or wrote it. -/
def New (t : Trace) (at_ : Nat) (words : List Nat) : Prop :=
  ∃ before after old rest, t = after ++ before ∧
    (∀ e ∈ after, ∀ w, ∀ n, e ≠ .load at_ w n ∧ e ≠ .store at_ w n) ∧
    (∃ n, before = .load at_ old n :: rest ∨ before = .store at_ old n :: rest) ∧
    bit (words.getD 3 0) 0 ≠ bit (old.getD 3 0) 0

/-- The interrupters a controller can have. -/
def interrupters : Nat := 1024

/-- One of the registers that say where an interrupter's table of segments is was just written. -/
def Names (t : Trace) (interrupter : Nat) : Prop :=
  ∃ r v before, t = .write r v :: before ∧
    (r = segments interrupter ∨ r = tableLow interrupter ∨ r = tableHigh interrupter)

/-- What an xHCI controller follows. `hardware` adds when it is done, when it has left and what it may be using.

It begins when it runs, but some do not wait for that with a table of segments. The controller in a DWC3 reads it as soon as the
low half of its address is written, with the high half that is there. Others do so with the high half. So any
write to these registers may make a controller read the table, unless it has no segments. -/
def walk (chip : Chip) : Hardware where
  Place := Place
  Begins t p := match p with
    | .array a => Runs t ∧ Aims chip t arrayLow arrayHigh 6 a
    -- It takes the address of the command ring when that is written or when it starts, and goes on by itself from there.
    | .command a cycle => Runs t ∧ Aims chip t commandLow commandHigh 6 a ∧
        (∃ v, Register t commandLow v ∧ bit v 0 = cycle) ∧
        ∃ r v before, t = .write r v :: before ∧ (r = usbCommand ∨ r = commandLow ∨ r = commandHigh)
    | .table i a => (Runs t ∨ Names t i) ∧ i < interrupters ∧ (∃ n, Register t (segments i) n ∧ bits n 0 16 ≠ 0) ∧
        Aims chip t (tableLow i) (tableHigh i) 6 a
    | _ => False
  Moves t p q := match p, q with
    -- The first entry of the array is for the scratchpads, the others for devices.
    | .array a, .scratchpads b => Scratch t 0 ∧ Points t a 6 b
    | .array a, .device b => ∃ n slot, Register t configure n ∧ 1 ≤ slot ∧ slot ≤ bits n 0 8 ∧
        Points t (a + 8 * slot) 6 b
    | .scratchpads a, .page b => ∃ n, Scratch t n ∧ Points t (a + 8 * n) 12 b
    | .table i a, .events b count => ∃ n k size, Register t (segments i) n ∧ k < bits n 0 16 ∧
        Points t (a + 16 * k) 6 b ∧ t.Word (a + 16 * k + 8) size ∧ count = bits size 0 16
    | .command a c, .command b c' => Next t a c b c'
    -- Address Device, Configure Endpoint and Evaluate Context have an input context.
    | .command a c, .input slot b => ∃ last, Ready t a c last ∧ kind last ∈ [11, 12, 13] ∧
        Points t a 4 b ∧ slot = bits last 24 8
    -- They also give the context of the device to the controller. The array is one that it had while it ran.
    | .command a c, .context slot b => ∃ last first before, Ready t a c last ∧ kind last ∈ [11, 12, 13] ∧
        slot = bits last 24 8 ∧ before <:+ t ∧ Runs before ∧ Aims chip before arrayLow arrayHigh 6 first ∧
        Points t (first + 8 * slot) 6 b
    -- Set TR Dequeue Pointer names a place in an endpoint's ring.
    | .command a c, .transfer slot b c' => ∃ last low, Ready t a c last ∧ kind last = 16 ∧
        Points t a 4 b ∧ t.Word a low ∧ c' = bit low 0 ∧ slot = bits last 24 8
    -- So does each endpoint that an input context adds: the flags are in its second word.
    | .input slot a, .transfer slot' b c' => slot' = slot ∧ ∃ size flags e low, ContextSize t size ∧ t.Word (a + 4) flags ∧
        1 ≤ e ∧ e < 32 ∧ bit flags e ∧ Points t (a + (e + 1) * size + 8) 4 b ∧
        t.Word (a + (e + 1) * size + 8) low ∧ c' = bit low 0
    | .transfer slot a c, .transfer slot' b c' => slot' = slot ∧ Next t a c b c'
    | _, _ => False
  Touches t p s := match p with
    | .array a => ∃ n, Register t configure n ∧ s = ⟨a, 8 * (bits n 0 8 + 1)⟩
    | .scratchpads a => ∃ n, Scratch t n ∧ s = ⟨a + 8 * n, 8⟩
    | .page a => ∃ size, PageSize t size ∧ s = ⟨a, size⟩
    | .device a | .context _ a => ∃ size, ContextSize t size ∧ s = ⟨a, 32 * size⟩
    | .input _ a => ∃ size, ContextSize t size ∧ s = ⟨a, 33 * size⟩
    | .table i a => ∃ n, Register t (segments i) n ∧ s = ⟨a, 16 * bits n 0 16⟩
    | .events a count => s = ⟨a, 16 * count⟩
    | .command a c => s = ⟨a, 16 * (ahead + 1)⟩ ∨
        -- A command of a type not listed here may name memory in a way this file does not know.
        ∃ last, Ready t a c last ∧
          kind last ∉ [0, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23]
    | .transfer _ a c => s = ⟨a, 16 * (ahead + 1)⟩ ∨ ∃ last, Ready t a c last ∧
        -- Normal and Data Stage name a buffer, unless bit 6 says that the data are in the entry.
        ((kind last ∈ [1, 3] ∧ ¬ bit last 6 ∧
            ∃ b size, Points t a 0 b ∧ t.Word (a + 8) size ∧ s = ⟨b, bits size 0 17⟩) ∨
          -- A Setup Stage without its data in the entry, and a type not listed, may name any memory.
          (kind last = 2 ∧ ¬ bit last 6) ∨ kind last ∉ [0, 1, 2, 3, 4, 6, 8])
  Writes p := match p with
    | .page _ | .device _ | .context _ _ | .events _ _ => True
    | _ => False
  Owner _ p s word := match p with
    | .command a _ | .transfer _ a _ => s = ⟨a, 16⟩ ∧ word = 3
    | _ => False
  Done _ _ _ := False
  Leaves _ _ _ := False
  Uses _ _ _ := False
  Known := Known

/-! ## When it has left a place -/

/-- The controller goes from one entry of a ring to the next. -/
def Step (t : Trace) : Place → Place → Prop
  | .command a c, .command b c' => Next t a c b c'
  | .transfer slot a c, .transfer slot' b c' => slot' = slot ∧ Next t a c b c'
  | _, _ => False

/-- It comes from one entry to another, in some steps or in none. -/
inductive Reaches (t : Trace) : Place → Place → Prop where
  /-- In none. -/
  | same (p : Place) : Reaches t p p
  /-- In one more. -/
  | step {p q r : Place} : Step t p q → Reaches t q r → Reaches t p r

/-- An entry may be one that comes after another. In a ring that leads back to itself every entry does. -/
def Beyond (t : Trace) (p q : Place) : Prop := ∃ next, Step t p next ∧ Reaches t next q

/-- This event is new and has these words. -/
def Tells (e : Event) (t : Trace) (words : List Nat) : Prop := ∃ at_, e = .load at_ words 3 ∧ New t at_ words

/-- The entry that an event is about. -/
def about (words : List Nat) : Nat := OdoDrive.wide (words.getD 0 0) (words.getD 1 0)

/-- How the work ended that an event is about. 1 is success. -/
def code (words : List Nat) : Nat := bits (words.getD 2 0) 24 8

/-- The controller said that the command ring stands still (code 24, Command Ring Stopped), and no doorbell and no start let it go on since. -/
def Stopped (t : Trace) : Prop :=
  ∃ later e before words, t = later ++ e :: before ∧ Tells e before words ∧ kind (words.getD 3 0) = 33 ∧ code words = 24 ∧
    ∀ x ∈ later, ∀ v, x ≠ .write (doorbell 0) v ∧ x ≠ .write usbCommand v

/-- This event, after this trace, shows that the controller has left this place.

A ring serves one endpoint here. If a driver gave one to two of them, an event of the first would say nothing of the
second. -/
def Leaves (chip : Chip) (e : Event) (t : Trace) (p : Place) : Prop :=
  -- It stands still, and was told to and not told otherwise since.
  (∃ v, e = .read usbStatus v ∧ bit v 0 ∧ ¬ Runs t) ∨
  (∃ words, Tells e t words ∧
    -- An entry of an endpoint's ring ended well (1), or with fewer data than there was room for (13). So all entries up to it
    -- are done, unless the ring leads to them again. After any other end the controller may take the entry once more.
    ((kind (words.getD 3 0) = 32 ∧ ¬ bit (words.getD 3 0) 2 ∧ code words ∈ [1, 13] ∧
        ∃ slot cycle last, Ready t (about words) cycle last ∧ Reaches t p (.transfer slot (about words) cycle) ∧
          ¬ Beyond t (.transfer slot (about words) cycle) p) ∨
      -- A command is over, in whatever way. One that was stopped is over with code 25, Command Aborted. Code 24 ends none: it
      -- names the entry at which the ring stands, and the controller goes on there if it is told to.
      (kind (words.getD 3 0) = 33 ∧ code words ≠ 24 ∧ ∃ cycle last, Ready t (about words) cycle last ∧
        match p with
        | .command _ _ => ¬ Beyond t (.command (about words) cycle) p
        -- What it named is left too, if the ring has no other command after it. The rings and the context of a device are
        -- left when Disable Slot (type 10) succeeded.
        | .input _ _ => ∀ q r, Beyond t (.command (about words) cycle) q → ¬ (walk chip).Moves t q r
        | .transfer slot _ _ | .context slot _ => code words = 1 ∧ kind last = 10 ∧ slot = bits last 24 8 ∧
            ∀ q r, Beyond t (.command (about words) cycle) q → ¬ (walk chip).Moves t q r
        | _ => False))) ∨
  -- While the command ring stands still, no command is at work, and a new address takes the place of the old one.
  ∃ v, e = .write commandLow v ∧ Stopped t ∧ ((∃ a c, p = .command a c) ∨ ∃ slot a, p = .input slot a)

/-- What the controller may be using of the descriptors at this place. -/
def Uses (chip : Chip) (t : Trace) (p : Place) (s : Span) : Prop :=
  match p with
  | .command a c => s = ⟨a, 16⟩ ∧ (∃ last, Ready t a c last) ∧ ¬ Stopped t
  | .transfer _ a c => s = ⟨a, 16⟩ ∧ ∃ last, Ready t a c last
  -- A context that no command gave to it is not looked at. The one that a command gave to it is at `context`.
  | .device _ => False
  | _ => (walk chip).Touches t p s

/-- An xHCI controller in a chip of this kind. -/
def hardware (chip : Chip) : Hardware where
  Place := Place
  Begins := (walk chip).Begins
  Moves := (walk chip).Moves
  Touches t p s := (walk chip).Touches t p s ∨ ∃ s', (walk chip).Touches t p s' ∧ s'.Past chip.reach
  Writes := (walk chip).Writes
  Owner := (walk chip).Owner
  Done e t s :=
    (∃ at_ words entry, e = .load at_ words 3 ∧ New t at_ words ∧
      entry = OdoDrive.wide (words.getD 0 0) (words.getD 1 0) ∧
      -- A Transfer Event (type 32) names the entry whose buffer holds this range. Bit 2 would say
      -- that it names none, and the codes left out that the entry is not finished.
      ((kind (words.getD 3 0) = 32 ∧ ¬ bit (words.getD 3 0) 2 ∧
          bits (words.getD 2 0) 24 8 ∉ [14, 15, 26, 27, 28] ∧
          ∃ low high size, t.Wrote entry low ∧ t.Wrote (entry + 4) high ∧
            t.Wrote (entry + 8) size ∧ s.Within ⟨OdoDrive.wide low high, bits size 0 17⟩) ∨
        -- A Command Completion Event (type 33) says that Disable Slot (type 10) succeeded, and only
        -- the rings of that slot lead to this range.
        (kind (words.getD 3 0) = 33 ∧ bits (words.getD 2 0) 24 8 = 1 ∧
          ∃ last, t.Wrote (entry + 12) last ∧ kind last = 10 ∧
            ∀ slot a c last' b size, (walk chip).Follows t (.transfer slot a c) →
              Ready t a c last' → kind last' ∈ [1, 3] → Points t a 0 b → t.Word (a + 8) size →
              ¬ s.Apart ⟨b, bits size 0 17⟩ → slot = bits last 24 8))) ∨
    -- Or the controller stands still, and was told to and not told otherwise since.
    ∃ v, e = .read usbStatus v ∧ bit v 0 ∧ ¬ Runs t
  Leaves := Leaves chip
  Uses := Uses chip
  Known := Known

/-! ## What the standard forbids before Disable Slot

Section 4.6.4: before a driver gives the slot of a device back, every endpoint of the slot has to be stopped or idle, "otherwise
undefined behavior may occur". Nothing of the above says anything about a controller whose behavior is undefined, so a driver has
to promise that it never comes to that. -/

/-- The bell of this endpoint was rung since the entry at this address was last written. -/
def RungSince (t : Trace) (at_ slot endpoint : Nat) : Prop :=
  ∃ later v before, t = later ++ .write (doorbell slot) v :: before ∧ v % 256 = endpoint ∧
    ∀ e ∈ later, ∀ words n, e ≠ .store at_ words n

/-- This event, after this trace, says that the endpoint does not work any more: a Stop Endpoint for it (type 15) is over, and
nothing was asked of the endpoint since that command was written. Code 1 is success. With 12 the device has no such endpoint
that is enabled, and with 19 the endpoint did not run (section 4.6.9). -/
def Halts (e : Event) (t : Trace) (slot endpoint : Nat) : Prop :=
  ∃ words last, Tells e t words ∧ kind (words.getD 3 0) = 33 ∧ code words ∈ [1, 12, 19] ∧ t.Wrote (about words + 12) last ∧
    kind last = 15 ∧ bits last 24 8 = slot ∧ bits last 16 5 = endpoint ∧ ¬ RungSince t (about words) slot endpoint

/-- The endpoint with this number may be at work: its bell was rung, and it was not stopped since, nor was the whole controller
reset. The standard is content with an endpoint that has nothing left to do. That is not said here, because it takes a
look at the whole ring to know it. -/
def Busy : Trace → (slot endpoint : Nat) → Prop
  | [], _, _ => False
  | e :: t, slot, endpoint =>
    (∃ v, e = .write (doorbell slot) v ∧ v % 256 = endpoint) ∨
      Busy t slot endpoint ∧ resets e = false ∧ ¬ Halts e t slot endpoint

/-- The controller is at a Disable Slot (type 10) for this slot, which it has not said to be over. -/
def Disables (chip : Chip) (t : Trace) (slot : Nat) : Prop :=
  ∃ a cycle last, (hardware chip).At t (.command a cycle) ∧ Ready t a cycle last ∧ kind last = 10 ∧ bits last 24 8 = slot

end OdoDrive.Xhci
