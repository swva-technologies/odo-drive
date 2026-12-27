-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Spec

/-!
# Whether a GEM and its memory can be served

What a controller says of itself is input: it can be wrong, and it can be more or less than the driver needs. The
registers are read once, before the start, and this decides.
-/

namespace OdoDrive.Gem

/-- What the caller and the board part say beside the memory. -/
structure Wishes where
  /-- How long sending a frame may take, in microseconds. -/
  limit : Nat
  /-- How many frames may wait to be received. -/
  receives : Nat
  /-- How many may wait to be sent. -/
  sends : Nat
  /-- The size of a buffer. -/
  buffer : Nat
  /-- What the register for the pins to the link chip is to hold, if there is one. -/
  pins : Nat
  /-- The address of the link chip. -/
  chip : Nat
  /-- The clock that the controller divides for talking to the link chip, in MHz. -/
  clock : Nat
  /-- What the board wants of the link chip. -/
  fixes : List Fix

/-- Why a controller or its memory cannot be served. -/
inductive Refusal where
  /-- The controller's queues have a gap, or are more than 8. A controller that is not there says that too. -/
  | queues
  /-- Addresses have more than 32 bits, and the controller takes only short ones. -/
  | reach
  /-- A ring has no descriptor or more than 256, or a buffer is not a multiple of 64 bytes from 1536 to 16320. -/
  | sizes
  /-- What the board part says has no room in the registers, or its clock is 0 or more than 560 MHz. -/
  | board
  /-- The memory is not as `Memory.Valid` asks, a line of the cache is longer than a descriptor or does not divide a buffer,
  or the memory lies at the end of what 64 bits can say. -/
  | memory
  /-- The memory is too short, a part of it goes over a multiple of 4 GiB, the rings do not begin with a whole descriptor, or the
  buffers do not begin at 64 bytes. -/
  | room
  deriving DecidableEq, Repr

/-- How many queues there are, by Design Configuration 6. 0 if that cannot be served. -/
def queuesOf (says : Nat) : Nat :=
  let others := bits says 1 15
  if others = 0 then 1 else if others = 1 then 2 else if others = 3 then 3 else if others = 7 then 4 else if others = 15 then 5
  else if others = 31 then 6 else if others = 63 then 7 else if others = 127 then 8 else 0

/-- How the clock is divided, so that the link chip gets 2.5 MHz or less. -/
def dividerOf (clock : Nat) : Nat :=
  if clock ≤ 20 then 0 else if clock ≤ 40 then 1 else if clock ≤ 80 then 2 else if clock ≤ 120 then 3
  else if clock ≤ 160 then 4 else if clock ≤ 240 then 5 else if clock ≤ 320 then 6 else 7

/-- Whether a fix has room in the registers. -/
def Fix.Fits (f : Fix) : Prop := f.register < 32 ∧ f.ask < 2 ^ 16 ∧ f.keep < 2 ^ 16 ∧ f.set < 2 ^ 16

instance (f : Fix) : Decidable f.Fits := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether lines of this size, if there are lines, divide a size. -/
def Divides (sharing : Sharing) (size : Nat) : Prop :=
  match sharing with
  | .same => True
  | .lines n => size % n = 0

instance (sharing : Sharing) (size : Nat) : Decidable (Divides sharing size) := by unfold Divides; split <;> infer_instance

/-- Judges a controller. -/
def judge (w : Wishes) (m : Memory) (registers : Nat → Nat) : Except Refusal Config :=
  let queues := queuesOf (registers design)
  let first := registers design1
  let reads := registers design10
  let ahead := max (Gem.ahead reads true) (Gem.ahead reads false)
  let wide := decide (32 < m.addressBits)
  let entry := if wide then 16 else 8
  let rings := m.grant.rings
  if queues = 0 then .error .queues
  else if wide = true ∧ ¬ bit (registers design) 23 then .error .reach
  else if ¬ ((1 ≤ w.receives ∧ w.receives ≤ 256) ∧ (1 ≤ w.sends ∧ w.sends ≤ 256) ∧ w.buffer % 64 = 0 ∧ 1536 ≤ w.buffer ∧ w.buffer ≤ 16320) then
    .error .sizes
  else if ¬ (w.pins < 2 ^ 32 ∧ w.chip < 32 ∧ (1 ≤ w.clock ∧ w.clock ≤ 560) ∧ w.fixes.length ≤ 4 ∧ ∀ f ∈ w.fixes, f.Fits) then .error .board
  else match m.grant.buffers with
    | [data] =>
      if ¬ (Grant.sound m data ∧ data.start ≤ 2 ^ 64 - 2 ^ 25 ∧ Divides m.rings entry ∧ Divides m.buffers w.buffer) then .error .memory
      else if ¬ ((w.receives + w.sends + 2 + ahead) * entry ≤ rings.length ∧ rings.start % entry = 0 ∧ OneBlock rings ∧
          data.start % 64 = 0 ∧ OneBlock data ∧ w.buffer ≤ data.length) then .error .room
      else .ok
        { memory := m
          wide
          queues
          ahead
          clears := bit first 23
          bus := if bits first 25 3 = 4 then 2 else if bits first 25 3 = 2 then 1 else 0
          hasPins := bit first 9
          pins := w.pins
          chip := w.chip
          divider := dividerOf w.clock
          fixes := w.fixes
          receives := w.receives
          sends := w.sends
          buffer := w.buffer
          shares := min 1024 (data.length / w.buffer)
          limit := w.limit }
    | _ => .error .room

/-! ## The judge as words

It works on the driver's words, `room` of them. The caller has written what it knows: words 8 to 12, 19, 20, 22 to 25, 27 to 29 and
the fixes are as in `configOf`, word 21 is the clock, and 64 to 66 are what the three registers of `capabilities` held. The judge
writes the others. Word 57 gets the number of the refusal, or 0.
-/

/-- The memory in some words. -/
def memoryOf (words : Nat → UInt64) : Memory where
  grant := ⟨⟨(words 8).toNat, (words 9).toNat⟩, [⟨(words 28).toNat, (words 29).toNat⟩]⟩
  addressBits := (words 12).toNat
  rings := sharingOf (words 10).toNat
  buffers := sharingOf (words 11).toNat

/-- The fixes in some words. -/
def fixesOf (words : Nat → UInt64) : List Fix :=
  (List.range (words 22).toNat).map fun i =>
    ⟨(words (72 + 4 * i)).toNat % 32, (words (73 + 4 * i)).toNat, (words (74 + 4 * i)).toNat, (words (75 + 4 * i)).toNat⟩

/-- The wishes in some words. -/
def wishesOf (words : Nat → UInt64) : Wishes where
  limit := (words 27).toNat
  receives := (words 23).toNat
  sends := (words 24).toNat
  buffer := (words 25).toNat
  pins := (words 19).toNat
  chip := (words 20).toNat
  clock := (words 21).toNat
  fixes := fixesOf words

/-- The registers in some words. -/
def registersOf (words : Nat → UInt64) (register : Nat) : Nat :=
  if register = design then (words 64).toNat
  else if register = design1 then (words 65).toNat
  else (words 66).toNat

/-- What the judge has to answer to some words: the configuration and how the driver starts, or why not. -/
def judged (words : Nat → UInt64) : Except Refusal (Config × State) :=
  (judge (wishesOf words) (memoryOf words) (registersOf words)).map fun c => (c, start c)

/-- The number of a refusal. 0 stands for none. -/
def Refusal.number : Refusal → Nat
  | .queues => 1
  | .reach => 2
  | .sizes => 3
  | .board => 4
  | .memory => 5
  | .room => 6

/-- The refusal with a number. -/
def refusalOf : Nat → Option Refusal
  | 1 => some .queues
  | 2 => some .reach
  | 3 => some .sizes
  | 4 => some .board
  | 5 => some .memory
  | 6 => some .room
  | _ => none

end OdoDrive.Gem
