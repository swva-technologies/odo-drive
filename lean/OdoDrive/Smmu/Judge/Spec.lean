-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Spec

/-!
# Whether an SMMU and its memory can be served

What an SMMU says of itself is input: it can be wrong, and it can be more or less than the driver needs. The
registers are read once, before the start and after the SMMU was shut, and this decides.
-/

namespace OdoDrive.Smmu

/-- What the caller says beside the memory. -/
structure Wishes where
  /-- How long the SMMU may take for one thing, in microseconds. -/
  limit : Nat
  /-- The table of streams is for those below `2 ^ depth`. -/
  depth : Nat
  /-- How many devices can have memory at a time. -/
  devices : Nat
  /-- Whether the processor caches the tables, and leaves it to the SMMU to look there. -/
  cached : Bool

/-- Why an SMMU or its memory cannot be served. -/
inductive Refusal where
  /-- It lacks something that the driver needs: stage 2, tables for 64 bits, pages of 4 KiB, a queue of four orders, or tables that the driver can place.
  Or it keeps requests that fail. An SMMU that is not there says that too. -/
  | abilities
  /-- The table of streams is not for 6 to 20 bits, or a stream has fewer. -/
  | streams
  /-- There are not 1 to 16 places for devices. -/
  | devices
  /-- The processor caches the tables, but the SMMU does not look there. -/
  | caches
  /-- Addresses have more than 43 bits, or more than the SMMU can use. -/
  | reach
  /-- It is not shut. -/
  | open
  /-- The memory is not as `Memory.Valid` asks. -/
  | memory
  /-- The memory for the tables is too short, or does not begin at a multiple of their size. -/
  | room
  deriving DecidableEq, Repr

/-- How many bits an address has, by the number that the SMMU says. The driver uses 48 of more. -/
def reachOf (n : Nat) : Nat := if n = 0 then 32 else if n = 1 then 36 else if n = 2 then 40 else if n = 3 then 42 else if n = 4 then 44 else 48

/-- It has what the driver needs. -/
def Able (can has long : Nat) : Prop :=
  (bit can 0 = true ∧ bit can 3 = true ∧ bits can 21 2 ≠ 3 ∧ bits can 24 2 ≠ 2) ∧ (2 ≤ bits has 21 5 ∧ bits has 29 2 = 0) ∧ bit long 4 = true

instance (can has long : Nat) : Decidable (Able can has long) := by unfold Able; infer_instance

/-- It is shut. -/
def Shut (registers : Nat → Nat) : Prop :=
  registers control = 0 ∧ registers controlDone = 0 ∧ bits (registers bypass) 20 12 = 1 ∧ registers interrupts = 0 ∧ registers interruptsDone = 0

instance (registers : Nat → Nat) : Decidable (Shut registers) := by unfold Shut; infer_instance

/-- Judges an SMMU. -/
def judge (w : Wishes) (m : Memory) (registers : Nat → Nat) : Except Refusal Config :=
  let can := registers abilities
  let has := registers sizes
  let long := registers addresses
  let reach := reachOf (bits long 0 3)
  let roots := 2 ^ (m.addressBits - 39)
  if ¬ Able can has long then .error .abilities
  else if ¬ ((6 ≤ w.depth ∧ w.depth ≤ 20) ∧ w.depth ≤ bits has 0 6) then .error .streams
  else if ¬ (1 ≤ w.devices ∧ w.devices ≤ 16) then .error .devices
  else if w.cached = true ∧ ¬ bit can 4 = true then .error .caches
  else if ¬ (m.addressBits ≤ 43 ∧ m.addressBits ≤ reach) then .error .reach
  else if ¬ Shut registers then .error .open
  else match m.grant.buffers with
    | [data] =>
      if ¬ Grant.sound m data then .error .memory
      else if ¬ (64 * 2 ^ w.depth + 4096 * ((roots + 8) * w.devices + 1) ≤ m.grant.rings.length ∧ m.grant.rings.start % (64 * 2 ^ w.depth) = 0 ∧
          (m.grant.rings.start + 64 * 2 ^ w.depth) % (4096 * roots) = 0) then .error .room
      else .ok
        { memory := m
          chip := ⟨reach, bit can 10, w.depth, 2, false⟩
          depth := w.depth
          devices := w.devices
          cached := w.cached
          limit := w.limit }
    | _ => .error .room

/-! ## The judge as words

It works on the driver's words, `room` of them. The caller has written what it knows: words 8 to 12, 15 to 18, 20 and 21 are as in
`configOf`, and 64 to 71 are what the registers of `capabilities` held, in their order. The judge writes the others. Word 57 gets the
number of the refusal, or 0.
-/

/-- The memory in some words. -/
def memoryOf (words : Nat → UInt64) : Memory where
  grant := ⟨⟨(words 8).toNat, (words 9).toNat⟩, [⟨(words 20).toNat, (words 21).toNat⟩]⟩
  addressBits := (words 12).toNat
  rings := sharingOf (words 10).toNat
  buffers := sharingOf (words 11).toNat

/-- The wishes in some words. -/
def wishesOf (words : Nat → UInt64) : Wishes where
  limit := (words 18).toNat
  depth := (words 15).toNat
  devices := (words 16).toNat
  cached := decide ((words 17).toNat = 1)

/-- The registers in some words. -/
def registersOf (words : Nat → UInt64) (register : Nat) : Nat :=
  if register = abilities then (words 64).toNat
  else if register = sizes then (words 65).toNat
  else if register = addresses then (words 66).toNat
  else if register = control then (words 67).toNat
  else if register = controlDone then (words 68).toNat
  else if register = bypass then (words 69).toNat
  else if register = interrupts then (words 70).toNat
  else (words 71).toNat

/-- What the judge has to answer to some words: the configuration and how the driver starts, or why not. -/
def judged (words : Nat → UInt64) : Except Refusal (Config × State) :=
  (judge (wishesOf words) (memoryOf words) (registersOf words)).map fun c => (c, start c)

/-- The number of a refusal. 0 stands for none. -/
def Refusal.number : Refusal → Nat
  | .abilities => 1
  | .streams => 2
  | .devices => 3
  | .caches => 4
  | .reach => 5
  | .open => 6
  | .memory => 7
  | .room => 8

/-- The refusal with a number. -/
def refusalOf : Nat → Option Refusal
  | 1 => some .abilities
  | 2 => some .streams
  | 3 => some .devices
  | 4 => some .caches
  | 5 => some .reach
  | 6 => some .open
  | 7 => some .memory
  | 8 => some .room
  | _ => none

end OdoDrive.Smmu
