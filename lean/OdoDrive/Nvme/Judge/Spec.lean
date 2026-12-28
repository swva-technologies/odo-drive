-- SPDX-License-Identifier: MIT
import OdoDrive.Nvme.Driver.Spec

/-!
# Whether an NVMe controller and its memory can be served

What a controller says of itself is input: it can be wrong, and it can be more or less than the driver needs. The
registers are read once, before the start, and this decides. What the disk says is not known before the driver has asked it.
-/

namespace OdoDrive.Nvme

/-- What the caller says beside the memory. -/
structure Wishes where
  /-- How long a request may take, in microseconds. -/
  limit : Nat
  /-- How many bits of an address the controller can use. The standard says 64. -/
  reach : Nat
  /-- A block of the disk has `2 ^ shift` bytes. -/
  shift : Nat
  /-- How many entries the queues for requests have. -/
  depth : Nat

/-- Why a controller or its memory cannot be served. -/
inductive Refusal where
  /-- It takes no commands for reading and writing, or it has no pages of 4 KiB. A controller that is not there says that too. -/
  | commands
  /-- The queues do not have 16, 32, 48 or 64 entries, or the controller has only shorter ones. -/
  | depth
  /-- A block does not have 512, 1024, 2048 or 4096 bytes. -/
  | blocks
  /-- Addresses have more bits than the controller can use. -/
  | reach
  /-- The memory is not as `Memory.Valid` asks, or lies at the end of what 64 bits can say. -/
  | memory
  /-- The memory for rings is too short, there is no page for buffers, or one of both does not begin with a page. -/
  | room
  deriving DecidableEq, Repr

/-- Judges a controller. -/
def judge (w : Wishes) (m : Memory) (registers : Nat → Nat) : Except Refusal Config :=
  let first := registers capabilitiesLow
  let more := registers capabilitiesHigh
  if ¬ (bit more 5 = true ∧ bits more 16 4 = 0) then .error .commands
  else if ¬ (w.depth % 16 = 0 ∧ (16 ≤ w.depth ∧ w.depth ≤ 64) ∧ w.depth ≤ bits first 0 16 + 1) then .error .depth
  else if ¬ (9 ≤ w.shift ∧ w.shift ≤ 12) then .error .blocks
  else if ¬ m.addressBits ≤ w.reach then .error .reach
  else match m.grant.buffers with
    | [data] =>
      let pages := min 65536 (data.length / 4096)
      if ¬ (Grant.sound m data ∧ m.grant.rings.start ≤ 2 ^ 64 - 2 ^ 29 ∧ data.start ≤ 2 ^ 64 - 2 ^ 29) then .error .memory
      else if ¬ (4096 * (6 + (pages + 255) / 256) ≤ m.grant.rings.length ∧ m.grant.rings.start % 4096 = 0 ∧ data.start % 4096 = 0 ∧
          1 ≤ pages) then .error .room
      else .ok
        { memory := m
          chip := ⟨w.reach, bits more 0 4, w.shift⟩
          depth := w.depth
          pages
          patience := (bits first 24 8 + 1) * 500000
          limit := w.limit }
    | _ => .error .room

/-! ## The judge as words

It works on the driver's words, `room` of them. The caller has written what it knows: words 8 to 13, 15, 16 and 19 to 21 are as in
`configOf`, and 64 and 65 are what the two registers of `capabilities` held. The judge writes the others. Word 57 gets the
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
  limit := (words 19).toNat
  reach := (words 13).toNat
  shift := (words 15).toNat
  depth := (words 16).toNat

/-- The registers in some words. -/
def registersOf (words : Nat → UInt64) (register : Nat) : Nat :=
  if register = capabilitiesLow then (words 64).toNat else (words 65).toNat

/-- What the judge has to answer to some words: the configuration and how the driver starts, or why not. -/
def judged (words : Nat → UInt64) : Except Refusal (Config × State) :=
  (judge (wishesOf words) (memoryOf words) (registersOf words)).map fun c => (c, start c)

/-- The number of a refusal. 0 stands for none. -/
def Refusal.number : Refusal → Nat
  | .commands => 1
  | .depth => 2
  | .blocks => 3
  | .reach => 4
  | .memory => 5
  | .room => 6

/-- The refusal with a number. -/
def refusalOf : Nat → Option Refusal
  | 1 => some .commands
  | 2 => some .depth
  | 3 => some .blocks
  | 4 => some .reach
  | 5 => some .memory
  | 6 => some .room
  | _ => none

end OdoDrive.Nvme
