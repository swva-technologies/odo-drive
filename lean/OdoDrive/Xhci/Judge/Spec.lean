-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Spec
import OdoDrive.Xhci.Driver.Spec

/-!
# Whether an xHCI controller and its memory can be served

What a controller says of itself is input: it can be wrong, and it can be more or less than the driver needs. The
registers are read once, before the start, and this decides.
-/

namespace OdoDrive.Xhci

/-- What the caller says beside the memory. -/
structure Wishes where
  /-- How long a device may take to answer, in microseconds. -/
  limit : Nat
  /-- The ports to serve, from 1 on, each higher than the one before. -/
  ports : List Nat
  /-- How many devices each of them may take. -/
  perPort : Nat
  /-- What the chip does otherwise than the standard says. -/
  chip : Chip
  /-- Whether each slot gets a large buffer. -/
  large : Bool

/-- Why a controller or its memory cannot be served. -/
inductive Refusal where
  /-- There is no port, there are more than 32, they do not rise, or the controller does not have one of them. -/
  | ports
  /-- The ports may take no device, or more than the controller or the driver can take. -/
  | devices
  /-- The controller does not say one size of pages. -/
  | page
  /-- Addresses have more bits than the chip can use, or more than 32 and the controller takes only short ones, or the chip keeps
  upper halves. -/
  | reach
  /-- The controller wants more than 128 scratchpad pages. -/
  | scratchpads
  /-- The memory is not as `Memory.Valid` asks, or its cache lines do not divide 256 bytes, or it is one of the last
  256 KiB that 64 bits can say. -/
  | memory
  /-- The memory is too short for this controller, does not begin with a page, or its buffers are not one range that
  begins at 1 KiB, or at 64 KiB if there are large buffers. -/
  | room
  deriving DecidableEq, Repr

/-- Whether the ports rise, from after `last`, and end at `top`. -/
def rising (top : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | last, p :: ps => decide (last < p ∧ p ≤ top) && rising top p ps

/-- Judges a controller. -/
def judge (w : Wishes) (m : Memory) (registers : Nat → Nat) : Except Refusal Config :=
  let says := registers structural1
  let more := registers structural2
  let slots := w.ports.length * w.perPort
  let page := 4096 * registers pageSize
  let scratchpads := 32 * bits more 21 5 + bits more 27 5
  if w.ports.length = 0 ∨ 32 < w.ports.length ∨ rising (bits says 24 8) 0 w.ports = false then .error .ports
  else if slots = 0 ∨ 32 < slots ∨ bits says 0 8 < slots then .error .devices
  else if ¬ ∃ n < 16, registers pageSize = 2 ^ n then .error .page
  else if w.chip.reach < m.addressBits ∨ 32 < m.addressBits ∧ (w.chip.keeps ∨ ¬ bit (registers capabilities1) 0) then .error .reach
  else if 128 < scratchpads then .error .scratchpads
  else match m.grant.buffers with
    | [data] =>
      if ¬ Grant.sound m data then .error .memory
      else if m.grant.rings.length < page * scratchpads + (slots + 1) * 6144 ∨ m.grant.rings.start % page ≠ 0 ∨
          data.length < (slots + 1) * 1024 ∨ data.start % 1024 ≠ 0 ∨
          w.large = true ∧ (data.length < (slots + 1) * 65536 ∨ data.start % 65536 ≠ 0) then .error .room
      else .ok
        { memory := m
          chip := w.chip
          wide := decide (32 < m.addressBits)
          slots
          ports := w.ports
          perPort := w.perPort
          context := if bit (registers capabilities1) 2 then 64 else 32
          page
          scratchpads
          limit := w.limit
          large := w.large }
    | _ => .error .room

/-! ## The judge as words

It works on the driver's words, `room` of them. The caller has written what it knows: words 8 and 9 are the start and
the length of the memory for rings, 10 to 12, 15, 16, 20 to 22, 53 to 55 and the ports are as in `configOf`, and 72 to 75 are what the
four registers of `capabilities` held. The judge writes the others. Word 57 gets the number of the refusal, or 0.
-/

/-- The memory in some words. -/
def memoryOf (words : Nat → UInt64) : Memory where
  grant := ⟨⟨(words 8).toNat, (words 9).toNat⟩, [⟨(words 21).toNat, (words 22).toNat⟩]⟩
  addressBits := (words 12).toNat
  rings := sharingOf (words 10).toNat
  buffers := sharingOf (words 11).toNat

/-- The wishes in some words. -/
def wishesOf (words : Nat → UInt64) : Wishes where
  limit := (words 20).toNat
  ports := (List.range (words 15).toNat).map fun i => (words (96 + i)).toNat % 256
  perPort := (words 16).toNat
  chip := chipOf words
  large := words 55 ≠ 0

/-- The registers in some words. -/
def registersOf (words : Nat → UInt64) (register : Nat) : Nat :=
  if register = structural1 then (words 72).toNat
  else if register = structural2 then (words 73).toNat
  else if register = capabilities1 then (words 74).toNat
  else (words 75).toNat

/-- What the judge has to answer to some words: the configuration and how the driver starts, or why not. -/
def judged (words : Nat → UInt64) : Except Refusal (Config × State) :=
  (judge (wishesOf words) (memoryOf words) (registersOf words)).map fun c => (c, start c)

/-- The number of a refusal. 0 stands for none. -/
def Refusal.number : Refusal → Nat
  | .ports => 1
  | .devices => 2
  | .page => 3
  | .reach => 4
  | .scratchpads => 5
  | .memory => 6
  | .room => 7

/-- The refusal with a number. -/
def refusalOf : Nat → Option Refusal
  | 1 => some .ports
  | 2 => some .devices
  | 3 => some .page
  | 4 => some .reach
  | 5 => some .scratchpads
  | 6 => some .memory
  | 7 => some .room
  | _ => none

end OdoDrive.Xhci
