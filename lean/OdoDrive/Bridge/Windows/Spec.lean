-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# The windows for one device

A window has a size of `2 ^ shift` bytes and begins at a multiple of that. So a range is cut into blocks of that kind, from the
smallest to the largest, off both of its ends. That takes as few as there can be, and the blocks are the range, no byte more.

All windows are shut before the first is opened, and each is opened by the last of its four writes. So whatever was open before, nothing
but the device's memory is reached at any time after the shutting.
-/

namespace OdoDrive.Bridge

/-- A part of a range that one window can have. -/
structure Block where
  /-- Where it begins, on the bus. -/
  start : Nat
  /-- It has `2 ^ shift` bytes. -/
  shift : Nat
  deriving DecidableEq, Repr

/-- How many looks at a range there are: one at each end for each size from 4 KiB to 64 GiB. -/
abbrev looks : Nat := 50

/-- The size that is looked at when so many looks are left after this one. -/
def shiftAt (left : Nat) : Nat := 12 + (49 - left) / 2

/-- Cuts the range from `a` up to `b` into blocks. The answer says too whether nothing is left. -/
def cut : (left a b : Nat) → List Block × Bool
  | 0, a, b => ([], decide (b ≤ a))
  | n + 1, a, b =>
    let shift := shiftAt n
    if a < b then
      if n % 2 = 1 then
        if a / 2 ^ shift % 2 = 1 then
          let rest := cut n (a + 2 ^ shift) b
          (⟨a, shift⟩ :: rest.1, rest.2)
        else cut n a b
      else
        if b / 2 ^ shift % 2 = 1 then
          let rest := cut n a (b - 2 ^ shift)
          (⟨b - 2 ^ shift, shift⟩ :: rest.1, rest.2)
        else cut n a b
    else cut n a b

/-- The code for the size of a window. -/
def codeOf (shift : Nat) : Nat := if shift ≤ 15 then shift + 16 else shift - 15

/-- Shuts all windows. -/
def shut : List Action := (List.range windows).map fun n => .write (target n) 0

/-- Opens window `n` for a block. The bus has the main memory `above` its own addresses. -/
def opening (above n : Nat) (block : Block) : List Action :=
  [.write (target n + 4) (block.start / 2 ^ 32), .write (place n + 4) ((block.start - above) / 2 ^ 32),
    .write (place n) ((block.start - above) % 2 ^ 32 + 1), .write (target n) (block.start % 2 ^ 32 + codeOf block.shift)]

/-- Opens windows for some blocks, from window `n` on. -/
def openings (above : Nat) : (n : Nat) → List Block → List Action
  | _, [] => []
  | n, block :: rest => opening above n block ++ openings above (n + 1) rest

/-- A range that windows can have: whole pages, that end within 64 bits and lie in what the bus has of the main memory. -/
def Sane (above : Nat) (s : Span) : Prop :=
  s.start % 4096 = 0 ∧ s.length % 4096 = 0 ∧ s.start + s.length < 2 ^ 64 ∧ above ≤ s.start

instance (above : Nat) (s : Span) : Decidable (Sane above s) := by unfold Sane; infer_instance

/-- The blocks of a range. -/
def blocksOf (s : Span) : List Block × Bool := cut looks s.start (s.start + s.length)

/-- The windows can have both ranges. -/
def Possible (above : Nat) (rings data : Span) : Prop :=
  (above % 2 ^ 36 = 0 ∧ Sane above rings ∧ Sane above data) ∧ (blocksOf rings).2 = true ∧ (blocksOf data).2 = true ∧
    (blocksOf rings).1.length + (blocksOf data).1.length ≤ windows

instance (above : Nat) (rings data : Span) : Decidable (Possible above rings data) := by unfold Possible; infer_instance

/-- What has to be written so that a device reaches these two ranges of the bus and nothing else, and whether that can be. If it cannot, all
windows are shut. The register that is read at the end makes sure that all writes have arrived. -/
def plan (above : Nat) (rings data : Span) : Bool × List Action :=
  if Possible above rings data then
    (true, shut ++ openings above 0 ((blocksOf rings).1 ++ (blocksOf data).1) ++ [.read (target 0)])
  else (false, shut ++ [.read (target 0)])

/-! ## As words

| Word | Holds |
|---|---|
| 0 to 160 | the list of actions, as `OdoDrive.Actions.Spec` says |
| 168, 169 | the first range: its start on the bus, and its length |
| 170, 171 | the second one |
| 172 | how far the main memory is above its own addresses on the bus |
| 173 | how many windows are open so far, while the core works |
| 174 | the answer: 1 if the device has its memory, 0 if all windows are shut |
-/

/-- What the core has to answer to some words. -/
def planned (words : Nat → UInt64) : Bool × List Action :=
  plan (words 172).toNat ⟨(words 168).toNat, (words 169).toNat⟩ ⟨(words 170).toNat, (words 171).toNat⟩

end OdoDrive.Bridge
