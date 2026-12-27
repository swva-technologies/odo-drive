-- SPDX-License-Identifier: MIT

/-!
# Numbers that look random

What the scripts share that make vectors. The numbers are the same on every run.
-/

namespace OdoDriveTest

/-- Numbers that look random. -/
abbrev Dice := StateM UInt64

/-- A number below `n`. -/
def below (n : Nat) : Dice Nat := do
  let x := (← get) * 6364136223846793005 + 1442695040888963407
  set x
  return (x.toNat / 2 ^ 20) % n

/-- One of these. -/
def oneOf (l : List Nat) : Dice Nat := do return l.getD (← below l.length) 0

/-- Once in `n` times. -/
def rarely (n : Nat) : Dice Bool := do return (← below n) = 0

/-- A number of 32 bits. -/
def half : Dice Nat := do return (← below (2 ^ 16)) * 2 ^ 16 + (← below (2 ^ 16))

/-- One of 64 bits, often at an edge. -/
def full : Dice Nat := do
  if ← rarely 3 then oneOf [0, 1, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63, 2 ^ 64 - 1] else
    return (← half) * 2 ^ 32 + (← half)

/-- Memory, as pairs of a place and a word. A later pair counts more. -/
abbrev Sparse := List (Nat × Nat)

/-- So many words, after these pairs were written to them. -/
def Sparse.onto (m : Sparse) (all : Array Nat) : Array Nat :=
  m.foldl (fun a (i, v) => a.setIfInBounds i v) all

/-- The words, as the specification takes them. They are put together before this is called, and only once. -/
def words (all : Array Nat) (i : Nat) : UInt64 := .ofNat (all.getD i 0)

/-- Its numbers, after how many pairs there are. -/
def Sparse.numbers (m : Sparse) : List Nat := m.length :: m.flatMap fun (i, v) => [i, v]

end OdoDriveTest
