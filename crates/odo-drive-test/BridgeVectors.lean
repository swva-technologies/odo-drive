-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Spec
import OdoDrive.Bridge.Windows.Spec
import OdoDriveTest.Dice.Spec

/-!
# Vectors for the windows of a bridge

Prints what the specification says, as numbers. The numbers are the same on every run. Each line has the five words that the core is
given, the answer, how many words the list has, and these words.
-/

open OdoDrive OdoDrive.Bridge OdoDriveTest

/-- A range that windows can have, mostly. -/
def range (above : Nat) : Dice (List Nat) := do
  let shift ← below 26
  let size := 4096 * 2 ^ shift
  let length ← match ← below 5 with
    | 0 => pure 0
    | 1 => return [above + 4096 * (← below 4096), 4096 * (← below 600)]
    | 2 => pure (3 * size)
    | _ => pure size
  return [above + size * (← below 20), length]

/-- A call: mostly one that makes sense. -/
def call : Dice (List Nat) := do
  let above ← oneOf [0, 2 ^ 36, 2 ^ 36, 2 ^ 40, 2 ^ 63]
  let words := (← range above) ++ (← range above) ++ [above]
  if ← rarely 4 then
    let at_ ← below 5
    let v ← match ← below 4 with
      | 0 => full
      | 1 => pure (words.getD at_ 0 + (← oneOf [1, 512, 2048, 4096]))
      | 2 => pure (2 ^ 64 - 4096 * (1 + (← below 3)))
      | _ => pure (4096 * 2 ^ (← below 45))
    return words.set at_ v
  return words

/-- A line. -/
def line (words : List Nat) : List Nat :=
  let (answer, actions) := planned fun i => .ofNat (words.getD (i - 168) 0)
  let list := actions.flatMap Actions.encode
  words ++ [answer.toNat, list.length] ++ list

def main : IO Unit := do
  let mut dice : UInt64 := 27
  for _ in [0:2000] do
    let (words, next) := call.run dice
    dice := next
    IO.println (" ".intercalate ((line words).map toString))
