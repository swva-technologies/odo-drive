-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Spec

/-!
# Vectors for lists of actions

Prints what the specification says, as numbers. A line that begins with 1 is a list: the script for
`OdoDriveTest.Writer.Impl`, the words that have to come of it, and the actions that have to be read back. One
that begins with 2 is any memory: its words, what the reader has to find and where it is then. The numbers
are the same on every run.
-/

open OdoDrive OdoDrive.Actions

/-- Numbers that look random. -/
abbrev Dice := StateM UInt64

/-- A number below `n`. -/
def below (n : Nat) : Dice Nat := do
  let x := (← get) * 6364136223846793005 + 1442695040888963407
  set x
  return (x.toNat / 2 ^ 20) % n

/-- One of these. -/
def oneOf (l : List Nat) : Dice Nat := do return l.getD (← below l.length) 0

/-- A number of 32 bits, often at an edge. -/
def half : Dice Nat := do
  if (← below 3) = 0 then oneOf [0, 1, 2 ^ 31, 2 ^ 32 - 1] else
    return (← below (2 ^ 16)) * 2 ^ 16 + (← below (2 ^ 16))

/-- One of 64 bits. -/
def full : Dice Nat := do return (← half) * 2 ^ 32 + (← half)

/-- The address of a descriptor. All of it, up to 16 words, has addresses of 64 bits. -/
def place : Dice Nat := do return (← full) % (2 ^ 64 - 64)

/-- An action that fits. -/
def action : Dice Action := do
  match ← below 8 with
  | 0 => return .write (← half) (← half)
  | 1 => return .read (← half)
  | 2 =>
    let n := 1 + (← below 9)
    return .store (← place) (← (List.range n).mapM fun _ => half) (← below n)
  | 3 =>
    let n := 1 + (← below mostLoaded)
    return .load (← place) n (← below n)
  | 4 => return .board (← half) (← half)
  | 5 => return .clean ⟨← full, ← full⟩
  | 6 => return .paced (← half) (← half) (← half)
  | _ => return .refresh ⟨← full, ← full⟩

/-- The steps of a script that ask for an action. -/
def script : Action → List Nat
  | .write r v => [1, r, v, 0]
  | .read r => [2, r, 0, 0]
  | .store a ws last => ws.zipIdx.flatMap (fun (w, k) => [9, k, w, 0]) ++ [3, a, ws.length, last]
  | .load a n first => [4, a, n, first]
  | .board r v => [5, r, v, 0]
  | .clean s => [6, s.start, s.length, 0]
  | .refresh s => [7, s.start, s.length, 0]
  | .paced r v pause => [8, r, v, pause]

/-- Some numbers, after how many there are. -/
def counted (l : List Nat) : List Nat := l.length :: l

/-- What was found: a kind, four numbers, and some words. The Rust part has 32 bits for a register, its value,
a pause and a word, and says that there is no list if a value or a pause is larger, and `2 ^ 32` for such a word. -/
def found : Found → List Nat
  | .over => [0, 0, 0, 0, 0, 0]
  | .bad => bad
  | .action a => match a with
    | .write r v => if v < 2 ^ 32 then [1, r, v, 0, 0, 0] else bad
    | .read r => [2, r, 0, 0, 0, 0]
    | .store a ws last => [3, a, last, 0, 0] ++ counted (ws.map (min (2 ^ 32)))
    | .load a n first => [4, a, n, first, 0, 0]
    | .board r v => if v < 2 ^ 32 then [5, r, v, 0, 0, 0] else bad
    | .clean s => [6, s.start, s.length, 0, 0, 0]
    | .refresh s => [7, s.start, s.length, 0, 0, 0]
    | .paced r v pause => if v < 2 ^ 32 ∧ pause < 2 ^ 32 then [8, r, v, pause, 0, 0] else bad
where
  /-- No list. -/
  bad := [255, 0, 0, 0, 0, 0]

/-- A list of up to `most` actions. -/
def list (most : Nat) : Dice (List Nat) := do
  let l ← (List.range (← below (most + 1))).mapM fun _ => action
  return 1 :: (counted (l.flatMap script) ++ counted (l.flatMap encode) ++
    l.length :: l.flatMap (found ∘ .action))

/-- A memory that holds almost a list, or nothing of the kind. -/
def memory : Dice (List Nat) := do
  let l := (← (List.range (← below 4)).mapM fun _ => action).flatMap encode
  let mut words := [8, 8 + l.length, 0, 0, 0, 0, 0, 0] ++ l
  -- What a change may do: the reader's place, the end, or a word of the list.
  for _ in List.range (← below 3) do
    let small ← below (words.length + 4)
    let v ← match ← below 4 with
      | 0 => full
      | 1 => pure small
      | 2 => pure (3 + 2 ^ 32 * small)
      | _ => return 2 :: read words
    words := words.set (← oneOf [0, 1, 1, 8, 8, 11]) v
  if (← below 12) = 0 then words := words.take (← below 9)
  return 2 :: read words
where
  /-- The memory and the answer. -/
  read (words : List Nat) : List Nat :=
    let (what, here) := OdoDrive.Actions.read words.length fun i => .ofNat (words.getD i 0)
    counted words ++ found what ++ [here]

/-- Prints them. -/
def main : IO Unit := do
  let all : Dice (List (List Nat)) := do
    let lists ← (List.range 150).mapM fun _ => list 6
    let one ← (List.range 100).mapM fun _ => list 1
    return lists ++ one ++ (← (List.range 600).mapM fun _ => memory)
  for line in (all.run 2026).1 do
    IO.println (" ".intercalate (line.map toString))
