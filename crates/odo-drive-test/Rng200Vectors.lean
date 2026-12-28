-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Spec
import OdoDrive.Rng200.Driver.Spec
import OdoDriveTest.Dice.Spec

/-!
# Vectors for the driver of a random number generator

Prints what the specification says, as numbers. The numbers are the same on every run, and the lines are as those of `Pl011Vectors.lean`. There is no
judge.
-/

open OdoDrive OdoDrive.Rng200 OdoDriveTest

/-- The words of a memory. -/
def OdoDriveTest.Sparse.all (m : Sparse) : Array Nat := m.onto (Array.replicate 88 0)

/-- The words of a state. That of the word held back has no meaning if there is none. -/
def ofState (s : State) : Sparse :=
  [(8, s.phase), (9, s.asking), (10, s.speed), (11, s.queue), (12, s.source), (13, s.warm.toNat), (14, s.skip), (15, s.held.isSome.toNat), (17, s.since),
    (18, s.again), (19, s.now), (20, s.left), (21, s.more.toNat), (22, s.wake), (23, s.room), (24, s.got.length)] ++ (s.held.toList.map fun v => (16, v)) ++
    s.got.zipIdx.map fun (v, i) => (32 + i, v)

/-- Those of the news. There is one at most. -/
def ofNews : List Rng200.News → Sparse
  | [] => [(31, 0)]
  | .given ws :: _ => [(31, 1), (48, ws.length)] ++ ws.zipIdx.map fun (v, i) => (32 + i, v)
  | .failed :: _ => [(31, 2)]

/-- What comes of a step. -/
def outcome : Option Answer → List Nat
  | none => [0]
  | some (s, actions, news) =>
    let list := actions.flatMap Actions.encode
    1 :: Sparse.numbers (ofState s ++ ofNews news) ++ list.length :: list

/-- Once in so many times one of these, and else one of those. -/
def seldom (n : Nat) (odd usual : List Nat) : Dice Nat := do if ← rarely n then oneOf odd else oneOf usual

/-- What a register says. A chip is `well` if it seldom fails. -/
def said (well : Nat) (s : State) : Dice Nat := do
  if ← rarely (2 * well) then half
  else if s.asking = 4 ∨ s.asking = 8 then seldom well [0x20, 0x80000000, 0xffffffff] [0, 1, 0x20000]
  else if s.asking = 5 then seldom 4 [0, 16] [17, 100000]
  else if s.asking = 6 then seldom 4 [0, 1, 255, 0xffffff00] [2, 5, 15, 16, 17, 33]
  else if s.asking = 7 then
    if ← rarely (4 * well) then return s.held.getD 0 else half
  else oneOf [0, 0xffffffff, 0x6000, 1, ← half]

/-- A life of a driver with so many calls. -/
def life (calls : Nat) : Dice (List (List Nat)) := do
  let well ← oneOf [8, 50, 500]
  let mut s := start
  let mut asked := false
  let mut lines := #[]
  for i in List.range calls do
    let told ← if asked then (do return [(28, 1), (29, ← said well s)]) else (do
      return [(28, 0), (29, max s.now (← oneOf [s.now, s.now + 1, s.wake, s.wake, s.now + 999999, s.now + 1000000])), (23, ← oneOf [0, 1, 4, 15, 16, 16, 17, 100])])
    let answer := stepped (words (Sparse.all (ofState s ++ told)))
    lines := lines.push ((if i = 0 then 1 else 0) :: Sparse.numbers told ++ outcome answer)
    match answer with
    | some a =>
      s := a.1
      asked := (Plain.question a.2.1).isSome
    | none => return lines.toList
  return lines.toList

/-- Any memory that is not quite nonsense. -/
def anything : Dice (List (List Nat)) := do
  let count ← oneOf [0, 0, 1, 7, 15, 16]
  let mut m : Sparse := [(8, ← seldom 20 [3, ← full] [0, 1, 1, 1, 2]), (9, ← seldom 20 [9, ← full] [0, 1, 2, 3, 4, 5, 6, 6, 7, 7, 7, 8]), (10, 0x6000), (11, ← oneOf [0, 2 ^ 32 - 2]),
    (12, 0), (13, ← below 2), (14, ← seldom 9 [← full] [0, 0, 1, 32]), (15, ← below 2), (16, ← oneOf [0, 5, ← half]), (17, ← oneOf [1000000, 1000001, 0]),
    (18, ← oneOf [0, 1999999, 2000000, 2000001, 2 ^ 64 - 1]), (19, 2000000), (20, ← oneOf [0, 0, 1, 15 - min count 15]), (21, ← below 2), (22, 0), (23, ← seldom 9 [← full] [0, 1, 16]), (24, count)]
  m := m ++ (← (List.range count).mapM fun i => do return (32 + i, ← half))
  let told ← below 2
  let state := stateOf (words m.all)
  m := m ++ [(28, ← seldom 40 [2, ← full] [told]), (29, ← if told = 0 then oneOf [2000000, 2000001, 2 ^ 63 - 1] else said 5 state)]
  if ← rarely 5 then
    let at_ ← oneOf [10, 11, 12, 17, 18, 19, 20, 24, 29]
    m := m ++ [(at_, ← oneOf [← full, 2 ^ 32 - 1, 2 ^ 32 - 2, 2 ^ 63, 2 ^ 63 - 1, 16, 17])]
  let w := words m.all
  -- The script itself would have to make a list that long.
  let answer := if 1000 < w 24 then none else stepped w
  return [1 :: m.numbers ++ outcome answer]

/-- Prints them. -/
def main : IO Unit := do
  let all : Dice (List (List (List Nat))) := do
    let long ← (List.range 40).mapM fun _ => life 300
    return long ++ (← (List.range 2000).mapM fun _ => anything)
  for lines in (all.run 2031).1 do
    for line in lines do
      IO.println (" ".intercalate (line.map toString))
