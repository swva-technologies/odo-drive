-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Spec
import OdoDrive.Pl011.Driver.Spec
import OdoDrive.Pl011.Judge.Spec
import OdoDriveTest.Dice.Spec

/-!
# Vectors for the driver of a serial port

Prints what the specification says, as numbers. The numbers are the same on every run.

* A line that begins with 2 is for the judge: words for an empty memory, as pairs of a place and a word, and then the words that the judge has to leave.
* A line that begins with 1 is for a step: words for an empty memory in the same way, and what comes of it.
* A line that begins with 0 is the same, but the memory is the one that the line before left.

What comes of a step is 0 if it has no answer, or 1, the words that it leaves, and the words of its list.
-/

open OdoDrive OdoDrive.Pl011 OdoDriveTest

/-- The words of a memory. -/
def OdoDriveTest.Sparse.all (m : Sparse) : Array Nat := m.onto (Array.replicate 200 0)

/-- The words of a configuration. -/
def ofConfig (c : Config) : Sparse := [(8, c.depth), (9, c.whole), (10, c.fraction), (11, c.drain), (12, c.settle), (13, c.refill)]

/-- Those of a state. The offer stays as it was. -/
def ofState (s : State) : Sparse :=
  [(16, s.phase), (17, s.asking), (18, s.until_), (19, s.waits.toNat), (20, s.left), (21, s.now), (22, s.wake), (23, s.offer.more.toNat), (24, s.offer.bytes.length)] ++
    s.offer.bytes.zipIdx.map fun (b, i) => (32 + i, b)

/-- Those of the news. There is one at most. -/
def ofNews : List Pl011.News → Sparse
  | [] => [(69, 0)]
  | .sent n :: _ => [(69, 1), (70, n)]
  | .heard x :: _ => [(69, 2), (70, x.byte), (71, match x.quality with
      | .good => 0
      | .damaged => 1
      | .break_ => 2), (72, x.lost.toNat)]

/-- What comes of a step. -/
def outcome (c : Config) : Option Answer → List Nat
  | none => [0]
  | some (s, actions, news) =>
    let list := actions.flatMap Actions.encode
    1 :: Sparse.numbers (ofConfig c ++ ofState s ++ ofNews news) ++ list.length :: list

/-- Once in so many times one of these, and else one of those. -/
def seldom (n : Nat) (odd usual : List Nat) : Dice Nat := do if ← rarely n then oneOf odd else oneOf usual

/-- What the judge is given: mostly something good. -/
def given : Dice Sparse := do
  let whole ← seldom 6 [0, 0xffff, ← half] [1, 5, 13, 26]
  return [(80, ← seldom 12 [0, 1, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 64 - 1] [9216000, 24000000, 48000000, 1843200, 100000000]),
    (81, ← seldom 12 [0, 1, 2 ^ 63, ← half] [115200, 9600, 38400, 921600, 1500000, 110]), (82, ← seldom 9 [2, 2 ^ 32] [0, 1]),
    (83, ← seldom 9 [0x00041010, 0x00141012, 2 ^ 64 - 1] [0x00341011, 0x00141011, 0xb1041011, 0x00241011]), (84, ← seldom 20 [0x10, ← half] [0x11]),
    (85, ← seldom 20 [0x11, ← half] [0x10, 0x5510]), (86, ← seldom 20 [0x35, ← half] [0x04, 0x14, 0x24, 0x34, 0xf4]), (87, ← half), (88, whole)]

/-- Bytes for an offer, with their count and whether there are more. -/
def offer (most : Nat) : Dice Sparse := do
  let count ← oneOf [0, 0, 1, 2, 14, 15, 16, 17, 27, 28, 29, 31, 32]
  let count := min count most
  let bytes ← (List.range count).mapM fun i => do return (32 + i, ← seldom 40 [2 ^ 64 - 1, 256, ← half] [← below 256])
  return (23, ← below 2) :: (24, count) :: bytes

/-- What a register says. -/
def said (asking : Nat) : Dice Nat := do
  if ← rarely 20 then half
  else if asking = 1 then oneOf [0, 8, 0x90, 0x98]
  else if asking = 3 then oneOf [← below 256, ← below 256, ← below 4096, 0x500 + (← below 256), 0x800 + (← below 256)]
  else if asking = 4 then oneOf [0, 0x20, 0x20, 0x7ff]
  else seldom 3 [0, 0x20, 0x80, 0x88] [0x10, 0x90, 0x90, 0x98, 0x30, 0x18]

/-- A life of a driver with so many calls. -/
def life (calls : Nat) : Dice (List (List Nat)) := do
  let m ← given
  match judged (words m.all) with
  | .error .identity => return [2 :: m.numbers ++ Sparse.numbers [(68, 1)]]
  | .error .speed => return [2 :: m.numbers ++ Sparse.numbers [(68, 2)]]
  | .ok (c, start) =>
    let mut s := start
    let mut asked := false
    let mut lines := #[2 :: m.numbers ++ Sparse.numbers ((68, 0) :: ofConfig c ++ ofState start)]
    for _ in List.range calls do
      let told ← if asked then (do return [(64, 1), (65, ← said s.asking)]) else (do
        let time ← oneOf [s.now, s.now + 1, s.now + c.settle, s.now + c.drain, s.now + 3 * c.refill, s.wake]
        -- Often the port has nothing to do for a long time.
        let time := if 2 ^ 63 ≤ time then s.now + 1000 else time
        return (← offer 32) ++ [(64, 0), (65, time)])
      let answer := stepped (words (Sparse.all (ofConfig c ++ ofState s ++ told)))
      lines := lines.push (0 :: Sparse.numbers told ++ outcome c answer)
      match answer with
      | some a =>
        s := a.1
        asked := (Plain.question a.2.1).isSome
      | none => return lines.toList
    return lines.toList

/-- Any memory that is not quite nonsense. -/
def anything : Dice (List (List Nat)) := do
  let mut m : Sparse := [(8, ← seldom 20 [0, 1, 7, 33] [16, 32]), (9, ← seldom 20 [65536] [5, 65535]), (10, ← seldom 20 [64] [0, 63]), (11, 5000), (12, 100), (13, 3000),
    (16, ← seldom 20 [4, ← full] [0, 1, 2, 3, 3, 3]), (17, ← seldom 20 [5, ← full] [0, 1, 2, 2, 2, 3, 4, 4]), (18, ← oneOf [0, 1000, 1001, 5000]), (19, ← below 2),
    (20, ← seldom 9 [← full] [0, 1, 64]), (21, 1000), (22, ← oneOf [0, 4000, 4001, 2 ^ 64 - 1])] ++ (← offer 32)
  let told ← below 2
  m := m ++ [(64, ← seldom 40 [2, ← full] [told]), (65, ← if told = 0 then oneOf [0, 1000, 5000, 2 ^ 63 - 1] else said (← oneOf [1, 2, 3, 4]))]
  if ← rarely 5 then
    let at_ ← oneOf [8, 9, 10, 11, 12, 13, 18, 20, 21, 22, 24, 65]
    m := m ++ [(at_, ← oneOf [← full, 2 ^ 62, 2 ^ 62 - 1, 2 ^ 63, 2 ^ 63 - 1, 33])]
  let w := words m.all
  -- The script itself would have to make a list that long.
  let answer := if 1000 < w 24 then none else stepped w
  return [1 :: m.numbers ++ outcome (configOf w) answer]

/-- Prints them. -/
def main : IO Unit := do
  let all : Dice (List (List (List Nat))) := do
    let short ← (List.range 400).mapM fun _ => life 0
    let long ← (List.range 60).mapM fun _ => life 100
    return short ++ long ++ (← (List.range 2000).mapM fun _ => anything)
  for lines in (all.run 2030).1 do
    for line in lines do
      IO.println (" ".intercalate (line.map toString))
