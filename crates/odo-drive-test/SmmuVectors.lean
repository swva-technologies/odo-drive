-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Spec
import OdoDrive.Smmu.Driver.Spec
import OdoDrive.Smmu.Judge.Spec
import OdoDrive.Smmu.Closing.Spec
import OdoDriveTest.Dice.Spec

/-!
# Vectors for the driver of an SMMU

Prints what the specification says, as numbers. The numbers are the same on every run.

* A line that begins with 1 is a life of a driver. First comes what the judge is given, as pairs of a place and a
  word, all others being 0. Then the refusal, or 0 and what the judge made of the SMMU, and then calls. Before each
  comes the word that says how far the driver is with its phase. It may be another than before, so that it does not
  take thousands of calls to fill the tables.
* A line that begins with 2 is any memory, given in the same way, with its call.
* A line that begins with 3 is what the registers hold that say whether an SMMU is shut, and what has to happen then.

What comes of a call is 0 if there is no such call, or 1 and the fields of the driver's state, the places of the devices that are not
as before, the time at which the driver wants to be called, the news, and the words of the list. At the end of either there is a stream, and whether its
device has its memory.
-/

open OdoDrive OdoDrive.Smmu OdoDriveTest

/-- The words of a memory. -/
def OdoDriveTest.Sparse.all (m : Sparse) : Array Nat := m.onto (Array.replicate room 0)

/-- The fields of the state in the order of their words. -/
def fields (s : State) : List Nat := [s.phase, s.step, s.now, s.rest, s.due, s.bell, s.key, s.serial, s.since]

/-- The fields of a place in the order of their words. -/
def ofSlot (x : Slot) : List Nat := [x.mark, x.stream, x.link, x.start, x.length, x.data, x.size]

/-- News: a kind and a ticket. -/
def tiding : News Job → List Nat
  | .accepted t _ => [1, t]
  | .refused _ => [2, 0]
  | .finished t none => [3, t]
  | .finished t (some _) => [6, t]
  | .returned t => [4, t]

/-- What comes of a call. -/
def outcome (before : State) : Answer → List Nat
  | (s, actions, news) =>
    let keys := (List.range 17).filter fun k => s.slots k ≠ before.slots k
    let list := actions.flatMap Actions.encode
    fields s ++ keys.length :: keys.flatMap (fun k => k :: ofSlot (s.slots k)) ++
      wake s :: news.length :: news.flatMap tiding ++ list.length :: list

/-- The same state, with its places looked up only once. -/
def State.still (s : State) : State :=
  let slots := (Array.range 17).map s.slots
  { s with slots := fun k => slots.getD k .empty }

/-- Once in so many times one of these, and else one of those. -/
def seldom (n : Nat) (odd usual : List Nat) : Dice Nat := do if ← rarely n then oneOf odd else oneOf usual

/-- What the judge is given: mostly something good. -/
def given : Dice Sparse := do
  let bits ← oneOf [32, 36, 39, 40, 41, 42, 43, 43]
  let top := if bits = 32 then 0 else 2 ^ (bits - 1)
  let depth ← seldom 20 [0, 5, 21, 2 ^ 40] [6, 6, 8, 12, 16, 20]
  let devices ← seldom 20 [0, 17, 2 ^ 33] [1, 1, 2, 3, 8, 16]
  let pages ← oneOf [2, 5, 512, 600, 2 ^ 17, 2 ^ (min 26 (bits - 16))]
  let table := 64 * 2 ^ min depth 20
  let length := table + 4096 * ((2 ^ (bits - 39) + 8) * min devices 16 + 1) + 4096 - (← seldom 15 [4097, 8192] [4096, 4096, 0])
  let cached ← below 2
  let flags := (← oneOf [9, 11, 13]) + 16 * (← seldom 8 [0] [1]) + 2 ^ 10 * (← below 2) + 2 ^ 21 * (← seldom 30 [3] [0, 2]) + 2 ^ 24 * (← seldom 30 [2] [0, 1])
  let reach ← seldom 20 [0, 1] [if bits ≤ 40 then 2 else if bits ≤ 42 then 3 else 4, 5, 6]
  let mut m : Sparse :=
    [(8, top + 2 ^ 26 - table), (9, length), (10, ← oneOf [0, 0, 64]), (12, bits), (15, depth), (16, devices), (17, cached),
      (18, ← oneOf [1000, 50000, 2 ^ 64 - 1]), (20, top + 2 ^ 28), (21, 4096 * pages), (64, flags + 2 ^ 26 * (← below 64)),
      (65, (← seldom 20 [5, 10] [16, 20, 32]) + 2 ^ 21 * (← seldom 20 [0, 1] [2, 8, 19]) + 2 ^ 29 * (← seldom 30 [1, 2] [0])),
      (66, reach + 16 * (← seldom 30 [0] [1, 5])), (67, ← seldom 40 [1, 8] [0]), (68, ← seldom 40 [1, 8] [0]),
      (69, 2 ^ 20 + (← seldom 40 [2 ^ 20, 2 ^ 31] [0, 0x100, 0xfffff])), (70, ← seldom 40 [1] [0]), (71, ← seldom 40 [4] [0])]
  if ← rarely 4 then
    -- Something is wrong.
    let at_ ← oneOf [8, 9, 10, 12, 15, 16, 17, 20, 21, 64, 65, 66, 69]
    let v ← match ← below 6 with
      | 0 => full
      | 1 => below 256
      | 2 => pure (top + 2 ^ 26)
      | 3 => pure (2 ^ bits - 0x1000)
      | 4 => oneOf [2 ^ 64 - 4096, 2 ^ 64 - 1]
      | _ => pure 0
    -- The script itself would have to make a number with so many bits.
    let v := if at_ = 12 then v % 1000 else v
    m := m ++ [(at_, v)]
  return m

/-- What a register says if all goes well. -/
def good (c : Config) (s : State) (register : Nat) : Dice Nat := do
  if ← rarely 30 then oneOf [0, 1, 4, 8, 9, 0x18, 0x19, 0x1000004, 2 ^ 32 - 1]
  else if register = ordersDone then
    if ← rarely 4 then return 4 - s.bell else return s.bell
  else if ← rarely 6 then return if s.phase = halting ∨ s.phase = resting then c.queue + 1 else 0
  else if s.phase = halting ∨ s.phase = resting then return 0
  else if s.phase = enabling then return c.queue + 1
  else return c.queue

/-- A range in the memory for devices, mostly. -/
def range (c : Config) (wide : Bool) : Dice (List Nat) := do
  let pages := c.data.length / 4096
  let count := min pages (← if wide then oneOf [1, 3, 8, 512, 600, 2 ^ 16, 2 ^ 18, 2 ^ 19 + 5] else oneOf [1, 2, 9])
  let spare := pages - count
  let unit ← oneOf [1, 1, 512, 2 ^ 18]
  let start := c.data.start + 4096 * (← oneOf [0, spare, ← below (spare + 1), unit * (← below (spare / unit + 1))])
  if ← rarely 25 then
    return [← oneOf [start, start + 512, c.data.start - 4096, c.data.start + c.data.length, 2 ^ 64 - 4096], ← oneOf [0, 512, 4096 * count + 4096 * pages, 2 ^ 64 - 4096]]
  return [start, 4096 * count]

/-- A request that makes sense, mostly. -/
def request (c : Config) (s : State) : Dice (List Nat) := do
  let taken := (List.range c.devices).filter fun k => s.Taken k
  let stream ← seldom 20 [2 ^ c.depth, 2 ^ 32 - 1] [0, 1, 2, 3, 2 ^ c.depth - 1, ← below (2 ^ c.depth)]
  if taken ≠ [] ∧ (← rarely (if taken.length = c.devices then 2 else 4)) then
    let key ← oneOf taken
    return [3, ← seldom 8 [stream] [(s.slots key).stream]]
  let first ← range c false
  let second ← range c true
  return if ← rarely 2 then [2, stream] ++ first ++ second else [2, stream] ++ second ++ first

/-- The next call, as its numbers. -/
def next (c : Config) (s : State) (asked : Option Action) (odd : Nat) : Dice (List Nat) := do
  if ← rarely odd then
    match ← below 4 with
    | 0 => return [1, ← oneOf [controlDone, ordersDone, ordersDone, control, 0], ← oneOf [0, 1, 4, 8, 9, 0x18, 0x19, ← half]]
    | 1 => return [0, ← oneOf [wake s, 0, never, s.now + 5000000]]
    | 2 => return ← request c s
    | _ => return [← oneOf [2, 3], ← full, ← full, ← full, ← full, ← full]
  else match asked with
    | some (.read r) => return [1, r, ← good c s r]
    | _ =>
      if s.phase = running ∧ !(← rarely 5) then request c s
      else if s.phase = running then return [0, s.now + (← below 50)]
      else if ← rarely 8 then return [0, s.now]
      else return [0, max s.now (min (wake s) (s.now + 1000000))]

/-- The numbers of a call, all 6 of them. -/
def whole (call : List Nat) : List Nat := (List.range 6).map fun i => call.getD i 0 % 2 ^ 64

/-- The memory with a call in it. -/
def OdoDriveTest.Sparse.called (m : Sparse) (call : List Nat) : Sparse := m ++ call.zipIdx.map fun (v, i) => (64 + i, v)

/-- A stream, and whether its device has its memory. -/
def question (c : Config) (s : State) : Dice (List Nat) := do
  let stream ← seldom 8 [← half, 0] [(s.slots (← below 17)).stream]
  return [stream, (opened c s stream).toNat]

/-- A life of a driver with so many calls. -/
def life (calls : Nat) : Dice (List (List Nat)) := do
  let m ← given
  match judged (words m.all) with
  | .error why => return [1 :: m.numbers ++ [why.number]]
  | .ok (c, start) =>
    let odd ← oneOf [15, 60, 1000, 1000]
    let mut s := start
    let mut asked := none
    let mut lines := #[1 :: m.numbers ++ [0, c.chip.reach, c.chip.ats.toNat, start.phase, calls]]
    for i in List.range calls do
      -- Most of the tables is filled in no time.
      if s.phase = filling ∧ 2 ≤ s.step ∧ s.step + 3 < 2 ^ c.depth then
        s := { s with step := ← oneOf [s.step + 1, 63, 2 ^ c.depth - 2, 2 ^ c.depth - 1] }
      if s.phase = drawing ∧ 2 ≤ s.step ∧ s.step + 3 < c.pieces then
        s := { s with step := ← oneOf [s.step + 1, ← below c.pieces, 64 * (← below (c.pieces / 64)), c.pieces - 1] }
      let call := whole (← next c s asked odd)
      match callOf (words (Sparse.called [] call).all) with
      | none => lines := lines.push (s.step :: call ++ 0 :: (← question c s))
      | some x =>
        let answer := step c s x
        lines := lines.push (s.step :: call ++ 1 :: outcome s answer ++ (← question c answer.1))
        s := if i % 4 = 0 then State.still answer.1 else answer.1
        asked := answer.2.1.getLast?
    return lines.toList

/-- Any memory that is not quite nonsense, and a call. -/
def anything : Dice (List (List Nat)) := do
  let bits ← oneOf [32, 40, 43]
  let depth ← oneOf [6, 16]
  let devices ← oneOf [1, 3, 16]
  let phase ← oneOf [0, 1, 2, 3, 4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 10, 11, 12]
  let data := 0x10000000
  let mut m : Sparse := [(8, 0x4000000), (9, 0x4000000), (12, bits), (13, ← oneOf [32, 36, 40, 42, 44, 48]), (14, ← below 2), (15, depth), (16, devices), (17, ← below 2),
    (18, 50000), (20, data), (21, 0x60000000), (30, phase), (31, ← oneOf [0, 1, 63, 64, 65, 500, 575, 576, 700, 1535, 1536]),
    (32, 1000), (33, ← oneOf [500, 3000]), (34, ← oneOf [500, 3000, never]), (35, ← oneOf [0, 4]), (36, ← below devices),
    (37, ← oneOf [40, 40, 2 ^ 55, 2 ^ 55 - 1]), (38, ← oneOf [0, 0, 30])]
  for k in [0, 1, 2, 3, 15, 16] do
    m := m ++ [(128 + 8 * k, ← oneOf [0, 20, 35]), (129 + 8 * k, ← below 5), (130 + 8 * k, ← oneOf [0, 1, 2, 2, 2]),
      (131 + 8 * k, data + 4096 * (← below 2000)), (132 + 8 * k, 4096 * (1 + (← below 40))),
      (133 + 8 * k, data + 0x1000000 + 4096 * (← oneOf [0, 512, ← below 2000])), (134 + 8 * k, 4096 * (← oneOf [1, 512, 1024, 2 ^ 18, 3000]))]
  for _ in List.range (← below 3) do
    let at_ ← match ← below 3 with
      | 0 => pure (30 + (← below 9))
      | 1 => pure (8 + (← below 14))
      | _ => pure (128 + (← below 136))
    let v ← match ← below 3 with
      | 0 => full
      | 1 => half
      | _ => below 64
    m := m ++ [(at_, v)]
  let all := m.all
  let (c, s) := (configOf (words all), stateOf (words all))
  -- What the script asks about must be small, also if a word is not.
  let calm := { c with depth := min c.depth 20, devices := min c.devices 16 }
  let call ← match ← below 5 with
    | 0 => pure [0, ← oneOf [0, 1500, 2500, 3500, never]]
    | 1 => do
      let r ← oneOf [controlDone, ordersDone]
      pure [1, r, ← good calm s r]
    | 2 | 3 => request calm s
    | _ => next calm s none 1
  let call ← if ← rarely 40 then (do return [← full]) else pure call
  let call := whole call
  let stream ← seldom 4 [← half] [(s.slots (← below 4)).stream]
  let answer := match stepped (words (m.called call).all) with
    | none => [0]
    | some (_, x) => 1 :: outcome s x
  -- This question is put to the memory as it was before the call.
  return [2 :: m.numbers ++ call ++ answer ++ [stream, (openedIn (words (m ++ [(65, stream)]).all)).toNat]]

/-- What the registers hold that say whether an SMMU is shut. -/
def shutting : Dice (List (List Nat)) := do
  let one := fun usual => do if ← rarely 6 then half else oneOf usual
  let shut := [2 ^ 20 + (← below (2 ^ 20)), 0, 0, 0, 0]
  let other := [← one [2 ^ 20, 2 ^ 20, 0, 2 ^ 31, 2 ^ 31 + 2 ^ 20], ← one [0, 0, 1, 0xd], ← one [0, 0, 1, 0xd], ← one [0, 0, 4], ← one [0, 0, 4]]
  -- Mostly the last change of what runs has taken effect.
  let settled := match other with
    | [b, c, _, i, _] => [b, c, c, i, i]
    | _ => other
  let registers := [shut, other].getD (← below 4) settled
  let answer := match close (closingOf (words registers.toArray)) with
    | .done => [0, 0, 0]
    | .wait => [1, 0, 0]
    | .write register value => [2, register, value]
  return [3 :: registers ++ answer]

/-- Prints them. -/
def main : IO Unit := do
  let all : Dice (List (List (List Nat))) := do
    let short ← (List.range 400).mapM fun _ => life 0
    let long ← (List.range 80).mapM fun _ => life 200
    let any ← (List.range 2000).mapM fun _ => anything
    return short ++ long ++ any ++ (← (List.range 500).mapM fun _ => shutting)
  for lines in (all.run 2029).1 do
    for line in lines do
      IO.println (" ".intercalate (line.map toString))
