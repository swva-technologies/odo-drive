-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Spec
import OdoDrive.Nvme.Driver.Spec
import OdoDrive.Nvme.Judge.Spec
import OdoDriveTest.Dice.Spec

/-!
# Vectors for the NVMe driver

Prints what the specification says, as numbers. The numbers are the same on every run.

* A line that begins with 1 is a life of a driver. First comes what the judge is given, as pairs of a place and a
  word, all others being 0. Then the refusal, or 0 and what the judge made of the controller, and then calls. Before each
  comes the word that says how far the driver is with its phase. It may be another than before, so that it does not
  take thousands of calls to fill the lists of pages.
* A line that begins with 2 is any memory, given in the same way, with its call.

What comes of a call is 0 if there is no such call, or 1 and the fields of the driver's state, the places of the queue that are not
as before, the time at which the driver wants to be called, the news, and the words of the list.
-/

open OdoDrive OdoDrive.Nvme OdoDriveTest

/-- The words of a memory. -/
def OdoDriveTest.Sparse.all (m : Sparse) : Array Nat := m.onto (Array.replicate room 0)

/-- The fields of the state in the order of their words. -/
def fields (s : State) : List Nat :=
  [s.phase, s.step, s.now, s.rest, s.due, s.head, s.turn, s.owed, s.tail, s.most, s.blocks, s.found, s.serial, s.since]

/-- News: a kind, a ticket and how many bytes. -/
def tiding : News Job → List Nat
  | .accepted t _ => [1, t, 0]
  | .refused _ => [2, 0, 0]
  | .finished t none => [3, t, 0]
  | .finished t (some n) => [6, t, n]
  | .returned t => [4, t, 0]

/-- What comes of a call. -/
def outcome (before : State) : Answer → List Nat
  | (s, actions, news) =>
    let keys := (List.range 64).filter fun k => s.slots k ≠ before.slots k
    let list := actions.flatMap Actions.encode
    fields s ++ keys.length :: keys.flatMap (fun k => let x := s.slots k; [k, x.mark, x.start, x.length, x.due, x.reads]) ++
      wake s :: news.length :: news.flatMap tiding ++ list.length :: list

/-- The same state, with its places looked up only once. -/
def State.still (s : State) : State :=
  let slots := (Array.range 64).map s.slots
  { s with slots := fun k => slots.getD k .empty }

/-- What the judge is given: mostly something good. -/
def given : Dice Sparse := do
  let bits ← oneOf [32, 36, 40, 48, 64]
  let top := if bits = 32 then 0 else 2 ^ (bits - 1)
  let pages ← oneOf [1, 2, 8, 255, 256, 257, 600, 1024, 65536]
  let depth ← if ← rarely 20 then oneOf [0, 8, 17, 80, 2 ^ 40] else oneOf [16, 16, 32, 48, 64]
  let shift ← if ← rarely 20 then oneOf [0, 8, 13, 2 ^ 63] else oneOf [9, 9, 10, 11, 12]
  let reach ← if ← rarely 20 then oneOf [32, 0] else oneOf [bits, 64]
  let length := 4096 * (6 + (pages + 255) / 256) + (← oneOf [0, 0, 5000 * 4096])
  let entries ← if ← rarely 20 then oneOf [0, 14] else oneOf [63, 127, 1023, 65535]
  let kinds ← if ← rarely 20 then oneOf [0, 0x100, 0x100020] else pure 0x20
  let mut m : Sparse :=
    [(8, top + 0x100000), (9, length), (10, ← oneOf [0, 0, 64]), (11, ← oneOf [0, 64, 128]), (12, bits), (13, reach),
      (15, shift), (16, depth), (19, ← oneOf [1000, 50000, 5000000, 2 ^ 64 - 1]), (20, top + 0x10000000), (21, 4096 * pages + (← oneOf [0, 0, 2048])),
      (64, entries + 2 ^ 16 * (← below 256) + 2 ^ 24 * (← below 256)), (65, kinds + (← oneOf [0, 0, 1, 4, 15]) + 2 ^ 20 * (← below 16))]
  if ← rarely 3 then
    -- Something is wrong.
    let at_ ← oneOf [8, 9, 10, 11, 12, 13, 15, 16, 20, 21, 64, 65]
    let v ← match ← below 6 with
      | 0 => full
      | 1 => below 256
      | 2 => pure (top + 0x100000)
      | 3 => pure (2 ^ bits - 0x1000)
      | 4 => pure (2 ^ 64 - 2 ^ 29 + 4096 * (← below 2))
      | _ => pure 0
    m := m ++ [(at_, v)]
  return m

/-- Controller Status, if all goes well. -/
def good (s : State) : Dice Nat := do
  if ← rarely 60 then oneOf [2, 3, 2 ^ 32 - 1]
  else if s.phase = halting then oneOf [0, 0, 1]
  else if s.phase = enabling then oneOf [0, 1, 1]
  else if ← rarely 100 then return 0 else return 1

/-- The words that the driver looks at, as the controller leaves them. `odd` is how rarely one is wrong. -/
def found (c : Config) (s : State) (odd : Nat) : Dice (List Nat) := do
  if s.phase = running then
    if s.serial ≠ 0 ∧ ¬ (← rarely 3) then
      let keys := c.keys s s.since
      let key ← if keys = [] ∨ (← rarely odd) then oneOf [← below 70, 65535] else oneOf keys
      let failed ← if ← rarely 10 then oneOf [1, 0x281, 0x7ff] else pure 0
      let queue ← if ← rarely odd then oneOf [0, 2] else pure 1
      -- Without a request that is open there is no new answer.
      let new := if keys = [] ∧ ¬ (← rarely odd) then 1 - s.turn else s.turn
      return [← half, 0, (← below 64) + 2 ^ 16 * queue, key + 2 ^ 16 * new + 2 ^ 17 * failed + 2 ^ 28 * (← below 16)]
    else return [← half, ← half, ← half, (← below 65536) + 2 ^ 16 * (1 - s.turn) + 2 ^ 17 * (← below 32768)]
  else if s.step = 1 then return [(← below 256) + 2 ^ 8 * (← oneOf [0, 1, 3, 5, 7, 8, 200]) + 2 ^ 16 * (← below 65536)]
  else if s.step = 3 then
    let flags ← if ← rarely odd then oneOf [2 ^ 21, 2 ^ 22] else pure 0
    return [← oneOf [0, 5000, 100000, 2 ^ 32 - 1], ← oneOf [0, 0, 1, 2 ^ 32 - 1], ← half, ← half, ← half, ← half,
      (← below 65536) + 2 ^ 16 * (← below 16) + flags, ← half]
  else if s.step = 4 then
    let beside ← if ← rarely odd then oneOf [8, 64] else pure 0
    let shift ← if ← rarely odd then oneOf [0, 9, 12, 70] else pure c.chip.shift
    return [beside + 2 ^ 16 * (shift % 256) + 2 ^ 24 * (← below 4)]
  else
    let n := number s.step
    let new ← if ← rarely 3 then pure 0 else pure 1
    let failed ← if ← rarely odd then oneOf [2, 0x4002] else pure 0
    let key ← if ← rarely odd then below 6 else pure n
    let queue ← if ← rarely odd then pure 1 else pure 0
    return [← half, 0, n + 1 + 2 ^ 16 * queue, key + 2 ^ 16 * new + 2 ^ 17 * failed + 2 ^ 28 * (← below 16)]

/-- A request that makes sense, mostly. -/
def request (c : Config) (s : State) : Dice (List Nat) := do
  if ← rarely 12 then return [5]
  let size := 2 ^ c.chip.shift
  let room := min s.most (4096 * c.pages)
  let count ← if ← rarely 20 then oneOf [0, 2048, 2049, 2 ^ 55, 2 ^ 64 - 1]
    else oneOf [1, 1, 2, 8, 9, 16, 17, 4096 / size, room / size, room / size - 1, 1 + (← below (room / size + 1))]
  let length := count * size % 2 ^ 64
  let first ← if ← rarely 15 then oneOf [s.blocks, s.blocks - count + 1, 2 ^ 64 - 1] else
    oneOf [0, 1, s.blocks - count, ← below (s.blocks + 1)]
  let spare := (4096 * c.pages - length) / 512
  let start ← if ← rarely 15 then
      oneOf [c.data + 4096 * c.pages - length + 512, c.data + 4, c.data - 512, 0, 2 ^ 64 - 512]
    else pure (c.data + 512 * (← oneOf [0, spare, ← below (spare + 1), 8 * (← below (spare / 8 + 1))]))
  let length ← if ← rarely 30 then oneOf [0, length + 512, 2 ^ 64 - 1] else pure length
  return [← oneOf [3, 4], first, count, start, length]

/-- The next call, as its numbers. -/
def next (c : Config) (s : State) (asked : Option Action) (odd : Nat) : Dice (List Nat) := do
  let told := fun (at_ first : Nat) (ws : List Nat) => [2, at_, first, ws.length] ++ ws
  if ← rarely odd then
    match ← below 5 with
    | 0 => return [1, ← oneOf [status, status, control, 0], ← oneOf [0, 1, 2, 3, ← half]]
    | 1 =>
      let place ← oneOf [c.done + 16 * s.head, c.done, (c.look s).1, c.about + 76, 0]
      let ws ← found c s 5
      return told place (← oneOf [0, 1, 3, 3]) (ws.take (← oneOf [0, 1, 4, 8, 8]))
    | 2 => return [2, c.done, 0, ← oneOf [9, 12, 2 ^ 64 - 1]]
    | 3 => return [0, ← oneOf [wake s, 0, never, s.now + 5000000]]
    | _ => return [← oneOf [3, 4, 5, 6], ← full, ← full, ← full, ← full]
  else match asked with
    | some (.read r) => return [1, r, ← good s]
    | some (.load at_ _ first) => return told at_ first (← found c s 60)
    | _ =>
      if s.phase = running ∧ !(← rarely 3) then request c s
      else if s.phase = running then return [0, ← if ← rarely 30 then pure (wake s) else pure (s.now + (← below 50))]
      else return [0, max s.now (min (wake s) (s.now + 1000000))]

/-- The numbers of a call, all 12 of them. -/
def whole (call : List Nat) : List Nat := (List.range 12).map fun i => call.getD i 0 % 2 ^ 64

/-- The memory with a call in it. -/
def OdoDriveTest.Sparse.called (m : Sparse) (call : List Nat) : Sparse := m ++ call.zipIdx.map fun (v, i) => (64 + i, v)

/-- A life of a driver with so many calls. -/
def life (calls : Nat) : Dice (List (List Nat)) := do
  let m ← given
  match judged (words m.all) with
  | .error why => return [1 :: m.numbers ++ [why.number]]
  | .ok (c, start) =>
    let odd ← oneOf [15, 60, 1000, 1000]
    let mut s := start
    let mut asked := none
    let mut lines := #[1 :: m.numbers ++ [0, c.chip.stride, c.pages, c.patience, start.phase, calls]]
    for i in List.range calls do
      -- Most of the lists is filled in no time.
      if s.phase = filling ∧ 2 ≤ s.step ∧ s.step + 3 < 64 * c.tables then
        s := { s with step := ← oneOf [s.step + 1, 63, 64 * c.tables - 2, 64 * c.tables - 1] }
      let call := whole (← next c s asked odd)
      match callOf (words (Sparse.called [] call).all) with
      | none => lines := lines.push (s.step :: call ++ [0])
      | some x =>
        let answer := step c s x
        lines := lines.push (s.step :: call ++ 1 :: outcome s answer)
        s := if i % 4 = 0 then State.still answer.1 else answer.1
        asked := answer.2.1.getLast?
    return lines.toList

/-- Any memory that is not quite nonsense, and a call. -/
def anything : Dice (List (List Nat)) := do
  let depth ← oneOf [16, 48, 64]
  let phase ← oneOf [0, 1, 2, 3, 4, 5, 5, 6, 6, 6, 6, 7]
  let mut m : Sparse := [(8, 0x100000), (9, 0x100000), (12, 32), (13, 64), (14, ← oneOf [0, 0, 2, 15]), (15, ← oneOf [9, 12]), (16, depth), (17, ← oneOf [16, 600]),
    (18, 500000), (19, 50000), (20, 0x10000000), (21, 0x258000), (30, phase), (31, ← if phase = asking then below 8 else oneOf [0, 0, 1, 7, 8, 63, 191, 192]),
    (32, 1000), (33, ← oneOf [500, 3000]), (34, ← oneOf [500, 3000]), (35, ← oneOf [0, 5, depth - 1]), (36, ← below 2), (37, ← below 2),
    (38, ← oneOf [0, 3, depth - 1]), (39, ← oneOf [4096, 2 ^ 20]), (40, ← oneOf [0, 100, 100000, 2 ^ 64 - 1]), (41, ← below 16),
    (42, ← oneOf [40, 40, 2 ^ 55, 2 ^ 55 - 1]), (43, ← oneOf [0, 0, 30])]
  for k in [0, 1, 2, 3, 4, 5, depth - 1] do
    m := m ++ [(128 + 8 * k, ← oneOf [0, 0, 20, 35]), (129 + 8 * k, 0x10000000 + 0x8000 * k), (130 + 8 * k, 4096 * (← below 5)),
      (131 + 8 * k, ← oneOf [500, 3000]), (132 + 8 * k, ← below 2)]
  for _ in List.range (← below 3) do
    let at_ ← match ← below 3 with
      | 0 => pure (30 + (← below 14))
      | 1 => pure (8 + (← below 14))
      | _ => pure (128 + (← below 64))
    let v ← match ← below 3 with
      | 0 => full
      | 1 => half
      | _ => below 64
    m := m ++ [(at_, v)]
  let all := m.all
  let (c, s) := (configOf (words all), stateOf (words all))
  -- What the script asks about must be small, also if a word is not.
  let calm := { c with depth := min c.depth 64, chip := { c.chip with shift := min c.chip.shift 16 } }
  let call ← match ← below 6 with
    | 0 => pure [0, ← oneOf [0, 1500, 2500, 3500, never]]
    | 1 => do pure [1, ← oneOf [status, status, status, control], ← good s]
    | 2 | 3 => do
      let ws ← found calm s 10
      let at_ := if s.phase = running then c.done + 16 * s.head else (c.look s).1
      pure ([2, at_, if s.phase = running then 3 else (c.look s).2.2, ws.length] ++ ws)
    | 4 => request calm s
    | _ => next calm s none 1
  let call ← if ← rarely 40 then (do return [← full]) else pure call
  let call := whole call
  return [2 :: m.numbers ++ call ++ match stepped (words (m.called call).all) with
    | none => [0]
    | some (_, x) => 1 :: outcome s x]

/-- Prints them. -/
def main : IO Unit := do
  let all : Dice (List (List (List Nat))) := do
    let short ← (List.range 300).mapM fun _ => life 0
    let long ← (List.range 80).mapM fun _ => life 200
    return short ++ long ++ (← (List.range 2000).mapM fun _ => anything)
  for lines in (all.run 2028).1 do
    for line in lines do
      IO.println (" ".intercalate (line.map toString))
