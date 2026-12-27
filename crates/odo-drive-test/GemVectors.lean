-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Spec
import OdoDrive.Gem.Driver.Spec
import OdoDrive.Gem.Judge.Spec
import OdoDriveTest.Dice.Spec

/-!
# Vectors for the driver of a GEM

Prints what the specification says, as numbers. The numbers are the same on every run.

* A line that begins with 1 is a life of a driver. First comes what the judge is given, as pairs of a place and a
  word, all others being 0. Then the refusal, or 0 and what the judge made of the controller, and then calls. Before each
  comes the word that says how far the driver is with its phase. It may be another than before, so that it does not
  take hundreds of calls to fill the rings.
* A line that begins with 2 is any memory, given in the same way, with its call.

What comes of a call is 0 if there is no such call, or 1 and the driver's memory as far as it is numbers, the requests and the marks that are not as before,
the time at which the driver wants to be called, the news, and the words of the list.
-/

open OdoDrive OdoDrive.Gem OdoDriveTest

/-- The words of a memory. -/
def OdoDriveTest.Sparse.all (m : Sparse) : Array Nat := m.onto (Array.replicate room 0)

/-- The fields of the state in the order of their words. -/
def fields (s : State) : List Nat :=
  [s.phase, s.step, s.now, s.rest, s.look, s.asked, s.talk, s.value, s.link, s.offer, s.mode, s.serial, s.since, s.receive,
    s.receiving, s.send, s.sending]

/-- News: a kind, a ticket and how many bytes. -/
def tiding : News Job → List Nat
  | .accepted t _ => [1, t, 0]
  | .refused _ => [2, 0, 0]
  | .finished t none => [3, t, 0]
  | .finished t (some n) => [6, t, n]
  | .returned t => [4, t, 0]

/-- What comes of a call. Only a few requests and marks can change. If another does, the test finds it, because it
compares all of them. -/
def outcome (c : Config) (before : State) (call : List Nat) : Answer → List Nat
  | (s, actions, news) =>
    let keys := [before.receive, 256 + before.send, round (before.receive + before.receiving) c.receives,
      256 + round (before.send + before.sending) c.sends].eraseDups.filter (· < 512)
    let shares := (c.shareOf (call.getD 1 0) :: keys.map fun k => (before.slots k).share).eraseDups.filter (· < 1024)
    let keys := keys.filter fun k => s.slots k ≠ before.slots k
    let shares := shares.filter fun k => s.marks k ≠ before.marks k
    let list := actions.flatMap Actions.encode
    fields s ++ keys.length :: keys.flatMap (fun k => let x := s.slots k; [k, x.ticket, x.share, x.length, x.due]) ++
      shares.length :: shares.flatMap (fun k => [k, s.marks k]) ++
      wake s :: news.length :: news.flatMap tiding ++ list.length :: list

/-- The same state, with its requests and marks looked up only once. -/
def State.still (s : State) : State :=
  let slots := (Array.range 512).map s.slots
  let marks := (Array.range 1024).map s.marks
  { s with slots := fun k => slots.getD k .empty, marks := fun k => marks.getD k 0 }

/-- A size of a ring. -/
def ring : Dice Nat := do if ← rarely 20 then oneOf [0, 257, 2 ^ 40] else oneOf [1, 2, 3, 8, 8, 256]

/-- What the judge is given: mostly something good. -/
def given : Dice Sparse := do
  let bits ← oneOf [32, 32, 40, 44, 64]
  let top := if bits = 32 then 0 else 2 ^ (bits - 1)
  let receives ← ring
  let sends ← ring
  let ahead ← oneOf [0, 0, 1, 2, 4]
  let buffer ← if ← rarely 20 then oneOf [0, 1472, 1550, 16384, 2 ^ 50] else oneOf [1536, 1536, 2048, 16320]
  let queues ← if ← rarely 20 then oneOf [0xfffe, 4, 6 * 2 ^ 8, 0x1fe] else oneOf [0, 2, 6, 0x0e, 0xfe]
  let length := (receives + sends + 2 + 2 ^ ahead) % 2 ^ 20 * 16 + (← oneOf [0, 0, 5000])
  let fixes ← if ← rarely 20 then oneOf [5, 900] else below 5
  let mut m : Sparse :=
    [(8, top + 0x100000), (9, length), (10, ← oneOf [0, 0, 0, 8]), (11, ← oneOf [0, 0, 0, 64, 64, 64, 128, 128, 256]), (12, bits), (19, ← oneOf [0, 1, 2 ^ 32 - 1]),
      (20, ← oneOf [1, 23, 31]), (21, ← oneOf [20, 100, 125, 200, 560]), (22, fixes), (23, receives), (24, sends), (25, buffer),
      (27, ← oneOf [1000, 50000, 1000000, 2 ^ 63]), (28, top + 0x8000000), (29, ← oneOf [buffer % 2 ^ 20, 0x10000, 0x100000, 0x2000000]),
      (64, queues + 2 ^ 23 + 2 ^ 24 * (← below 256)), (65, ← half), (66, 2 ^ 8 * (← below (ahead + 1)) + 2 ^ 12 * (← below (ahead + 1)))]
  for i in List.range (min fixes 4) do
    m := m ++ [(72 + 4 * i, ← below 32), (73 + 4 * i, ← below 65536), (74 + 4 * i, ← below 65536), (75 + 4 * i, ← below 65536)]
  if ← rarely 3 then
    -- Something is wrong.
    let at_ ← oneOf [8, 9, 10, 11, 12, 19, 20, 21, 22, 23, 24, 25, 28, 29, 64, 66, 72, 73, 74, 75]
    let v ← match ← below 5 with
      | 0 => full
      | 1 => below 256
      | 2 => pure (top + 0x100000)
      | 3 => pure (2 ^ bits - 0x80)
      | _ => pure 0
    -- The specification makes a list of the fixes.
    m := m ++ [(at_, if at_ = 22 then v % 1000 else v)]
  return m

/-- What a controller and its link chip would say, if all went well. -/
def good (s : State) (register : Nat) : Dice Nat := do
  if register = control then return if ← rarely 8 then goes else talks
  else if register = transmitStatus then oneOf [0, 0x20, 0, 8]
  else if register = status then oneOf [4, 4, 4, 6, 6, 0]
  else if register = interrupts then
    if ← rarely 25 then oneOf [0x10, 0x20, 0x40, 0x800, 0xffffffff] else oneOf [0, 2, 0x80, 0x82, 0x8f]
  else if register = management then
    let bad ← rarely 12
    let v ← if s.phase = running then (if bad then oneOf [0x7949, 0xffff] else pure 0x796d)
      else if s.talk = 16 ∨ s.talk = 17 then (if bad then oneOf [0x7949, 0xffff, 0x794d] else oneOf [0x796d, 0x782d, 0x796d])
      else if s.talk = 18 then oneOf [0x01e1, 0x01e1, 0x0061, 0]
      else if s.talk = 19 then oneOf [0xcde1, 0x41e1, 0x40a1, 0x4061, 0x4021]
      else if s.talk = 20 then oneOf [0x0300, 0x0300, 0]
      else if s.talk = 21 then oneOf [0x7c00, 0x3800, 0]
      else below 65536
    return v + 2 ^ 16 * (← oneOf [0, 0x6086, 0xffff])
  else half

/-- The words of a descriptor, as the controller leaves them. -/
def found (c : Config) (s : State) (first : Nat) : Dice (List Nat) := do
  let marked := !(← rarely 3)
  if first = 1 then
    let x := s.slots (256 + s.send)
    let failed ← if ← rarely 30 then oneOf [2 ^ 26, 2 ^ 27, 2 ^ 28, 2 ^ 29] else pure 0
    return [low (c.share x.share).start, 0x8000 + x.length + failed + if marked then 2 ^ 31 else 0]
  else
    let x := s.slots s.receive
    let flags ← if ← rarely 12 then oneOf [0, 0x4000, 0x8000] else pure 0xc000
    let length ← oneOf [60, 1514, 1518, c.buffer, c.buffer + 1, 13, 14, 8191]
    return [low (c.share x.share).start + if marked then 1 else 0, flags + length % 8192 + 2 ^ 16 * (← below 65536)]

/-- A request that makes sense, mostly. -/
def request (c : Config) (s : State) : Dice (List Nat) := do
  let free := (List.range (min c.shares 24)).filter fun k => ¬ s.Lent k
  let k ← if free ≠ [] ∧ !(← rarely 15) then oneOf free else below (c.shares + 2)
  let share := c.share k
  if ← rarely 2 then
    if ← rarely 15 then return [3, ← oneOf [share.start + 64, share.start - 1, 0, 2 ^ 64 - 1], ← oneOf [c.buffer, c.buffer - 64, 0]]
    else return [3, share.start, share.length]
  else
    let length ← if ← rarely 15 then oneOf [0, 13, 1515, c.buffer + 1, 2 ^ 64 - 1] else oneOf [14, 60, 1514]
    let into ← if ← rarely 15 then oneOf [c.buffer - 20, c.buffer] else oneOf [0, 0, 2, 22]
    return [4, share.start + into, length]

/-- The next call, as its numbers. -/
def next (c : Config) (s : State) (asked : Option Action) (odd : Nat) : Dice (List Nat) := do
  if ← rarely odd then
    match ← below 4 with
    | 0 => return [1, ← oneOf [control, status, interrupts, management, transmitStatus, 0x20], ← half]
    | 1 =>
      let first ← oneOf [0, 1, 1, 2]
      return [2, ← oneOf [c.place s.receive, c.place (c.receives + s.send), 0], first] ++ (← found c s (min first 1))
    | 2 => return [0, ← oneOf [wake s, 0, never, s.now + 5000000]]
    | _ => return [← oneOf [3, 4, 5, 6], ← full, ← full, ← full, ← full]
  else match asked with
    | some (.read r) => return [1, r, ← good s r]
    | some (.load at_ _ first) => return [2, at_, first] ++ (← found c s first)
    | _ =>
      if s.phase = running ∧ !(← rarely 3) then request c s
      else if s.phase = running then return [0, ← if ← rarely 30 then pure (wake s) else pure (s.now + (← below 50))]
      else return [0, max s.now (min (wake s) (s.now + 100000))]

/-- The numbers of a call, all 5 of them. -/
def whole (call : List Nat) : List Nat := (List.range 5).map fun i => call.getD i 0 % 2 ^ 64

/-- The memory with a call in it. -/
def OdoDriveTest.Sparse.called (m : Sparse) (call : List Nat) : Sparse := m ++ call.zipIdx.map fun (v, i) => (64 + i, v)

/-- A life of a driver with so many calls. -/
def life (calls : Nat) : Dice (List (List Nat)) := do
  let m ← given
  match judged (words m.all) with
  | .error why => return [1 :: m.numbers ++ [why.number]]
  | .ok (c, start) =>
    let odd ← oneOf [15, 60, 1000, 1000]
    let one := fun b : Bool => if b then 1 else 0
    let mut s := start
    let mut asked := none
    let mut lines := #[1 :: m.numbers ++ [0, one c.wide, c.queues, c.ahead, one c.clears, c.bus, one c.hasPins, c.divider, c.shares, start.phase, calls]]
    for i in List.range calls do
      -- Most of the rings is filled in no time.
      if s.phase = filling ∧ 2 ≤ s.step ∧ s.step + 3 < c.entries then
        s := { s with step := ← oneOf [s.step + 1, c.receives - 1, c.receives + c.sends - 1, c.entries - 2] }
      let call := whole (← next c s asked odd)
      match callOf (words (Sparse.called [] call).all) with
      | none => lines := lines.push (s.step :: call ++ [0])
      | some x =>
        let answer := step c s x
        lines := lines.push (s.step :: call ++ 1 :: outcome c s call answer)
        s := if i % 8 = 0 then State.still answer.1 else answer.1
        asked := answer.2.1.getLast?
    return lines.toList

/-- Any memory that is not quite nonsense, and a call. -/
def anything : Dice (List (List Nat)) := do
  let receives ← oneOf [1, 2, 4, 256]
  let sends ← oneOf [1, 2, 4, 256]
  let mut m : Sparse := [(8, 0x100000), (9, 0x10000), (12, 32), (13, ← below 2), (14, ← oneOf [1, 2, 8]), (15, ← below 5), (16, ← below 2), (17, ← below 3),
    (18, ← below 2), (19, 1), (20, ← below 32), (21, ← below 8), (22, ← below 5), (23, receives), (24, sends), (25, 1536), (26, 30), (27, 50000),
    (28, 0x8000000), (29, 0x10000), (30, ← oneOf [0, 1, 2, 3, 4, 4, 4, 4, 5, 6]), (31, ← oneOf [0, 1, 1, 2, 3, 9, 515]), (32, 1000), (33, ← oneOf [500, 3000]),
    (34, ← oneOf [500, 3000]), (35, ← below 3), (36, ← below 23), (37, ← below 65536), (38, ← oneOf [0x796d, 0x782d]), (39, ← oneOf [0x1e1, 0x300]),
    (40, ← below 6), (41, ← oneOf [40, 40, 2 ^ 55, 2 ^ 55 - 1]), (42, ← oneOf [0, 0, 30]), (43, ← below receives), (44, ← oneOf [0, 1, receives]),
    (45, ← below sends), (46, ← oneOf [0, 1, sends])]
  for k in [0, 1, 2, 3, 255, 256, 257, 258, 259, 511] do
    m := m ++ [(160 + 4 * k, k % 100), (161 + 4 * k, ← below 30), (162 + 4 * k, ← oneOf [60, 1514]), (163 + 4 * k, ← oneOf [500, 3000])]
  for k in List.range 30 do
    m := m ++ [(2208 + k, ← oneOf [0, 0, 20, 35])]
  for i in List.range 4 do
    m := m ++ [(72 + 4 * i, ← below 32), (73 + 4 * i, ← below 65536), (74 + 4 * i, ← below 65536), (75 + 4 * i, ← below 65536)]
  for _ in List.range (← below 3) do
    let at_ ← match ← below 3 with
      | 0 => pure (30 + (← below 17))
      | 1 => pure (8 + (← below 22))
      | _ => pure (160 + (← below 40))
    let v ← match ← below 3 with
      | 0 => full
      | 1 => half
      | _ => below 40
    -- Yes or no is one bit, the core keeps a share in ten, and the specification makes a list of the fixes.
    m := m ++ [(at_, if at_ ∈ [13, 16, 18] then v % 2 else if at_ = 22 then v % 1000 else if 160 ≤ at_ ∧ at_ % 4 = 1 then v % 1024 else v)]
  let all := m.all
  let (c, s) := (configOf (words all), stateOf (words all))
  let call ← match ← below 6 with
    | 0 => pure [0, ← oneOf [0, 1500, 2500, 3500, never]]
    | 1 => do
      let r ← oneOf [control, transmitStatus, status, interrupts, management]
      pure [1, r, ← good s r]
    | 2 => do pure ([2, c.place s.receive, 0] ++ (← found c s 0))
    | 3 => do pure ([2, c.place (c.receives + s.send), 1] ++ (← found c s 1))
    | 4 => request { c with shares := min c.shares 1024 } s
    | _ => next { c with shares := min c.shares 1024 } s none 1
  let call ← if ← rarely 40 then (do return [← full]) else pure call
  let call := whole call
  return [2 :: m.numbers ++ call ++ match stepped (words (m.called call).all) with
    | none => [0]
    | some (c, x) => 1 :: outcome c s call x]

/-- Prints them. -/
def main : IO Unit := do
  let all : Dice (List (List (List Nat))) := do
    let short ← (List.range 300).mapM fun _ => life 0
    let long ← (List.range 80).mapM fun _ => life 200
    return short ++ long ++ (← (List.range 2000).mapM fun _ => anything)
  for lines in (all.run 2028).1 do
    for line in lines do
      IO.println (" ".intercalate (line.map toString))
