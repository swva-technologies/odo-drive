-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Spec
import OdoDrive.Xhci.Driver.Spec
import OdoDrive.Xhci.Judge.Spec
import OdoDriveTest.Dice.Spec

/-!
# Vectors for the driver of an xHCI controller

Prints what the specification says, as numbers. The numbers are the same on every run.

* A line that begins with 1 is a life of a driver. First comes what the judge is given, as pairs of a place and a
  word, all others being 0. Then the refusal, or 0 and what the judge made of the controller, and then calls. Before each
  come two words of the driver, those that say how far it is with a piece of work. They may be others than before, so
  that it does not take hundreds of calls to clear its memory.
* A line that begins with 2 is any memory, given in the same way, with its call.

What comes of a call is the driver's memory as far as it is numbers, the endpoints that are not as before, the news, and
the words of the list.
-/

open OdoDrive OdoDrive.Xhci OdoDriveTest

/-- The words of a memory. -/
def OdoDriveTest.Sparse.all (m : Sparse) : Array Nat := m.onto (Array.replicate room 0)

/-- What a word says of an endpoint, beside its number and interval. -/
def more (e : Endpoint) : Nat := e.packet + 65536 * e.type + 16777216 * e.burst

/-- The fields of the state in the order of their words, without the lanes. -/
def fields (s : State) : List Nat :=
  let q := s.shape
  [s.phase, s.step, s.now, s.rest, s.work, s.due, s.kind, s.slot, s.ticket, s.cleared, q.slot.1, q.slot.2.1, q.slot.2.2,
    q.packet, q.first.number, q.first.interval, more q.first, q.second.number, q.second.interval, more q.second,
    s.cycle, s.turn, s.lap, s.batch, s.look, s.serial, s.given, s.port, s.status]

/-- The numbers of a lane, in the order of its words. -/
def lane (l : Lane) : List Nat := [l.mode, l.cycle, l.ticket, l.length, l.door]

/-- News: a kind, a ticket and how many bytes. -/
def tiding : News Work → List Nat
  | .accepted t _ => [1, t, 0]
  | .refused _ => [2, 0, 0]
  | .finished t none => [3, t, 0]
  | .finished t (some n) => [6, t, n]
  | .returned t => [4, t, 0]

/-- What comes of a call. -/
def outcome (before : State) : Answer → List Nat
  | (s, actions, news) =>
    let changed := (List.range 132).filter fun k => s.lanes k ≠ before.lanes k
    let list := actions.flatMap Actions.encode
    fields s ++ changed.length :: changed.flatMap (fun k => k :: lane (s.lanes k)) ++
      news.length :: news.flatMap tiding ++ list.length :: list

/-- The same state, with its lanes looked up only once. -/
def State.still (s : State) : State :=
  let all := (Array.range 132).map s.lanes
  { s with lanes := fun k => all.getD k .fresh }

/-- What the judge is given: mostly something good. -/
def given : Dice Sparse := do
  let bits ← oneOf [32, 32, 40, 44, 64]
  let top := if bits = 32 then 0 else 2 ^ (bits - 1)
  let ports ← if ← rarely 20 then oneOf [0, 16, 32, 33, 200] else oneOf [1, 1, 2, 3, 4]
  let perPort ← if ← rarely 20 then oneOf [0, 9, 32, 2 ^ 63] else oneOf [1, 2, 4]
  let slots := min (ports * perPort) 32
  let page ← if ← rarely 8 then oneOf [2, 4, 0, 3, 65536] else pure 1
  let pads ← oneOf [0, 0, 1, 31, 33, 128]
  let gap ← oneOf [1, 1, 2]
  let keeps ← oneOf [0, 0, 1, 2 ^ 40]
  let large ← oneOf [0, 0, 1, 2 ^ 40]
  let mut m : Sparse :=
    [(8, top + 0x100000), (9, 4096 * page * pads + (slots + 1) * 6144), (10, ← oneOf [0, 0, 64]), (11, ← oneOf [0, 0, 64, 128]),
      (12, bits), (15, ports), (16, perPort), (20, ← oneOf [1000, 1000000, 2 ^ 63]), (53, ← oneOf [64, 64, bits, bits]),
      (54, if bits = 32 then keeps else 0), (21, top + 0x8000000), (22, if large = 0 then 0x8400 else (slots + 1) * 65536), (55, large),
      (72, (← oneOf [slots, 32, 64, 255]) + 256 + 2 ^ 24 * (← oneOf [ports * gap, 255])),
      (73, 2 ^ 21 * (pads / 32) + 2 ^ 27 * (pads % 32)), (74, 1 + 4 * (← below 2) + 2 ^ 16 * (← below 9)), (75, page)]
  for i in List.range (min ports 32) do
    m := m ++ [(96 + i, gap * (i + 1))]
  if ← rarely 10 then
    -- A chip that cannot use all bits of these addresses, or keeps upper halves.
    let one ← if ← rarely 2 then pure [(53, bits - 1 - (← below 5))] else pure [(54, 1 + (← half))]
    m := m ++ one
  else if ← rarely 3 then
    -- Something is wrong.
    let at_ ← oneOf [8, 9, 10, 11, 12, 15, 16, 21, 22, 53, 54, 55, 72, 73, 74, 75, 96, 97]
    let v ← match ← below 5 with
      | 0 => full
      | 1 => below 256
      | 2 => pure (top + 0x100000)
      | 3 => pure (2 ^ bits - 0x80)
      | _ => pure 0
    -- The specification makes a list of the ports.
    m := m ++ [(at_, if at_ = 15 then v % 1000 else v)]
  return m

/-- What a controller would say, if all went well. -/
def good (c : Config) (s : State) (register : Nat) : Dice Nat := do
  if register = usbStatus then
    return if s.phase = halting ∨ s.phase = filling then 1 else if s.phase = running then 0x18 else 0
  else if register = usbCommand then return 0
  else if s.work = 4 ∧ s.slot + 1 = s.look ∧ register = portStatus (c.ports.getD s.slot 1) then
    oneOf [0x200e03, 0x200e03, 0x200e01, 0x2f1]
  else oneOf [0x2a0, 0x202e1, 0xe03, 0xe03, 0x2002a0]

/-- An event that has its reason, or none. -/
def happens (c : Config) (s : State) : Dice (List Nat) := do
  let event := fun entry d type rest => [low entry, high entry, d, 1024 * type + s.lap + rest]
  let some_ ← below 132
  let waits := ((List.range 132).filter fun k => k % 4 ≠ 0 ∧ (s.lanes k).mode = 2)
  let bad ← rarely 20
  let code ← if bad then oneOf [4, 6, 13, 14, 24, 25, 26] else pure 1
  if ← rarely 4 then return [0, 0, 2 ^ 24, 1024 * 34 + (1 - s.lap)]
  else if ← rarely 20 then
    return event (c.ring (some_ / 4 + 1) (some_ % 4) + 16 * (some_ % 5)) (2 ^ 24 * code) (← oneOf [32, 33, 37]) 0
  else if s.work = 1 then
    let free := (List.range 33).find? fun i => i ≠ 0 && (List.range 4).all fun e => (s.lanes (4 * i + e)).mode = 0
    let slot := if s.kind = 9 ∧ !(← rarely 30) then free.getD 1 else s.slot
    return event (c.base + 2048) (2 ^ 24 * code) 33 (2 ^ 24 * slot)
  else if s.work = 3 then return event (c.base + 2048) (2 ^ 24 * (← oneOf [24, 24, 24, 25, 1])) 33 0
  else if s.work = 5 ∨ s.work = 6 then
    let l := s.lanes (4 * s.slot)
    let place := if s.work = 5 ∧ l.length ≠ 0 then 16 else 32
    let left ← if ← rarely 3 then below (l.length + 2) else pure 0
    return event (c.ring s.slot 0 + place) (2 ^ 24 * code + left) 32 0
  else if waits ≠ [] then
    let k := waits.getD (← below waits.length) 0
    return event (c.ring (k / 4) (k % 4)) (2 ^ 24 * code + (← below 3)) 32 0
  else return event 0 0 34 0

/-- An endpoint for a command. -/
def endpoint (number : Nat) : Dice (List Nat) := do 
  return [number, 6, (← oneOf [8, 8, 4, 64, 2047]) + 65536 * (← oneOf [7, 7, 2, 6]) + 16777216 * (← oneOf [0, 0, 15, 16])]

/-- Work that makes sense, mostly. -/
def request (c : Config) (s : State) : Dice (List Nat) := do
  let used := (List.range (c.slots + 1)).filter fun i => (s.lanes (4 * i + 3)).mode = 1
  let slot ← if used ≠ [] ∧ !(← rarely 4) then oneOf used else pure (1 + (← below c.slots))
  let mode := fun e => (s.lanes (4 * slot + e)).mode
  let slot ← if ← rarely 40 then below 34 else pure slot
  let shape : Dice (List Nat) := do
    let first ← oneOf [3, 3, 5, 31]
    let second ← if ← rarely 20 then oneOf [first, 1, 32, 2 ^ 40] else oneOf [0, 0, 7]
    return [← half, ← half, ← half, ← oneOf [8, 64]] ++ (← endpoint first) ++ (← endpoint second)
  if ← rarely 12 then return [3, ← if ← rarely 5 then below 40 else below c.ports.length]
  else if mode 3 ≠ 1 ∧ !(← rarely 10) then return [4, 9, 0] ++ (← shape)
  else if ← rarely 15 then return [4, 10, slot] ++ (← shape)
  else if mode 0 = 0 then return [4, 11, slot] ++ (← shape)
  else if mode 1 = 0 ∧ (← rarely 2) then return [4, 12, slot] ++ (← shape)
  else if ← rarely 6 then return [4, 13, slot] ++ (← shape)
  else
    let lane ← below 3
    let share := c.place slot lane (if ← rarely 2 then 65536 else 1)
    let length ← if ← rarely 15 then oneOf [0, share.length + 1, 2 ^ 64 - 1] else pure (1 + (← below share.length))
    let start := (c.place slot lane length).start
    let start ← if ← rarely 20 then oneOf [start + 1, c.base, 0] else pure start
    if lane ≠ 0 then return [7, slot, lane, 0, start, length]
    else if ← rarely 3 then return [5, slot, lane, ← full]
    else return [6, slot, lane, ← full, start, length]

/-- The next call, as its numbers. -/
def next (c : Config) (s : State) (asked : Option Action) (odd : Nat) : Dice (List Nat) := do
  let time := fun n : Nat => [0, n]
  if ← rarely odd then
    match ← below 4 with
    | 0 => return [1, ← oneOf [usbStatus, usbCommand, portStatus 1, portStatus 2, 0], ← oneOf [0, 1, 4, 0x1000, 0xffffffff, 0x800]]
    | 1 => return [2, ← oneOf [c.event s.turn, c.event 5, 0], ← oneOf [3, 3, 0], ← half, ← half, ← half, ← half]
    | 2 => return time (← oneOf [s.due, 0, never, s.now + 5000000])
    | _ => return [← oneOf [5, 6, 7, 3, 4], ← full, ← full, ← full, ← full, ← full, ← full, ← full, ← full, ← full, ← full, ← full, ← full]
  else match asked with
    | some (.read r) => return [1, r, ← good c s r]
    | some (.load at_ _ first) => return [2, at_, first] ++ (← happens c s)
    | _ =>
      if s.phase = running ∧ s.look = 0 then
        if s.work = 0 then
          if ← rarely 3 then return time (s.now + (← below 50)) else request c s
        -- An interrupt.
        else return time (← if ← rarely 30 then pure s.due else pure (s.now + (← below 50)))
      else return time (max s.now (min (wake s) (s.now + 1000)))

/-- The memory with a call in it. -/
def OdoDriveTest.Sparse.called (m : Sparse) (call : List Nat) : Sparse := m ++ call.zipIdx.map fun (v, i) => (72 + i, v)

/-- The numbers of a call, all 13 of them. -/
def whole (call : List Nat) : List Nat := (List.range 13).map fun i => call.getD i 0 % 2 ^ 64

/-- A life of a driver with so many calls. -/
def life (calls : Nat) : Dice (List (List Nat)) := do
  let m ← given
  let all := m.all
  match judged (words all) with
  | .error why => return [1 :: m.numbers ++ [why.number]]
  | .ok (c, start) =>
    let odd ← oneOf [15, 60, 1000, 1000]
    let wide := if c.wide then 1 else 0
    let mut s := start
    let mut asked := none
    let mut lines := #[1 :: m.numbers ++ [0, wide, c.slots, c.context, c.page, c.scratchpads, c.base, calls]]
    for _ in List.range calls do
      -- Most of the memory is cleared in no time.
      if s.phase = filling ∧ 3 ≤ s.step ∧ s.step + 5 < c.fills then
        s := { s with step := ← oneOf [s.step + 1, c.fills / (c.slots + 1), c.fills - 4, c.fills - 4] }
      if s.phase = halting ∧ s.step = 4 ∧ !(← rarely 5) then
        s := { s with step := 4 * c.slots }
      if s.work = 2 ∧ s.cleared = 2 then
        s := { s with cleared := 31 }
      let call := whole (← next c s asked odd)
      let callWords := (Sparse.called [] call).all
      let some x := callOf (words callWords) | lines := lines.push [99]
      let answer := step c s x
      lines := lines.push (s.step :: s.cleared :: call ++ outcome s answer)
      s := State.still answer.1
      asked := answer.2.1.getLast?
    return lines.toList

/-- Any memory that is not quite nonsense, and a call. -/
def anything : Dice (List (List Nat)) := do
  let slots ← oneOf [1, 2, 4, 32]
  let slot := 1 + (← below slots)
  let ports := 4
  let kind ← oneOf [9, 10, 11, 12, 13]
  let mut m : Sparse := [(8, 0x100000), (9, 0x100000), (12, 32), (14, slots), (15, ports), (16, 1), (17, ← oneOf [32, 64]), (18, 4096),
    (19, 1), (20, 1000), (21, 0x8000000), (22, 0x8400), (23, 0x101000), (24, ← oneOf [0, 1, 2, 3, 4, 5, 5, 5, 5]), (25, ← below 130),
    (26, 1000), (27, 2000), (28, ← oneOf [0, 0, 0, 0, 1, 2, 3, 4, 5, 6]), (29, ← oneOf [500, 3000]), (30, kind), (31, slot), (32, 256 * 7), (33, ← oneOf [0, 31, 32]),
    (37, 8), (38, 3), (39, 6), (40, 8 + 65536 * (← oneOf [2, 6, 7])), (55, ← oneOf [0, 1]), (41, ← oneOf [0, 5]), (44, ← below 2), (45, ← oneOf [0, 30, 31]), (46, ← below 2),
    (47, ← oneOf [1, 2, 32]), (48, ← below 5), (49, 9), (50, 1), (96, 1), (97, 2), (98, 3), (99, 4)]
  for k in List.range 4 do
    m := m ++ [(128 + 5 * (4 * slot + k), ← if k = 3 then oneOf [1, 1, 1, 0] else oneOf [0, 1, 1, 2, 2, 3, 4, 5]), (129 + 5 * (4 * slot + k), ← below 2), (130 + 5 * (4 * slot + k), 256 * k + 4 * slot + k),
      (131 + 5 * (4 * slot + k), ← oneOf [0, 8, 100]), (132 + 5 * (4 * slot + k), ← below 32)]
  for _ in List.range (← below 3) do
    let at_ ← match ← below 3 with
      | 0 => pure (24 + (← below 29))
      | 1 => pure (8 + (← below 16))
      | _ => pure (128 + (← below 660))
    let v ← match ← below 3 with
      | 0 => full
      | 1 => half
      | _ => below 40
    -- What the driver keeps in a few bits, and the lists that the specification would make very long.
    let few := at_ ∈ [44, 46] ∨ 128 ≤ at_ ∧ (at_ - 128) % 5 = 1
    let long := at_ = 40 ∨ at_ = 43
    let short := at_ = 15 ∨ at_ = 45 ∨ 128 ≤ at_ ∧ (at_ - 128) % 5 = 4
    m := m ++ [(at_, if few then v % 2 else if long then v % 2 ^ 32 else if short then v % 32 else v)]
  let all := m.all
  let (c, s) := (configOf (words all), stateOf (words all))
  let last ← oneOf [0, 1, 2, 3, 4, 5, 6]
  let call ← match last with
    | 0 => pure [0, ← oneOf [0, 1500, 2500, 3500, never]]
    | 1 => pure [1, ← oneOf [usbStatus, usbStatus, usbCommand, portStatus s.look, portStatus 1], ← oneOf [0, 1, 0x200e03, 0x200e01, 0x1000, 0x800, 2]]
    | 2 | 3 => pure ([2, c.event s.turn, 3] ++ (← happens c s))
    | 4 => request { c with slots := max 1 (min c.slots 32), ports := [1] } s
    | _ => next { c with slots := max 1 (min c.slots 32), ports := [1] } s none 1
  let call ← if ← rarely 40 then (do return [← full]) else pure call
  let call := whole call
  let filled := (m.called call).all
  return [2 :: m.numbers ++ call ++ match stepped (words filled) with
    | none => [0]
    | some (_, x) => 1 :: outcome s x]

/-- Prints them. -/
def main : IO Unit := do
  let all : Dice (List (List (List Nat))) := do
    let short ← (List.range 250).mapM fun _ => life 0
    let long ← (List.range 80).mapM fun _ => life 200
    return short ++ long ++ (← (List.range 2000).mapM fun _ => anything)
  for lines in (all.run 2027).1 do
    for line in lines do
      IO.println (" ".intercalate (line.map toString))
