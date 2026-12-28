-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Spec
import OdoDrive.Sdhci.Judge.Spec
import OdoDriveTest.Dice.Spec

/-!
# Vectors for the SD card driver

Prints what the specification says, as numbers. The numbers are the same on every run.

* A line that begins with 1 is a life of a driver. First comes what the judge is given, as pairs of a place and a
  word, all others being 0. Then the refusal, or 0 and what the judge made of the controller, and then calls: each with
  its numbers and the buffers of a request, and what has to come of it.
* A line that begins with 2 is any memory, given in the same way, and one call.

What comes of a call is the driver's memory as far as it is numbers, the news, how many blocks the card has, and the
words of the list.
-/

open OdoDrive OdoDrive.Sdhci OdoDriveTest

/-- The words of a memory. -/
def OdoDriveTest.Sparse.all (m : Sparse) : Array Nat := m.onto (Array.replicate room 0)

/-- The news as three numbers. -/
def told : List (News Job) → List Nat
  | [] => [0, 0, 0]
  | [.accepted t _] => [1, t, 0]
  | [.refused _] => [2, 0, 0]
  | [.finished t none] => [3, t, 0]
  | [.finished t (some b), .returned _] => [4, t, b]
  | [.finished t none, .returned _] => [5, t, 0]
  | [.returned t] => [6, t, 0]
  | _ => [99, 0, 0]

/-- The number of a level. -/
def levelNumber : Level → Nat
  | .high => 0
  | .asking => 1
  | .low => 2

/-- The number of what the slot has to give. -/
def supplyNumber : Supply → Nat
  | .off => 0
  | .high => 1
  | .low => 2

/-- What comes of a call. -/
def outcome (c : Config) : Answer → List Nat
  | (s, actions, news) =>
    let written := match s.written with
      | .nothing => 0
      | .some => 1
      | .doubtful => 2
    let loan := match s.loan with
      | none => [0, 0, 0, 0]
      | some (.read first count b) => [1, first, count, b.length]
      | some (.write first count b) => [2, first, count, b.length]
      | some .flush => [3, 0, 0, 0]
    let list := actions.flatMap Actions.encode
    [s.phase.number, s.now, s.due, s.wake, s.rest, s.next, s.seen, s.identity, s.number, s.address, s.csdLow,
      s.csdHigh, written, s.fetched, if s.quick then 1 else 0, s.speed, levelNumber s.level, s.strikes] ++ loan ++ told news ++
      [capacityOf s, supplyNumber (supplyOf c s), list.length] ++ list

/-- What the judge is given: mostly something good. -/
def given : Dice Sparse := do
  let bits ← oneOf [32, 32, 36, 40, 64]
  let high := if bits = 32 then 0 else 2 ^ (bits - 1)
  let ranges ← if ← rarely 30 then oneOf [16, 17, 200] else oneOf [0, 1, 1, 2, 3, 15]
  let writes ← if ← rarely 30 then oneOf [9, 100] else below 9
  let mut m : Sparse :=
    [(8, ranges), (9, ← oneOf [0, 0, 64, 4]), (10, ← oneOf [0, 0, 64, 128]), (11, bits), (14, ← oneOf [0, 1000, 5000000]),
      (17, writes), (48, 0x012900b2 + 2 ^ 28 * (← below 2) + (← below 256) * 2 ^ 8), (49, ← oneOf [2 * 65536, 0x20000, 3 * 65536, 5 * 65536, 0x99020000 + (← below 65536)]),
      (50, ← oneOf [0, 0, 200, 100, 800]), (52, ← oneOf [2, 7, 1, 5, 0, 0x8000077, 0xa525]), (53, ← oneOf [1, 1, 1, 0, 2]), (54, ← oneOf [64, 64, bits, bits]),
      (64, high + 0x10000), (65, ← oneOf [1536, 1536, 64, 256, 3072])]
  if bits ≠ 32 then m := m ++ [(48, 0x112900b2 + (1 + (← below 255)) * 2 ^ 8)]
  -- In some, a multiple of 128 MiB lies in the first range, 0x1100 bytes after its start.
  let line ← oneOf [0, 0, 0x8000000 - 0x101100]
  for i in List.range (min ranges 15) do
    m := m ++ [(66 + 2 * i, high + line + 0x100000 * (i + 1)), (67 + 2 * i, ← oneOf [0x100000, 0x10000, 0x80])]
  for i in List.range (min writes 8) do
    m := m ++ [(96 + i, (← half) * 2 ^ 32 + (← half))]
  -- Something is wrong.
  if ← rarely 4 then
    let pairs := [(48, 0x012900b2), (48, 0x102900b2), (64, high + 0x10004), (65, 0)]
    m := m ++ [pairs.getD (← below 4) (0, 0)]
  else if ← rarely 4 then
    let at_ ← oneOf [9, 10, 11, 48, 49, 50, 54, 64, 65, 66, 67, 68, 69]
    let v ← match ← below 4 with
      | 0 => full
      | 1 => below 256
      | 2 => pure (high + 0x100000)
      | _ => pure (2 ^ bits - 0x80)
    m := m ++ [(at_, v)]
  else if ← rarely 10 then
    -- A controller that cannot use all bits of these addresses.
    m := m ++ [(54, bits - 1 - (← below 5))]
  return m

/-- What a card and its controller would say, if all went well. -/
def good (s : State) (register : Nat) : Dice Nat := do
  if register = clockControl then return if s.phase = .reset then 0 else 0xefa03
  else if register = status then return 0x23
  else if register = response then match s.phase with
    | .probed => return 0x1aa
    | .powered => oneOf [0x00ff8000, 0xc0ff8000, 0xc1ff8000, 0xc1ff8000]
    | .judged => if ← rarely 3 then return 0xe00 else return 0x900
    | _ => oneOf [0x1b534d45, 0x1b534d45, 0x03534453]
  else if register = response1 then
    if s.phase = .sized then return (← below (2 ^ 22)) * 2 ^ 8 + 0x5b else oneOf [0x30303030, 0x30303030, 0x12345678]
  else if register = response3 then return if s.phase = .capacity then 0x400e00 else 0x900
  -- The speed that the card is at, or that it stays at a lower one.
  else if register = dataPort then return if ← rarely 5 then 1 else s.speed
  else if register = present then match s.phase with
    | .dropping => return if ← rarely 20 then 0x100000 else 0x0f0000
    | .rising => return if ← rarely 20 then 0xe00000 else 0xf00000
    | _ => return if ← rarely 3 then 0 else 0x1f0000
  else if register = hostControl2 then match s.phase with
    | .tuned => oneOf [0x4b0000, 0x4b0000, 0xcb0000, 0x8b0000, 0x8b0000]
    | _ => return if ← rarely 20 then 0 else 0x80000
  else return 0

/-- Buffers for so many bytes: from one range, one after the other. -/
def cut (c : Config) (bytes : Nat) : Dice (List Span) := do
  let r := c.memory.grant.buffers.getD (← below (max 1 c.memory.grant.buffers.length)) ⟨0, 0⟩
  let mut at_ := r.start
  let mut left := bytes
  let mut all := []
  for _ in List.range 140 do
    if left = 0 then break
    let length := min left (← oneOf [512, 512, 128, 4096, 65536, 65536])
    all := all ++ [⟨at_, length⟩]
    at_ := at_ + length
    left := left - length
  return all

/-- A request, mostly a good one: what, first block, how many, and buffers. -/
def request (c : Config) (s : State) : Dice (Nat × Nat × Nat × List Span) := do
  let count ← oneOf [1, 1, 2, 8, 8, 16, 128, 200]
  let first ← if ← rarely 4 then pure (capacityOf s - (← below 3) - count + 1) else below (2 ^ 20)
  let mut buffers ← cut c (512 * count)
  let count ← if ← rarely 20 then oneOf [0, 65535, 65536, 2 ^ 64 - 1] else pure count
  if ← rarely 5 then
    let i ← below (max 1 buffers.length)
    let b := buffers.getD i ⟨0, 0⟩
    let v ← match ← below 6 with
      | 0 => pure ⟨b.start + 4, b.length⟩
      | 1 => pure ⟨b.start, b.length + 8⟩
      | 2 => pure (buffers.getD 0 ⟨0, 0⟩)
      | 3 => pure ⟨← full, b.length⟩
      | 4 => pure ⟨b.start, ← full⟩
      | _ => pure ⟨b.start, 0⟩
    buffers := buffers.set i v
  return (← oneOf [2, 2, 3, 3, 4], first, count, buffers)

/-- Some numbers for a call, and its buffers. -/
structure Numbers where
  /-- The five numbers of a call. -/
  (what a b count now : Nat)
  /-- The buffers of a request. -/
  buffers : List Span

/-- What happens next. -/
def next (c : Config) (s : State) (asked : Option Nat) (odd : Nat) : Dice Numbers := do
  let soon ← below 50
  -- Where the driver waits for the controller, an interrupt comes first. Elsewhere the time does.
  let now := if s.wake < s.due then max s.now s.wake else s.now + soon
  let now ← if ← rarely (8 * odd) then oneOf [s.due, s.now + 10000000, 0, never] else pure now
  if ← rarely odd then
    let r ← oneOf [status, response, response1, response3, clockControl, clockControl, dataPort, present, hostControl2, 0x44]
    let v ← match ← below 4 with
      | 0 => oneOf [0x8000, 0x8001, 0xffffffff, 0, 1, 2, 0x20, 0x1000000]
      | 1 => half
      | 2 => pure (0x900 + 2 ^ (12 + (← below 20)))
      | _ => good s r
    return ⟨1, asked.getD r, v, 0, 0, []⟩
  else match asked with
    | some r => return ⟨1, r, ← good s r, 0, 0, []⟩
    | none =>
      if s.phase = .ready || (← rarely 20) then
        if ← rarely 10 then return ⟨0, 0, 0, 0, now, []⟩
        let (what, first, count, buffers) ← request c s
        return ⟨what, first, count, buffers.length, now, buffers⟩
      else return ⟨0, 0, 0, 0, now, []⟩

/-- The call that some numbers are, by the specification of the words. -/
def Numbers.call (n : Numbers) : Option Call :=
  let m : Sparse := (n.buffers.take most).zipIdx.flatMap fun (b, i) => [(384 + 2 * i, b.start), (385 + 2 * i, b.length)]
  -- More than there is room for is refused, whatever the rest is.
  let all := m.all
  callOf (words all) (.ofNat n.what) (.ofNat n.a) (.ofNat n.b) (.ofNat (min n.count 700)) (.ofNat n.now)

/-- A life of a driver with so many calls. -/
def life (calls : Nat) : Dice (List Nat) := do
  let m ← given
  let all := m.all
  match judged (words all) with
  | .error why => return 1 :: m.numbers ++ [why.number]
  | .ok (c, start) =>
    let odd ← oneOf [15, 60, 1000, 1000]
    let mut s := start
    let mut asked := none
    let mut all := 1 :: m.numbers ++ [0, if c.wide then 1 else 0, c.entries, c.clock, if c.fast then 1 else 0,
      if c.low then 1 else 0, if c.top then 1 else 0, calls]
    for _ in List.range calls do
      let n ← next c s asked odd
      let some x := n.call | continue
      let answer := call c s x
      s := answer.1
      asked := answer.2.1.findSome? fun
        | .read r => some r
        | _ => none
      let given := [n.what, n.a, n.b, n.count, n.now, (n.buffers.take most).length] ++
        (n.buffers.take most).flatMap fun b => [b.start, b.length]
      all := all ++ given.map (· % 2 ^ 64) ++ outcome c answer
    return all

/-- Any memory that is not quite nonsense, and a call. -/
def anything : Dice (List Nat) := do
  let mut m : Sparse := [(8, 1), (11, 32), (13, 128), (14, 1000), (15, 200), (64, 0x10000), (65, 1024), (66, 0x100000),
    (67, 0x100000), (18, ← if ← rarely 2 then below 47 else oneOf [15, 16, 17, 18, 43]), (19, 5), (20, 1000), (21, 100),
    (23, ← below 3), (28, ← oneOf [← half, 0]), (29, ← oneOf [0x400e00, 0x400e00, 0x100]), (30, ← below 4), (31, ← below 20),
    (32, ← below 3), (33, ← below 5), (34, ← oneOf [← below 100, 1023, 1022]), (35, ← oneOf [← below 20, 1, 2]), (36, 0),
    (37, ← below 5), (38, ← below 4), (39, ← below 5), (47, ← below 3), (55, ← below 3),
    (384, 0x100000), (385, 512), (386, 0x100200), (387, 512)]
  for _ in List.range (← below 4) do
    let at_ ← match ← below 4 with
      | 0 => pure (18 + (← below 19))
      | 1 => pure (8 + (← below 10))
      | 2 => pure (384 + (← below 4))
      | _ => below room
    let v ← match ← below 3 with
      | 0 => full
      | 1 => half
      | _ => below 20
    -- `blocksIn` counts the lent buffers one by one.
    m := m ++ [(at_, if at_ = 36 then v % 200 else v)]
  let what ← if ← rarely 20 then full else below 5
  let a ← if what = 1 then oneOf [status, response, response1, response3, clockControl, clockControl, dataPort, present, hostControl2]
    else below 1000
  let b ← if what = 1 then
      if ← rarely 2 then oneOf [0, 1, 2, 0x1aa, 0x900, 0x23, 0x8000, 0xc1ff8000, 0x400000, 0x800000, 0x80000, 0xffffffff, 2 ^ 32 + 2, 0x900 + 2 ^ (12 + (← below 20)), 0x80000900, 0xf00000,
        0x80000900] else full
    else oneOf [1, 2, 2, 2]
  let count ← oneOf [1, 2, 2, 2, 0]
  let now ← oneOf [0, 50, 100, 999, 1000, 2 ^ 64 - 1]
  let numbers := [what, a, b, count, now]
  let all := m.all
  let answer := stepped (words all) (.ofNat what) (.ofNat a) (.ofNat b) (.ofNat count) (.ofNat now)
  return 2 :: m.numbers ++ numbers ++ blocksIn (words all) :: match answer with
    | none => [0]
    | some (_, x) => 1 :: outcome (configOf (words all)) x

/-- Prints them. -/
def main : IO Unit := do
  let all : Dice (List (List Nat)) := do
    let short ← (List.range 200).mapM fun _ => life 0
    let long ← (List.range 70).mapM fun _ => life 250
    return short ++ long ++ (← (List.range 1200).mapM fun _ => anything)
  for line in (all.run 2026).1 do
    IO.println (" ".intercalate (line.map toString))
