-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# The driver of the random number generator RNG200

What the driver does, as one function, as in `OdoDrive.Pl011.Driver.Spec`.

**A call** asks the chip how it is, takes some words, and asks again how it is. Only then are the words given out. So a test that fails while the driver reads spoils
them all.

**One word is always held back,** until the next one has come and is another. That is the repetition test of NIST SP 800-90B for words that have all of their 32
bits of entropy: two equal ones in a row happen by chance once in four billion. The chip has tests of its own, and a chip that is stuck does not run them.

**A chip that fails is started anew,** at once the first time, and then once a second at most. It never gives a bad word, and it never gives up.
-/

namespace OdoDrive.Rng200

/-- Nothing happened yet. -/
abbrev unborn : Nat := 0
/-- The chip is on. -/
abbrev up : Nat := 1
/-- It failed, and is to be started anew later. -/
abbrev down : Nat := 2

/-- What the driver remembers. -/
structure State where
  /-- One of the phases above. -/
  phase : Nat
  /-- What it asked for: 0 for nothing, 1 to 3 for `control`, `queueReset` and `sourceReset` before the first start, 4 for `status`, 5 for `made`, 6 for `count`, 7 for
  `data`, and 8 for `status` again. -/
  asking : Nat
  /-- What `control` has beside the bits that say what runs. -/
  speed : Nat
  /-- What `queueReset` has beside its bit. -/
  queue : Nat
  /-- What `sourceReset` has beside its bit. -/
  source : Nat
  /-- Whether the source is past its begin. -/
  warm : Bool
  /-- How many words are still to be thrown away. -/
  skip : Nat
  /-- The word that is held back. -/
  held : Option Nat
  /-- When the chip last gave something, or was switched on. -/
  since : Nat
  /-- When it may be started anew. -/
  again : Nat
  /-- The time of the call. -/
  now : Nat
  /-- For how many words the caller has room. -/
  room : Nat
  /-- How many words are still to be read in this call. -/
  left : Nat
  /-- Whether the chip has more words than are read. -/
  more : Bool
  /-- The words that are given out at the end of this call if all is well. -/
  got : List Nat
  /-- When the caller has to call again if it wants more. -/
  wake : Nat

/-- How long the chip takes to fill its queue, about, in microseconds. -/
abbrev filling : Nat := 500

/-- The most words that a call gives. -/
abbrev most : Nat := 16

/-- The driver at the start. -/
def start : State := ⟨unborn, 0, 0, 0, 0, false, 0, none, 0, 0, 0, 0, 0, false, [], 0⟩

/-- What a step gives. -/
abbrev Answer : Type := State × List Action × List News

/-- What starts the chip anew, in the order that Linux has. A reset may forget everything else, so how many bits to waste comes after it, and before the chip
runs. -/
def starting (s : State) : List Action :=
  [.write control s.speed, .write interrupts 0, .write status 0xffffffff, .write sourceReset (s.source + 1), .write queueReset (s.queue + 1),
    .write queueReset s.queue, .write sourceReset s.source, .write wasted 0x40000, .write control (s.speed + 1)]

/-- The chip is started anew. -/
def restart (s : State) (again : Nat) (news : List News) : Answer :=
  ({ s with phase := up, asking := 0, warm := false, skip := skipped, held := none, since := s.now, again, got := [], wake := s.now + filling }, starting s, news)

/-- The chip failed. Everything that it gave last is thrown away. -/
def fail (s : State) : Answer :=
  if s.again ≤ s.now then restart s (s.now + patience) [.failed]
  else ({ s with phase := down, asking := 0, held := none, got := [], wake := min s.again (s.now + patience) }, [], [.failed])

/-- There is nothing to do now. -/
def rest (s : State) : Answer := ({ s with asking := 0, wake := s.now + filling }, [], [])

/-- The caller calls. -/
def call (s : State) : Answer :=
  if s.phase = unborn then ({ s with asking := 1 }, [.read control], [])
  else if s.phase = down then
    if s.again ≤ s.now then restart s (s.now + patience) []
    else ({ s with asking := 0, wake := min s.again (s.now + patience) }, [], [])
  else ({ s with asking := 4 }, [.read status], [])

/-- Bits `low` to 31 of a value, where they are. -/
def above (low v : Nat) : Nat := bits v low (32 - low) * 2 ^ low

/-- Holds this word back. The one that was held back before is given out, or thrown away. -/
def keep (s : State) (v : Nat) : State :=
  let s := match s.held with
    | none => s
    | some w => if s.skip = 0 then { s with got := s.got ++ [w] } else { s with skip := s.skip - 1 }
  { s with held := some v }

/-- So many words are there. Some of them are read. -/
def fetch (s : State) (there : Nat) : Answer :=
  if there = 0 then if s.since + patience ≤ s.now then fail s else rest s
  else if s.room = 0 then rest s
  else
    let n := min (min there most) s.room
    ({ s with asking := 7, left := n - 1, more := decide (n < there), got := [] }, [.read data], [])

/-- A word came. -/
def take (s : State) (v : Nat) : Answer :=
  if s.held = some v then fail s
  else
    let s := keep s v
    if s.left = 0 then ({ s with asking := 8, since := s.now }, [.read status], []) else ({ s with left := s.left - 1 }, [.read data], [])

/-- A register held this. -/
def value (s : State) (v : Nat) : Answer :=
  if s.asking = 1 then ({ s with asking := 2, speed := above 13 v }, [.read queueReset], [])
  else if s.asking = 2 then ({ s with asking := 3, queue := above 1 v }, [.read sourceReset], [])
  else if s.asking = 3 then restart { s with source := above 1 v } 0 []
  else if s.asking = 4 then
    if Bad v then fail s
    else if s.warm then ({ s with asking := 6 }, [.read count], []) else ({ s with asking := 5 }, [.read made], [])
  else if s.asking = 5 then
    if 16 < v then ({ s with asking := 6, warm := true }, [.read count], [])
    else if s.since + patience ≤ s.now then fail s else rest s
  else if s.asking = 6 then fetch s (bits v 0 8)
  else if s.asking = 7 then take s v
  else if s.asking = 8 then
    if Bad v then fail s
    else ({ s with asking := 0, got := [], wake := if s.more then s.now else s.now + filling }, [], [.given s.got])
  else (s, [], [])

/-- One step. -/
def step (s : State) : Told Nat → Answer
  | .call now room => call { s with now, room }
  | .value _ v => value s v

/-- The driver. -/
def source : Source where
  State := State
  start := start
  step := step
  wake := State.wake

/-! ## The words of the core's memory

| Word | Holds |
|---|---|
| 0 to 7 | the reader's words (`OdoDrive.Actions`) |
| 8 to 22 | the state: `phase`, `asking`, `speed`, `queue`, `source`, `warm`, `skip`, whether a word is held, that word, `since`, `again`, `now`, `left`, `more`, `wake` |
| 23 and 24 | `room`, and how many words `got` has |
| 28 and 29 | what the driver is told: 0 and the time for a call, 1 and the value for an answer. The room is in word 23 |
| 30 | 1 if the step had an answer |
| 31 | the news: 0 for none, 1 if words are given, 2 if the chip failed |
| 32 to 47 | `got` |
| 48 and 49 | how many words are given. They are those from word 32 on |
| 56 to 82 | the actions |
-/

/-- So many words from word 32 on. -/
def wordsOf (w : Nat → UInt64) (n : Nat) : List Nat := (List.range n).map fun i => (w (32 + i)).toNat

/-- The state in some words. -/
def stateOf (w : Nat → UInt64) : State :=
  ⟨(w 8).toNat, (w 9).toNat, (w 10).toNat, (w 11).toNat, (w 12).toNat, decide (w 13 = 1), (w 14).toNat,
    if w 15 = 1 then some (w 16).toNat else none, (w 17).toNat, (w 18).toNat, (w 19).toNat, (w 23).toNat, (w 20).toNat, decide (w 21 = 1),
    wordsOf w (w 24).toNat, (w 22).toNat⟩

/-- What the driver is told. -/
def toldOf (w : Nat → UInt64) : Option (Told Nat) :=
  if w 28 = 0 then some (.call (w 29).toNat (w 23).toNat) else if w 28 = 1 then some (.value 0 (w 29).toNat) else none

/-- The news. -/
def newsOf (w : Nat → UInt64) : List News :=
  if w 31 = 0 then [] else if w 31 = 1 then [.given (wordsOf w (w 48).toNat)] else [.failed]

/-- The numbers are such that everything has room in its words. -/
def Fits (s : State) (told : Told Nat) : Prop :=
  s.speed < 2 ^ 32 - 1 ∧ s.queue < 2 ^ 32 - 1 ∧ s.source < 2 ^ 32 - 1 ∧ s.now < 2 ^ 63 ∧ s.since < 2 ^ 63 ∧ s.got.length ≤ 16 ∧
    (s.asking = 7 → s.got.length + s.left < 16) ∧
    match told with
    | .call now _ => now < 2 ^ 63
    | .value _ _ => True

instance (s : State) (told : Told Nat) : Decidable (Fits s told) := by
  unfold Fits; cases told <;> infer_instance

/-- What the core has to answer, on any words at all: `none` if they are no driver's. -/
def stepped (w : Nat → UInt64) : Option Answer :=
  match toldOf w with
  | some told => if Fits (stateOf w) told then some (step (stateOf w) told) else none
  | none => none

end OdoDrive.Rng200
