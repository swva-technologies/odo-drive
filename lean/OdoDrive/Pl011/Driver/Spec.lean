-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# The driver of a serial port

What the driver does, as one function: `step` takes a state and what the driver is told, and gives the next state, the actions and the news. The compiled
core answers the same (`Refinement`), and the promises of `OdoDrive.Promises` hold for it (`Theorems`).

**The start.** The port may still send what firmware wrote. The driver lets it end, switches it off, waits for as long as a character lasts, and only then sets it
up. If the port does not get done in time, the driver goes on all the same.

**A call** ends the interrupts for characters that came, and takes characters until the port has no more. Then it sends. If the queue for sending is empty, all
of it is free, and if the port says that the queue is down at its level, all but that. So one or two readings are enough to send up to 32 characters.
Otherwise nothing is sent. The port interrupts when there is room, and only while bytes wait.

**The driver keeps no bytes.** The caller does, and hears how many were taken.
-/

namespace OdoDrive.Pl011

/-- Nothing happened yet. -/
abbrev unborn : Nat := 0
/-- The port may go on to send what firmware left. -/
abbrev draining : Nat := 1
/-- It is off. A last character may be under way. -/
abbrev settling : Nat := 2
/-- It is set up. -/
abbrev running : Nat := 3

/-- What the driver remembers. -/
structure State where
  /-- One of the phases above. -/
  phase : Nat
  /-- What it asked for: 0 for nothing, 1 for `flags` while firmware's characters leave, 2 for `flags`, 3 for `data`, and 4 for `happened`. -/
  asking : Nat
  /-- When the phase has to end. -/
  until_ : Nat
  /-- Whether the interrupt for room is on. -/
  waits : Bool
  /-- How many characters it may still take in this call. -/
  left : Nat
  /-- The time of the call. -/
  now : Nat
  /-- When the caller has to call again. -/
  wake : Nat
  /-- What the caller offers with this call. -/
  offer : Offer

/-- A time so late that it never comes. -/
abbrev never : Nat := 2 ^ 64 - 1

/-- The most characters that a call takes. -/
abbrev most : Nat := 64

/-- The driver at the start. -/
def start (_ : Config) : State := ⟨unborn, 0, 0, false, 0, 0, 0, ⟨[], false⟩⟩

/-- What a step gives. -/
abbrev Answer : Type := State × List Action × List News

/-- What sets the port up. The queues are emptied by switching them off. They interrupt when the one for what comes is half full, and when the one for sending is down
to an eighth. -/
def setting (c : Config) : List Action :=
  [.write shape 0, .write dma 0, .write whole c.whole, .write fraction c.fraction, .write shape 0x70, .write levels 0x10, .write interrupts receiving,
    .write clear 0x7ff, .write control 0xf01]

/-- The end of a call in which there is room for so many characters. -/
def finish (c : Config) (s : State) (room : Nat) : Answer :=
  let n := min room s.offer.bytes.length
  let waits := s.offer.more || decide (n < s.offer.bytes.length)
  ({ s with asking := 0, waits, wake := if waits then min s.wake (s.now + c.refill) else s.wake },
    (s.offer.bytes.take n).map (fun b => .write data (b % 256)) ++
      (if waits = s.waits then [] else [.write interrupts (if waits then both else receiving)]),
    [.sent n])

/-- The caller calls. -/
def call (c : Config) (s : State) : Answer :=
  if s.phase = unborn then ({ s with phase := draining, asking := 1, until_ := s.now + c.drain }, [.write interrupts 0, .read flags], [])
  else if s.phase = draining then ({ s with asking := 1 }, [.read flags], [])
  else if s.phase = settling then
    if s.until_ ≤ s.now then ({ s with phase := running, asking := 0, waits := false, wake := s.now }, setting c, [])
    else ({ s with asking := 0, wake := s.until_ }, [], [])
  else ({ s with asking := 2, left := most }, [.write clear 0x7d0, .read flags], [])

/-- A register held this. -/
def value (c : Config) (s : State) (v : Nat) : Answer :=
  if s.asking = 1 then
    if ¬ bit v 3 ∨ s.until_ ≤ s.now then
      ({ s with phase := settling, asking := 0, until_ := s.now + c.settle, wake := s.now + c.settle }, [.write control 0], [])
    else ({ s with asking := 0, wake := min s.until_ (s.now + c.settle) }, [], [])
  else if s.asking = 2 then
    if ¬ bit v 4 ∧ 0 < s.left then ({ s with asking := 3, left := s.left - 1 }, [.read data], [])
    else
      let s := { s with wake := if bit v 4 then never else s.now }
      if s.offer.bytes.length = 0 then finish c s 0
      else if bit v 7 then finish c s c.depth
      else ({ s with asking := 4 }, [.read happened], [])
  else if s.asking = 3 then ({ s with asking := 2 }, [.read flags], [.heard (heard v)])
  else if s.asking = 4 then finish c s (if bit v 5 then c.depth - c.depth / 8 else 0)
  else (s, [], [])

/-- One step. -/
def step (c : Config) (s : State) : Told Offer → Answer
  | .call now offer => call c { s with now, offer }
  | .value _ v => value c s v

/-- The driver. -/
def line : Line where
  State := State
  start := start
  step := step
  ready s := s.phase = running
  wake := State.wake

/-! ## The words of the core's memory

| Word | Holds |
|---|---|
| 0 to 7 | the reader's words (`OdoDrive.Actions`) |
| 8 to 13 | the configuration: `depth`, `whole`, `fraction`, `drain`, `settle`, `refill` |
| 16 to 22 | the state: `phase`, `asking`, `until_`, `waits`, `left`, `now`, `wake` |
| 23 and 24 | the offer: whether there is more, and how many bytes it has here, 32 at most |
| 32 to 63 | the bytes |
| 64 and 65 | what the driver is told: 0 and the time for a call, 1 and the value for an answer |
| 68 | 1 if the step had an answer |
| 69 to 72 | the news: 0 for none, 1 and how many were sent, or 2, the byte, 0 to 2 for its quality, and whether others are lost |
| 80 to 88 | what the judge is given (`OdoDrive.Pl011.Judge.Spec`) |
| 96 to 199 | the actions |
-/

/-- The configuration in some words. -/
def configOf (w : Nat → UInt64) : Config :=
  ⟨(w 8).toNat, (w 9).toNat, (w 10).toNat, (w 11).toNat, (w 12).toNat, (w 13).toNat⟩

/-- The offer. -/
def offerOf (w : Nat → UInt64) : Offer := ⟨(List.range (w 24).toNat).map fun i => (w (32 + i)).toNat, decide (w 23 = 1)⟩

/-- The state. -/
def stateOf (w : Nat → UInt64) : State :=
  ⟨(w 16).toNat, (w 17).toNat, (w 18).toNat, decide (w 19 = 1), (w 20).toNat, (w 21).toNat, (w 22).toNat, offerOf w⟩

/-- What the driver is told. -/
def toldOf (w : Nat → UInt64) : Option (Told Offer) :=
  if w 64 = 0 then some (.call (w 65).toNat (offerOf w)) else if w 64 = 1 then some (.value 0 (w 65).toNat) else none

/-- The quality with this number. -/
def qualityOf (n : UInt64) : Quality := if n = 0 then .good else if n = 1 then .damaged else .break_

/-- The news. -/
def newsOf (w : Nat → UInt64) : List News :=
  if w 69 = 0 then [] else if w 69 = 1 then [.sent (w 70).toNat] else [.heard ⟨(w 70).toNat, qualityOf (w 71), decide (w 72 = 1)⟩]

/-- The numbers of a configuration and the time are such that everything has room in its words. -/
def Fits (c : Config) (s : State) (told : Told Offer) : Prop :=
  c.depth ≤ 32 ∧ c.whole < 2 ^ 16 ∧ c.fraction < 64 ∧ c.drain < 2 ^ 62 ∧ c.settle < 2 ^ 62 ∧ c.refill < 2 ^ 62 ∧ s.now < 2 ^ 63 ∧ s.offer.bytes.length ≤ 32 ∧
    match told with
    | .call now _ => now < 2 ^ 63
    | .value _ _ => True

instance (c : Config) (s : State) (told : Told Offer) : Decidable (Fits c s told) := by
  unfold Fits; cases told <;> infer_instance

/-- What the core has to answer, on any words at all: `none` if they are no driver's. -/
def stepped (w : Nat → UInt64) : Option Answer :=
  match toldOf w with
  | some told => if Fits (configOf w) (stateOf w) told then some (step (configOf w) (stateOf w) told) else none
  | none => none

end OdoDrive.Pl011
