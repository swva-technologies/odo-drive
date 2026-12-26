-- SPDX-License-Identifier: MIT
import OdoDrive.Spec.Actions
import OdoDrive.Spec.Sdhci
import OdoDrive.Spec.SdhciJudge

/-!
# The SD card driver as words

The driver's core works on 1432 words that belong to its caller and that no device can reach. This file says
what they mean, so that the theorem about the core is about every content that they can have.

| Words | Hold |
|---|---|
| 0 to 7 | the reader's, see `OdoDrive.Spec.Actions` |
| 8 to 17 | how many ranges for buffers, how rings and buffers are shared, address bits, whether addresses are long, entries, limit, clock, whether it is fast, how many writes to the board |
| 18 to 32 | the fields of `State`, in their order, without the loan |
| 33 to 36 | the loan: its kind (0 none, 1 read, 2 write, 3 flush), first block, how many, how many buffers |
| 40 to 43 | the answer: whether there is one, the kind of news, the ticket, how many bytes |
| 44 | the core's own |
| 45 | how many blocks the card has, if that was asked |
| 48 to 51 | for the judge: the two registers, the wish for a clock, and its answer |
| 64 to 95 | the range for the table, and those for buffers: start and length |
| 96 to 103 | what to write to the board: register and value, 32 bits each |
| 128 to 383 | the buffers that are lent |
| 384 to 639 | the buffers of a new request |
| from 640 on | the list of actions |
-/

namespace OdoDrive.Sdhci

/-- How many words there are. -/
abbrev room : Nat := 1432

/-- Ranges, each in two words from this place on. -/
def spans (words : Nat → UInt64) (place count : Nat) : List Span :=
  (List.range count).map fun i => ⟨(words (place + 2 * i)).toNat, (words (place + 2 * i + 1)).toNat⟩

/-- The number of a phase. -/
def Phase.number : Phase → Nat
  | .off => 0
  | .reset => 1
  | .slowClock => 2
  | .settle => 3
  | .probed => 4
  | .powered => 5
  | .powering => 6
  | .identified => 7
  | .identity => 8
  | .addressed => 9
  | .sized => 10
  | .capacity => 11
  | .drain => 12
  | .drained => 13
  | .fastClock => 14
  | .ready => 15
  | .moving => 16
  | .busy => 17
  | .checking => 18
  | .judged => 19
  | .programming => 20
  | .sent .go => 32
  | .sent .probe => 33
  | .sent .app => 34
  | .sent .power => 35
  | .sent .identify => 36
  | .sent .address => 37
  | .sent .size => 38
  | .sent .select => 39
  | .sent .appWires => 40
  | .sent .wires => 41
  | .sent .speed => 42
  | .sent .status => 43

/-- All phases. -/
def phases : List Phase :=
  [.off, .reset, .slowClock, .settle, .probed, .powered, .powering, .identified, .identity, .addressed, .sized,
    .capacity, .drain, .drained, .fastClock, .ready, .moving, .busy, .checking, .judged, .programming,
    .sent .go, .sent .probe, .sent .app, .sent .power, .sent .identify, .sent .address, .sent .size,
    .sent .select, .sent .appWires, .sent .wires, .sent .speed, .sent .status]

/-- The phase with a number. -/
def phaseOf (n : Nat) : Option Phase := phases.find? fun p => p.number == n

/-- How memory is shared. -/
def sharingOf (n : Nat) : Sharing := if n = 0 then .same else .lines n

/-- The configuration in some words. -/
def configOf (words : Nat → UInt64) : Config where
  memory :=
    { grant := ⟨⟨(words 64).toNat, (words 65).toNat⟩, spans words 66 (words 8).toNat⟩
      addressBits := (words 11).toNat
      rings := sharingOf (words 9).toNat
      buffers := sharingOf (words 10).toNat }
  wide := words 12 = 1
  entries := (words 13).toNat
  limit := (words 14).toNat
  clock := (words 15).toNat
  fast := words 16 = 1
  board := (List.range (words 17).toNat).map fun i =>
    ((words (96 + i)).toNat / 2 ^ 32, (words (96 + i)).toNat % 2 ^ 32)

/-- The loan in some words. -/
def loanOf (words : Nat → UInt64) : Option Job :=
  let buffers := spans words 128 (words 36).toNat
  match (words 33).toNat with
  | 0 => none
  | 1 => some (.read (words 34).toNat (words 35).toNat buffers)
  | 2 => some (.write (words 34).toNat (words 35).toNat buffers)
  | _ => some .flush

/-- What is known of the blocks that were written, as a number. -/
def writtenOf : Nat → Written
  | 0 => .nothing
  | 1 => .some
  | _ => .doubtful

/-- The driver's memory in some words, in this phase. -/
def stateIn (words : Nat → UInt64) (phase : Phase) : State where
  phase
  now := (words 19).toNat
  due := (words 20).toNat
  wake := (words 21).toNat
  rest := (words 22).toNat
  next := (words 23).toNat
  loan := loanOf words
  seen := (words 24).toNat % 2 ^ 32
  identity := (words 25).toNat
  number := (words 26).toNat
  address := (words 27).toNat
  csdLow := (words 28).toNat
  csdHigh := (words 29).toNat
  written := writtenOf (words 30).toNat
  fetched := (words 31).toNat
  quick := words 32 = 1

/-- The numbers in the words have room in the tables, so that they can say something at all. -/
def Shaped (words : Nat → UInt64) : Prop :=
  (words 8).toNat ≤ 15 ∧ (words 13).toNat ≤ most ∧ (words 15).toNat ≤ 800 ∧ (words 17).toNat ≤ 8 ∧
    (words 35).toNat ≤ 65535 ∧ (words 36).toNat ≤ most

instance (words : Nat → UInt64) : Decidable (Shaped words) := inferInstanceAs (Decidable (_ ∧ _))

/-- The configuration and the driver's memory in some words, if they say something. -/
def holds (words : Nat → UInt64) : Option (Config × State) :=
  if Shaped words then (phaseOf (words 18).toNat).map fun p => (configOf words, stateIn words p) else none

/-! ## Calls -/

/-- What the driver is called for. -/
inductive Call where
  /-- It is now this late, or there was an interrupt. -/
  | time (now : Nat)
  /-- This register held this value. -/
  | register (register value : Nat)
  /-- The caller wants something, and it is now this late. -/
  | ask (now : Nat) (job : Job)

/-- What the driver answers. A request comes with the time, so that its limit counts from now on. -/
def call (c : Config) (s : State) : Call → Answer
  | .time now => step c s (.time now)
  | .register r v => step c s (.register r v)
  | .ask now job => step c (if s.phase = .ready then { s with now := max now s.now } else s) (.submit job)

/-- The call in some words and three numbers. The buffers of a request are in the words. -/
def callOf (words : Nat → UInt64) (what a b count now : UInt64) : Option Call :=
  let buffers := spans words 384 count.toNat
  match what.toNat with
  | 0 => some (.time now.toNat)
  | 1 => some (.register a.toNat b.toNat)
  | 2 => some (.ask now.toNat (.read a.toNat b.toNat buffers))
  | 3 => some (.ask now.toNat (.write a.toNat b.toNat buffers))
  | 4 => some (.ask now.toNat .flush)
  | _ => none

/-- The request in a call. -/
def Call.job : Call → Job
  | .ask _ job => job
  | _ => .flush

/-- The news in some words, about this request if it is new. -/
def newsOf (words : Nat → UInt64) (job : Job) : List (News Job) :=
  let ticket := (words 42).toNat
  match (words 41).toNat with
  | 0 => []
  | 1 => [.accepted ticket job]
  | 2 => [.refused job]
  | 3 => [.finished ticket none]
  | 4 => [.finished ticket (some (words 43).toNat), .returned ticket]
  | 5 => [.finished ticket none, .returned ticket]
  | _ => [.returned ticket]

/-- What a step has to answer to some words and numbers: the configuration, which stays, the new state, the
actions and the news. `none` if the words are not a driver's, or the call is none. -/
def stepped (words : Nat → UInt64) (what a b count now : UInt64) :
    Option (Config × State × List Action × List (News Job)) :=
  match holds words, callOf words what a b count now with
  | some (c, s), some x => some (c, call c s x)
  | _, _ => none

/-- How many blocks the card has that is ready, by some words. -/
def blocksIn (words : Nat → UInt64) : Nat :=
  match phaseOf (words 18).toNat with
  | some p => capacityOf (stateIn words p)
  | none => 0

/-! ## The judge -/

/-- The number of a refusal. 0 stands for none. -/
def Refusal.number : Refusal → Nat
  | .many => 1
  | .version => 2
  | .descriptors => 3
  | .voltage => 4
  | .clock => 5
  | .reach => 6
  | .memory => 7
  | .table => 8

/-- The refusal with a number. -/
def refusalOf : Nat → Option Refusal
  | 1 => some .many
  | 2 => some .version
  | 3 => some .descriptors
  | 4 => some .voltage
  | 5 => some .clock
  | 6 => some .reach
  | 7 => some .memory
  | 8 => some .table
  | _ => none

/-- What the judge has to answer to some words: the configuration and how the driver starts, or why not. -/
def judged (words : Nat → UInt64) : Except Refusal (Config × State) :=
  let c := configOf words
  (judge ⟨c.limit, (words 50).toNat, c.board⟩ c.memory
    fun r => if r = 0x40 then (words 48).toNat else (words 49).toNat).map fun c => (c, start c)

end OdoDrive.Sdhci
