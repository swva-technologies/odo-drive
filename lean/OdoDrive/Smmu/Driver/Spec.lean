-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Spec

/-!
# The driver of an SMMU

What the driver does, as one function: `step` takes a state and what the driver is told, and gives the next
state, the actions and the news. The compiled core answers the same (`Refinement`), and the promises of
`OdoDrive.Promises` hold for it (`Theorems`).

**The memory for rings** begins with the table of streams. Each device has a first table of its own, and eight pages for four tables of level 2 and
four of level 3. The last page has the orders.

**A device's tables are a function of its two ranges.** An address leads to itself, or nowhere. A descriptor is a block or a page if all that it is for lies in
one range. It leads to a smaller table if an end of a range lies there, and there are four ends. So four tables of each kind are always enough, whatever the
ranges are, and large ranges use large blocks.

**The orders are written once.** They are those of a flush, and every flush is the same four. So nothing that the SMMU may be reading is ever
written, but for the word that says whether an entry is valid.

**An entry becomes valid in two steps.** The SMMU may read its words at different times. So the driver writes all of it while it is not valid, has
the SMMU forget what it read, and only then sets the bit.

**One thing at a time.** Memory is lent, or a device cut off, while nothing else goes on. If the SMMU does not answer in time, all requests fail, and it is told
to stop. Requests of devices that it took in before may still be on their way then. So the driver has it carry out orders again, but translate nothing, and flushes it.
Only after that does the memory come back. Then the SMMU stops once more, and the driver starts it anew. If it does not get so far, the driver tries again, and the memory
stays lent.
-/

namespace OdoDrive.Smmu

/-! ## Places -/

/-- The first address that devices can be given. -/
def Config.data (c : Config) : Span := match c.memory.grant.buffers with
  | b :: _ => b
  | [] => ⟨0, 0⟩

/-- The table of streams. -/
def Config.table (c : Config) : Nat := c.memory.grant.rings.start
/-- The entry of a stream. -/
def Config.entry (c : Config) (stream : Nat) : Nat := c.table + 64 * stream
/-- The first table of a device. -/
def Config.root (c : Config) (key : Nat) : Nat := c.table + 64 * 2 ^ c.depth + 4096 * (c.roots * key)
/-- Its other tables. -/
def Config.below (c : Config) (key : Nat) : Nat := c.table + 64 * 2 ^ c.depth + 4096 * (c.roots * c.devices) + 4096 * (8 * key)
/-- The orders. -/
def Config.orders (c : Config) : Nat := c.below c.devices

/-- The low half of a number. -/
def low (a : Nat) : Nat := a % 2 ^ 32
/-- The high half. -/
def high (a : Nat) : Nat := a / 2 ^ 32

/-! ## The state -/

/-- A place for a device. -/
structure Slot where
  /-- One more than the ticket of the request that has it. -/
  mark : Nat
  /-- The device's stream. -/
  stream : Nat
  /-- 0 while the SMMU knows nothing of it, 1 while that changes, 2 when the device has its memory. -/
  link : Nat
  /-- Where its rings are. -/
  start : Nat
  /-- How long they are. -/
  length : Nat
  /-- Where its buffers are. -/
  data : Nat
  /-- How long they are. -/
  size : Nat
  deriving DecidableEq

/-- None. -/
def Slot.empty : Slot := ⟨0, 0, 0, 0, 0, 0, 0⟩

/-- The driver fills the table of streams and the queue of orders. -/
abbrev filling : Nat := 0
/-- The SMMU was told to take orders. -/
abbrev starting : Nat := 1
/-- It forgets what it knew. -/
abbrev clearing : Nat := 2
/-- It was told to translate. -/
abbrev enabling : Nat := 3
/-- Requests can be made. -/
abbrev running : Nat := 4
/-- The driver writes the tables of a device. -/
abbrev drawing : Nat := 5
/-- The entry is written, but is not valid. The SMMU forgets what it read before. -/
abbrev settling : Nat := 6
/-- The entry is valid. -/
abbrev opening : Nat := 7
/-- The entry is not valid any more. -/
abbrev cutting : Nat := 8
/-- The SMMU was told to stop. The driver waits until it has. -/
abbrev halting : Nat := 9
/-- It has stopped, and was told to take orders again, but not to translate. -/
abbrev resuming : Nat := 10
/-- It forgets everything, and ends what is still on its way. -/
abbrev emptying : Nat := 11
/-- All memory is back. The SMMU was told to stop, so that everything can begin anew. -/
abbrev resting : Nat := 12

/-- What the driver remembers. -/
structure State where
  /-- One of the phases above. -/
  phase : Nat
  /-- How far the phase is. -/
  step : Nat
  /-- The latest time it was told. -/
  now : Nat
  /-- When it has something to do again. -/
  rest : Nat
  /-- When what the phase waits for has to be over. -/
  due : Nat
  /-- How far orders were given: 0 or 4. -/
  bell : Nat
  /-- The place of the device that the phase is about. -/
  key : Nat
  /-- How many tickets were given out. -/
  serial : Nat
  /-- How many had been given out when all memory was free. -/
  since : Nat
  /-- The places. The one after the last device's is for the request to cut a device off. -/
  slots : Nat → Slot

/-- The driver at the start. -/
def start (_ : Config) : State where
  phase := filling
  step := 0
  now := 0
  rest := 0
  due := 0
  bell := 0
  key := 0
  serial := 0
  since := 0
  slots := fun _ => .empty

/-- What a call gives. -/
abbrev Answer : Type := State × List Action × List (News Job)

/-- Something else at this place. -/
def State.put (s : State) (key : Nat) (x : Slot) : State :=
  { s with slots := fun k => if k = key then x else s.slots k }

/-- The device at this place has got to another step of what `Slot.link` counts. -/
def State.relink (s : State) (key link : Nat) : State := s.put key { s.slots key with link }

/-- Whether a request has this place, or had it when the SMMU was told to stop. -/
def State.Taken (s : State) (key : Nat) : Prop := s.since < (s.slots key).mark

instance (s : State) (key : Nat) : Decidable (s.Taken key) := inferInstanceAs (Decidable (_ < _))

/-- A time so late that it never comes. -/
abbrev never : Nat := 2 ^ 64 - 1

/-- So long after a time, but not after `never`. -/
def later (time wait : Nat) : Nat := min (time + wait) never

/-- When the caller has to call again. -/
def wake (s : State) : Nat := if s.phase = running then never else min s.rest s.due

/-! ## The tables of a device -/

/-- One end of a range: the first and the last byte of the rings, and of the buffers. -/
def Slot.edge (x : Slot) (n : Nat) : Nat :=
  if n = 0 then x.start else if n = 1 then x.start + x.length - 1 else if n = 2 then x.data else x.data + x.size - 1

/-- All of `n` bytes from `p` on lie in one of the ranges. -/
def Slot.Covers (x : Slot) (p n : Nat) : Prop :=
  x.start ≤ p ∧ p + n ≤ x.start + x.length ∨ x.data ≤ p ∧ p + n ≤ x.data + x.size

instance (x : Slot) (p n : Nat) : Decidable (x.Covers p n) := inferInstanceAs (Decidable (_ ∨ _))

/-- The first end that lies in the `n` bytes from `p` on, or 4. `p` is a multiple of `n`. -/
def Slot.hit (x : Slot) (p n : Nat) : Nat :=
  if x.edge 0 / n = p / n then 0 else if x.edge 1 / n = p / n then 1 else if x.edge 2 / n = p / n then 2
  else if x.edge 3 / n = p / n then 3 else 4

/-- The descriptor of a device's table of this level for what begins at `p`. A page has bit 1 and a block has not. The other bits
allow reading and writing, and say that this is normal memory, which the caches may hold. -/
def Config.descriptor (c : Config) (key : Nat) (x : Slot) (level p : Nat) : Nat :=
  if x.Covers p (span level) then p + (if level = 3 then 0x7ff else 0x7fd)
  else if level < 3 ∧ x.hit p (span level) < 4 then c.below key + 4096 * (4 * (level - 1) + x.hit p (span level)) + 3
  else 0

/-- Eight descriptors, as they are written at once. -/
def Config.eight (c : Config) (key : Nat) (x : Slot) (level p : Nat) : List Nat :=
  let a := c.descriptor key x level p
  let b := c.descriptor key x level (p + span level)
  let d := c.descriptor key x level (p + 2 * span level)
  let e := c.descriptor key x level (p + 3 * span level)
  let f := c.descriptor key x level (p + 4 * span level)
  let g := c.descriptor key x level (p + 5 * span level)
  let h := c.descriptor key x level (p + 6 * span level)
  let i := c.descriptor key x level (p + 7 * span level)
  [low a, high a, low b, high b, low d, high d, low e, high e, low f, high f, low g, high g, low h, high h, low i, high i]

/-- Where the table with this number begins to translate: four of level 2, each around one end, and four of level 3. -/
def Slot.first (x : Slot) (n : Nat) : Nat := if n < 4 then x.edge n / 2 ^ 30 * 2 ^ 30 else x.edge (n - 4) / 2 ^ 21 * 2 ^ 21

/-- The level of the table with this number. -/
def levelOf (n : Nat) : Nat := if n < 4 then 2 else 3

/-- How many pieces the tables of a device are written in. -/
def Config.pieces (c : Config) : Nat := 64 * c.roots + 512

/-- One piece of a device's tables. The first table comes first. -/
def Config.piece (c : Config) (key : Nat) (x : Slot) (n : Nat) : Action :=
  if n < 64 * c.roots then .store (c.root key + 64 * n) (c.eight key x 1 (2 ^ 33 * n)) 0
  else
    let m := n - 64 * c.roots
    .store (c.below key + 64 * m) (c.eight key x (levelOf (m / 64)) (x.first (m / 64) + 8 * span (levelOf (m / 64)) * (m % 64))) 0

/-- How an entry says how many bits addresses have, up to 48. -/
def _root_.DmaIsolation.Arm.SmmuV3.Chip.code (chip : Chip) : Nat :=
  if chip.reach = 32 then 0 else if chip.reach = 36 then 1 else if chip.reach = 40 then 2 else if chip.reach = 42 then 3
  else if chip.reach = 44 then 4 else 5

/-- Word 5 of an entry: how many bits a device's addresses have, that the first table is one of level 1, how the tables are read, how many bits
the addresses have to which they lead, and that the tables are those for 64 bits. -/
def Config.kind (c : Config) : Nat :=
  (64 - c.memory.addressBits) + 0x40 + (if c.cached then 0x3500 else 0) + 2 ^ 16 * c.chip.code + 2 ^ 19

/-- The entry of a device. Bit 0 of `first` says whether it is valid. Its addresses are kept under a name that no other device has. -/
def Config.words (c : Config) (key first : Nat) : List Nat :=
  [first, 0, 0, 0, key + 1, c.kind, low (c.root key), high (c.root key), 0, 0, 0, 0, 0, 0, 0, 0]

/-- The first word of an entry for stage 2 alone. -/
abbrev valid : Nat := 0xd
/-- The same, but not valid. -/
abbrev void : Nat := 0xc

/-! ## Small steps -/

/-- Nothing to do. -/
def quiet (s : State) : Answer := (s, [], [])

/-- The places of the requests with a higher mark than this. -/
def Config.keys (c : Config) (s : State) (since : Nat) : List Nat :=
  (List.range (c.devices + 1)).filter fun key => since < (s.slots key).mark

/-- Their tickets. -/
def tickets (c : Config) (s : State) (since : Nat) : List Nat := (c.keys s since).map fun key => (s.slots key).mark - 1

/-- The SMMU has to stop, and the driver looks whether it has. An SMMU may pass over a change while it is busy with the one before, so it is told each time. -/
def stop (s : State) (phase : Nat) (news : List (News Job)) : Answer :=
  ({ s with phase, rest := later s.now 1000, due := never }, [.write control 0, .read controlDone], news)

/-- Every request ends. The memory stays lent until nothing can be on its way there. -/
def fail (c : Config) (s : State) : Answer := stop s halting ((tickets c s s.since).map fun k => .finished k none)

/-- What the driver writes to the register that says what runs, before anything is translated: the queue, and the check of addresses that devices say they
have translated. -/
def Config.queue (c : Config) : Nat := if c.chip.ats then 0x18 else 8

/-- After these stores, the SMMU has to forget what it read. -/
def flushed (c : Config) (s : State) (phase : Nat) (stores : List Action) (news : List (News Job)) : Answer :=
  ({ s with phase, bell := 4 - s.bell, rest := later s.now 10, due := later s.now c.limit },
    stores ++ [.write ordersEnd (4 - s.bell)], news)

/-- Sixteen words of nothing. -/
def zeros : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The registers before the SMMU takes orders, and the word that lets it. -/
def begin_ (c : Config) (s : State) : Answer :=
  ({ s with phase := starting, bell := 0, rest := later s.now 10, due := later s.now c.limit },
    [.write attributes (if c.cached then 0xd75 else 0), .write options 4, .write streamsLow (low c.table), .write streamsHigh (high c.table),
      .write streamsSize c.depth, .write ordersLow (low c.orders + 2), .write ordersHigh (high c.orders), .write ordersEnd 0, .write ordersDone 0,
      .write control c.queue], [])

/-- The SMMU has stopped. Its queue begins anew, and it takes orders, but translates nothing. It still knows where everything is. -/
def resume (c : Config) (s : State) : Answer :=
  ({ s with phase := resuming, bell := 0, rest := later s.now 10, due := later s.now c.limit },
    [.write ordersEnd 0, .write ordersDone 0, .write control c.queue], [])

/-! ## Requests -/

/-- So many requests may be made. At a million each second they last for a thousand years, and every ticket has
room in 64 bits. -/
abbrev many : Nat := 2 ^ 55

/-- Two ranges share something. No sum is made, so none can overflow. -/
def Meets (a la b lb : Nat) : Prop := if a ≤ b then b - a < la else a - b < lb

instance (a la b lb : Nat) : Decidable (Meets a la b lb) := by unfold Meets; infer_instance

/-- A range that can be lent: whole pages, at least one, that lie in the memory for devices. -/
def Config.Lendable (c : Config) (b : Span) : Prop :=
  b.start % 4096 = 0 ∧ b.length % 4096 = 0 ∧ 1 ≤ b.length ∧ c.data.start ≤ b.start ∧ b.length ≤ c.data.length ∧
    b.start - c.data.start ≤ c.data.length - b.length

instance (c : Config) (b : Span) : Decidable (c.Lendable b) := by unfold Config.Lendable; infer_instance

/-- A device has a part of one of these ranges, or it has this stream. -/
def Slot.Clashes (x : Slot) (stream : Nat) (rings data : Span) : Prop :=
  x.stream = stream ∨ Meets x.start x.length rings.start rings.length ∨ Meets x.data x.size rings.start rings.length ∨
    Meets x.start x.length data.start data.length ∨ Meets x.data x.size data.start data.length

instance (x : Slot) (stream : Nat) (rings data : Span) : Decidable (x.Clashes stream rings data) := by unfold Slot.Clashes; infer_instance

/-- The first free one of the first `n` places, or else `found`. -/
def State.free (s : State) : (n found : Nat) → Nat
  | 0, found => found
  | n + 1, found => s.free n (if s.Taken n then found else n)

/-- The place of the device with this stream among the first `n`, or else `found`. -/
def State.find (s : State) (stream : Nat) : (n found : Nat) → Nat
  | 0, found => found
  | n + 1, found => s.find stream n (if s.Taken n ∧ (s.slots n).stream = stream then n else found)

/-- The caller wants to lend memory to a device. -/
def lend (c : Config) (s : State) (stream : Nat) (rings data : Span) : Answer :=
  let key := s.free c.devices c.devices
  if s.phase = running ∧ s.serial < many ∧ stream < 2 ^ c.depth ∧ c.Lendable rings ∧ c.Lendable data ∧
      ¬ Meets rings.start rings.length data.start data.length ∧ key < c.devices ∧
      ∀ k, k < c.devices → s.Taken k → ¬ (s.slots k).Clashes stream rings data then
    ({ s.put key ⟨s.serial + 1, stream, 0, rings.start, rings.length, data.start, data.length⟩ with
        phase := drawing, step := 0, rest := s.now, due := never, key, serial := s.serial + 1 }, [],
      [.accepted s.serial (.lend stream rings data)])
  else (s, [], [.refused (.lend stream rings data)])

/-- The caller wants a device cut off. -/
def cut (c : Config) (s : State) (stream : Nat) : Answer :=
  let key := s.find stream c.devices c.devices
  if s.phase = running ∧ s.serial < many ∧ stream < 2 ^ c.depth ∧ key < c.devices ∧ (s.slots key).link = 2 then
    flushed c { ({ s.put c.devices { Slot.empty with mark := s.serial + 1, stream } with serial := s.serial + 1 }).relink key 1 with key } cutting
      [.store (c.entry stream) [void] 0] [.accepted s.serial (.cut stream)]
  else (s, [], [.refused (.cut stream)])

/-- The caller wants something. -/
def submit (c : Config) (s : State) : Job → Answer
  | .lend stream rings data => lend c s stream rings data
  | .cut stream => cut c s stream

/-! ## What the SMMU says -/

/-- The SMMU has carried out a flush. -/
def forgot (c : Config) (s : State) : Answer :=
  let x := s.slots s.key
  if s.phase = clearing then
    ({ s with phase := enabling, rest := later s.now 10, due := later s.now c.limit }, [.write control (c.queue + 1)], [])
  else if s.phase = settling then
    flushed c (s.relink s.key 1) opening [.store (c.entry x.stream) [valid] 0] []
  else if s.phase = opening then ({ s.relink s.key 2 with phase := running, rest := never, due := never }, [], [])
  else if s.phase = cutting then
    let y := s.slots c.devices
    ({ (s.put s.key { x with mark := 0 }).put c.devices { y with mark := 0 } with phase := running, rest := never, due := never }, [],
      [.finished (x.mark - 1) (some 0), .returned (x.mark - 1), .finished (y.mark - 1) (some 0), .returned (y.mark - 1)])
  else if s.phase = emptying then
    ({ s with phase := resting, rest := later s.now 10, due := never, since := s.serial }, [.write control 0], (tickets c s s.since).map .returned)
  else quiet s

/-- A register was read. Two are ever asked for: how far orders were carried out, and what runs. -/
def heard (c : Config) (s : State) (register v : Nat) : Answer :=
  if register = ordersDone then
    if v = s.bell then forgot c s else quiet s
  else if register = controlDone then
    if s.phase = starting then if bits v 0 5 = c.queue then flushed c s clearing [] [] else quiet s
    else if s.phase = enabling then
      if bits v 0 5 = c.queue + 1 then ({ s with phase := running, rest := never, due := never }, [], []) else quiet s
    else if s.phase = halting then if bits v 0 5 = 0 then resume c s else quiet s
    else if s.phase = resuming then if bits v 0 5 = c.queue then flushed c s emptying [] [] else quiet s
    else if s.phase = resting then if bits v 0 5 = 0 then ({ s with phase := filling, step := 0, rest := s.now }, [], []) else quiet s
    else quiet s
  else quiet s

/-! ## Time -/

/-- The phases in which a change of what runs has to take effect. Until then it is not changed again, however long that takes: the SMMU could settle for
any of the values. No memory of a device is in use then that could come back sooner in another way. -/
def Changing (phase : Nat) : Prop := phase = starting ∨ phase = enabling ∨ phase = halting ∨ phase = resuming ∨ phase = resting

instance (phase : Nat) : Decidable (Changing phase) := by unfold Changing; infer_instance

/-- What there is to do at this time. -/
def passed (c : Config) (s : State) : Answer :=
  if s.phase = running then quiet s
  else if s.phase = filling then
    if s.step < 2 ^ c.depth then ({ s with step := s.step + 1, rest := s.now, due := never }, [.store (c.entry s.step) zeros 0], [])
    else if s.step = 2 ^ c.depth then ({ s with step := s.step + 1, rest := s.now, due := never }, [.store c.orders flush 0], [])
    else begin_ c s
  else if s.phase = drawing then
    let x := s.slots s.key
    if s.step < c.pieces then ({ s with step := s.step + 1, rest := s.now, due := never }, [c.piece s.key x s.step], [])
    else flushed c s settling [.store (c.entry x.stream) (c.words s.key void) 0] []
  else if Changing s.phase then
    if s.due ≤ s.now ∨ s.due = never then ({ s with rest := later s.now 1000, due := never }, [.read controlDone], [])
    else ({ s with rest := later s.now 10 }, [.read controlDone], [])
  else if s.due ≤ s.now then if s.phase < halting then fail c s else stop s halting []
  else ({ s with rest := later s.now 10 }, [.read ordersDone], [])

/-- It is now this late. -/
def tick (c : Config) (s : State) (now : Nat) : Answer := passed c { s with now := max now s.now }

/-- One call. The driver never reads what it wrote to memory. -/
def step (c : Config) (s : State) (i : Input Job) : Answer :=
  match i with
  | .submit q => submit c s q
  | .register r v => heard c s r v
  | .words _ _ _ => quiet s
  | .time now => tick c s now

/-- Whether the device with this stream has its memory. -/
def opened (c : Config) (s : State) (stream : Nat) : Bool :=
  let key := s.find stream c.devices c.devices
  decide (s.phase < halting ∧ key < c.devices ∧ (s.slots key).link = 2)

/-- The driver. -/
abbrev guard : Guard where
  State := State
  start := start
  step := step
  opened := opened
  wake := wake

/-! ## The driver as words

The core works on 264 words that belong to its caller and that no device can reach. This part says what they mean, so
that the theorem about the core is about every content that they can have.

| Words | Hold |
|---|---|
| 0 to 7 | the reader's, see `OdoDrive.Actions` |
| 8 to 21 | what is known of the SMMU and its memory: `configOf` |
| 30 to 38 | the fields of `State`, in their order, without the places |
| 56 | the answer: 1 if there is one |
| 57 to 59 | the news: its kind, and two numbers |
| 60 | whether a device has its memory, when that was asked: `openedIn` |
| 64 to 69 | the call: what it is, and its numbers |
| 96 to 127 | the list of actions |
| from 128 on | the places of the devices, and one more, eight words each |
-/

/-- How many words there are. -/
abbrev room : Nat := 264

/-- The configuration in some words. -/
def configOf (words : Nat → UInt64) : Config where
  memory :=
    { grant := ⟨⟨(words 8).toNat, (words 9).toNat⟩, [⟨(words 20).toNat, (words 21).toNat⟩]⟩
      addressBits := (words 12).toNat
      rings := sharingOf (words 10).toNat
      buffers := sharingOf (words 11).toNat }
  chip := ⟨(words 13).toNat, decide ((words 14).toNat = 1), (words 15).toNat, 2, false⟩
  depth := (words 15).toNat
  devices := (words 16).toNat
  cached := decide ((words 17).toNat = 1)
  limit := (words 18).toNat

/-- The place with this number in some words. -/
def slotOf (words : Nat → UInt64) (key : Nat) : Slot where
  mark := (words (128 + 8 * key)).toNat
  stream := (words (129 + 8 * key)).toNat
  link := (words (130 + 8 * key)).toNat
  start := (words (131 + 8 * key)).toNat
  length := (words (132 + 8 * key)).toNat
  data := (words (133 + 8 * key)).toNat
  size := (words (134 + 8 * key)).toNat

/-- The driver's memory in some words. -/
def stateOf (words : Nat → UInt64) : State where
  phase := (words 30).toNat
  step := (words 31).toNat
  now := (words 32).toNat
  rest := (words 33).toNat
  due := (words 34).toNat
  bell := (words 35).toNat
  key := (words 36).toNat
  serial := (words 37).toNat
  since := (words 38).toNat
  slots key := if key < 17 then slotOf words key else .empty

/-- The numbers of a configuration fit together. -/
def Config.Shaped (c : Config) : Prop :=
  (c.table ≤ 2 ^ 43 ∧ c.table % 4096 = 0) ∧ (32 ≤ c.memory.addressBits ∧ c.memory.addressBits ≤ 43) ∧ (6 ≤ c.depth ∧ c.depth ≤ 20) ∧
    (1 ≤ c.devices ∧ c.devices ≤ 16) ∧ c.data.start ≤ 2 ^ 43 ∧ c.data.length ≤ 2 ^ 43

/-- So do those of the driver's memory. Of the places, only the one counts that the phase is about. -/
def State.Shaped (s : State) : Prop :=
  s.step ≤ 2 ^ 20 + 1 ∧ s.bell ≤ 4 ∧ s.key ≤ 16 ∧ s.serial ≤ many ∧ (s.slots s.key).stream < 2 ^ 20 ∧
    (s.phase = drawing → (s.slots s.key).start ≤ 2 ^ 44 ∧ (1 ≤ (s.slots s.key).length ∧ (s.slots s.key).length ≤ 2 ^ 44) ∧
      (s.slots s.key).data ≤ 2 ^ 44 ∧ 1 ≤ (s.slots s.key).size ∧ (s.slots s.key).size ≤ 2 ^ 44)

/-- The numbers in the words fit together, so that they can say something at all. -/
def Shaped (words : Nat → UInt64) : Prop := (configOf words).Shaped ∧ (stateOf words).Shaped

instance (words : Nat → UInt64) : Decidable (Shaped words) := by unfold Shaped Config.Shaped State.Shaped; infer_instance

/-- The call in some words. The driver never asks what memory holds, so no call says that. -/
def callOf (words : Nat → UInt64) : Option (Input Job) :=
  let n := fun i => (words i).toNat
  match n 64 with
  | 0 => some (.time (n 65))
  | 1 => some (.register (n 65) (n 66))
  | 2 => some (.submit (.lend (n 65) ⟨n 66, n 67⟩ ⟨n 68, n 69⟩))
  | 3 => some (.submit (.cut (n 65)))
  | _ => none

/-- The news in some words. The request that it may be about is the one in the call. Kinds 3 and 4 are about all requests
with a higher mark than the first number. Kind 5 is about the request that lent memory to a device and the one that cut it off, by their marks. -/
def newsOf (words : Nat → UInt64) (q : Job) : List (News Job) :=
  let a := (words 58).toNat
  let b := (words 59).toNat
  match (words 57).toNat with
  | 0 => []
  | 1 => [.accepted a q]
  | 2 => [.refused q]
  | 3 => (tickets (configOf words) (stateOf words) a).map fun k => .finished k none
  | 4 => (tickets (configOf words) (stateOf words) a).map .returned
  | _ => [.finished (a - 1) (some 0), .returned (a - 1), .finished (b - 1) (some 0), .returned (b - 1)]

/-- The request in a call. -/
def asked : Input Job → Job
  | .submit q => q
  | _ => .cut 0

/-- What a call has to answer to some words: the configuration, which stays, the new state, the actions and the news.
`none` if the words are not a driver's, or the call is none. -/
def stepped (words : Nat → UInt64) : Option (Config × Answer) :=
  match callOf words with
  | some i => if Shaped words then some (configOf words, step (configOf words) (stateOf words) i) else none
  | none => none

/-- Whether the device with the stream in word 65 has its memory. -/
def openedIn (words : Nat → UInt64) : Bool :=
  decide ((configOf words).devices ≤ 16) && opened (configOf words) (stateOf words) (words 65).toNat

export DmaIsolation.Arm.SmmuV3 (Chip.code)

end OdoDrive.Smmu
