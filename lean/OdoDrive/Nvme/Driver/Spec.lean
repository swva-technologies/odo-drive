-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Spec

/-!
# The NVMe driver

What the driver does, as one function: `step` takes a state and what the driver is told, and gives the next
state, the actions and the news. The compiled core answers the same (`Refinement`), and the promises of
`OdoDrive.Promises` hold for it (`Theorems`).

**The memory for rings** is pages of 4 KiB: the admin queue and its answers, the queue for requests and its answers, two
pages to which the controller writes what it is and what its disk is, and the lists of pages.

**The lists of pages are written once,** before the controller runs for the first time. A list page has the addresses of 512
pages of the buffers, one after the other, and the next list page begins 256 further on. So whatever pages a request has, their
addresses already stand in a row somewhere, and the request points there. A request has 257 pages at most, so it never comes
to the last place of a list page.

**A request is one buffer, and one command.** Its number is its place in the queue. The controller may answer in any order. The
driver takes another request only if the next place and the one after it are free. So the queue never looks empty when it is
full, and a request that takes long holds up the others once the driver has come round to it.

**The phases.** The lists are filled, and the controller is told to stop. When it has shown that it stands still, the driver
clears the answers, sets the registers and lets it run. Then it asks what the controller and the disk are, and has the queues for
requests made. If a request takes too long, or the controller fails or answers what nobody asked, every request ends
at once, the controller is stopped, and only when it has shown that do the buffers come back. Then the driver starts it
again by itself.

**What nobody asked for stops the controller, too.** The controller's answers are told apart only by a bit that turns over, so the
driver has to know every look at them. The Rust part tells it nothing else.
-/

namespace OdoDrive.Nvme

/-! ## Places -/

/-- The first address for buffers. -/
def Config.data (c : Config) : Nat := match c.memory.grant.buffers with
  | b :: _ => b.start
  | [] => 0

/-- The admin queue. -/
def Config.adminQueue (c : Config) : Nat := c.memory.grant.rings.start
/-- Its answers. -/
def Config.adminDone (c : Config) : Nat := c.memory.grant.rings.start + 4096
/-- The queue for requests. -/
def Config.queue (c : Config) : Nat := c.memory.grant.rings.start + 8192
/-- Its answers. -/
def Config.done (c : Config) : Nat := c.memory.grant.rings.start + 12288
/-- Where the controller writes what it is. -/
def Config.about (c : Config) : Nat := c.memory.grant.rings.start + 16384
/-- Where it writes what its disk is. -/
def Config.space (c : Config) : Nat := c.memory.grant.rings.start + 20480
/-- The lists of pages. -/
def Config.table (c : Config) : Nat := c.memory.grant.rings.start + 24576

/-- The low half of an address. -/
def low (a : Nat) : Nat := a % 2 ^ 32
/-- The high half. -/
def high (a : Nat) : Nat := a / 2 ^ 32

/-- The page of the buffers whose address is at this place in the lists. -/
def Config.listed (c : Config) (i : Nat) : Nat := c.data + 4096 * (256 * (i / 512) + i % 512)

/-- Eight addresses of the lists, as they are written at once. -/
def Config.chunk (c : Config) (n : Nat) : List Nat :=
  let a := c.listed (8 * n)
  let b := c.listed (8 * n + 1)
  let d := c.listed (8 * n + 2)
  let e := c.listed (8 * n + 3)
  let f := c.listed (8 * n + 4)
  let g := c.listed (8 * n + 5)
  let h := c.listed (8 * n + 6)
  let i := c.listed (8 * n + 7)
  [low a, high a, low b, high b, low d, high d, low e, high e, low f, high f, low g, high g, low h, high h, low i, high i]

/-! ## Commands -/

/-- An admin command: its kind, its number, the disk it is about, the address in it, and its words 10 and 11. -/
def order (kind number disk address a b : Nat) : List Nat :=
  [kind + 2 ^ 16 * number, disk, 0, 0, 0, 0, low address, high address, 0, 0, a, b, 0, 0, 0, 0]

/-- The admin commands of a start, in order: what the controller is, what the disk is, one pair of queues, the queue of
answers, which gives interrupts, and the queue for requests. -/
def Config.order (c : Config) (n : Nat) : List Nat :=
  if n = 0 then Nvme.order 6 0 0 c.about 1 0
  else if n = 1 then Nvme.order 6 1 1 c.space 0 0
  else if n = 2 then Nvme.order 9 2 0 0 7 0
  else if n = 3 then Nvme.order 5 3 0 c.done (1 + 2 ^ 16 * (c.depth - 1)) 3
  else Nvme.order 1 4 0 c.queue (1 + 2 ^ 16 * (c.depth - 1)) 0x10001

/-- The second address in a command that moves this buffer: that of the next page, or where the addresses of the others stand. -/
def Config.second (c : Config) (b : Span) : Nat :=
  let next := (b.start - c.data) / 4096 + 1
  if b.length ≤ upTo b.start then 0
  else if b.length ≤ upTo b.start + 4096 then b.start + upTo b.start
  else c.table + 4096 * (next / 256) + 8 * (next % 256)

/-- A command that reads or writes. -/
def Config.move (c : Config) (kind key first count : Nat) (b : Span) : List Nat :=
  let second := c.second b
  [kind + 2 ^ 16 * key, 1, 0, 0, 0, 0, low b.start, high b.start, low second, high second, low first, high first, count - 1, 0, 0, 0]

/-- The command of a request at this place in the queue. -/
def Config.words (c : Config) (key : Nat) : Job → List Nat
  | .read first count b => c.move 2 key first count b
  | .write first count b => c.move 1 key first count b
  | .flush => [2 ^ 16 * key, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-! ## The state -/

/-- A place in the queue. -/
structure Slot where
  /-- One more than the ticket of the request that has it. -/
  mark : Nat
  /-- Where its buffer is. -/
  start : Nat
  /-- How long that is. -/
  length : Nat
  /-- When it has to be over. -/
  due : Nat
  /-- 1 if the controller writes to the buffer. -/
  reads : Nat
  deriving DecidableEq

/-- None. -/
def Slot.empty : Slot := ⟨0, 0, 0, 0, 0⟩

/-- The driver fills the lists of pages. -/
abbrev filling : Nat := 0
/-- The controller has been told to stop. The driver waits until it has, and gives the buffers back. -/
abbrev halting : Nat := 1
/-- It stands still, and is left alone for a moment. -/
abbrev resting : Nat := 2
/-- The driver clears the answers. -/
abbrev clearing : Nat := 3
/-- The controller gets ready. -/
abbrev enabling : Nat := 4
/-- The driver asks what the disk is, and has the queues made. -/
abbrev asking : Nat := 5
/-- Requests can be made. -/
abbrev running : Nat := 6
/-- The disk has blocks of another size than the caller said, or keeps other bytes with them. The controller was told to stop. -/
abbrev unfit : Nat := 7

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
  /-- No request, or what the phase waits for, has to be over before this. -/
  due : Nat
  /-- The next answer to look at. -/
  head : Nat
  /-- The bit that makes it a new one, 0 or 1. -/
  turn : Nat
  /-- 1 if the controller does not know yet how far the answers were read. -/
  owed : Nat
  /-- The next place in the queue. -/
  tail : Nat
  /-- The most bytes that a request may move. -/
  most : Nat
  /-- How many blocks the disk has. -/
  blocks : Nat
  /-- What the disk said about its blocks: bits 0 to 15 are how many bytes it keeps beside each, bits 16 to 23 are the size. While
  the driver asks for that, the number of the format. -/
  found : Nat
  /-- How many tickets were given out. -/
  serial : Nat
  /-- How many had been given out when all buffers were free. -/
  since : Nat
  /-- The places in the queue. -/
  slots : Nat → Slot

/-- The driver at the start. -/
def start (_ : Config) : State where
  phase := filling
  step := 0
  now := 0
  rest := 0
  due := 0
  head := 0
  turn := 0
  owed := 0
  tail := 0
  most := 0
  blocks := 0
  found := 0
  serial := 0
  since := 0
  slots := fun _ => .empty

/-- What a call gives. -/
abbrev Answer : Type := State × List Action × List (News Job)

/-- Something else at this place. -/
def State.put (s : State) (key : Nat) (x : Slot) : State :=
  { s with slots := fun k => if k = key then x else s.slots k }

/-- Whether a request has this place, or had it when the controller was told to stop. -/
def State.Taken (s : State) (key : Nat) : Prop := s.since < (s.slots key).mark

instance (s : State) (key : Nat) : Decidable (s.Taken key) := inferInstanceAs (Decidable (_ < _))

/-- A time so late that it never comes. -/
abbrev never : Nat := 2 ^ 64 - 1

/-- So long after a time, but not after `never`. -/
def later (time wait : Nat) : Nat := min (time + wait) never

/-- The first time at which one of the requests in the first `n` places has to be over. -/
def State.first (s : State) : Nat → Nat
  | 0 => never
  | n + 1 => if s.Taken n then min (s.first n) (s.slots n).due else s.first n

/-- When the caller has to call again. -/
def wake (s : State) : Nat := if s.phase = running then min s.rest s.due else s.rest

/-- How many blocks the disk has, if it is ready. -/
def ready (s : State) : Option Nat := if s.phase = running then some s.blocks else none

/-- The place after this one. -/
def Config.after (c : Config) (i : Nat) : Nat := if i + 1 = c.depth then 0 else i + 1

/-! ## Small steps -/

/-- Nothing to do. -/
def quiet (s : State) : Answer := (s, [], [])

/-- The news that a request is over and its buffer is free. -/
def closed (ticket : Nat) (moved : Option Nat) : List (News Job) := [.finished ticket moved, .returned ticket]

/-- The places of the requests with a higher mark than this. -/
def Config.keys (c : Config) (s : State) (since : Nat) : List Nat :=
  (List.range c.depth).filter fun key => since < (s.slots key).mark

/-- Their tickets. -/
def tickets (c : Config) (s : State) (since : Nat) : List Nat := (c.keys s since).map fun key => (s.slots key).mark - 1

/-- Controller Configuration while the controller stands still. -/
abbrev still : Nat := 0x46_0000
/-- While it runs: pages of 4 KiB, and entries of 64 and 16 bytes. -/
abbrev goes : Nat := 0x46_0001

/-- The controller has to stop. Every request ends, and the buffers stay lent until it has. -/
def halt (c : Config) (s : State) (step : Nat) : Answer :=
  ({ s with phase := halting, step, rest := later s.now 10000 }, [.write control still, .read status],
    (tickets c s s.since).map fun k => .finished k none)

/-- It has to stop because something went wrong. -/
def fail (c : Config) (s : State) : Answer := halt c s 1

/-! ## The start -/

/-- The controller learns that so many admin commands had their answers read. It counts from 0 itself, and the standard calls it
an error to tell it the number that it has. -/
def Config.heard (c : Config) (n : Nat) : List Action := if n = 0 then [] else [.write (c.chip.head 0) n]

/-- The next admin command. -/
def send (c : Config) (s : State) (n step : Nat) : Answer :=
  ({ s with phase := asking, step, rest := later s.now 1000, due := later s.now c.limit },
    c.heard n ++ [.store (c.adminQueue + 64 * n) (c.order n) 0, .write (c.chip.tail 0) (n + 1)], [])

/-- The registers before the controller runs, and the word that lets it. The admin queues have 16 entries. -/
def enable (c : Config) (s : State) : Answer :=
  ({ s with phase := enabling, step := 0, rest := later s.now 1000, due := later s.now c.patience },
    [.write adminSizes 0xf_000f, .write adminQueueLow (low c.adminQueue), .write adminQueueHigh (high c.adminQueue),
      .write adminDoneLow (low c.adminDone), .write adminDoneHigh (high c.adminDone), .write control goes], [])

/-- Sixteen words of nothing. -/
def zeros : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Four answers are cleared: those of the admin queue first. -/
def Config.cleared (c : Config) (n : Nat) : Nat := if n < 4 then c.adminDone + 64 * n else c.done + 64 * (n - 4)

/-- The disk cannot be used as the caller said. -/
def refuse (s : State) (found : Nat) : Answer :=
  ({ s with phase := unfit, step := 0, rest := never, found }, [.write control still], [])

/-- Which admin command the driver waits for in this step of the talk. -/
def number (step : Nat) : Nat := if step < 2 then 0 else if step < 5 then 1 else step - 3

/-- What the driver looks at in a step of the talk: where, how many words, and which first. Steps 0, 2, 5, 6 and 7 wait for the
answers to the five commands. Step 1 looks at how much a request may move, step 3 at the disk, and step 4 at the format that it
has. -/
def Config.look (c : Config) (s : State) : Nat × Nat × Nat :=
  if s.step = 1 then (c.about + 76, 1, 0)
  else if s.step = 3 then (c.space, 8, 0)
  else if s.step = 4 then (c.space + 128 + 4 * (s.found % 16), 1, 0)
  else (c.adminDone + 16 * number s.step, 4, 3)

/-- The look itself. -/
def Config.looks (c : Config) (s : State) : Action := .load (c.look s).1 (c.look s).2.1 (c.look s).2.2

/-- The most bytes that a request may move, by word 19 of what the controller is: bits 8 to 15 are the exponent, and 0 stands
for no limit. The driver never asks for more than 1 MiB. -/
def mostOf (w : Nat) : Nat := if bits w 8 8 = 0 ∨ 8 ≤ bits w 8 8 then 2 ^ 20 else 4096 * 2 ^ bits w 8 8

/-- The controller has answered an admin command. -/
def answered (c : Config) (s : State) (a b : Nat) : Answer :=
  let n := number s.step
  if ¬ bit b 16 then quiet s
  else if bits b 0 16 ≠ n ∨ bits a 16 16 ≠ 0 ∨ bits b 17 11 ≠ 0 then fail c s
  else if s.step = 0 ∨ s.step = 2 then
    let s := { s with step := s.step + 1 }
    (s, [c.looks s], [])
  else if s.step = 7 then
    ({ s with phase := running, step := 0, rest := later s.now 1000000, due := never, head := 0, turn := 1, owed := 0, tail := 0 },
      [.write (c.chip.head 0) 5], [])
  else send c s (n + 1) (s.step + 1)

/-- What the driver looked at in the talk. -/
def talked (c : Config) (s : State) (words : List Nat) : Answer :=
  if s.step = 1 then match words with
    | [w] => send c { s with most := mostOf w } 1 2
    | _ => fail c s
  else if s.step = 3 then match words with
    | [a, b, _, _, _, _, g, _] =>
      -- Bits 21 and 22 say that the format is none of the first sixteen.
      if bits g 21 2 ≠ 0 then refuse s 0
      else
        let s := { s with step := 4, blocks := OdoDrive.wide (low a) (low b), found := bits g 16 4 }
        (s, [c.looks s], [])
    | _ => fail c s
  else if s.step = 4 then match words with
    | [w] =>
      if bits w 0 16 = 0 ∧ bits w 16 8 = c.chip.shift then send c { s with found := bits w 0 24 } 2 5
      else refuse s (bits w 0 24)
    | _ => fail c s
  else match words with
    | [_, _, a, b] => answered c s a b
    | _ => fail c s

/-! ## Requests -/

/-- So many requests may be made. At a million each second they last for a thousand years, and every ticket has
room in 64 bits. -/
abbrev many : Nat := 2 ^ 55

/-- Two ranges share something. No sum is made, so none can overflow. -/
def Meets (a la b lb : Nat) : Prop := if a ≤ b then b - a < la else a - b < lb

instance (a la b lb : Nat) : Decidable (Meets a la b lb) := by unfold Meets; infer_instance

/-- None of the requests has a part of this buffer. -/
def Config.Free (c : Config) (s : State) (b : Span) : Prop :=
  ∀ key, key < c.depth → s.Taken key → ¬ Meets (s.slots key).start (s.slots key).length b.start b.length

instance (c : Config) (s : State) (b : Span) : Decidable (c.Free s b) := by unfold Config.Free; infer_instance

/-- The blocks are on the disk, and the buffer is as long as they are, begins at a multiple of 512, lies in the memory for buffers
and is free. -/
def Config.Takes (c : Config) (s : State) (first count : Nat) (b : Span) : Prop :=
  (1 ≤ count ∧ count ≤ 2048 ∧ b.length = count * 2 ^ c.chip.shift ∧ b.length ≤ s.most) ∧
    (count ≤ s.blocks ∧ first ≤ s.blocks - count) ∧
    (c.data ≤ b.start ∧ b.start % 512 = 0 ∧ b.length ≤ 4096 * c.pages ∧ b.start - c.data ≤ 4096 * c.pages - b.length) ∧ c.Free s b

instance (c : Config) (s : State) (first count : Nat) (b : Span) : Decidable (c.Takes s first count b) :=
  by unfold Config.Takes; infer_instance

/-- The request gets the next place in the queue. -/
def take (c : Config) (s : State) (q : Job) (b : Span) (reads : Nat) (care : List Action) : Answer :=
  let due := later s.now c.limit
  ({ s.put s.tail ⟨s.serial + 1, b.start, b.length, due, reads⟩ with
      tail := c.after s.tail, serial := s.serial + 1, due := min s.due due },
    care ++ [.store (c.queue + 64 * s.tail) (c.words s.tail q) 0, .write (c.chip.tail 1) (c.after s.tail)],
    [.accepted s.serial q])

/-- The caller wants something. -/
def submit (c : Config) (s : State) (q : Job) : Answer :=
  let refused : Answer := (s, [], [.refused q])
  if s.phase ≠ running ∨ many ≤ s.serial ∨ s.Taken s.tail ∨ s.Taken (c.after s.tail) then refused
  else match q with
    | .read first count b => if c.Takes s first count b then take c s q b 1 [.clean b] else refused
    | .write first count b => if c.Takes s first count b then take c s q b 0 [.clean b] else refused
    | .flush => take c s q ⟨0, 0⟩ 0 []

/-- Looks at the next answer. -/
def Config.next (c : Config) (s : State) : Action := .load (c.done + 16 * s.head) 4 3

/-- The next answer was read. If it is a new one, the request it names is over. After the last new one the controller
learns how far the driver has read. -/
def completed (c : Config) (s : State) (a b : Nat) : Answer :=
  let key := bits b 0 16
  if bits b 16 1 ≠ s.turn then
    if s.owed = 1 then ({ s with owed := 0 }, [.write (c.chip.head 1) s.head], []) else quiet s
  else if bits a 16 16 = 1 ∧ key < c.depth ∧ s.Taken key then
    let x := s.slots key
    let s := { s.put key { x with mark := 0 } with
      head := c.after s.head, turn := if s.head + 1 = c.depth then 1 - s.turn else s.turn, owed := 1 }
    (s, (if x.reads = 1 then [.refresh ⟨x.start, x.length⟩] else []) ++ [c.next s],
      closed (x.mark - 1) (if bits b 17 11 = 0 then some x.length else none))
  else fail c s

/-- Some words of memory were read. -/
def loaded (c : Config) (s : State) (at_ : Nat) (words : List Nat) (first : Nat) : Answer :=
  if s.phase = running then
    if at_ = c.done + 16 * s.head ∧ first = 3 then match words with
      | [_, _, a, b] => completed c s a b
      | _ => fail c s
    else fail c s
  else if s.phase = asking then
    if at_ = (c.look s).1 ∧ first = (c.look s).2.2 then talked c s words else fail c s
  else if s.phase = clearing ∨ s.phase = enabling then fail c s
  else quiet s

/-- A register was read. Only one is ever asked for: Controller Status. If there is no controller, all its bits are set. -/
def heard (c : Config) (s : State) (register v : Nat) : Answer :=
  if register ≠ status then quiet s
  else if s.phase = halting then
    if bit v 0 then quiet s
    else
      ({ s with phase := resting, step := 0, since := s.serial, rest := if s.step = 0 then s.now else later s.now 100000 }, [],
        (tickets c s s.since).map .returned)
  else if s.phase = enabling then
    if bit v 1 then fail c s else if bit v 0 then send c s 0 0 else quiet s
  else if s.phase = running then
    if bit v 1 ∨ ¬ bit v 0 then fail c s else (s, [c.next s], [])
  else quiet s

/-! ## Time -/

/-- Looks at the controller's state each second, and otherwise at its answers. -/
def watch (c : Config) (s : State) : Answer :=
  if s.rest ≤ s.now then ({ s with rest := later s.now 1000000 }, [.read status], []) else (s, [c.next s], [])

/-- What there is to do at this time. -/
def passed (c : Config) (s : State) : Answer :=
  if s.phase = running then
    if s.due ≤ s.now then
      let first := s.first c.depth
      if first ≤ s.now then fail c s else watch c { s with due := first }
    else watch c s
  else if s.phase = asking then
    if s.due ≤ s.now then fail c s else ({ s with rest := later s.now 1000 }, [c.looks s], [])
  else if s.phase = enabling then
    if s.due ≤ s.now then fail c s else ({ s with rest := later s.now 1000 }, [.read status], [])
  else if s.phase = halting then ({ s with rest := later s.now 10000 }, [.read status], [])
  else if s.phase = filling then
    if s.step < 64 * c.tables then
      ({ s with step := s.step + 1, rest := s.now }, [.store (c.table + 64 * s.step) (c.chunk s.step) 0], [])
    else halt c s 0
  else if s.phase = resting then
    if s.rest ≤ s.now then quiet { s with phase := clearing, step := 0, rest := s.now } else quiet s
  else if s.phase = clearing then
    if s.step < 4 + c.depth / 4 then ({ s with step := s.step + 1, rest := s.now }, [.store (c.cleared s.step) zeros 0], [])
    else enable c s
  else quiet s

/-- It is now this late. -/
def tick (c : Config) (s : State) (now : Nat) : Answer := passed c { s with now := max now s.now }

/-- One call. -/
def step (c : Config) (s : State) (i : Input Job) : Answer :=
  match i with
  | .submit q => submit c s q
  | .register r v => heard c s r v
  | .words a ws first => loaded c s a ws first
  | .time now => tick c s now

/-- The driver. -/
abbrev disk : Disk where
  State := State
  start := start
  step := step
  ready := ready
  wake := wake

/-! ## The driver as words

The core works on 640 words that belong to its caller and that no device can reach. This part says what they mean, so
that the theorem about the core is about every content that they can have.

| Words | Hold |
|---|---|
| 0 to 7 | the reader's, see `OdoDrive.Actions` |
| 8 to 21 | what is known of the controller and its memory: `configOf` |
| 30 to 43 | the fields of `State`, in their order, without the places |
| 56 | the answer: 1 if there is one |
| 57 to 59 | the news: its kind, and two numbers |
| 64 to 75 | the call: what it is, and its numbers |
| 96 to 127 | the list of actions |
| from 128 on | the places of the queue, eight words each |
-/

/-- How many words there are. -/
abbrev room : Nat := 640

/-- The configuration in some words. -/
def configOf (words : Nat → UInt64) : Config where
  memory :=
    { grant := ⟨⟨(words 8).toNat, (words 9).toNat⟩, [⟨(words 20).toNat, (words 21).toNat⟩]⟩
      addressBits := (words 12).toNat
      rings := sharingOf (words 10).toNat
      buffers := sharingOf (words 11).toNat }
  chip := ⟨(words 13).toNat, (words 14).toNat, (words 15).toNat⟩
  depth := (words 16).toNat
  pages := (words 17).toNat
  patience := (words 18).toNat
  limit := (words 19).toNat

/-- The place with this number in some words. -/
def slotOf (words : Nat → UInt64) (key : Nat) : Slot where
  mark := (words (128 + 8 * key)).toNat
  start := (words (129 + 8 * key)).toNat
  length := (words (130 + 8 * key)).toNat
  due := (words (131 + 8 * key)).toNat
  reads := (words (132 + 8 * key)).toNat

/-- The driver's memory in some words. -/
def stateOf (words : Nat → UInt64) : State where
  phase := (words 30).toNat
  step := (words 31).toNat
  now := (words 32).toNat
  rest := (words 33).toNat
  due := (words 34).toNat
  head := (words 35).toNat
  turn := (words 36).toNat
  owed := (words 37).toNat
  tail := (words 38).toNat
  most := (words 39).toNat
  blocks := (words 40).toNat
  found := (words 41).toNat
  serial := (words 42).toNat
  since := (words 43).toNat
  slots key := if key < 64 then slotOf words key else .empty

/-- The numbers in the words fit together, so that they can say something at all. -/
def Shaped (words : Nat → UInt64) : Prop :=
  let n := fun i => (words i).toNat
  (n 8 ≤ 2 ^ 64 - 2 ^ 29 ∧ n 20 ≤ 2 ^ 64 - 2 ^ 29 ∧ n 14 < 16 ∧ n 15 ≤ 12 ∧ (1 ≤ n 16 ∧ n 16 ≤ 64) ∧ n 17 ≤ 65536) ∧
  (n 31 ≤ 2 ^ 20 ∧ (n 30 = asking → n 31 ≤ 7) ∧ n 35 < n 16 ∧ n 36 ≤ 1 ∧ n 38 < n 16 ∧ n 39 ≤ 2 ^ 20 ∧ n 42 ≤ many)

instance (words : Nat → UInt64) : Decidable (Shaped words) := inferInstanceAs (Decidable (_ ∧ _))

/-- The call in some words. -/
def callOf (words : Nat → UInt64) : Option (Input Job) :=
  let n := fun i => (words i).toNat
  match n 64 with
  | 0 => some (.time (n 65))
  | 1 => some (.register (n 65) (n 66))
  | 2 => if n 67 ≤ 8 then some (.words (n 65) ((List.range (n 67)).map fun i => n (68 + i)) (n 66)) else none
  | 3 => some (.submit (.read (n 65) (n 66) ⟨n 67, n 68⟩))
  | 4 => some (.submit (.write (n 65) (n 66) ⟨n 67, n 68⟩))
  | 5 => some (.submit .flush)
  | _ => none

/-- The news in some words. The request that it may be about is the one in the call. Kinds 3 and 4 are about all requests
with a higher mark than the first number. -/
def newsOf (words : Nat → UInt64) (q : Job) : List (News Job) :=
  let a := (words 58).toNat
  let b := (words 59).toNat
  match (words 57).toNat with
  | 0 => []
  | 1 => [.accepted a q]
  | 2 => [.refused q]
  | 3 => (tickets (configOf words) (stateOf words) a).map fun k => .finished k none
  | 4 => (tickets (configOf words) (stateOf words) a).map .returned
  | 5 => closed a none
  | _ => closed a (some b)

/-- The request in a call. -/
def asked : Input Job → Job
  | .submit q => q
  | _ => .flush

/-- What a call has to answer to some words: the configuration, which stays, the new state, the actions and the news.
`none` if the words are not a driver's, or the call is none. -/
def stepped (words : Nat → UInt64) : Option (Config × Answer) :=
  match callOf words with
  | some i => if Shaped words then some (configOf words, step (configOf words) (stateOf words) i) else none
  | none => none

end OdoDrive.Nvme
