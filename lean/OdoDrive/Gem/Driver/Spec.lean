-- SPDX-License-Identifier: MIT
import OdoDrive.Ethernet.Frame.Spec
import OdoDrive.Grant.Spec

/-!
# The GEM driver

What the driver does, as one function: `step` takes a state and what the driver is told, and gives the next
state, the actions and the news. The compiled core answers the same (`Refinement`), and the promises of
`OdoDrive.Promises` hold for it (`Theorems`).

**It is loop-free.** One call does one small thing. If the next one can follow at once, the list ends with a
question to the controller, whose answer is the next call.

**The memory for rings** is descriptors, one after the other: the receive ring, the transmit ring, one descriptor for
each direction that belongs to the driver for ever, and room for what the controller reads ahead. All queues but the
first point at the two spare ones, so the controller finds nothing to do there.

**The memory for buffers** is shares of one size. A frame that comes in gets a whole share, and a frame that goes out
lies in one. So two buffers overlap only if they lie in the same share, and one look tells.

**The phases.** The controller is told to stop, and shows that it has. Then the driver talks to the link chip until
there is a link, fills the rings, sets the registers and lets it run. If a frame is not sent in time, the controller
reports a failure, or the link goes, every request ends at once, the controller is stopped again, and only when it has
shown that do the buffers come back. Then the driver starts it again by itself.

**A kick can be lost.** If the controller is told to send in the moment in which it finds nothing more to send, it may
miss that. So while frames wait, the driver tells it again each millisecond.
-/

namespace OdoDrive.Gem

/-! ## Registers -/

/-- Network Configuration: speed, what is received, and the clock for the link chip. -/
def configuration : Nat := 0x004
/-- Network Status: bit 2 says that nothing is under way to the link chip. -/
def status : Nat := 0x008
/-- User Input/Output: the kind of pins to the link chip. -/
def userPins : Nat := 0x00c
/-- Receive Status. -/
def receiveStatus : Nat := 0x020
/-- Interrupt Status of the first queue. -/
def interrupts : Nat := 0x024
/-- Interrupt Enable. -/
def enable : Nat := 0x028
/-- Interrupt Disable of a queue. -/
def disable (queue : Nat) : Nat := if queue = 0 then 0x02c else 0x620 + 4 * (queue - 1)
/-- PHY Maintenance: one word to or from the link chip. -/
def management : Nat := 0x034

/-- Network Control while the driver only talks to the link chip. -/
abbrev talks : Nat := 0x010
/-- While the controller receives and sends. -/
abbrev goes : Nat := 0x01c
/-- The same, and it is to look for frames to send. -/
abbrev kicks : Nat := 0x21c

/-! ## Places -/

/-- The first address for buffers. -/
def Config.data (c : Config) : Nat := match c.memory.grant.buffers with
  | b :: _ => b.start
  | [] => 0

/-- How many descriptors there are. -/
def Config.entries (c : Config) : Nat := c.receives + c.sends + 2

/-- Where a descriptor is. -/
def Config.place (c : Config) (i : Nat) : Nat := c.memory.grant.rings.start + c.entry * i

/-- A share of the memory for buffers. -/
def Config.share (c : Config) (k : Nat) : Span := ⟨c.data + c.buffer * k, c.buffer⟩

/-- The share in which an address lies. -/
def Config.shareOf (c : Config) (a : Nat) : Nat := (a - c.data) / c.buffer

/-- The low half of an address. -/
def low (a : Nat) : Nat := a % 2 ^ 32
/-- The high half. -/
def high (a : Nat) : Nat := a / 2 ^ 32

/-- The words of a descriptor. Those with short addresses have only the first two. -/
def Config.words (c : Config) (a b h : Nat) : List Nat := if c.wide then [a, b, h, 0] else [a, b]

/-- What a descriptor holds that is the driver's: of a receive ring or for receiving, and otherwise for sending.
Those at the end of a ring lead back. -/
def initial (c : Config) (i : Nat) : List Nat :=
  if i < c.receives then c.words (if i + 1 = c.receives then 3 else 1) 0 0
  else if i < c.receives + c.sends then
    c.words 0 (if i + 1 = c.receives + c.sends then 0xc000_0000 else 0x8000_0000) 0
  else if i = c.receives + c.sends then c.words 3 0 0
  else c.words 0 0xc000_0000 0

/-! ## The state -/

/-- A request in a ring. -/
structure Slot where
  /-- Its ticket. -/
  ticket : Nat
  /-- The share of its buffer. -/
  share : Nat
  /-- The length of a frame that is sent. -/
  length : Nat
  /-- When it has to be sent. -/
  due : Nat
  deriving DecidableEq

/-- None. -/
def Slot.empty : Slot := ⟨0, 0, 0, 0⟩

/-- The controller has been told to stop. The driver waits until it has, and gives the buffers back. -/
abbrev halting : Nat := 0
/-- It stands still, and the driver talks to the link chip. -/
abbrev still : Nat := 1
/-- The driver fills the rings. -/
abbrev filling : Nat := 2
/-- It sets the registers. -/
abbrev pointing : Nat := 3
/-- The controller runs. -/
abbrev running : Nat := 4
/-- Nothing has happened yet. -/
abbrev off : Nat := 5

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
  /-- When it looks at the link again while the controller runs. -/
  look : Nat
  /-- Whether the link chip has been asked something. -/
  asked : Nat
  /-- How far the talk with the link chip is. -/
  talk : Nat
  /-- What it said last. -/
  value : Nat
  /-- Its status. -/
  link : Nat
  /-- What it offers the other side. -/
  offer : Nat
  /-- What both sides can do. 0: nothing. 1 and 2: 10 Mbit/s, 3 and 4: 100, 5: 1000. Even numbers and 5 are full duplex,
  the others half. -/
  mode : Nat
  /-- How many tickets were given out. -/
  serial : Nat
  /-- How many had been given out when all buffers were free. -/
  since : Nat
  /-- The oldest request to receive. -/
  receive : Nat
  /-- How many there are. -/
  receiving : Nat
  /-- The oldest request to send. -/
  send : Nat
  /-- How many there are. -/
  sending : Nat
  /-- The requests: those to receive by their descriptors, and those to send from 256 on. -/
  slots : Nat → Slot
  /-- For each share, one more than the ticket of the request that has it, or 0. -/
  marks : Nat → Nat

/-- The driver at the start. Its first call stops the controller. -/
def start (_ : Config) : State where
  phase := off
  step := 0
  now := 0
  rest := 0
  look := 0
  asked := 0
  talk := 0
  value := 0
  link := 0
  offer := 0
  mode := 0
  serial := 0
  since := 0
  receive := 0
  receiving := 0
  send := 0
  sending := 0
  slots := fun _ => .empty
  marks := fun _ => 0

/-- What a call gives. -/
abbrev Answer : Type := State × List Action × List (News Job)

/-- Another request at this number. -/
def State.put (s : State) (key : Nat) (x : Slot) : State :=
  { s with slots := fun k => if k = key then x else s.slots k }

/-- Another mark at this share. -/
def State.mark (s : State) (share n : Nat) : State :=
  { s with marks := fun k => if k = share then n else s.marks k }

/-- Whether a share is lent. -/
def State.Lent (s : State) (share : Nat) : Prop := s.since < s.marks share

instance (s : State) (share : Nat) : Decidable (s.Lent share) := inferInstanceAs (Decidable (_ < _))

/-- A time so late that it never comes. -/
abbrev never : Nat := 2 ^ 64 - 1

/-- So long after a time, but not after `never`. -/
def later (time wait : Nat) : Nat := min (time + wait) never

/-- When the caller has to call again. -/
def wake (s : State) : Nat :=
  if s.phase = running ∧ s.sending ≠ 0 then min s.rest (s.slots (256 + s.send)).due else s.rest

/-- A number less than twice `size`, counted round. -/
def round (n size : Nat) : Nat := if n < size then n else n - size

/-! ## Small steps -/

/-- Nothing to do. -/
def quiet (s : State) : Answer := (s, [], [])

/-- Asks for a register, and does nothing else. -/
def ask (s : State) (register : Nat) : Answer := (s, [.read register], [])

/-- What was read says that it is too early. The driver looks again after a millisecond. -/
def again (s : State) : Answer := quiet { s with rest := later s.now 1000 }

/-- The news that a request is over and its buffer is free. -/
def closed (ticket : Nat) (moved : Option Nat) : List (News Job) := [.finished ticket moved, .returned ticket]

/-- The tickets of so many requests to receive and to send, the oldest first. -/
def tickets (c : Config) (s : State) (receiving sending : Nat) : List Nat :=
  (List.range receiving).map (fun i => (s.slots (round (s.receive + i) c.receives)).ticket) ++
    (List.range sending).map (fun i => (s.slots (256 + round (s.send + i) c.sends)).ticket)

/-- The controller has to stop. Every request ends, and the buffers stay lent until it has. -/
def fail (c : Config) (s : State) : Answer :=
  ({ s with phase := halting, step := 0, asked := 0, rest := later s.now 1000 },
    [.write control talks, .write (disable 0) 0xffff_ffff, .read control],
    (tickets c s s.receiving s.sending).map fun k => .finished k none)

/-- When there is something to do again while the controller runs. -/
def State.settled (s : State) : State :=
  { s with rest := if s.sending = 0 then s.look else min s.look (later s.now 1000) }

/-! ## The link chip -/

/-- The word that reads a register of the link chip. -/
def reads (c : Config) (register : Nat) : Nat := 0x6002_0000 + 2 ^ 23 * c.chip + 2 ^ 18 * register

/-- The word that writes one. -/
def writes (c : Config) (register value : Nat) : Nat :=
  0x5002_0000 + 2 ^ 23 * c.chip + 2 ^ 18 * register + value % 2 ^ 16

/-- What is said at one place of the talk. The first 16 places are the fixes, four for each. -/
def says (c : Config) (s : State) (talk : Nat) : Nat :=
  if talk < 16 then
    let fix := c.fixes.getD (talk / 4) ⟨0, 0, 0, 0⟩
    if talk % 4 = 0 then writes c fix.register fix.ask
    else if talk % 4 = 1 then reads c fix.register
    else writes c fix.register ((s.value &&& fix.keep) ||| fix.set)
  -- The status is read twice, because the first says what was in between.
  else reads c (if talk < 18 then 1 else if talk = 18 then 4 else if talk = 19 then 5 else if talk = 20 then 9 else 10)

/-- Says what is to be said at this place, or at the first place after the fixes, if there is no such fix. -/
def say (c : Config) (s : State) (talk : Nat) : Answer :=
  let talk := if talk < 16 ∧ 4 * c.fixes.length ≤ talk then 16 else talk
  ({ s with talk, asked := 1, rest := later s.now 1000 }, [.write management (says c s talk)], [])

/-- There is no link. The driver looks again after a tenth of a second. -/
def down (s : State) : Answer := quiet { s with talk := 16, rest := later s.now 100000 }

/-- Network Configuration: everything is received, up to 1536 bytes and without its checksum. -/
def Config.setup (c : Config) (mode : Nat) : Nat :=
  0x2_0110 + 2 ^ 18 * c.divider + 2 ^ 21 * c.bus +
    (if mode = 5 then 0x402 else if mode = 4 then 3 else if mode = 3 then 1 else if mode = 2 then 2 else 0)

/-- The talk is over. If both sides can do something, there is a link. -/
def decided (c : Config) (s : State) : Answer :=
  if s.mode = 0 then down s
  else ({ s with phase := filling, step := 0, talk := 16, receive := 0, send := 0 }, [.write configuration (c.setup s.mode), .read status], [])

/-- What both sides can do below 1000 Mbit/s, by their offers. -/
def common (a b : Nat) : Nat :=
  if bit a 8 ∧ bit b 8 then 4 else if bit a 7 ∧ bit b 7 then 3 else if bit a 6 ∧ bit b 6 then 2
  else if bit a 5 ∧ bit b 5 then 1 else 0

/-- Whether a status of the link chip is one without a link. If there is no chip, all bits are set. -/
def Down (v : Nat) : Prop := v = 0xffff ∨ ¬ bit v 2

instance (v : Nat) : Decidable (Down v) := inferInstanceAs (Decidable (_ ∨ _))

/-- The link chip has answered. -/
def told (c : Config) (s : State) (v : Nat) : Answer :=
  let v := v % 2 ^ 16
  if s.asked ≠ 1 then quiet s
  else if s.phase = running then
    let s := { s with asked := 0 }
    if Down v then fail c s else quiet { s with look := later s.now 1000000 }.settled
  else if s.phase = still then
    let s := { s with asked := 0, value := v }
    if s.talk < 16 then say c s (if s.talk % 4 < 2 then s.talk + 1 else 4 * (s.talk / 4 + 1))
    else if s.talk = 16 then say c s 17
    else if s.talk = 17 then
      -- Bit 5: both sides have agreed.
      if Down v ∨ ¬ bit v 5 then down s else say c { s with link := v } 18
    else if s.talk = 18 then say c { s with offer := v } 19
    else if s.talk = 19 then
      let s := { s with mode := common s.offer v }
      -- Bit 8: there are the registers for 1000 Mbit/s.
      if bit s.link 8 then say c s 20 else decided c s
    else if s.talk = 20 then say c { s with offer := v } 21
    else decided c { s with mode := if bit s.offer 9 ∧ bit v 11 then 5 else s.mode }
  else quiet s

/-! ## The start -/

/-- DMA Configuration: bursts of 16, all of the controller's own memory, the size of a buffer and of addresses. -/
def Config.transfers (c : Config) : Nat := 0x710 + 2 ^ 16 * (c.buffer / 64) + if c.wide then 2 ^ 30 else 0

/-- Where the ring of a queue begins. -/
def Config.ring (c : Config) (receives : Bool) (queue : Nat) : Nat :=
  c.place (if queue = 0 then (if receives then 0 else c.receives) else c.receives + c.sends + if receives then 0 else 1)

/-- The last registers before the controller runs. What was left over from the time before is cleared. -/
def Config.lasts (c : Config) : List Action :=
  (if c.wide then [.write receiveHigh (high c.memory.grant.rings.start),
      .write transmitHigh (high c.memory.grant.rings.start)] else []) ++
    [.write dma c.transfers, .write transmitStatus 0xffff_ffff, .write receiveStatus 0xffff_ffff,
      .write interrupts 0xffff_ffff, .read interrupts]

/-- The driver hears that the controller still answers, and whether the link chip is ready. -/
def ready (c : Config) (s : State) (v : Nat) : Answer :=
  if s.phase = still then
    if ¬ bit v 2 then again s else if s.asked = 1 then ask s management else say c s s.talk
  else if s.phase = filling then
    if s.step < c.entries then
      ({ s with step := s.step + 1 },
        [.store (c.place s.step) (initial c s.step)
          (if s.step < c.receives ∨ s.step = c.receives + c.sends then 0 else 1), .read status], [])
    else ask { s with phase := pointing, step := 0 } status
  else if s.phase = pointing then
    if s.step < c.queues then
      ({ s with step := s.step + 1 },
        [.write (receiveRing s.step) (low (c.ring true s.step)), .write (transmitRing s.step) (low (c.ring false s.step)),
          .write (disable s.step) 0xffff_ffff, .read status], [])
    else ({ s with step := c.queues + 1 }, c.lasts, [])
  else if s.phase = running then
    let s' := { s with look := later s.now 1000 }.settled
    if ¬ bit v 2 then quiet s'
    else if s.asked = 1 then ask s' management
    else ({ s' with asked := 1 }, [.write management (reads c 1)], [])
  else quiet s

/-- The controller has said what it still does. -/
def halted (c : Config) (s : State) (v : Nat) : Answer :=
  if s.phase = halting ∧ s.step = 1 then
    if bit v 3 then again s
    else
      ({ s with phase := still, step := 0, asked := 0, rest := later s.now 1000, since := s.serial, receiving := 0, sending := 0 },
        .write configuration (c.setup 0) :: (if c.hasPins then [.write userPins c.pins] else []) ++ [.read status],
        (tickets c s s.receiving s.sending).map .returned)
  else quiet s

/-! ## Requests -/

/-- So many requests may be made. At a million each second they last for a thousand years, and every ticket has
room in 64 bits. -/
abbrev most : Nat := 2 ^ 55

/-- The request has this share now. -/
def State.lend (s : State) (key share length due : Nat) : State :=
  { (s.put key ⟨s.serial, share, length, due⟩).mark share (s.serial + 1) with serial := s.serial + 1 }

/-- The unit in which buffers are made visible to the device: a line of the cache if it has more than 64 bytes, and
otherwise 64, which are whole lines too. A line divides 256 bytes, so there are no others. -/
def unitOf (sharing : Sharing) : Nat := match sharing with
  | .lines n => if n = 128 then 128 else if n = 256 then 256 else 64
  | .same => 64

/-- The whole units around a range. -/
def units (unit : Nat) (s : Span) : Span := ⟨s.start / unit * unit, (s.start % unit + s.length + (unit - 1)) / unit * unit⟩

/-- The caller wants something. -/
def submit (c : Config) (s : State) (q : Job) : Answer :=
  let refused : Answer := (s, [], [.refused q])
  if s.phase ≠ running ∨ most ≤ s.serial then refused
  else match q with
    | .receive b =>
      let k := c.shareOf b.start
      if c.data ≤ b.start ∧ k < c.shares ∧ b.start = c.data + c.buffer * k ∧ b.length = c.buffer ∧ ¬ s.Lent k ∧
          s.receiving < c.receives then
        let i := round (s.receive + s.receiving) c.receives
        ({ s.lend i k 0 0 with receiving := s.receiving + 1 },
          [.clean b, .store (c.place i) (c.words (low b.start + if i + 1 = c.receives then 2 else 0) 0 (high b.start)) 0,
            .write control goes],
          [.accepted s.serial q])
      else refused
    | .send b =>
      let k := c.shareOf b.start
      if c.data ≤ b.start ∧ k < c.shares ∧ b.start + b.length ≤ c.data + c.buffer * k + c.buffer ∧ 14 ≤ b.length ∧
          b.length ≤ 1514 ∧ ¬ s.Lent k ∧ s.sending < c.sends then
        let i := round (s.send + s.sending) c.sends
        ({ s.lend (256 + i) k b.length (later s.now c.limit) with
            sending := s.sending + 1, rest := min s.rest (later s.now 1000) },
          [.clean (units (unitOf c.memory.buffers) b),
            .store (c.place (c.receives + i))
              (c.words (low b.start) (0x8000 + b.length + if i + 1 = c.sends then 2 ^ 30 else 0) (high b.start)) 1,
            .write control kicks],
          [.accepted s.serial q])
      else refused

/-! ## Frames -/

/-- Nothing more to look at in the rings. -/
def rests (s : State) : Answer :=
  (s.settled, (if s.sending = 0 then [] else [.write control kicks]) ++ if s.look ≤ s.now then [.read status] else [], [])

/-- Looks at the oldest request to receive. -/
def nextReceive (c : Config) (s : State) : Answer :=
  if s.receiving = 0 then rests s else (s, [.load (c.place s.receive) 2 0], [])

/-- Looks at the oldest request to send, or to receive. -/
def nextSend (c : Config) (s : State) : Answer :=
  if s.sending = 0 then nextReceive c s else (s, [.load (c.place (c.receives + s.send)) 2 1], [])

/-- The same call, with these actions before it and this news. -/
def Answer.after (a : Answer) (actions : List Action) (news : List (News Job)) : Answer := (a.1, actions ++ a.2.1, news)

/-- The descriptor of the oldest request was read. -/
def loaded (c : Config) (s : State) (at_ : Nat) (words : List Nat) (first : Nat) : Answer :=
  match words with
  | [a, b] =>
    if s.phase ≠ running then quiet s
    else if first = 1 ∧ s.sending ≠ 0 ∧ at_ = c.place (c.receives + s.send) then
      let x := s.slots (256 + s.send)
      if ¬ bit b 31 then nextReceive c s
      -- The controller gave up on this frame, and sends no other until it is started again.
      else if bits b 26 4 ≠ 0 then fail c s
      else (nextSend c { s.mark x.share 0 with
          send := round (s.send + 1) c.sends, sending := s.sending - 1 }).after [] (closed x.ticket (some x.length))
    else if first = 0 ∧ s.receiving ≠ 0 ∧ at_ = c.place s.receive then
      let x := s.slots s.receive
      if ¬ bit a 0 then rests s
      else (nextReceive c { s.mark x.share 0 with
          receive := round (s.receive + 1) c.receives, receiving := s.receiving - 1 }).after
        [.refresh (c.share x.share)] (closed x.ticket (Ethernet.accept c.buffer (claim b)))
    else quiet s
  | _ => quiet s

/-- The interrupts were read. -/
def interrupted (c : Config) (s : State) (v : Nat) : Answer :=
  if s.phase = pointing ∧ s.step = c.queues + 1 then
    ({ s with phase := running, asked := 0, look := later s.now 1000000, rest := later s.now 1000000 },
      [.write enable 0x8f2, .write control goes], [])
  else if s.phase = running then
    -- Bits 4 to 6: sending failed. Bit 11: the memory did.
    if bits v 4 3 ≠ 0 ∨ bit v 11 then fail c s
    else (nextSend c s).after (if c.clears then [] else [.write interrupts (low v)]) []
  else quiet s

/-- A register was read. -/
def heard (c : Config) (s : State) (register v : Nat) : Answer :=
  if register = status then ready c s v
  else if register = interrupts then interrupted c s v
  else if register = management then told c s v
  else if register = control then
    if s.phase = halting then if v = talks then ask { s with step := 1 } transmitStatus else again s
    else quiet s
  else if register = transmitStatus then halted c s v
  else quiet s

/-! ## Time -/

/-- It is now this late. -/
def tick (c : Config) (s : State) (now : Nat) : Answer :=
  let s := { s with now := max now s.now }
  if s.phase = off then fail c s
  else if s.phase = running then
    if s.sending ≠ 0 ∧ (s.slots (256 + s.send)).due ≤ s.now then fail c s
    else ask { s with rest := later s.now 1000 } interrupts
  else ask { s with rest := later s.now 1000 } (if s.phase = halting then control else status)

/-- One call. -/
def step (c : Config) (s : State) (i : Input Job) : Answer :=
  match i with
  | .submit q => submit c s q
  | .register r v => heard c s r v
  | .words a ws first => loaded c s a ws first
  | .time now => tick c s now

/-- The driver. -/
abbrev port : Port where
  State := State
  start := start
  step := step
  wake := wake
  accept := Ethernet.accept

/-! ## The driver as words

The core works on 3232 words that belong to its caller and that no device can reach. This part says what they mean, so
that the theorem about the core is about every content that they can have.

| Words | Hold |
|---|---|
| 0 to 7 | the reader's, see `OdoDrive.Actions` |
| 8 to 29 | what is known of the controller and its memory: `configOf` |
| 30 to 46 | the fields of `State`, in their order, without the requests and the marks |
| 56 | the answer: 1 if there is one |
| 57 to 59 | the news: its kind, and two numbers |
| 64 to 68 | the call: what it is, and its numbers |
| 72 to 87 | the fixes of the link chip, four words each |
| 96 to 159 | the list of actions |
| 160 to 2207 | the requests, four words each |
| from 2208 on | the marks |
-/

/-- How many words there are. -/
abbrev room : Nat := 3232

/-- The configuration in some words. -/
def configOf (words : Nat → UInt64) : Config where
  memory :=
    { grant := ⟨⟨(words 8).toNat, (words 9).toNat⟩, [⟨(words 28).toNat, (words 29).toNat⟩]⟩
      addressBits := (words 12).toNat
      rings := sharingOf (words 10).toNat
      buffers := sharingOf (words 11).toNat }
  wide := words 13 = 1
  queues := (words 14).toNat
  ahead := (words 15).toNat
  clears := words 16 = 1
  bus := (words 17).toNat
  hasPins := words 18 = 1
  pins := (words 19).toNat
  chip := (words 20).toNat
  divider := (words 21).toNat
  fixes := (List.range (words 22).toNat).map fun i =>
    ⟨(words (72 + 4 * i)).toNat % 32, (words (73 + 4 * i)).toNat, (words (74 + 4 * i)).toNat, (words (75 + 4 * i)).toNat⟩
  receives := (words 23).toNat
  sends := (words 24).toNat
  buffer := (words 25).toNat
  shares := (words 26).toNat
  limit := (words 27).toNat

/-- The request with this number in some words. -/
def slotOf (words : Nat → UInt64) (key : Nat) : Slot where
  ticket := (words (160 + 4 * key)).toNat
  share := (words (161 + 4 * key)).toNat % 1024
  length := (words (162 + 4 * key)).toNat
  due := (words (163 + 4 * key)).toNat

/-- The driver's memory in some words. -/
def stateOf (words : Nat → UInt64) : State where
  phase := (words 30).toNat
  step := (words 31).toNat
  now := (words 32).toNat
  rest := (words 33).toNat
  look := (words 34).toNat
  asked := (words 35).toNat
  talk := (words 36).toNat
  value := (words 37).toNat
  link := (words 38).toNat
  offer := (words 39).toNat
  mode := (words 40).toNat
  serial := (words 41).toNat
  since := (words 42).toNat
  receive := (words 43).toNat
  receiving := (words 44).toNat
  send := (words 45).toNat
  sending := (words 46).toNat
  slots key := if key < 512 then slotOf words key else .empty
  marks share := if share < 1024 then (words (2208 + share)).toNat else 0

/-- The numbers in the words fit together, so that they can say something at all. -/
def Shaped (words : Nat → UInt64) : Prop :=
  let n := fun i => (words i).toNat
  (n 8 ≤ 2 ^ 64 - 2 ^ 18 ∧ n 28 ≤ 2 ^ 64 - 2 ^ 25 ∧ n 14 ≤ 8 ∧ n 17 ≤ 2 ∧ n 19 < 2 ^ 32 ∧ n 20 < 32 ∧ n 21 < 8 ∧ n 22 ≤ 4 ∧
    n 23 ≤ 256 ∧ n 24 ≤ 256 ∧ (64 ≤ n 25 ∧ n 25 ≤ 64 * 255) ∧ n 26 ≤ 1024 ∧ n 25 % 64 = 0 ∧ n 28 % 64 = 0) ∧
  (n 36 < 32 ∧ n 41 ≤ most ∧ n 43 < n 23 ∧ n 44 ≤ n 23 ∧ n 45 < n 24 ∧ n 46 ≤ n 24)

instance (words : Nat → UInt64) : Decidable (Shaped words) := inferInstanceAs (Decidable (_ ∧ _))

/-- The call in some words. -/
def callOf (words : Nat → UInt64) : Option (Input Job) :=
  let n := fun i => (words i).toNat
  match n 64 with
  | 0 => some (.time (n 65))
  | 1 => some (.register (n 65) (n 66))
  | 2 => some (.words (n 65) [n 67, n 68] (n 66))
  | 3 => some (.submit (.receive ⟨n 65, n 66⟩))
  | 4 => some (.submit (.send ⟨n 65, n 66⟩))
  | _ => none

/-- The news in some words. The request that it may be about is the one in the call. Kinds 3 and 4 are about all requests,
of which there are so many to receive and to send. -/
def newsOf (words : Nat → UInt64) (q : Job) : List (News Job) :=
  let a := (words 58).toNat
  let b := (words 59).toNat
  match (words 57).toNat with
  | 0 => []
  | 1 => [.accepted a q]
  | 2 => [.refused q]
  | 3 => (tickets (configOf words) (stateOf words) a b).map fun k => .finished k none
  | 4 => (tickets (configOf words) (stateOf words) a b).map .returned
  | 5 => closed a none
  | _ => closed a (some b)

/-- The request in a call. -/
def asked : Input Job → Job
  | .submit q => q
  | _ => .receive ⟨0, 0⟩

/-- What a call has to answer to some words: the configuration, which stays, the new state, the actions and the news.
`none` if the words are not a driver's, or the call is none. -/
def stepped (words : Nat → UInt64) : Option (Config × Answer) :=
  match callOf words with
  | some i => if Shaped words then some (configOf words, step (configOf words) (stateOf words) i) else none
  | none => none

end OdoDrive.Gem
