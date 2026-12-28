-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Spec

/-!
# The xHCI driver

What the driver does, as one function: `step` takes a state and what the driver is told, and gives the next
state, the actions and the news. The compiled core answers the same (`Refinement`), and the promises of
`OdoDrive.Promises.Spec` hold for it (`Theorems`).

**It is loop-free.** One call does one small thing. If the next one can follow at once, the list ends with a
question to the controller, whose answer is the next call. So the work of a call has a bound that nobody can
raise, and a long piece of work, such as clearing memory, is many calls.

**The memory** begins with the pages that the controller keeps for itself. After them, at `base`:

| From | Holds |
|---|---|
| 0 | the array of device contexts, one address for each slot |
| 2048 | the command ring: one command and a link back to it |
| 2112 | the table with the one segment of the event ring |
| 2560 | the event ring, of 32 events |
| 3072 | the array of scratchpad pages |
| 4096 × slot | the input context of that slot |
| 4096 × slot + 3072 + 64 × lane | the ring of one endpoint: three entries or one, and a link back |
| 4096 × (slots + 1) + 2048 × slot | the device context of that slot |

**A lane** is one endpoint of one slot: 0 is the control endpoint, 1 and 2 are endpoints that send by
interrupts or move data in bulk. It has one ring, one share of the memory for buffers, and at most one request. The two last
ones can have a large buffer too, one for both, and only one of them at a time gets it. So two requests can
never meet, in any ring or buffer, and no request is ever searched for.

**A failure** of a lane ends its request and closes the lane until the slot is given back. If the controller
itself fails, or stops to answer, everything ends: the driver stops it, waits until it says that it stands
still, gives all buffers back, and starts it again.
-/

namespace OdoDrive.Xhci

/-! ## Places -/

/-- The events of the ring. -/
abbrev events : Nat := 32

/-- Where the driver's own part of the memory begins. -/
def Config.base (c : Config) : Nat := c.memory.grant.rings.start + c.page * c.scratchpads

/-- The first address for buffers. -/
def Config.data (c : Config) : Nat := match c.memory.grant.buffers with
  | b :: _ => b.start
  | [] => 0

/-- The input context of a slot. -/
def Config.input (c : Config) (slot : Nat) : Nat := c.base + 4096 * slot

/-- The ring of a lane. -/
def Config.ring (c : Config) (slot lane : Nat) : Nat := c.base + 4096 * slot + 3072 + 64 * lane

/-- The device context of a slot. -/
def Config.device (c : Config) (slot : Nat) : Nat := c.base + (c.slots + 1) * 4096 + 2048 * slot

/-- Where the share of a lane begins in the memory for buffers. -/
def shareStart (lane : Nat) : Nat := if lane = 0 then 0 else 256 + 256 * lane

/-- How long it is. -/
def shareLength (lane : Nat) : Nat := if lane = 0 then 512 else 256

/-- The share of a lane in the memory for buffers. -/
def Config.share (c : Config) (slot lane : Nat) : Span :=
  ⟨c.data + 1024 * slot + shareStart lane, shareLength lane⟩

/-- How long a large buffer may be. One entry of a ring names no more, and may not cross a multiple of it. -/
abbrev windowLength : Nat := 65536

/-- The large buffer of a slot. Its two endpoints share it, so only one of them can use it at a time. -/
def Config.window (c : Config) (slot : Nat) : Span := ⟨c.data + 65536 * slot, windowLength⟩

/-- Whether a buffer of this length has to be the large one. -/
def Config.Big (c : Config) (lane length : Nat) : Prop := c.large = true ∧ lane ≠ 0 ∧ shareLength lane < length

instance (c : Config) (lane length : Nat) : Decidable (c.Big lane length) := inferInstanceAs (Decidable (_ ∧ _))

/-- Where a buffer of this length begins that a lane is given, and how long it can be at most. -/
def Config.place (c : Config) (slot lane length : Nat) : Span :=
  if c.Big lane length then c.window slot else c.share slot lane

/-! ## Words -/

/-- The low half of an address. -/
def low (a : Nat) : Nat := a % 2 ^ 32
/-- The high half. -/
def high (a : Nat) : Nat := a / 2 ^ 32

/-- What a cell of 16 bytes holds at the start, by its place after `base`. -/
def initial (c : Config) (cell : Nat) : List Nat :=
  let page := cell / 256
  let inside := cell % 256
  if page = 0 then
    if inside < 128 then
      let first := if inside = 0 then (if c.scratchpads = 0 then 0 else c.base + 3072)
        else if 2 * inside ≤ c.slots then c.device (2 * inside) else 0
      let second := if 2 * inside + 1 ≤ c.slots then c.device (2 * inside + 1) else 0
      [low first, high first, low second, high second]
    else if inside = 132 then [low (c.base + 2560), high (c.base + 2560), events, 0]
    else if 192 ≤ inside then
      let pad := fun n => if n < c.scratchpads then c.memory.grant.rings.start + c.page * n else 0
      let n := 2 * (inside - 192)
      [low (pad n), high (pad n), low (pad (n + 1)), high (pad (n + 1))]
    else [0, 0, 0, 0]
  else if page ≤ c.slots ∧ inside < 132 ∧ inside % (c.context / 16) = 0 then
    [0, 0, low (c.ring page 0) + 1, high (c.ring page 0)]
  else [0, 0, 0, 0]

/-- How many steps it takes to fill the memory, with four cells each. -/
def Config.fills (c : Config) : Nat := (c.slots + 1) * 96

/-! ## The state -/

/-- One endpoint of one slot. -/
structure Lane where
  /-- 0: closed. 1: open and idle. 2: with a request. 3: the request is over, but the device still has to
  confirm it. 4: failed, or its device got no address. 5: failed, and the controller may still use the buffer. In lane 3 of a slot, which is
  no endpoint, 1 says that the slot is in use. -/
  mode : Nat
  /-- The cycle bit of its next entries. -/
  cycle : Nat
  /-- The ticket of its request. -/
  ticket : Nat
  /-- How many bytes the request's buffer has. -/
  length : Nat
  /-- The endpoint's number for the doorbell. -/
  door : Nat
  deriving DecidableEq

/-- A lane at the start. -/
def Lane.fresh : Lane := ⟨0, 1, 0, 0, 0⟩

/-- The controller has been told to stand still. The driver waits until it does, and takes the buffers back. -/
abbrev halting : Nat := 0
/-- The controller resets itself. -/
abbrev resetting : Nat := 1
/-- It has done so, and is not ready yet. -/
abbrev waking : Nat := 2
/-- The driver fills the memory. -/
abbrev filling : Nat := 3
/-- The controller has been told to run. The driver waits until it does. -/
abbrev starting : Nat := 4
/-- The controller runs. -/
abbrev running : Nat := 5
/-- Nothing has happened yet. -/
abbrev off : Nat := 6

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
  /-- The work with a limit that is open. 0: none. 1: a command. 2: an Address Device that waits for its
  context to be cleared. 3: a command that is being stopped. 4: the reset of a port. 5: a control transfer. 6: a
  control transfer that is over, but not confirmed. -/
  work : Nat
  /-- When it has to be over. -/
  due : Nat
  /-- The type of the command. -/
  kind : Nat
  /-- The slot that the work is for, or the place of the port. -/
  slot : Nat
  /-- The ticket of a command or a reset. -/
  ticket : Nat
  /-- How far the clearing is, or the stopping of a slot's endpoints. -/
  cleared : Nat
  /-- What the command tells about the device. -/
  shape : Shape
  /-- The cycle bit of the next command. -/
  cycle : Nat
  /-- The next event to look at. -/
  turn : Nat
  /-- The cycle bit that it has when it is new. -/
  lap : Nat
  /-- How many events may still be handled in one go. -/
  batch : Nat
  /-- How many ports are still to be looked at. -/
  look : Nat
  /-- How many tickets were given out. -/
  serial : Nat
  /-- The slot that the last Enable Slot gave. -/
  given : Nat
  /-- What was just seen: the place of a port, plus 1, or 0 for nothing. -/
  port : Nat
  /-- And its status. -/
  status : Nat
  /-- The lanes: that of an endpoint has the number 4 × slot + lane. -/
  lanes : Nat → Lane

/-- No command says anything about a device. -/
def Shape.empty : Shape := ⟨(0, 0, 0), 0, ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩

/-- The driver at the start. Its first call stops the controller. -/
def start (_ : Config) : State where
  phase := off
  step := 0
  now := 0
  rest := 0
  work := 0
  due := 0
  kind := 0
  slot := 0
  ticket := 0
  cleared := 0
  shape := .empty
  cycle := 1
  turn := 0
  lap := 1
  batch := 0
  look := 0
  serial := 0
  given := 0
  port := 0
  status := 0
  lanes := fun _ => .fresh

/-- What a call gives. -/
abbrev Answer : Type := State × List Action × List (News Work)

/-- Another lane at this number. -/
def State.set (s : State) (key : Nat) (l : Lane) : State :=
  { s with lanes := fun k => if k = key then l else s.lanes k }

/-- A time so late that it never comes. -/
abbrev never : Nat := 2 ^ 64 - 1

/-- So long after a time, but not after `never`. -/
def later (time wait : Nat) : Nat := min (time + wait) never

/-- When the caller has to call again. -/
def wake (s : State) : Nat := if s.work = 0 then s.rest else min s.rest s.due

/-! ## Small steps -/

/-- Nothing to do. -/
def quiet (s : State) : Answer := (s, [], [])

/-- Asks for a register, and does nothing else. -/
def ask (s : State) (register : Nat) : Answer := (s, [.read register], [])

/-- What was read says that it is too early. The driver looks again after a millisecond. -/
def again (s : State) : Answer := quiet { s with rest := later s.now 1000 }

/-- The news that a request is over that has no buffers, or whose buffers are free. -/
def closed (ticket : Nat) (moved : Option Nat) : List (News Work) :=
  [.finished ticket moved, .returned ticket]

/-- What becomes of the open work, if it has a limit, when the driver gives it up: the state without it, and the
news. -/
def giveUp (s : State) : State × List (News Work) :=
  let key := 4 * s.slot
  let l := s.lanes key
  let s' := { s with work := 0 }
  if s.work = 1 ∨ s.work = 2 ∨ s.work = 4 then (s', closed s.ticket none)
  else if s.work = 5 then (s'.set key { l with mode := 5 }, [.finished l.ticket none])
  else if s.work = 6 then (s'.set key { l with mode := 4 }, [])
  else (s', [])

/-- The controller has failed. Everything ends, and it has to stand still first. -/
def fail (s : State) : Answer :=
  let (s, news) := giveUp s
  ({ s with phase := halting, step := 0, rest := later s.now 1000, look := 0 },
    [.write usbCommand 0, .read usbStatus], news)

/-- The news when a lane is closed and its buffer is free. -/
def freed (l : Lane) : List (News Work) :=
  if l.mode = 2 then closed l.ticket none else if l.mode = 5 then [.returned l.ticket] else []

/-- After the events: looks at the next port, if any is left to look at. -/
def onward (c : Config) (s : State) (before : List Action) : Answer :=
  if s.look = 0 then (s, before, [])
  else (s, before ++ [.read (portStatus (c.ports.getD (s.look - 1) 1))], [])

/-- The address of the event to look at next. -/
def Config.event (c : Config) (turn : Nat) : Nat := c.base + 2560 + 16 * turn

/-! ## The start -/

/-- Told to the controller when the memory is filled. The last write lets it run.

Some controllers read the table of segments when the low half of its address is written, others with the high half, and before
they run. So the address is there before the table has a segment, and then both halves are written once more. -/
def begin (c : Config) (s : State) : Answer :=
  ({ s with phase := starting, cycle := 1, turn := 0, lap := 1, look := c.ports.length },
    [.write configure c.slots,
      .write arrayLow (low c.base), .write arrayHigh (high c.base),
      .write commandLow (low (c.base + 2048) + 1), .write commandHigh (high (c.base + 2048)),
      .write dequeueLow (low (c.event 0)), .write dequeueHigh (high (c.event 0)),
      .write (tableHigh 0) (high (c.base + 2112)), .write (tableLow 0) (low (c.base + 2112)),
      .write (segments 0) 1,
      .write (tableLow 0) (low (c.base + 2112)), .write (tableHigh 0) (high (c.base + 2112)),
      .write management 3, .write usbCommand 5, .read usbStatus], [])

/-- Four cells of the memory get what `words` says. -/
def store4 (at_ : Nat) (words : Nat → List Nat) : List Action :=
  [.store at_ (words 0) 3, .store (at_ + 16) (words 1) 3, .store (at_ + 32) (words 2) 3,
    .store (at_ + 48) (words 3) 3]

/-- The driver hears whether the controller stands still, is ready, or is in order. -/
def status (c : Config) (s : State) (v : Nat) : Answer :=
  if s.phase = halting then
    if bit v 0 then
      let s' := s.set s.step .fresh
      if s.step < 4 * c.slots + 3 then
        ({ s' with step := s.step + 1 }, [.read usbStatus], freed (s.lanes s.step))
      else ({ s' with phase := resetting }, [.write usbCommand 2, .read usbCommand], freed (s.lanes s.step))
    else again s
  else if s.phase = waking then
    if bit v 11 then again s else ask { s with phase := filling, step := 0 } usbStatus
  else if s.phase = filling then
    if s.step < c.fills then
      ({ s with step := s.step + 1 },
        store4 (c.base + 64 * s.step) (fun i => initial c (4 * s.step + i)) ++ [.read usbStatus], [])
    else begin c s
  else if s.phase = starting ∧ bit v 0 then again s
  else if s.phase = starting ∨ s.phase = running then
    -- Bit 0: it stands still. Bit 2: the memory failed. Bit 12: the controller failed.
    if bit v 0 ∨ bit v 2 ∨ bit v 12 then fail s
    else ({ s with phase := running, batch := events, rest := never },
      [.write usbStatus 0x18, .write management 3, .load (c.event s.turn) 4 3], [])
  else quiet s

/-! ## Requests -/

/-- The last words of a ring's entry. `flags` are the bits below the type, without the cycle bit. -/
def last (type flags cycle : Nat) : Nat := 1024 * type + flags + cycle

/-- The link back to the first entry, which turns the cycle bit over. It is written together with a request whose entries
have this cycle bit, and gets the other one: that is what the controller looks for if it still stands at the link from the
time before. After the request it stops there, because it then looks for this bit. -/
def link (at_ cycle : Nat) : List Nat := [low at_, high at_, 0, last 6 2 (1 - cycle)]

/-- Writes a command to its ring and rings the bell. `before` comes first. -/
def command (c : Config) (s : State) (words : List Nat) (before : List Action) : State × List Action :=
  ({ s with work := 1, cycle := 1 - s.cycle },
    before ++ [.store (c.base + 2064) (link (c.base + 2048) s.cycle) 3, .store (c.base + 2048) words 3,
      .write (doorbell 0) 0])

/-- The context of an endpoint: how it is asked, its largest packet and the ring of its lane. The first word of the second
half says how much it moves: at most in one of its turns, if it has turns, and on the average in one entry. -/
def Config.endpoint (c : Config) (at_ slot lane : Nat) (e : Endpoint) (cycle : Nat) : List Action :=
  [.store at_ [65536 * (e.interval % 256), 65536 * (e.packet % 65536) + 256 * (e.burst % 256) + 8 * (e.type % 8) + 6,
      low (c.ring slot lane) + cycle, high (c.ring slot lane)] 3,
    .store (at_ + 16) [if e.type = 2 ∨ e.type = 6 then 3072 else 65536 * (e.packet % 65536) + 8, 0, 0, 0] 3]

/-- What a command for a device needs in the input context. The flags come last. -/
def contexts (c : Config) (s : State) : List Action :=
  let q := s.shape
  let at_ := c.input s.slot
  let cycle := fun e => (s.lanes (4 * s.slot + e)).cycle
  let one := c.endpoint (at_ + 2 * c.context) s.slot 0 ⟨1, 0, q.packet, 4, 0⟩ (cycle 0)
  let slot : List Action := [.store (at_ + c.context)
    [q.slot.1 % 2 ^ 32, q.slot.2.1 % 2 ^ 32, q.slot.2.2 % 2 ^ 32, 0] 3]
  let flags := fun n : Nat => ([.store at_ [0, n, 0, 0] 3] : List Action)
  if s.kind = 11 then slot ++ one ++ flags 3
  else if s.kind = 13 then one ++ flags 2
  else if s.kind = 12 then
    slot ++
      c.endpoint (at_ + (q.first.number + 1) * c.context) s.slot 1 q.first (cycle 1) ++
      (if q.second.number = 0 then [] else
        c.endpoint (at_ + (q.second.number + 1) * c.context) s.slot 2 q.second (cycle 2)) ++
      flags (low (1 + 2 ^ q.first.number + if q.second.number = 0 then 0 else 2 ^ q.second.number))
  else []

/-- The endpoint that a command is about. Only one of type 15 is about one: Stop Endpoint, for the lane `cleared`. -/
def State.target (s : State) : Nat := if s.kind = 15 then (s.lanes (4 * s.slot + s.cleared % 4)).door % 32 else 0

/-- Gives the controller the command that the state names. -/
def send (c : Config) (s : State) : State × List Action :=
  let p := if s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15 then 0 else c.input s.slot
  command c s [low p, high p, 0, last s.kind 0 s.cycle + 2 ^ 16 * s.target + 2 ^ 24 * s.slot] (contexts c s)

/-- The next lane to stop, from `cleared` on, or 3 if none is left. Every lane that was opened is stopped, also one without
a request: that costs one more command when a device goes, and nobody has to know whether its endpoint is at work. -/
def State.unstopped (s : State) : Nat :=
  let open_ := fun e => s.cleared ≤ e ∧ (s.lanes (4 * s.slot + e)).mode ≠ 0
  if open_ 0 then 0 else if open_ 1 then 1 else if open_ 2 then 2 else 3

/-- On the way to give a slot back. The standard leaves open what a controller does that gets a Disable Slot while an endpoint
of the slot is at work, so each of them is stopped first, one after the other (Stop Endpoint, type 15). -/
def closing (c : Config) (s : State) : State × List Action :=
  let e := s.unstopped
  send c { s with cleared := e, kind := if e = 3 then 10 else 15 }

/-- The next ticket for a lane, or for other work with the number 0. -/
def State.fresh (s : State) (key : Nat) : Nat := 256 * s.serial + key

/-- A request for work with a limit that is no transfer. -/
def opened (c : Config) (s : State) (work kind slot : Nat) (shape : Shape) : State :=
  { s with work, kind, slot, shape, ticket := s.fresh 0, serial := s.serial + 1, cleared := 0
           due := later s.now c.limit }

/-- Whether an endpoint can be one that a command describes. -/
def Endpoint.good (e : Endpoint) : Prop := (2 ≤ e.number ∧ e.number < 32) ∧ (e.type = 2 ∨ e.type = 6 ∨ e.type = 7)

instance (e : Endpoint) : Decidable e.good := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether the driver can carry out this command now. -/
def Allowed (c : Config) (s : State) (kind slot : Nat) (q : Shape) : Prop :=
  let mode := fun e => (s.lanes (4 * slot + e)).mode
  (q.first.number < 32 ∧ q.second.number < 32) ∧ if kind = 9 then slot = 0
  else (1 ≤ slot ∧ slot ≤ c.slots) ∧
    (kind = 10 ∨ mode 3 = 1 ∧
      (kind = 11 ∧ mode 0 = 0 ∨ kind = 13 ∧ mode 0 = 1 ∨
        kind = 12 ∧ mode 0 = 1 ∧ mode 1 = 0 ∧ mode 2 = 0 ∧ q.first.good ∧
          (q.second.number = 0 ∨ q.second.good ∧ q.second.number ≠ q.first.number)))

instance (c : Config) (s : State) (kind slot : Nat) (q : Shape) : Decidable (Allowed c s kind slot q) := by
  unfold Allowed; infer_instance

/-- The entries of a control transfer, the first one last, since it hands over the others. There are always three before
the link, so that the controller always waits at the same place. Without data the first only leads on to the next. -/
def control (at_ cycle setup : Nat) : Option Span → List Action
  | some b =>
    [.store (at_ + 48) (link at_ cycle) 3,
      .store (at_ + 32) [0, 0, 0, last 4 32 cycle] 3,
      .store (at_ + 16) [low b.start, high b.start, b.length, last 3 (65536 + 32 + 4) cycle] 3,
      .store at_ [low setup, high setup, 8, last 2 (3 * 65536 + 64) cycle] 3]
  | none =>
    [.store (at_ + 48) (link at_ cycle) 3,
      .store (at_ + 32) [0, 0, 0, last 4 (65536 + 32) cycle] 3,
      .store (at_ + 16) [low setup, high setup, 8, last 2 64 cycle] 3,
      .store at_ [low (at_ + 16), high (at_ + 16), 0, last 6 0 cycle] 3]

/-- The entries of a transfer that has only data. -/
def interrupt (at_ cycle : Nat) (b : Span) : List Action :=
  [.store (at_ + 16) (link at_ cycle) 3,
    .store at_ [low b.start, high b.start, b.length, last 1 (32 + 4) cycle] 3]

/-- So many requests may be made. At a million each second they last for a thousand years, and every ticket has
room in 64 bits. -/
abbrev tickets : Nat := 2 ^ 55

/-- How long a transfer's buffer is. -/
def lengthOf : Option Span → Nat
  | some b => b.length
  | none => 0

/-- Whether the large buffer of a slot is with the other of its two endpoints. -/
def State.Shut (s : State) (slot lane : Nat) : Prop :=
  let mode := (s.lanes (4 * slot + (3 - lane))).mode
  mode = 2 ∨ mode = 5

instance (s : State) (slot lane : Nat) : Decidable (s.Shut slot lane) := inferInstanceAs (Decidable (_ ∨ _))

/-- The caller wants something. -/
def submit (c : Config) (s : State) (q : Work) : Answer :=
  let refused : Answer := (s, [], [.refused q])
  if s.phase ≠ running ∨ tickets ≤ s.serial then refused
  else match q with
    | .command kind slot shape =>
      if s.work = 0 ∧ Allowed c s kind slot shape then
        let k := s.fresh 0
        if kind = 10 ∧ (s.lanes (4 * slot + 3)).mode ≠ 1 then
          -- The slot is not in use, so there is nothing to give back.
          ({ s with serial := s.serial + 1 }, [], .accepted k q :: closed k (some 0))
        else if kind = 11 then
          (opened c s 2 kind slot shape, [.read usbStatus], [.accepted k q])
        else
          let s := opened c s 1 kind slot shape
          let (s, actions) := if kind = 10 then closing c s else send c s
          (s, actions, [.accepted k q])
      else refused
    | .reset place =>
      if s.work = 0 ∧ place < c.ports.length then
        -- Bit 4 resets the port, bit 9 keeps its power on.
        (opened c s 4 0 place .empty, [.write (portStatus (c.ports.getD place 1)) 0x210],
          [.accepted (s.fresh 0) q])
      else refused
    | .transfer slot lane setup data =>
      let key := 4 * slot + lane
      let l := s.lanes key
      let length := lengthOf data
      let share := c.place slot lane length
      -- Nothing is asked of a device while a command for its slot is open.
      let good : Prop := (1 ≤ slot ∧ slot ≤ c.slots ∧ lane < 3 ∧ l.mode = 1 ∧ ¬ (s.work = 1 ∧ s.slot = slot)) ∧
        (∀ b, data = some b → b.start = share.start ∧ 1 ≤ b.length ∧ b.length ≤ share.length) ∧
        (c.Big lane length → ¬ s.Shut slot lane)
      let taken := { s.set key { l with mode := 2, cycle := 1 - l.cycle, ticket := s.fresh key, length } with
        serial := s.serial + 1 }
      match setup, data with
      | some setup, _ =>
        if good ∧ lane = 0 ∧ s.work = 0 ∧ setup < 2 ^ 64 then
          ({ taken with work := 5, slot, due := later s.now c.limit },
            .clean ⟨share.start, length⟩ :: control (c.ring slot 0) l.cycle setup data ++ [.write (doorbell slot) 1],
            [.accepted (s.fresh key) q])
        else refused
      | none, some b =>
        if good ∧ lane ≠ 0 then
          (taken, .clean b :: interrupt (c.ring slot lane) l.cycle b ++ [.write (doorbell slot) l.door],
            [.accepted (s.fresh key) q])
        else refused
      | none, none => refused

/-! ## Events -/

/-- An endpoint has news, by the entry of its ring that the event names. -/
def transferred (c : Config) (s : State) (slot lane entry code left : Nat) : Answer :=
  let key := 4 * slot + lane
  let l := s.lanes key
  let good := code = 1 ∨ code = 13
  let free := { s with work := if lane = 0 then 0 else s.work }
  let share : Action := .refresh ⟨(c.place slot lane l.length).start, l.length⟩
  if l.mode = 2 then
    if l.length ≠ 0 ∧ entry = (if lane = 0 then 1 else 0) then
      let moved := if good ∧ left ≤ l.length then some (l.length - left) else none
      if good ∧ lane = 0 then
        ({ s with work := 6 }.set key { l with mode := 3 }, [share], closed l.ticket moved)
      else (free.set key { l with mode := if good then 1 else 4 }, [share], closed l.ticket moved)
    else if l.length = 0 ∧ entry = 2 then
      (free.set key { l with mode := if code = 1 then 1 else 4 }, [],
        closed l.ticket (if code = 1 then some 0 else none))
    else (free.set key { l with mode := 5 }, [], [.finished l.ticket none])
  else if l.mode = 3 ∧ entry = 2 then
    quiet (free.set key { l with mode := if code = 1 then 1 else 4 })
  else quiet s

/-- Opens a lane if the device has its endpoint. -/
def State.opens (s : State) (key door : Nat) : State :=
  if door = 0 then s else s.set key { s.lanes key with mode := 1, door }

/-- The command is over. -/
def completed (c : Config) (s : State) (code slot : Nat) : Answer :=
  let s' := { s with work := 0 }
  let over := fun s moved => ((s, [], closed s.ticket moved) : Answer)
  let mode := fun e => (s.lanes (4 * slot + e)).mode
  let key := 4 * s.slot
  if s.kind = 9 then
    if code ≠ 1 then over s' none
    else if 1 ≤ slot ∧ slot ≤ c.slots ∧ mode 0 = 0 ∧ mode 1 = 0 ∧ mode 2 = 0 ∧ mode 3 = 0 then
      over ({ s' with given := slot }.set (4 * slot + 3) { s.lanes (4 * slot + 3) with mode := 1 }) (some 0)
    -- It gives a slot that is in use, or that there is not.
    else fail s
  else if s.kind = 10 then
    -- A slot that it does not take back stays open to its device.
    if code ≠ 1 then fail s
    else
      let close := fun (s : State) e => s.set (key + e) { s.lanes (key + e) with mode := 0 }
      (close (close (close (close s' 0) 1) 2) 3, [],
        freed (s.lanes (key + 0)) ++ freed (s.lanes (key + 1)) ++ freed (s.lanes (key + 2)) ++
          closed s.ticket (some 0))
  else if s.kind = 15 then
    -- 1: the endpoint was stopped. 12: the device has none like it. 19: it did not run.
    if code = 1 ∨ code = 12 ∨ code = 19 then
      let (s, actions) := closing c { s with cleared := s.cleared + 1 }
      (s, actions, [])
    else fail s
  -- A device that got no address keeps its slot closed: the controller may still use its context and its ring.
  else if code ≠ 1 then over (if s.kind = 11 then s'.set key { s.lanes key with mode := 4 } else s') none
  else if s.kind = 11 then over (s'.opens key 1) (some 0)
  else if s.kind = 12 then
    over ((s'.opens (key + 1) s.shape.first.number).opens (key + 2) s.shape.second.number) (some 0)
  else over s' (some 0)

/-- A new event: its four words. -/
def event (c : Config) (s : State) (a b d e : Nat) : Answer :=
  let type := kind e
  let code := bits d 24 8
  let entry := wide a b
  if type = 32 then
    let place := entry - (c.base + 4096)
    let slot := place / 4096 + 1
    let inside := place % 4096 - 3072
    if ¬ bit e 2 ∧ code ∉ [14, 15, 26, 27, 28] ∧ c.base + 4096 ≤ entry ∧ slot ≤ c.slots ∧
        3072 ≤ place % 4096 ∧ inside < 192 ∧ inside % 16 = 0 then
      transferred c s slot (inside / 64) (inside % 64 / 16) code (bits d 0 24)
    else quiet s
  else if type = 33 then
    if s.work = 1 then
      -- Code 24 is no end of a command. It says that the ring stands still, and nobody asked for that.
      if entry = c.base + 2048 then if code = 24 then fail s else completed c s code (bits e 24 8) else quiet s
    else if s.work = 3 ∧ code = 24 then
      -- Code 25 came before, if a command was stopped: the ring still runs then. Now it stands still, so the driver may say where it goes on. The device got no address.
      ({ s with work := 0, cycle := 1 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := 4 },
        [.store (c.base + 2048) [0, 0, 0, 0] 3, .write commandLow (low (c.base + 2048) + 1),
          .write commandHigh (high (c.base + 2048))], [])
    else quiet s
  else if type = 34 then quiet { s with look := c.ports.length }
  -- The controller has news about itself: it had no room for an event.
  else if type = 37 then fail s
  else quiet s

/-- An event was read. -/
def loaded (c : Config) (s : State) (at_ : Nat) (words : List Nat) (first : Nat) : Answer :=
  if s.phase < filling then quiet s
  else if s.phase ≠ running then fail s
  else match words with
    | [a, b, d, e] =>
      if at_ ≠ c.event s.turn ∨ first ≠ 3 ∨ 2 ^ 32 ≤ a ∨ 2 ^ 32 ≤ b ∨ 2 ^ 32 ≤ d ∨ 2 ^ 32 ≤ e then fail s
      else if e % 2 ≠ s.lap then onward c s []
      else
        let (s, actions, news) := event c s a b d e
        if s.phase ≠ running then (s, actions, news)
        else
          let turn := (s.turn + 1) % events
          let s := { s with turn, lap := if turn = 0 then 1 - s.lap else s.lap, batch := s.batch - 1 }
          let actions := actions ++ [.write dequeueLow (low (c.event turn) + 8),
            .write dequeueHigh (high (c.event turn))]
          if s.batch = 0 then
            let (s, actions, _) := onward c { s with rest := s.now } actions
            (s, actions, news)
          else (s, actions ++ [.load (c.event turn) 4 3], news)
    | _ => fail s

/-! ## Ports -/

/-- A port's status was read. Bit 21 says that a reset is over, and bit 1 that a device can be used there. -/
def looked (c : Config) (s : State) (v : Nat) : Answer :=
  let place := s.look - 1
  let register := portStatus (c.ports.getD place 1)
  let s := { s with look := place, port := place + 1, status := v % 2 ^ 32 }
  -- The changes that were seen are cleared, and the power stays on.
  let seen : List Action := [.write register (512 + 131072 * bits v 17 7)]
  let (s, news) := if s.work = 4 ∧ s.slot = place ∧ bit v 21 then
      ({ s with work := 0 }, closed s.ticket (if bit v 1 then some 0 else none))
    else (s, [])
  let (s, actions, _) := onward c s seen
  (s, actions, news)

/-- A register was read. -/
def heard (c : Config) (s : State) (register v : Nat) : Answer :=
  if register = usbStatus then
    if s.phase = running ∧ s.work = 2 then
      if bit v 2 ∨ bit v 12 then fail s
      else if s.cleared < 32 then
        ({ s with cleared := s.cleared + 1 },
          store4 (c.device s.slot + 64 * s.cleared) (fun _ => [0, 0, 0, 0]) ++ [.read usbStatus], [])
      else
        let (s, actions) := send c s
        (s, actions, [])
    else status c s v
  else if register = usbCommand then
    if s.phase = resetting then
      if bit v 1 then again s else ask { s with phase := waking } usbStatus
    else quiet s
  else if s.phase = running ∧ s.look ≠ 0 ∧ register = portStatus (c.ports.getD (s.look - 1) 1) then looked c s v
  else quiet s

/-! ## Time -/

/-- The driver looks at what it waits for. -/
def poll (s : State) : Answer :=
  if s.phase = off then
    ({ s with phase := halting, step := 0, rest := later s.now 1000 }, [.write usbCommand 0, .read usbStatus], [])
  else if s.phase = resetting then ask { s with rest := later s.now 1000 } usbCommand
  else ask { s with rest := if s.phase = running then never else later s.now 1000 } usbStatus

/-- It is now this late. -/
def tick (c : Config) (s : State) (now : Nat) : Answer :=
  let s := { s with now := max now s.now }
  if s.work = 0 ∨ s.now < s.due then poll s
  else if s.work = 1 ∧ s.kind = 11 then
    -- Only this command waits for a device. Bit 2 stops it, and the others go on.
    ({ s with work := 3, due := later s.now c.limit },
      [.write commandLow (low (c.base + 2048) + 4 + (1 - s.cycle)), .write commandHigh (high (c.base + 2048))],
      closed s.ticket none)
  else if s.work = 1 ∨ s.work = 3 then fail s
  else
    let (s, news) := giveUp s
    let (s, actions, _) := poll s
    (s, actions, news)

/-- One call. -/
def step (c : Config) (s : State) (i : Input Work) : Answer :=
  let s := { s with port := 0 }
  match i with
  | .submit q => submit c s q
  | .register r v => heard c s r v
  | .words a ws first => loaded c s a ws first
  | .time now => tick c s now

/-- The driver. -/
abbrev host : Host where
  State := State
  start := start
  step := step
  wake := wake

/-! ## The driver as words

The core works on 880 words that belong to its caller and that no device can reach. This part says what they mean, so
that the theorem about the core is about every content that they can have.

| Words | Hold |
|---|---|
| 0 to 7 | the reader's, see `OdoDrive.Actions` |
| 8 to 22 | what is known of the controller and its memory: `configOf` |
| 23 | where the driver's own part of the memory begins |
| 24 to 52 | the fields of `State`, in their order, without the lanes |
| 53, 54 | how many bits of an address the chip can use, and whether it keeps upper halves (0 no) |
| 55 | whether each slot has a large buffer (0 no) |
| 56 | the answer: 1 if there is one |
| 57 to 68 | the news: up to four, each with its kind, its ticket and how many bytes |
| 72 to 84 | the call: what it is, and its numbers |
| 96 to 127 | the ports |
| 128 to 787 | the lanes, five words each |
| from 800 on | the list of actions |
-/

/-- How many words there are. -/
abbrev room : Nat := 880

/-- The chip in some words. -/
def chipOf (words : Nat → UInt64) : Chip := ⟨(words 53).toNat, words 54 ≠ 0⟩

/-- The configuration in some words. -/
def configOf (words : Nat → UInt64) : Config where
  memory :=
    { grant := ⟨⟨(words 23).toNat - (words 18).toNat * (words 19).toNat, (words 9).toNat⟩,
        [⟨(words 21).toNat, (words 22).toNat⟩]⟩
      addressBits := (words 12).toNat
      rings := sharingOf (words 10).toNat
      buffers := sharingOf (words 11).toNat }
  chip := chipOf words
  wide := words 13 = 1
  slots := (words 14).toNat
  ports := (List.range (words 15).toNat).map fun i => (words (96 + i)).toNat % 256
  perPort := (words 16).toNat
  context := (words 17).toNat
  page := (words 18).toNat
  scratchpads := (words 19).toNat
  limit := (words 20).toNat
  large := words 55 ≠ 0

/-- An endpoint in three words. The last one holds the largest packet, and from bit 16 and bit 24 on its type and its burst. -/
def endpointOf (number interval more : UInt64) : Endpoint where
  number := number.toNat
  interval := interval.toNat
  packet := more.toNat % 65536
  type := more.toNat / 65536 % 256
  burst := more.toNat / 16777216 % 256

/-- The lane with this number in some words. -/
def laneOf (words : Nat → UInt64) (key : Nat) : Lane where
  mode := (words (128 + 5 * key)).toNat
  cycle := (words (128 + 5 * key + 1)).toNat % 2
  ticket := (words (128 + 5 * key + 2)).toNat
  length := (words (128 + 5 * key + 3)).toNat
  door := (words (128 + 5 * key + 4)).toNat % 256

/-- The driver's memory in some words. -/
def stateOf (words : Nat → UInt64) : State where
  phase := (words 24).toNat
  step := (words 25).toNat
  now := (words 26).toNat
  rest := (words 27).toNat
  work := (words 28).toNat
  due := (words 29).toNat
  kind := (words 30).toNat
  slot := (words 31).toNat
  ticket := (words 32).toNat
  cleared := (words 33).toNat
  shape :=
    { slot := ((words 34).toNat, (words 35).toNat, (words 36).toNat)
      packet := (words 37).toNat
      first := endpointOf (words 38) (words 39) (words 40)
      second := endpointOf (words 41) (words 42) (words 43) }
  cycle := (words 44).toNat % 2
  turn := (words 45).toNat % 32
  lap := (words 46).toNat % 2
  batch := (words 47).toNat
  look := (words 48).toNat
  serial := (words 49).toNat
  given := (words 50).toNat
  port := (words 51).toNat
  status := (words 52).toNat
  lanes key := if key < 132 then laneOf words key else .fresh

/-- The numbers in the words fit together, so that they can say something at all. -/
def Shaped (words : Nat → UInt64) : Prop :=
  (words 14).toNat ≤ 32 ∧ (words 15).toNat ≤ 32 ∧ ((words 17).toNat = 32 ∨ (words 17).toNat = 64) ∧
    (words 18).toNat ≤ 2 ^ 27 ∧ (words 19).toNat ≤ 128 ∧ (words 18).toNat * (words 19).toNat ≤ (words 23).toNat ∧
    (words 23).toNat % 64 = 0 ∧ (words 23).toNat ≤ 2 ^ 64 - 2 ^ 18 ∧ (words 21).toNat ≤ 2 ^ 64 - 2 ^ 18 ∧
    (words 55 ≠ 0 → (words 21).toNat + 65536 * (words 14).toNat ≤ 2 ^ 64 - 2 ^ 18) ∧
    (words 30).toNat ≤ 15 ∧ (words 31).toNat ≤ 32 ∧ (words 38).toNat < 32 ∧ (words 41).toNat < 32 ∧
    (words 49).toNat ≤ tickets

instance (words : Nat → UInt64) : Decidable (Shaped words) := inferInstanceAs (Decidable (_ ∧ _))

/-- The call in some words. -/
def callOf (words : Nat → UInt64) : Option (Input Work) :=
  let n := fun i => (words i).toNat
  match n 72 with
  | 0 => some (.time (n 73))
  | 1 => some (.register (n 73) (n 74))
  | 2 => some (.words (n 73) [n 75, n 76, n 77, n 78] (n 74))
  | 3 => some (.submit (.reset (n 73)))
  | 4 => some (.submit (.command (n 73) (n 74) ⟨(n 75, n 76, n 77), n 78, endpointOf (words 79) (words 80) (words 81),
      endpointOf (words 82) (words 83) (words 84)⟩))
  | 5 => some (.submit (.transfer (n 73) (n 74) (some (n 75)) none))
  | 6 => some (.submit (.transfer (n 73) (n 74) (some (n 75)) (some ⟨n 76, n 77⟩)))
  | 7 => some (.submit (.transfer (n 73) (n 74) none (some ⟨n 76, n 77⟩)))
  | _ => none

/-- One of the news in some words. The request that it may be about is the one in the call. -/
def tidingOf (words : Nat → UInt64) (q : Work) (i : Nat) : List (News Work) :=
  let ticket := (words (57 + 3 * i + 1)).toNat
  match (words (57 + 3 * i)).toNat with
  | 0 => []
  | 1 => [.accepted ticket q]
  | 2 => [.refused q]
  | 3 => [.finished ticket none]
  | 4 => [.returned ticket]
  | 5 => closed ticket none
  | _ => closed ticket (some (words (57 + 3 * i + 2)).toNat)

/-- The news in some words. -/
def newsOf (words : Nat → UInt64) (q : Work) : List (News Work) :=
  tidingOf words q 0 ++ (tidingOf words q 1 ++ (tidingOf words q 2 ++ tidingOf words q 3))

/-- The request in a call. -/
def asked : Input Work → Work
  | .submit q => q
  | _ => .reset 0

/-- What a call has to answer to some words: the configuration, which stays, the new state, the actions and the news.
`none` if the words are not a driver's, or the call is none. -/
def stepped (words : Nat → UInt64) : Option (Config × Answer) :=
  match callOf words with
  | some i => if Shaped words then some (configOf words, step (configOf words) (stateOf words) i) else none
  | none => none

end OdoDrive.Xhci
