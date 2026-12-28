-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Spec
import OdoDrive.Confined.Spec
import OdoDrive.Grant.Spec

/-!
# The SD card driver

What the driver does, as one machine. `OdoDrive.Sdhci.Driver.Impl` is the code that runs, and
`OdoDrive.Sdhci.Driver.Refinement.Calls` proves that it does the same. The promises are proved of this machine, in
`OdoDrive.Sdhci.Driver.Theorems.Promises`.

**One way in.** The driver resets the controller, sets it up, and goes through the commands with which
an SD card starts. Whatever goes wrong, at any time, leads back to the reset. So there is no second way to
handle an error, and after one the card is in a state that is known.

**One request at a time.** Another is refused until the first is over. A request names up to
`Config.entries` buffers, each up to 64 KiB.

**Signals at 1.8 volts** (`Config.low`). The modes SDR50 and SDR104 need them. The card is asked for them when it
turns on, switches with command 11, and is tuned with command 19. It goes back to 3.3 volts only when its power
is cut, so then every start begins with that. The slot's power and the level of the signals are the caller's to
switch: `supplyOf` says what is needed. If the way fails three times, the card runs at 3.3 volts until no card is
found. A controller without SDR104 is asked for SDR50, and there is nothing else that differs.

**Registers are written as words.** Some controllers take only accesses of 32 bits, so there are no others here, on any
controller. Registers that share a word are written together.

**No write is lost.** Some controllers lose a write that comes too soon after another while the card's clock is slow or off.
So each write of the start is followed by a pause (`put`). Once the card is fast, none is.

**What it waits for.** Every state says until when nothing has to happen (`State.wake`). Before that, only an
interrupt of the controller is a reason to call.

Commands, their arguments and the card's answers are from the SD Physical Layer Simplified Specification,
version 9.10, chapter 4. Registers are from the SD Host Controller Simplified Specification, version 3.00,
chapter 2. Times are in microseconds.
-/

namespace OdoDrive.Sdhci

/-! ## Registers that are only read -/

/-- Response: the first of four words. -/
def response : Nat := 0x10

/-- Its second word. -/
def response1 : Nat := 0x14

/-- Its fourth word, where the answer to a stop goes that the controller sent by itself. -/
def response3 : Nat := 0x1c

/-- Buffer Data Port: data that do not go to memory. -/
def dataPort : Nat := 0x20

/-- Present State: bits 20 to 23 are the levels of the data lines. A busy card holds the first low, and one that
switches to 1.8 volts all of them. -/
def present : Nat := 0x24

/-! ## States -/

/-- A command with which a card starts, or which asks how it is. -/
inductive Stage where
  /-- Command 0: start again. -/
  | go
  /-- Command 8: are you of version 2? -/
  | probe
  /-- Command 55: an application command follows. -/
  | app
  /-- Application command 41: turn on. The answer says when it is done. -/
  | power
  /-- Command 11: change to signals at 1.8 volts. -/
  | lower
  /-- Command 2: who are you? -/
  | identify
  /-- Command 3: take an address. -/
  | address
  /-- Command 9: how large are you? -/
  | size
  /-- Command 7: you are meant from now on. -/
  | select
  /-- Command 55 again, now with the card's address. -/
  | appWires
  /-- Application command 6: use four wires. -/
  | wires
  /-- Command 6: change to this speed. The answer is 64 bytes of data. -/
  | speed
  /-- Command 19: send the block by which the controller finds out when to listen. -/
  | tune
  /-- Command 13: how are you? -/
  | status
  deriving DecidableEq, Repr

/-- What the word with Transfer Mode and Command gets. In its upper half: the number, whether data follow, which checks, and
the kind of answer. In its lower: 0x10 if data come from the card. They are moved without DMA. -/
def Stage.command : Stage → Nat
  | .go => 0
  | .probe => 0x081a0000
  | .app | .appWires => 0x371a0000
  | .power => 0x29020000
  | .lower => 0x0b1a0000
  | .identify => 0x02090000
  | .address => 0x031a0000
  | .size => 0x09090000
  | .select => 0x071b0000
  | .wires => 0x061a0000
  | .speed => 0x063a0010
  | .tune => 0x133a0010
  | .status => 0x0d1a0000

/-- Whether the card's clock is still slow when this is sent. -/
def Stage.slow : Stage → Bool
  | .tune | .status => false
  | _ => true

/-- The bit of `status` that ends the wait: the command is complete, or the card is no longer busy after it,
or there are data to fetch. -/
def Stage.awaits : Stage → Nat
  | .select => 1
  | .speed | .tune => 5
  | _ => 0

/-- What the driver is doing. -/
inductive Phase where
  /-- Nothing yet. -/
  | off
  /-- The controller resets itself. -/
  | reset
  /-- Its clock starts, slow enough for a new card. -/
  | slowClock
  /-- The card is without power. -/
  | cut
  /-- It has power again, but no clock yet. -/
  | lift
  /-- A pause before the first command. -/
  | settle
  /-- A command is on its way. -/
  | sent (stage : Stage)
  /-- The answer to `probe` is to be read. -/
  | probed
  /-- That to `power`. -/
  | powered
  /-- The card is not yet on. A pause before asking again. -/
  | powering
  /-- The clock stands still, and the card has to hold the data lines low. -/
  | dropping
  /-- The signals change to 1.8 volts. -/
  | lowering
  /-- The clock runs again, and the card has to let go of the data lines. -/
  | rising
  /-- The first word of who the card is. -/
  | identified
  /-- The second. -/
  | identity
  /-- The card's address. -/
  | addressed
  /-- One word of its size. -/
  | sized
  /-- The other. -/
  | capacity
  /-- The 64 bytes of the answer to `speed` are to be fetched. -/
  | drain
  /-- They were fetched, and the controller has to say that it is done. -/
  | drained
  /-- The clock starts at its full speed. -/
  | fastClock
  /-- The controller has seen a block of `tune`, and says whether it needs another. -/
  | tuned
  /-- The card can be used. -/
  | ready
  /-- Blocks are on their way. -/
  | moving
  /-- They were written, and the card is still at work. -/
  | busy
  /-- Its answer to the stop is to be read. -/
  | checking
  /-- For a flush, the card's state is to be read. -/
  | judged
  /-- It is still at work. A pause before asking again. -/
  | programming
  deriving DecidableEq, Repr

/-- Whether a request is open. -/
def Phase.working : Phase → Bool
  | .moving | .busy | .checking | .sent .status | .judged | .programming => true
  | _ => false

/-- Whether the card's clock is fast. -/
def Phase.fast : Phase → Bool
  | .tuned | .ready | .moving | .busy | .checking | .judged | .programming => true
  | .sent stage => !stage.slow
  | _ => false

/-- What is known of the blocks that were written since the last flush. -/
inductive Written where
  /-- There are none. -/
  | nothing
  /-- There are some, and nothing went wrong since. -/
  | some
  /-- Something went wrong since. The next flush fails, and says so in this way. -/
  | doubtful
  deriving DecidableEq, Repr

/-- At which level the signals are. -/
inductive Level where
  /-- At 3.3 volts. -/
  | high
  /-- At 3.3 volts, and the card is asked whether it can take 1.8. -/
  | asking
  /-- At 1.8 volts. -/
  | low
  deriving DecidableEq, Repr

/-- What the driver remembers. -/
structure State where
  /-- What it is doing. -/
  phase : Phase
  /-- The latest time it was told. -/
  now : Nat
  /-- When it gives up what it is doing. -/
  due : Nat
  /-- The time at which it has to be called, if no interrupt comes before. -/
  wake : Nat
  /-- How long it pauses before the first command. -/
  rest : Nat
  /-- The next ticket. -/
  next : Nat
  /-- The request whose buffers are lent. Its ticket is the one before `next`. -/
  loan : Option Job
  /-- The first word of who the card is, before the second is known. -/
  seen : Nat
  /-- Who the card is: its serial number, date and revision, and a part of its name. -/
  identity : Nat
  /-- How many cards there were, each that is another one than the last counted. -/
  number : Nat
  /-- The answer with the card's address, which is its upper half. -/
  address : Nat
  /-- Bits 40 to 71 of the card's CSD register. -/
  csdLow : Nat
  /-- Bits 104 to 127. -/
  csdHigh : Nat
  /-- What is known of what was written. -/
  written : Written
  /-- How many words of the answer to `speed` were fetched, or how many blocks of `tune` came before this one. -/
  fetched : Nat
  /-- Whether the card said that it is at the speed that it was asked for. -/
  quick : Bool
  /-- The speed that it was asked for or is at, by its number in the standard: 25, 50, 100 or 208 MHz. -/
  speed : Nat
  /-- The level of the signals. -/
  level : Level
  /-- How often the way to 1.8 volts, or something there, went wrong since there was no card. -/
  strikes : Nat

/-- A time so late that it never comes. -/
def never : Nat := 2 ^ 64 - 1

/-- So long after a time, but not after `never`. -/
def later (time wait : Nat) : Nat := min (time + wait) never

/-- How long to pause between two looks at something that takes a moment. -/
def moment : Nat := 100

/-- How it starts. -/
def start (_ : Config) : State :=
  { phase := .off, now := 0, due := 0, wake := 0, rest := 10000, next := 0, loan := none, seen := 0
    identity := 0, number := 0, address := 0, csdLow := 0, csdHigh := 0, written := .nothing
    fetched := 0, quick := false, speed := 0, level := .high, strikes := 0 }

/-- When to look again after a pause, while a request is open: not after the time at which it ends anyway. -/
def State.soon (s : State) (wait : Nat) : Nat := min (later s.now wait) s.due

/-- Whether the request whose buffers are lent writes blocks. -/
def State.writing (s : State) : Bool := match s.loan with
  | some (.write ..) => true
  | _ => false

/-- The card's CSD register, as far as it was read. -/
def State.csd (s : State) : Nat := 2 ^ 40 * s.csdLow + 2 ^ 104 * s.csdHigh

/-- The CSD of the card, if it can be used. -/
def ready (s : State) : Option Nat :=
  if s.phase = .ready ∨ s.phase.working then some s.csd else none

/-- How many blocks the card has, or 0 if none can be used. -/
def capacityOf (s : State) : Nat := ((ready s).bind blocks).getD 0

/-- What the slot has to give the card. -/
def supplyOf (c : Config) (s : State) : Supply :=
  if c.low then match s.phase with
    | .off | .reset | .slowClock | .cut => .off
    | _ => if s.level = .low then .low else .high
  else .high

/-! ## What it writes -/

/-- Writes a register. While the card's clock is slow or off, a pause follows. -/
def put (slow : Bool) (register value : Nat) : Action :=
  if slow then .paced register value pause else .write register value

/-- What Host Control 1 and Power Control hold: the kind of ADMA2, how the card is wired, and 3.3 volts for it. -/
def control (c : Config) : Nat := if c.wide then 0xf18 else 0xf10

/-- What Clock Control holds to divide the clock by twice this number. -/
def divided (n : Nat) : Nat := 256 * (n % 256) + 64 * (n / 256 % 4)

/-- For at most 400 kHz. -/
def slow (c : Config) : Nat := (5 * c.clock + 3) / 4

/-- What the word with Clock Control holds: the clock divided in this way, and `on`, which is 1 for the controller's part
alone and 5 for the card too. Timeout Control in the same word has the longest limit. -/
def ticking (n on : Nat) : Nat := 0xe0000 + divided n + on

/-- For at most 25, 50, 100 and 208 MHz. 0 is the clock as it is. -/
def full (c : Config) : Nat → Nat
  | 0 => (c.clock + 49) / 50
  | 1 => (c.clock + 99) / 100
  | 2 => if c.clock ≤ 100 then 0 else (c.clock + 199) / 200
  | _ => if c.clock ≤ 208 then 0 else (c.clock + 415) / 416

/-- What Host Control 2 holds: the level of the signals in bit 19 of the word, and at 1.8 volts the speed below it. -/
def control2 (s : State) : Nat := if s.level = .low then 65536 * (8 + s.speed % 4) else 0

/-- Whether the controller has to be tuned for this speed. -/
def tunes (s : State) : Bool := decide (s.level = .low ∧ 2 ≤ s.speed)

/-- Which speed the card is asked for first. -/
def wish (c : Config) (s : State) : Nat := if s.level = .low then (if c.top then 3 else 2) else if c.fast then 1 else 0

/-- What the Argument register gets for a command. -/
def argumentOf (s : State) : Stage → Nat
  | .probe => 0x1aa
  -- Cards of the kinds SDHC and SDXC are served, at 3.2 to 3.4 volts.
  | .power => if s.level = .asking then 0x41300000 else 0x40300000
  | .size | .select | .appWires | .status => s.address / 65536 % 65536 * 65536
  | .wires => 2
  | .speed => 0x80fffff0 + s.speed
  | _ => 0

/-- What to set up before a command. Only those with data need something: one block of 64 bytes. -/
def Stage.setup : Stage → List Action
  | .speed => [put true block 0x10040]
  | .tune => [put false block 0x10040]
  | _ => []

/-- One descriptor: valid, data, and `last` for the end. Then how many bytes, and where. -/
def descriptor (wide last : Bool) (b : Span) : List Nat :=
  let word := (if last then 0x23 else 0x21) + 65536 * (b.length % 65536)
  if wide then [word, b.start % 2 ^ 32, b.start / 2 ^ 32] else [word, b.start % 2 ^ 32]

/-- The table for some buffers. -/
def table (wide : Bool) : List Span → List Nat
  | [] => []
  | b :: rest => descriptor wide rest.isEmpty b ++ table wide rest

/-- Whether the driver has to care for the cache. -/
def Sharing.cached : Sharing → Bool
  | .same => false
  | .lines _ => true

/-- For each buffer, if the cache needs care. -/
def care (c : Config) (act : Span → Action) (buffers : List Span) : List Action :=
  if Sharing.cached c.memory.buffers then buffers.map act else []

/-! ## What a request has to be -/

/-- Whether a buffer can be used: not empty, not longer than one descriptor can say, aligned to 8 bytes and to
the lines of the cache, not across a multiple of 128 MiB, and in one part of the memory for buffers. -/
def usable (c : Config) (b : Span) : Bool :=
  let line := match c.memory.buffers with
    | .same => 1
    | .lines n => n
  decide (1 ≤ b.length ∧ b.length ≤ 65536 ∧ b.start % 8 = 0 ∧ b.length % 8 = 0 ∧
    b.start % line = 0 ∧ b.length % line = 0 ∧ b.start % stretch + b.length ≤ stretch) &&
    c.memory.grant.buffers.any fun r => decide (r.start ≤ b.start ∧ b.start + b.length ≤ r.start + r.length)

/-- Whether the buffers can be used together, and have this many bytes. -/
def together (c : Config) (buffers : List Span) (bytes : Nat) : Bool :=
  buffers.all (usable c) && decide (buffers.Pairwise Span.Apart) &&
    decide ((buffers.map (·.length)).sum = bytes)

/-- Whether so many blocks from this one on can be moved to or from these buffers. -/
def movable (c : Config) (s : State) (first count : Nat) (buffers : List Span) : Bool :=
  decide (1 ≤ count ∧ count ≤ 65535 ∧ first + count ≤ capacityOf s ∧ buffers.length ≤ c.entries) &&
    together c buffers (512 * count)

/-- Whether a request is taken. -/
def taken (c : Config) (s : State) : Job → Bool
  | .read first count buffers | .write first count buffers =>
    decide (s.phase = .ready ∧ s.next < never) && movable c s first count buffers
  | .flush => decide (s.phase = .ready ∧ s.next < never)

/-! ## Steps -/

/-- What a call answers. -/
abbrev Answer := State × List Action × List (News Job)

/-- Nothing happens. -/
def still (s : State) : Answer := (s, [], [])

/-- A register is read, and nothing changes. -/
def ask (s : State) (register : Nat) : Answer := (s, [.read register], [])

/-- What was read says that it is too early. -/
def again (s : State) : Answer := still { s with wake := later s.now moment }

/-- Resets the controller. -/
def begin (s : State) : Answer :=
  ({ s with phase := .reset, wake := later s.now moment },
    [put true clockControl 0x1000000, .read clockControl], [])

/-- The strikes after something went wrong. No answer to `probe` means that there is no card, and the next one
gets its own chance. -/
def struck (s : State) : Nat :=
  if s.level = .low ∨ s.phase = .sent .lower ∨ s.phase = .dropping then (s.strikes + 1) % 4
  else if s.phase = .sent .probe then 0 else s.strikes

/-- Gives up. A request that is open has failed. Its buffers stay lent until the controller has reset
itself. A card that does not start gets a pause of a second, because there may be none. -/
def fail (s : State) : Answer :=
  let (s', actions, _) := begin { s with
    strikes := struck s
    rest := if s.phase.working then 10000 else 1000000
    written := if s.written = .nothing ∧ s.writing = false then .nothing else .doubtful }
  (s', actions, if s.phase.working then [.finished (s.next - 1) none] else [])

/-- Sends a command of the start, after some other actions. -/
def issue (s : State) (stage : Stage) (before : List Action) : Answer :=
  ({ s with phase := .sent stage, wake := s.due },
    before ++ stage.setup ++ [put stage.slow signals (0x3ff0000 + 2 ^ stage.awaits),
      put stage.slow argument (argumentOf s stage), put stage.slow command stage.command], [])

/-- The controller has reset itself, so it is done with every buffer. Sets it up. -/
def setUp (c : Config) (s : State) : Answer :=
  ({ s with phase := .slowClock, loan := none, due := later s.now 5000000, wake := later s.now moment
            quick := false, speed := 0, level := if c.low ∧ s.strikes < 3 then .asking else .high },
    c.board.map (fun (r, v) => .board r v) ++
      [put true hostControl (if c.low then control c % 256 else control c), put true statusEnable 0x3ff0023,
        put true clockControl (ticking (slow c) 1), .read clockControl],
    if s.loan.isSome then [.returned (s.next - 1)] else [])

/-- Clears what `status` shows, so that it can show it again. -/
def clear (slow : Bool) : Action := put slow status 0x33

/-- Reads the answer to a command. -/
def hearing (s : State) (phase : Phase) (register : Nat) (slow : Bool := true) : Answer :=
  ({ s with phase }, [clear slow, .read register], [])

/-- Gives the card its full clock and the controller its wires, after some other actions. -/
def speedUp (c : Config) (s : State) (before : List Action) : Answer :=
  ({ s with phase := .fastClock, wake := later s.now moment },
    before ++ [put true clockControl (ticking 0 0),
      put true hostControl (control c + 2 + if s.speed = 0 then 0 else 4),
      put true hostControl2 (control2 s), put true clockControl (ticking (full c s.speed) 1),
      .read clockControl], [])

/-- The card can be used, after some other actions. -/
def finish (s : State) (before : List Action) : Answer :=
  ({ s with phase := .ready, wake := never }, before ++ [put false signals 0x3ff0002], [])

/-- Its clock begins, after a reset or after it was cut off. -/
def settled (c : Config) (s : State) : Answer :=
  ({ s with phase := .settle, wake := later s.now s.rest }, [put true clockControl (ticking (slow c) 5)], [])

/-- A command of the start is through. -/
def arrived (c : Config) (s : State) : Stage → Answer
  | .go => issue s .probe [clear true]
  | .probe => hearing s .probed response
  | .app => issue s .power [clear true]
  | .power => hearing s .powered response
  | .lower => ({ s with phase := .dropping, wake := later s.now 1000 },
      [clear true, put true clockControl (ticking (slow c) 1)], [])
  | .identify => hearing s .identified response
  | .address => hearing s .addressed response
  | .size => hearing s .sized response1
  | .select => issue s .appWires [clear true]
  | .appWires => issue s .wires [clear true]
  | .wires => if wish c s = 0 then speedUp c { s with speed := 0 } [clear true]
    else issue { s with speed := wish c s } .speed [clear true, put true hostControl (control c + 2)]
  | .speed => ({ s with phase := .drain, fetched := 0 }, [clear true, .read dataPort], [])
  | .tune => hearing s .tuned hostControl2 false
  | .status => hearing s .judged response false

/-- What a card says that did not do what it was asked: a wrong address or length, a protected block, a command
that came damaged or that it does not know, an error of its own. -/
def complains (v : Nat) : Bool :=
  bit v 30 || bit v 29 || bit v 26 || bit v 23 || bit v 22 || bit v 21 || bit v 20 || bit v 19

/-- Whether the request that is open goes up to the last block of the card. -/
def State.toEnd (s : State) : Bool := match s.loan with
  | some (.read first count _) | some (.write first count _) => first + count = (blocks s.csd).getD 0
  | _ => false

/-- Whether a card says at the end of a request that it was led outside. The standard has a host ignore this
after the last block of the card, because the card may begin to fetch the next one before it is stopped. In the
answer for a flush the bit is about a request that was judged before, so it is not looked at there. -/
def strays (s : State) (v : Nat) : Bool := bit v 31 && !s.toEnd

/-- The request is over, and all went well. -/
def succeed (c : Config) (s : State) : Answer :=
  let over (count : Nat) (written : Written) (actions : List Action) : Answer :=
    ({ s with phase := .ready, loan := none, wake := never, written }, clear false :: actions,
      [.finished (s.next - 1) (some (512 * count)), .returned (s.next - 1)])
  match s.loan with
  | some (.read _ count buffers) => over count s.written (care c .refresh buffers)
  | some (.write _ count _) => over count (if s.written = .doubtful then .doubtful else .some) []
  | _ => fail s

/-- The card has everything that was written, or something went wrong since the last flush. -/
def flushed (s : State) : Answer :=
  ({ s with phase := .ready, loan := none, wake := never, written := .nothing }, [put false signals 0x3ff0002],
    [.finished (s.next - 1) (if s.written = .doubtful then none else some 0), .returned (s.next - 1)])

/-- It hears how the data lines are. -/
def hearLines (s : State) (v : Nat) : Answer :=
  match s.phase with
  | .busy => if bit v 20 then ({ s with phase := .checking, wake := s.due }, [.read response3], [])
    else still { s with wake := s.soon moment }
  | .dropping => if v / 2 ^ 20 % 16 = 0 then
      ({ s with phase := .lowering, level := .low, speed := 0, wake := later s.now 10000 },
        [put true hostControl2 0x80000], [])
    else fail s
  | .rising => if v / 2 ^ 20 % 16 = 15 then issue s .identify [] else fail s
  | _ => still s

/-- It hears what Host Control 2 holds. -/
def hearLevel (c : Config) (s : State) (v : Nat) : Answer :=
  match s.phase with
  | .lowering => if bit v 19 then
      ({ s with phase := .rising, wake := later s.now 1000 }, [put true clockControl (ticking (slow c) 5)], [])
    else fail s
  | .tuned => if bit v 22 then
      if s.fetched < 39 then issue { s with fetched := s.fetched + 1 } .tune [] else fail s
    else if bit v 23 then finish s [] else fail s
  | _ => still s

/-- The driver hears what it asked for. Anything else says nothing to it. -/
def hear (c : Config) (s : State) (register v : Nat) : Answer :=
  if register = clockControl then match s.phase with
    | .reset => if bit v 24 then again s else setUp c s
    | .slowClock => if bit v 1 then
        if c.low then still { s with phase := .cut, wake := later s.now 50000 } else settled c s
      else again s
    | .lift => if bit v 1 then settled c s else again s
    | .fastClock => if bit v 1 then
        if tunes s then issue { s with fetched := 0 } .tune
          [put true clockControl (ticking (full c s.speed) 5), put false hostControl2 (0x400000 + control2 s)]
        else finish s [put true clockControl (ticking (full c s.speed) 5)]
      else again s
    | _ => still s
  else if register = status then match s.phase with
    | .sent stage => if bit v 15 then fail s else if bit v stage.awaits then arrived c s stage else still s
    | .drained => if bit v 15 then fail s else if bit v 1 then
        if s.quick then speedUp c s [clear true]
        else if s.speed ≤ 1 then speedUp c { s with speed := 0 } [clear true]
        else issue { s with speed := s.speed - 1 } .speed [clear true]
      else still s
    | .moving => if bit v 15 then fail s else if bit v 1 then match s.loan with
        | some (.write ..) => ({ s with phase := .busy }, [.read present], [])
        | _ => ({ s with phase := .checking }, [.read response3], [])
      else still s
    | _ => still s
  else if register = response then match s.phase with
    | .probed => if v % 4096 = 0x1aa then issue s .app [] else fail s
    | .powered => if bit v 31 then
        if bit v 30 then issue s (if s.level = .asking ∧ bit v 24 then .lower else .identify) [] else fail s
      else still { s with phase := .powering, wake := later s.now 5000 }
    | .identified => ({ s with phase := .identity, seen := v % 2 ^ 32 }, [.read response1], [])
    | .addressed => issue { s with address := v % 2 ^ 32 } .size []
    | .judged => if complains v then fail s
      -- State 4, and ready for data.
      else if v / 512 % 16 = 4 ∧ bit v 8 then flushed s
      else still { s with phase := .programming, wake := s.soon 1000 }
    | _ => still s
  else if register = response1 then match s.phase with
    | .identity =>
      let identity := OdoDrive.wide s.seen (v % 2 ^ 32)
      issue { s with identity, number := if identity = s.identity then s.number else (s.number + 1) % 2 ^ 64 }
        .address []
    | .sized => ({ s with phase := .capacity, csdLow := v % 2 ^ 32 }, [.read response3], [])
    | _ => still s
  else if register = response3 then match s.phase with
    | .capacity =>
      let s := { s with csdHigh := v % 2 ^ 24 }
      if (blocks s.csd).isSome then issue s .select [] else fail s
    | .checking => if complains v || strays s v then fail s else succeed c s
    | _ => still s
  else if register = dataPort then match s.phase with
    | .drain =>
      -- The lower half of byte 16 says which speed the card is at now.
      let quick := if s.fetched = 4 then decide (v % 16 = s.speed) else s.quick
      if 15 ≤ s.fetched then ({ s with phase := .drained, wake := s.due }, [.read status], [])
      else ({ s with fetched := s.fetched + 1, quick }, [.read dataPort], [])
    | _ => still s
  else if register = present then hearLines s v
  else if register = hostControl2 then hearLevel c s v
  else still s

/-- The register that a phase waits for. -/
def Phase.asks : Phase → Nat
  | .reset | .slowClock | .lift | .fastClock => clockControl
  | .sent _ | .drained | .moving => status
  | .identity | .sized => response1
  | .capacity | .checking => response3
  | .drain => dataPort
  | .busy | .dropping | .rising => present
  | .lowering | .tuned => hostControl2
  | _ => response

/-- The driver hears what time it is, or that there was an interrupt. -/
def tick (c : Config) (s : State) : Answer :=
  if s.phase = .off then begin s
  else if s.phase = .ready then still s
  else if s.phase = .reset then ask s clockControl
  else if s.due ≤ s.now then fail s
  else match s.phase with
    | .cut => if s.wake ≤ s.now then
        ({ s with phase := .lift, wake := later s.now 10000 }, [put true hostControl (control c)], []) else still s
    | .lift | .dropping | .lowering | .rising =>
      if s.wake ≤ s.now then ask s s.phase.asks else still s
    | .settle => if s.wake ≤ s.now then issue s .go [] else still s
    | .powering => if s.wake ≤ s.now then issue s .app [] else still s
    | .programming => if s.wake ≤ s.now then issue s .status [] else still s
    | phase => ask s phase.asks

/-- Sends a command that moves blocks. The controller counts them and stops the card after the last. The
address of the table is written each time, because the controller moves it on. -/
def move (c : Config) (first count code : Nat) (buffers : List Span) : List Action :=
  .store c.memory.grant.rings.start (table c.wide buffers) 0 :: care c .clean buffers ++
    [put false tableLow (c.memory.grant.rings.start % 2 ^ 32),
      put false tableHigh (c.memory.grant.rings.start / 2 ^ 32),
      put false block (512 + 65536 * count), put false argument first, put false command code]

/-- The caller wants something. -/
def submit (c : Config) (s : State) (job : Job) : Answer :=
  if taken c s job then
    let due := later s.now c.limit
    let s := { s with next := s.next + 1, loan := some job, due, wake := due }
    let news := [.accepted (s.next - 1) job]
    match job with
    | .read first count buffers => ({ s with phase := .moving }, move c first count 0x123a0037 buffers, news)
    | .write first count buffers => ({ s with phase := .moving }, move c first count 0x193a0027 buffers, news)
    | .flush =>
      let (s, actions, _) := issue s .status []
      (s, actions, news)
  else (s, [], [.refused job])

/-- One call. -/
def step (c : Config) (s : State) : Input Job → Answer
  | .submit job => submit c s job
  | .register r v => hear c s r v
  | .words _ _ _ => still s
  | .time now => tick c { s with now := max now s.now }

/-- The SD card driver. -/
def card : Card := { State, start, step, ready, wake := State.wake, supply := supplyOf }

end OdoDrive.Sdhci

/-!
# How long a table can be
-/

namespace OdoDrive.Sdhci

/-- The most descriptors that a table has. -/
abbrev most : Nat := 128

end OdoDrive.Sdhci

/-!
# The SD card driver as words

The driver's core works on 1432 words that belong to its caller and that no device can reach. This part
says what they mean, so that the theorem about the core is about every content that they can have.

| Words | Hold |
|---|---|
| 0 to 7 | the reader's, see `OdoDrive.Actions.Spec` |
| 8 to 17 | how many ranges for buffers, how rings and buffers are shared, address bits, whether addresses are long, entries, limit, clock, whether it is fast, how many writes to the board |
| 18 to 32 | the fields of `State`, in their order, without the loan |
| 33 to 36 | the loan: its kind (0 none, 1 read, 2 write, 3 flush), first block, how many, how many buffers |
| 37 to 39 | the speed, the level of the signals (0 high, 1 asking, 2 low) and the strikes |
| 40 to 43 | the answer: whether there is one, the kind of news, the ticket, how many bytes |
| 44 | the core's own |
| 45, 46 | how many blocks the card has, and what the slot has to give it (0 no power, 1 high, 2 low), if that was asked |
| 47 | whether signals at 1.8 volts are allowed |
| 48 to 53 | for the judge: two registers, the wish for a clock, its answer, the third register, and whether the caller can switch the slot |
| 54, 55 | how many bits of an address the controller can use, and whether it has SDR104 |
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
  | .cut => 21
  | .lift => 22
  | .dropping => 23
  | .lowering => 24
  | .rising => 25
  | .tuned => 26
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
  | .sent .lower => 44
  | .sent .tune => 45

/-- All phases. -/
def phases : List Phase :=
  [.off, .reset, .slowClock, .settle, .probed, .powered, .powering, .identified, .identity, .addressed, .sized,
    .capacity, .drain, .drained, .fastClock, .ready, .moving, .busy, .checking, .judged, .programming,
    .cut, .lift, .dropping, .lowering, .rising, .tuned, .sent .lower, .sent .tune,
    .sent .go, .sent .probe, .sent .app, .sent .power, .sent .identify, .sent .address, .sent .size,
    .sent .select, .sent .appWires, .sent .wires, .sent .speed, .sent .status]

/-- The phase with a number. -/
def phaseOf (n : Nat) : Option Phase := phases.find? fun p => p.number == n

/-- The configuration in some words. -/
def configOf (words : Nat → UInt64) : Config where
  memory :=
    { grant := ⟨⟨(words 64).toNat, (words 65).toNat⟩, spans words 66 (words 8).toNat⟩
      addressBits := (words 11).toNat
      rings := sharingOf (words 9).toNat
      buffers := sharingOf (words 10).toNat }
  reach := (words 54).toNat
  wide := words 12 = 1
  entries := (words 13).toNat
  limit := (words 14).toNat
  clock := (words 15).toNat
  fast := words 16 = 1
  low := words 47 = 1
  top := words 55 = 1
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

/-- The level of the signals, by its number. -/
def levelOf : Nat → Level
  | 0 => .high
  | 1 => .asking
  | _ => .low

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
  speed := (words 37).toNat % 4
  level := levelOf (words 38).toNat
  strikes := (words 39).toNat % 4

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

/-- What the slot has to give the card, by some words, as a number. -/
def supplyIn (words : Nat → UInt64) : Nat :=
  match phaseOf (words 18).toNat with
  | some p => match supplyOf (configOf words) (stateIn words p) with
    | .off => 0
    | .high => 1
    | .low => 2
  | none => 1

end OdoDrive.Sdhci

/-!
# The rules of the SD card driver

What the driver may do (`allows`), for the general theorem in `OdoDrive.Confined.Theorems`. It
writes nothing to shared memory but whole tables of descriptors, always at the same place, whose last entry
is marked as the end. And it sends a command with data only after it turned DMA off, or after it wrote
the address of the table to the controller.
-/

namespace OdoDrive.Sdhci

/-! ## The table -/

/-- A buffer that a descriptor can name: in the grant, and with an address and a length that have room. -/
structure Named (c : Config) (b : Span) : Prop where
  /-- It lies in the grant. -/
  covered : c.memory.grant.Covers b
  /-- Its length has room. -/
  length : 1 ≤ b.length ∧ b.length ≤ 65536
  /-- So has its address. -/
  start : b.start < 2 ^ (if c.wide then 64 else 32)
  /-- It does not lie across a multiple of 128 MiB. -/
  unbroken : Unbroken b

/-- Where entry `i` of the table is. -/
def entry (c : Config) (i : Nat) : Place :=
  ⟨c.memory.grant.rings.start + i * (if c.wide then 12 else 8), c.wide⟩

/-- Whatever the controller finds in entry `i` of `n` is data in the grant, and the last is the end. -/
def Sound (c : Config) (t : Trace) (n i : Nat) : Prop :=
  ∀ word address, (entry c i).Reads t word address →
    bits word 4 2 = 2 ∧ c.memory.grant.Covers ⟨address, lengthOf word⟩ ∧
      Unbroken ⟨address, lengthOf word⟩ ∧ (i + 1 = n → bit word 1)

/-- The first `n` entries are sound. -/
def Entries (c : Config) (t : Trace) (n : Nat) : Prop :=
  1 ≤ n ∧ n ≤ c.entries ∧ ∀ i, i < n → Sound c t n i

/-! ## The rules -/

/-- The controller is told where the table is, in the way in which it is to read it. -/
structure Aimed (c : Config) (t : Trace) : Prop where
  /-- The kind of descriptors. -/
  control : ∀ v, Register t hostControl v → bits v 3 2 = if c.wide then 3 else 2
  /-- None of the ways of version 4. -/
  control2 : ∀ v, Register t hostControl2 v → bit v 28 = false ∧ bit v 26 = false
  /-- The table. -/
  low : ∀ v, Register t tableLow v → v = c.memory.grant.rings.start % 2 ^ 32
  /-- The upper half of its address. -/
  high : ∀ v, Register t tableHigh v → v = c.memory.grant.rings.start / 2 ^ 32

/-- What the driver may do. -/
def allows (c : Config) : Event → Trace → Prop
  | .store a words _, _ => a = c.memory.grant.rings.start ∧ ∃ l, l ≠ [] ∧ l.length ≤ c.entries ∧
      words = table c.wide l ∧ ∀ b ∈ l, Named c b
  | .write r v, t => r = command → bit v 21 →
      bit v 0 = false ∨ Aimed c t ∧ ∃ n, Entries c t n
  | _, _ => True

end OdoDrive.Sdhci

/-!
# What the trace holds

`Traced` says what the trace holds in each phase: that the controller was set up, that a reset or a command is
under way, or that the controller has shown that it is done. `Did` says what a step does to it.
`OdoDrive.Sdhci.Driver.Theorems.Trace` proves both.
-/

namespace OdoDrive.Sdhci

/-! ## Words for traces -/

/-- The driver told the device nothing in these events. -/
def NoWrites (l : Trace) : Prop := ∀ x ∈ l, ∀ r v a ws last, x ≠ .write r v ∧ x ≠ .store a ws last

/-- It sent no command. -/
def NoCommand (l : Trace) : Prop := ∀ x ∈ l, ∀ v, x ≠ .write command v

/-- Transfer Complete was cleared, and no command was sent since. -/
def Cleared (t : Trace) : Prop :=
  ∃ since v older, t = since ++ .write status v :: older ∧ bit v 1 ∧ NoCommand since

/-- After `t0` the driver told the controller to reset itself, and nothing since. -/
def ResetSent (t0 t : Trace) : Prop :=
  ∃ since before, t = since ++ .write clockControl 0x1000000 :: before ∧ NoWrites since ∧ t0 <:+ before

/-- After `t0` the driver sent a command with data, with Transfer Complete cleared before, and no command
since. -/
def Sent (t0 t : Trace) : Prop :=
  ∃ since v before, t = since ++ .write command v :: before ∧ bit v 21 ∧ NoCommand since ∧
    Cleared before ∧ t0 <:+ before

/-- After `t0` the controller showed that it is done with every buffer, and the driver told it nothing
since. -/
def Shown (c : Config) (t0 t : Trace) : Prop := ∀ s, (hardware c.reach).Released t0 t s

/-- The controller was told which kind of descriptors to use, and none of the ways of version 4. -/
def Wired (c : Config) (t : Trace) : Prop :=
  (∀ v, Register t hostControl v → bits v 3 2 = if c.wide then 3 else 2) ∧
    ∀ v, Register t hostControl2 v → bit v 28 = false ∧ bit v 26 = false

/-- What the trace holds in a phase. `t0` is any moment before what is under way. -/
structure Traced (c : Config) (p : Phase) (t0 t : Trace) : Prop where
  /-- It is a moment before. -/
  suffix : t0 <:+ t
  /-- The controller was set up. -/
  wired : p ≠ .off → p ≠ .reset → Wired c t
  /-- It is resetting itself. -/
  reset : p = .reset → ResetSent t0 t
  /-- Before a command with data can come, Transfer Complete is cleared. -/
  cleared : p = .fastClock ∨ p = .tuned ∨ p = .ready ∨ p = .judged ∨ p = .programming → Cleared t
  /-- Blocks are on their way. -/
  sent : p = .moving → Sent t0 t
  /-- They have arrived. -/
  shown : p = .busy ∨ p = .checking → Shown c t0 t

/-! ## Actions -/

/-- What some actions add to the trace. -/
def added (actions : List Action) : Trace := (actions.filterMap Action.event).reverse

/-- The commands that move blocks. -/
def moves : List Nat := [17, 18, 24, 25]

/-- An action that says nothing of memory, and leaves the controller wired as it is. -/
def Tame (c : Config) : Action → Prop
  | .write r v | .paced r v _ => (r = clockControl → bit v 24 = false) ∧
      (r = hostControl2 → bit v 28 = false ∧ bit v 26 = false) ∧
      (r = hostControl → bits v 3 2 = if c.wide then 3 else 2) ∧
      (r = command → bits v 24 6 ∈ allowed ∧ bits v 24 6 ∉ moves ∧ bit v 21 = false)
  | .store _ _ _ => False
  | _ => True

/-- What a step that starts no request does to the trace. -/
structure Did (c : Config) (t0 t : Trace) (answer : Answer) : Prop where
  /-- The trace holds what it has to in the new phase. -/
  traced : Traced c answer.1.phase t0 (added answer.2.1 ++ t)
  /-- The rules are kept. -/
  kept : t.Kept (allows c) → (added answer.2.1 ++ t).Kept (allows c)
  /-- Only the last action asks. -/
  asks : ∀ a ∈ answer.2.1.dropLast, a.asks = false
  /-- New commands are ones that may be sent, and move no blocks. -/
  commands : ∀ v t1, .write command v :: t1 <:+ added answer.2.1 ++ t →
    .write command v :: t1 <:+ t ∨ bits v 24 6 ∈ allowed ∧ bits v 24 6 ∉ moves

/-- Every new command among some actions is one that may be sent and moves no blocks. -/
def Modest (t : Trace) (actions : List Action) : Prop :=
  ∀ v t1, .write command v :: t1 <:+ added actions ++ t →
    .write command v :: t1 <:+ t ∨ bits v 24 6 ∈ allowed ∧ bits v 24 6 ∉ moves

/-- Phases in which nothing is under way that later steps rely on. -/
def Phase.plain : Phase → Bool
  | .off | .reset | .fastClock | .tuned | .ready | .judged | .programming | .moving | .busy | .checking => false
  | _ => true

end OdoDrive.Sdhci

/-!
# How a request goes on

There are few ways in which a request can go on (`Fate`). `OdoDrive.Sdhci.Driver.Theorems.Jobs` proves that each
step is one of them.
-/

namespace OdoDrive.Sdhci

/-- What a request that was taken has: whole blocks. -/
def Job.Whole : Job → Prop
  | .read _ count buffers | .write _ count buffers => (buffers.map (·.length)).sum = 512 * count
  | .flush => True

/-- What holds of the driver's memory between two calls. -/
structure Sane (s : State) : Prop where
  /-- Blocks on their way are those of a request that moves blocks. -/
  moving : s.phase = .moving ∨ s.phase = .busy ∨ s.phase = .checking →
    ∃ job, s.loan = some job ∧ job ≠ .flush
  /-- A question about the card's state is a flush. -/
  asking : s.phase = .sent .status ∨ s.phase = .judged ∨ s.phase = .programming → s.loan = some .flush
  /-- Buffers are lent while a request is open, and until the controller has reset itself. -/
  idle : s.phase.working = false → s.phase ≠ .reset → s.loan = none
  /-- The request has whole blocks. -/
  whole : ∀ job, s.loan = some job → job.Whole

/-- The ways in which a step that starts no request can go on. -/
inductive Fate (s : State) : Answer → Prop where
  /-- Nothing is over. -/
  | quiet (s' : State) (actions : List Action) : s'.loan = s.loan → s'.next = s.next → s'.now = s.now →
      s'.phase.working = s.phase.working → (s.phase.working = true → s'.due = s.due) → Sane s' →
      Fate s (s', actions, [])
  /-- The request failed. Its buffers stay lent. -/
  | failed (s' : State) (actions : List Action) : s.phase.working = true → s'.loan = s.loan →
      s'.next = s.next → s'.now = s.now → s'.phase = .reset → Sane s' →
      Fate s (s', actions, [.finished (s.next - 1) none])
  /-- The request is over. If it moved blocks, its data were checked. -/
  | over (s' : State) (actions : List Action) (moved : Option Nat) (job : Job) : s.phase.working = true →
      s.loan = some job → s'.loan = none → s'.next = s.next → s'.now = s.now → s'.phase = .ready →
      (∀ n, moved = some n → n ≤ (job.buffers.map (·.length)).sum) →
      (job.buffers = [] ∨ s.phase = .checking) → Sane s' →
      Fate s (s', actions, [.finished (s.next - 1) moved, .returned (s.next - 1)])
  /-- The controller has reset itself, and the buffers of a request that failed come back. -/
  | released (s' : State) (actions : List Action) (job : Job) : s.phase = .reset → s.loan = some job →
      s'.loan = none → s'.next = s.next → s'.now = s.now → s'.phase = .slowClock → Sane s' →
      Fate s (s', actions, [.returned (s.next - 1)])

end OdoDrive.Sdhci

/-!
# What the SD card driver does when it takes a request

A request is taken only when the card is ready, so nothing else is under way. Its buffers were looked at
(`taken`), which is where every address and length in the table comes from.
-/

namespace OdoDrive.Sdhci

/-! ## What was looked at -/

/-- What holds of the buffers of a request that was taken. -/
structure Fit (c : Config) (job : Job) : Prop where
  /-- Each can be named by a descriptor. -/
  named : ∀ b ∈ job.buffers, Named c b
  /-- Each lies in one part of the memory for buffers. -/
  inside : ∀ b ∈ job.buffers, ∃ r ∈ c.memory.grant.buffers, b.Within r
  /-- They share nothing. -/
  apart : job.buffers.Pairwise Span.Apart
  /-- They hold whole blocks. -/
  whole : job.Whole

/-! ## What is sent -/

/-- What the trace holds before the command that moves blocks. -/
def before (c : Config) (first count : Nat) (buffers : List Span) (t : Trace) : Trace :=
  .write argument first :: .write block (512 + 65536 * count) ::
    .write tableHigh (c.memory.grant.rings.start / 2 ^ 32) ::
    .write tableLow (c.memory.grant.rings.start % 2 ^ 32) ::
    .store c.memory.grant.rings.start (table c.wide buffers) 0 :: t

/-- A command that moves blocks goes out after this trace, for this request. -/
def Ordered (v : Nat) (t : Trace) (job : Job) : Prop :=
  ∃ first count, bits v 24 6 ∈ [18, 25] ∧ Register t argument first ∧ count < 65536 ∧
    Register t block (512 + 65536 * count) ∧ bit v 1 ∧
    ((bits v 24 6 = 18 ∧ ∃ buffers, job = .read first count buffers) ∨
      (bits v 24 6 = 25 ∧ ∃ buffers, job = .write first count buffers))

/-- What the driver does when it takes a request. -/
structure Takes (c : Config) (s : State) (t : Trace) (job : Job) (answer : Answer) : Prop where
  /-- It is lent the buffers. -/
  loan : answer.1.loan = some job
  /-- The next request has another ticket. -/
  next : answer.1.next = s.next + 1
  /-- It has not forgotten the time. -/
  now : answer.1.now = s.now
  /-- The request has a limit. -/
  due : answer.1.due = later s.now c.limit
  /-- It is open. -/
  working : answer.1.phase.working = true
  /-- Its state is as it should be. -/
  sane : Sane answer.1
  /-- It says so. -/
  news : answer.2.2 = [.accepted s.next job]
  /-- The trace holds what it has to. -/
  traced : ∀ t0, t0 <:+ t → Traced c answer.1.phase t0 (added answer.2.1 ++ t)
  /-- The rules are kept. -/
  kept : t.Kept (allows c) → (added answer.2.1 ++ t).Kept (allows c)
  /-- Only the last action asks. -/
  asks : ∀ a ∈ answer.2.1.dropLast, a.asks = false
  /-- The one new command that moves blocks is for this request. -/
  commands : ∀ v t1, .write command v :: t1 <:+ added answer.2.1 ++ t → .write command v :: t1 <:+ t ∨
    bits v 24 6 ∈ allowed ∧ (bits v 24 6 ∈ moves → t <:+ t1 ∧ Ordered v t1 job)

end OdoDrive.Sdhci

/-!
# What always holds

One statement about everything that can happen (`Inv`). All promises of the driver follow from it, and
`OdoDrive.Sdhci.Driver.Theorems.Promises` proves them.
-/

namespace OdoDrive.Sdhci

/-! ## Tickets -/

/-- The ticket in the news that a request was taken. -/
def took : News Job → Option Nat
  | .accepted k _ => some k
  | _ => none

/-- That in the news that one is over. -/
def ended : News Job → Option Nat
  | .finished k _ => some k
  | _ => none

/-- That in the news that buffers come back. -/
def gave : News Job → Option Nat
  | .returned k => some k
  | _ => none

/-- The tickets in some news. -/
def tickets (f : News Job → Option Nat) (said : List (Said Job)) : List Nat := said.filterMap fun x => f x.news

/-- News that came now. -/
def fresh (t : Trace) (time : Nat) (news : List (News Job)) : List (Said Job) :=
  (news.map fun n => ⟨t, time, n⟩).reverse

/-! ## What holds at every moment -/

/-- Each command was one that may be sent. One that moves blocks was for a request that was open. -/
def Commanded (said : List (Said Job)) (t : Trace) : Prop :=
  ∀ v t1, .write command v :: t1 <:+ t → bits v 24 6 ∈ allowed ∧ (bits v 24 6 ∈ moves →
    ∃ k job t' time, Ordered v t1 job ∧ ⟨t', time, .accepted k job⟩ ∈ said ∧ t' <:+ t1 ∧
      ∀ x ∈ said, ∀ moved, x.news = .finished k moved → t1 <:+ x.trace)

/-- What holds between two calls. -/
structure Inv (c : Config) (s : State) (t : Trace) (time : Nat) (said : List (Said Job)) : Prop where
  /-- The driver knows the time. -/
  now : s.now = time
  /-- Its state is as it should be. -/
  sane : Sane s
  /-- So is the trace. -/
  traced : Traced c s.phase [] t
  /-- The rules of the main theorem were kept. -/
  kept : t.Kept (allows c)
  /-- Tickets count up. -/
  order : (tickets took said).Pairwise (· > ·)
  /-- The next one is new. -/
  below : ∀ k ∈ tickets took said, k < s.next
  /-- The request whose buffers are lent is the last one that was taken. -/
  loan : ∀ job, s.loan = some job → ∃ t0 n, ⟨t0, n, .accepted (s.next - 1) job⟩ ∈ said ∧
    Traced c s.phase t0 t ∧ (s.phase.working = true → s.due = later n c.limit) ∧
    (s.phase.working = true → s.next - 1 ∉ tickets ended said) ∧ s.next - 1 ∉ tickets gave said
  /-- Every other one is over. -/
  closed : ∀ k ∈ tickets took said, k ∈ tickets ended said ∧ k ∈ tickets gave said ∨
    s.loan ≠ none ∧ k = s.next - 1 ∧ (s.phase.working = false → k ∈ tickets ended said)
  /-- Each ended once. -/
  ends : (tickets ended said).Nodup ∧ ∀ k ∈ tickets ended said, k ∈ tickets took said
  /-- Each gave its buffers back once. -/
  gives : (tickets gave said).Nodup ∧ ∀ k ∈ tickets gave said, k ∈ tickets took said
  /-- What was taken was looked at. -/
  fit : ∀ t0 n k q, ⟨t0, n, .accepted k q⟩ ∈ said → Fit c q
  /-- Buffers come back, and requests succeed, only when the controller is done. -/
  real : ∀ t0 n k q x, ⟨t0, n, .accepted k q⟩ ∈ said → x ∈ said →
    (x.news = .returned k ∨ ∃ m, x.news = .finished k (some m)) →
    ∀ b ∈ q.buffers, (hardware c.reach).Released t0 x.trace b
  /-- No more is said to be moved than the buffers have. -/
  most : ∀ t0 n k q x m, ⟨t0, n, .accepted k q⟩ ∈ said → x ∈ said → x.news = .finished k (some m) →
    m ≤ (q.buffers.map (·.length)).sum
  /-- The commands were for requests that were open. -/
  commands : Commanded said t

/-! ## When it asks to be called -/

/-- While a request is open, the driver asks to be called no later than when it gives up. -/
def State.InTime (s : State) : Prop := s.phase.working = true → s.wake ≤ s.due

/-! ## Work -/

/-- How many questions in a row the driver may still ask, from a phase in which it asked one. -/
def State.patience (s : State) : Nat := match s.phase with
  | .sent _ => 23
  | .drain => 6 + (16 - s.fetched)
  | .moving => 6
  | .drained | .busy => 5
  | .identified | .sized | .checking => 4
  | .off | .slowClock | .lift | .fastClock => 1
  | .reset => 2
  | _ => 3

/-- If the answer has a question, the driver is nearer to the end of its questions. -/
def Nearer (s : State) (answer : Answer) : Prop :=
  (∃ a ∈ answer.2.1, a.asks = true) → answer.1.patience < s.patience

end OdoDrive.Sdhci
