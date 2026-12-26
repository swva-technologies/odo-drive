-- SPDX-License-Identifier: MIT
import OdoDrive.Promises

/-!
# The SD card driver

What the driver does, as one machine. `OdoDrive.Core.Sdhci` is the code that runs, and
`OdoDrive.Refinement.Sdhci` proves that it does the same. The promises are proved of this machine, in
`OdoDrive.Theorems.Sdhci`.

**One way in.** The driver resets the controller, sets it up, and goes through the commands with which
an SD card starts. Whatever goes wrong, at any time, leads back to the reset. So there is no second way to
handle an error, and after one the card is in a state that is known.

**One request at a time.** Another is refused until the first is over. A request names up to
`Config.entries` buffers, each up to 64 KiB.

**What it waits for.** Every state says until when nothing has to happen (`State.wake`). Before that, only an
interrupt of the controller is a reason to call.

Commands, their arguments and the card's answers are from the SD Physical Layer Simplified Specification,
version 9.10, chapter 4. Registers are from the SD Host Controller Simplified Specification, version 3.00,
chapter 2. Times are in microseconds.
-/

namespace OdoDrive.Sdhci

/-! ## Registers that say nothing of memory -/

/-- Block Size, in bytes. -/
def blockSize : Nat := 0x04
/-- Response: the first of four words. -/
def response : Nat := 0x10
/-- Its second word. -/
def response1 : Nat := 0x14
/-- Its fourth word, where the answer to a stop goes that the controller sent by itself. -/
def response3 : Nat := 0x1c
/-- Buffer Data Port: data that do not go to memory. -/
def dataPort : Nat := 0x20
/-- Present State: bit 20 is the level of the first data line, which a busy card holds low. -/
def present : Nat := 0x24
/-- Power Control. -/
def power : Nat := 0x29
/-- Clock Control: bit 0 turns the clock on, bit 1 says that it is stable, bit 2 gives it to the card. -/
def clockControl : Nat := 0x2c
/-- Timeout Control: how long the controller waits for data. -/
def timeout : Nat := 0x2e
/-- Which events `status` shows. -/
def statusEnable : Nat := 0x34
/-- Which errors it shows. -/
def errorEnable : Nat := 0x36
/-- Which events raise an interrupt. -/
def signals : Nat := 0x38
/-- Which errors do. -/
def errorSignals : Nat := 0x3a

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
  /-- Command 6: change to high speed. The answer is 64 bytes of data. -/
  | speed
  /-- Command 13: how are you? -/
  | status
  deriving DecidableEq, Repr

/-- What the Command register gets: the number, whether data follow, which checks, and the kind of answer. -/
def Stage.command : Stage → Nat
  | .go => 0x0000
  | .probe => 0x081a
  | .app | .appWires => 0x371a
  | .power => 0x2902
  | .identify => 0x0209
  | .address => 0x031a
  | .size => 0x0909
  | .select => 0x071b
  | .wires => 0x061a
  | .speed => 0x063a
  | .status => 0x0d1a

/-- The bit of `status` that ends the wait: the command is complete, or the card is no longer busy after it,
or there are data to fetch. -/
def Stage.awaits : Stage → Nat
  | .select => 1
  | .speed => 5
  | _ => 0

/-- What the driver is doing. -/
inductive Phase where
  /-- Nothing yet. -/
  | off
  /-- The controller resets itself. -/
  | reset
  /-- Its clock starts, slow enough for a new card. -/
  | slowClock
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

/-- What is known of the blocks that were written since the last flush. -/
inductive Written where
  /-- There are none. -/
  | nothing
  /-- There are some, and nothing went wrong since. -/
  | some
  /-- Something went wrong since. The next flush fails, and says so in this way. -/
  | doubtful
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
  /-- How many words of the answer to `speed` were fetched. -/
  fetched : Nat
  /-- Whether the card said that it is at high speed. -/
  quick : Bool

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
    fetched := 0, quick := false }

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

/-! ## What it writes -/

/-- What Host Control 1 holds: the kind of ADMA2, and how the card is wired. -/
def control (c : Config) : Nat := if c.wide then 0x18 else 0x10

/-- What Clock Control holds to divide the clock by twice this number. -/
def divided (n : Nat) : Nat := 256 * (n % 256) + 64 * (n / 256 % 4)

/-- For at most 400 kHz. -/
def slow (c : Config) : Nat := (5 * c.clock + 3) / 4

/-- For at most 50 MHz at high speed, and 25 MHz without. -/
def full (c : Config) (quick : Bool) : Nat := if quick then (c.clock + 99) / 100 else (c.clock + 49) / 50

/-- What the Argument register gets for a command. -/
def argumentOf (s : State) : Stage → Nat
  | .probe => 0x1aa
  -- Cards of the kinds SDHC and SDXC are served, at 3.2 to 3.4 volts.
  | .power => 0x40300000
  | .size | .select | .appWires | .status => s.address / 65536 % 65536 * 65536
  | .wires => 2
  | .speed => 0x80fffff1
  | _ => 0

/-- What to set up before a command. Only the one with data needs something. It moves them without
DMA. -/
def Stage.setup : Stage → List Action
  | .speed => [.write blockSize 64, .write blockCount 1, .write transferMode 0x10]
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
the lines of the cache, and in one part of the memory for buffers. -/
def usable (c : Config) (b : Span) : Bool :=
  let line := match c.memory.buffers with
    | .same => 1
    | .lines n => n
  decide (1 ≤ b.length ∧ b.length ≤ 65536 ∧ b.start % 8 = 0 ∧ b.length % 8 = 0 ∧
    b.start % line = 0 ∧ b.length % line = 0) &&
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
    [.write softwareReset 1, .read softwareReset], [])

/-- Gives up. A request that is open has failed. Its buffers stay lent until the controller has reset
itself. A card that does not start gets a pause of a second, because there may be none. -/
def fail (s : State) : Answer :=
  let (s', actions, _) := begin { s with
    rest := if s.phase.working then 10000 else 1000000
    written := if s.written = .nothing ∧ s.writing = false then .nothing else .doubtful }
  (s', actions, if s.phase.working then [.finished (s.next - 1) none] else [])

/-- Sends a command of the start, after some other actions. -/
def issue (s : State) (stage : Stage) (before : List Action) : Answer :=
  ({ s with phase := .sent stage, wake := s.due },
    before ++ stage.setup ++ [.write signals (2 ^ stage.awaits), .write argument (argumentOf s stage),
      .write command stage.command], [])

/-- The controller has reset itself, so it is done with every buffer. Sets it up. -/
def setUp (c : Config) (s : State) : Answer :=
  ({ s with phase := .slowClock, loan := none, due := later s.now 5000000, wake := later s.now moment
            quick := false },
    c.board.map (fun (r, v) => .board r v) ++
      [.write timeout 0x0e, .write power 0x0f, .write hostControl (control c),
        .write statusEnable 0x23, .write errorEnable 0x3ff, .write errorSignals 0x3ff,
        .write clockControl (divided (slow c) + 1), .read clockControl],
    if s.loan.isSome then [.returned (s.next - 1)] else [])

/-- Clears what `status` shows, so that it can show it again. -/
def clear : Action := .write status 0x33

/-- Reads the answer to a command. -/
def hearing (s : State) (phase : Phase) (register : Nat) : Answer :=
  ({ s with phase }, [clear, .read register], [])

/-- Gives the card its full clock and the controller its wires, after some other actions. -/
def speedUp (c : Config) (s : State) (before : List Action) : Answer :=
  ({ s with phase := .fastClock, wake := later s.now moment },
    before ++ [.write clockControl 0, .write hostControl (control c + 2 + if s.quick then 4 else 0),
      .write clockControl (divided (full c s.quick) + 1), .read clockControl], [])

/-- A command of the start is through. -/
def arrived (c : Config) (s : State) : Stage → Answer
  | .go => issue s .probe [clear]
  | .probe => hearing s .probed response
  | .app => issue s .power [clear]
  | .power => hearing s .powered response
  | .identify => hearing s .identified response
  | .address => hearing s .addressed response
  | .size => hearing s .sized response1
  | .select => issue s .appWires [clear]
  | .appWires => issue s .wires [clear]
  | .wires => if c.fast then issue s .speed [clear, .write hostControl (control c + 2)]
    else speedUp c s [clear]
  | .speed => ({ s with phase := .drain, fetched := 0 }, [clear, .read dataPort], [])
  | .status => hearing s .judged response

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
    ({ s with phase := .ready, loan := none, wake := never, written }, clear :: actions,
      [.finished (s.next - 1) (some (512 * count)), .returned (s.next - 1)])
  match s.loan with
  | some (.read _ count buffers) => over count s.written (care c .refresh buffers)
  | some (.write _ count _) => over count (if s.written = .doubtful then .doubtful else .some) []
  | _ => fail s

/-- The card has everything that was written, or something went wrong since the last flush. -/
def flushed (s : State) : Answer :=
  ({ s with phase := .ready, loan := none, wake := never, written := .nothing }, [.write signals 2],
    [.finished (s.next - 1) (if s.written = .doubtful then none else some 0), .returned (s.next - 1)])

/-- The driver hears what it asked for. Anything else says nothing to it. -/
def hear (c : Config) (s : State) (register v : Nat) : Answer :=
  if register = softwareReset then match s.phase with
    | .reset => if bit v 0 then again s else setUp c s
    | _ => still s
  else if register = clockControl then match s.phase with
    | .slowClock => if bit v 1 then
        ({ s with phase := .settle, wake := later s.now s.rest },
          [.write clockControl (divided (slow c) + 5)], [])
      else again s
    | .fastClock => if bit v 1 then
        ({ s with phase := .ready, wake := never },
          [.write clockControl (divided (full c s.quick) + 5), .write blockSize 512, .write signals 2], [])
      else again s
    | _ => still s
  else if register = status then match s.phase with
    | .sent stage => if bit v 15 then fail s else if bit v stage.awaits then arrived c s stage else still s
    | .drained => if bit v 15 then fail s else if bit v 1 then speedUp c s [clear] else still s
    | .moving => if bit v 15 then fail s else if bit v 1 then match s.loan with
        | some (.write ..) => ({ s with phase := .busy }, [.read present], [])
        | _ => ({ s with phase := .checking }, [.read response3], [])
      else still s
    | _ => still s
  else if register = response then match s.phase with
    | .probed => if v % 4096 = 0x1aa then issue s .app [] else fail s
    | .powered => if bit v 31 then if bit v 30 then issue s .identify [] else fail s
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
      let quick := if s.fetched = 4 then decide (v % 16 = 1) else s.quick
      if 15 ≤ s.fetched then ({ s with phase := .drained, wake := s.due }, [.read status], [])
      else ({ s with fetched := s.fetched + 1, quick }, [.read dataPort], [])
    | _ => still s
  else if register = present then match s.phase with
    | .busy => if bit v 20 then ({ s with phase := .checking, wake := s.due }, [.read response3], [])
      else still { s with wake := s.soon moment }
    | _ => still s
  else still s

/-- The register that a phase waits for. -/
def Phase.asks : Phase → Nat
  | .reset => softwareReset
  | .slowClock | .fastClock => clockControl
  | .sent _ | .drained | .moving => status
  | .identity | .sized => response1
  | .capacity | .checking => response3
  | .drain => dataPort
  | .busy => present
  | _ => response

/-- The driver hears what time it is, or that there was an interrupt. -/
def tick (s : State) : Answer :=
  if s.phase = .off then begin s
  else if s.phase = .ready then still s
  else if s.phase = .reset then ask s softwareReset
  else if s.due ≤ s.now then fail s
  else match s.phase with
    | .settle => if s.wake ≤ s.now then issue s .go [] else still s
    | .powering => if s.wake ≤ s.now then issue s .app [] else still s
    | .programming => if s.wake ≤ s.now then issue s .status [] else still s
    | phase => ask s phase.asks

/-- Sends a command that moves blocks. The controller counts them and stops the card after the last. The
address of the table is written each time, because the controller moves it on. -/
def move (c : Config) (first count mode code : Nat) (buffers : List Span) : List Action :=
  .store c.memory.grant.rings.start (table c.wide buffers) 0 :: care c .clean buffers ++
    [.write tableLow (c.memory.grant.rings.start % 2 ^ 32),
      .write tableHigh (c.memory.grant.rings.start / 2 ^ 32),
      .write blockCount count, .write argument first, .write transferMode mode, .write command code]

/-- The caller wants something. -/
def submit (c : Config) (s : State) (job : Job) : Answer :=
  if taken c s job then
    let due := later s.now c.limit
    let s := { s with next := s.next + 1, loan := some job, due, wake := due }
    let news := [.accepted (s.next - 1) job]
    match job with
    | .read first count buffers => ({ s with phase := .moving }, move c first count 0x37 0x123a buffers, news)
    | .write first count buffers => ({ s with phase := .moving }, move c first count 0x27 0x193a buffers, news)
    | .flush =>
      let (s, actions, _) := issue s .status []
      (s, actions, news)
  else (s, [], [.refused job])

/-- One call. -/
def step (c : Config) (s : State) : Input Job → Answer
  | .submit job => submit c s job
  | .register r v => hear c s r v
  | .words _ _ _ => still s
  | .time now => tick { s with now := max now s.now }

/-- The SD card driver. -/
def card : Card := { State, start, step, ready, wake := State.wake }

end OdoDrive.Sdhci
