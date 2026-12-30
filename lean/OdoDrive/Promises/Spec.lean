-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Sdhci.Spec
import OdoDrive.Hardware.Xhci.Spec
import OdoDrive.Hardware.Gem.Spec
import OdoDrive.Hardware.Nvme.Spec
import OdoDrive.Hardware.Bridge.Spec
import OdoDrive.Hardware.Smmu.Spec
import OdoDrive.Hardware.Storage.Spec
import OdoDrive.Hardware.Pl011.Spec
import OdoDrive.Hardware.Rng200.Spec

/-!
# What odo-drive promises

Every theorem this project exists to prove, as a statement a reader can check without reading a
proof. Each `structure … : Prop` whose name ends in `Promise` is a list of promises, and each of its
fields is one. The step of `planning/PLAN.md` that builds a driver proves its lists.
`OdoDriveAudit/Kept.lean` has those that are proved, and `cargo xtask lean` says which are open.

**How to read it.** A driver may not exist yet, so its functions are parameters. Everything else is
defined in full, here or in `OdoDrive/Hardware/`, which says what each controller follows in memory.

**No board appears here.** Each promise is for every configuration that the controller's `Valid`
accepts.

**Rules for changing it.** A statement changes only in a pull request that says so. One that turns
out false or too strong is reported to the maintainer, never weakened quietly. What the promises
are worth, and where they stop, is in `docs/THREAT_MODEL.md`.

**What these lists leave out.** A driver that refused every request would keep most of them. What
it should answer is its specification's to say, and `Core.Promise.equal` ties the running code to
that. That real cards, devices and networks then work is shown by tests, not proved.
-/

namespace OdoDrive

/-! ## 1. Every core

Two more facts are not fields, because no core that compiles can break them. A core reaches its own
memory only through a load and a store that take a proof that the place is inside. And Lean
accepts only functions that stop.
-/

/-- A core beside its specification. -/
structure Core (Config Input Answer : Type) where
  /-- What the core should answer. -/
  specification : Config → Input → Answer
  /-- What the code that is linked answers. -/
  running : Config → Input → Answer
  /-- How many times its loops go round. Every loop of a core is one shared function that counts its
  own rounds, so this is not a separate estimate. -/
  rounds : Config → Input → Nat
  /-- The most rounds allowed. It is not given the input, so nothing that a device, a card or a
  network says can raise it. -/
  budget : Config → Nat

/-- What every core promises. -/
structure Core.Promise {Config Input Answer : Type} (core : Core Config Input Answer) : Prop where
  /-- The code that runs answers exactly what the specification says. -/
  equal : ∀ config input, core.running config input = core.specification config input
  /-- One call does a limited amount of work, whatever the input holds. -/
  bounded : ∀ config input, core.rounds config input ≤ core.budget config

/-! ## 2. The memory a driver is given -/

/-- How the processor and the device see the same memory. -/
inductive Sharing where
  /-- Each sees what the other wrote: the device snoops the caches, or the memory is not cached. -/
  | same
  /-- The processor caches it in lines of this many bytes, and the device does not look there. The
  driver asks for lines to be written back or dropped. -/
  | lines (size : Nat)
  deriving DecidableEq, Repr

/-- The memory of one device. -/
structure Memory where
  /-- Which it is. -/
  grant : Grant
  /-- How many bits an address may have that this device is given. -/
  addressBits : Nat
  /-- How the rings are shared. -/
  rings : Sharing
  /-- How the buffers are shared. -/
  buffers : Sharing

/-- A range of whole lines, if there are lines. -/
def Sharing.Whole (sharing : Sharing) (s : Span) : Prop :=
  match sharing with
  | .same => True
  | .lines n => 4 ≤ n ∧ s.start % n = 0 ∧ s.length % n = 0

/-- What every device's memory has to be. -/
structure Memory.Valid (m : Memory) : Prop where
  /-- Addresses have 32 bits or more. -/
  bits : 32 ≤ m.addressBits ∧ m.addressBits ≤ 64
  /-- The device can address all of it. -/
  reached : ∀ s ∈ m.grant.rings :: m.grant.buffers, s.start + s.length ≤ 2 ^ m.addressBits
  /-- No two parts share a byte. -/
  apart : (m.grant.rings :: m.grant.buffers).Pairwise Span.Apart
  /-- No two parts share a cache line that needs care. -/
  whole : m.rings.Whole m.grant.rings ∧ ∀ b ∈ m.grant.buffers, m.buffers.Whole b

/-! ## 3. Every driver

A driver is one machine for the caller. The caller tells it something: a request, the time, or what a
register or a descriptor held. It answers with a list of actions, which the Rust part does in
order, and with news for the caller. So every register write and every descriptor comes out of a
core, and Rust adds none.
-/

/-- What a driver asks the Rust part to do. -/
inductive Action where
  /-- Write a register of the controller. -/
  | write (register value : Nat)
  /-- Write a register of the controller, and then do nothing with the controller for so many microseconds. Some lose a write
  that comes too soon after another while the clock of the bus behind them is slow. -/
  | paced (register value pause : Nat)
  /-- Read a register of the controller, once, and tell the driver. -/
  | read (register : Nat)
  /-- Write a descriptor so that the device sees all other words before the word `last`. -/
  | store (address : Nat) (words : List Nat) (last : Nat)
  /-- Read a descriptor of this many words, each once, the word `first` before all others, and tell
  the driver. -/
  | load (address count first : Nat)
  /-- Write a register of the board, as the board part says. -/
  | board (register value : Nat)
  /-- Make what the processor wrote to this buffer visible to the device. -/
  | clean (buffer : Span)
  /-- Make what the device wrote to this buffer visible to the processor. -/
  | refresh (buffer : Span)

/-- What an action adds to the trace. What was read is added when the answer comes. -/
def Action.event : Action → Option Event
  | .write r v | .paced r v _ => some (.write r v)
  | .store a ws last => some (.store a ws last)
  | .board r v => some (.board r v)
  | _ => none

/-- Whether it asks for what only the device knows. -/
def Action.asks : Action → Bool
  | .read _ | .load _ _ _ => true
  | _ => false

/-- What a driver is told. Any value can come at any time, also one it did not ask for. -/
inductive Input (Request : Type) where
  /-- The caller wants something done. -/
  | submit (request : Request)
  /-- This register held this value. -/
  | register (register value : Nat)
  /-- This descriptor held these words, read from this one on. -/
  | words (address : Nat) (words : List Nat) (first : Nat)
  /-- It is now this late. -/
  | time (now : Nat)

/-- What an input adds to the trace. -/
def Input.events {Request : Type} : Input Request → Trace
  | .register r v => [.read r v]
  | .words a ws first => [.load a ws first]
  | _ => []

/-- News for the caller. An answer and the buffers can come apart: a controller that never says that
it has stopped may still write, so the request fails and its buffers stay lent. -/
inductive News (Request : Type) where
  /-- The request was taken and has this ticket. -/
  | accepted (ticket : Nat) (request : Request)
  /-- The request was not taken. -/
  | refused (request : Request)
  /-- The request is over. It moved this many bytes, or it failed. -/
  | finished (ticket : Nat) (moved : Option Nat)
  /-- The request's buffers are the caller's again. -/
  | returned (ticket : Nat)

/-- The request that this news answers, if it says whether one was taken. -/
def News.answer {Request : Type} : News Request → Option Request
  | .accepted _ q | .refused q => some q
  | _ => none

/-- A driver. -/
structure Driver where
  /-- What it is told at the start. -/
  Config : Type
  /-- The controller it drives. The configuration says what a chip does otherwise than its standard says. -/
  hardware : Config → Hardware
  /-- The configurations it accepts. -/
  Valid : Config → Prop
  /-- The registers in which the controller describes itself. They were read before the start. -/
  capabilities : List Nat
  /-- What they held agrees with the configuration. -/
  Agrees : Config → (Nat → Nat) → Prop
  /-- The memory in a configuration. -/
  memory : Config → Memory
  /-- What the caller can ask for. -/
  Request : Type
  /-- The buffers of a request. -/
  buffers : Request → List Span
  /-- How long a request may take, if there is a limit. -/
  limit : Config → Request → Option Nat
  /-- What it remembers, in memory that no device can reach. -/
  State : Type
  /-- How it starts. -/
  start : Config → State
  /-- One call. -/
  step : Config → State → Input Request → State × List Action × List (News Request)

/-- One piece of news, with what had happened by then. -/
structure Said (Request : Type) where
  /-- The trace at that time, with what the driver had just been told. -/
  trace : Trace
  /-- The time. -/
  time : Nat
  /-- The news. -/
  news : News Request

/-- All that happened to a driver. -/
structure History (d : Driver) where
  /-- What it remembers. -/
  state : d.State
  /-- What happened between it and the device. -/
  trace : Trace
  /-- The latest time it was told. -/
  time : Nat
  /-- All news so far, the newest first. -/
  said : List (Said d.Request)

/-- One more call. -/
def History.next {d : Driver} (c : d.Config) (h : History d) (i : Input d.Request) : History d :=
  let trace := i.events ++ h.trace
  let time := match i with
    | .time now => max now h.time
    | _ => h.time
  let (state, actions, news) := d.step c h.state i
  { state, time
    trace := (actions.filterMap Action.event).reverse ++ trace
    said := (news.map fun n => ⟨trace, time, n⟩).reverse ++ h.said }

/-- Everything that can happen to a driver, whatever it is told and in whatever order. -/
inductive Driver.Happens (d : Driver) (c : d.Config) : History d → Prop where
  /-- Only the registers in which the controller describes itself were read. -/
  | start (registers : Nat → Nat) : d.Agrees c registers →
      d.Happens c ⟨d.start c, d.capabilities.map fun r => .read r (registers r), 0, []⟩
  /-- One more call. -/
  | next {h : History d} (i : Input d.Request) : d.Happens c h → d.Happens c (h.next c i)

/-- A request was taken, and when. -/
def History.Accepted {d : Driver} (h : History d) (ticket : Nat) (q : d.Request) (at_ : Trace)
    (time : Nat) : Prop := ⟨at_, time, .accepted ticket q⟩ ∈ h.said

/-- The tickets that were given out. -/
def History.accepted {d : Driver} (h : History d) : List Nat :=
  h.said.filterMap fun s => match s.news with | .accepted k _ => some k | _ => none

/-- The tickets whose requests are over. -/
def History.finished {d : Driver} (h : History d) : List Nat :=
  h.said.filterMap fun s => match s.news with | .finished k _ => some k | _ => none

/-- The tickets whose buffers are the caller's again. -/
def History.returned {d : Driver} (h : History d) : List Nat :=
  h.said.filterMap fun s => match s.news with | .returned k => some k | _ => none

/-- Between two moments the controller showed that it was done with this range, and the driver has
told it nothing since. -/
def _root_.DmaIsolation.Hardware.Released (h : Hardware) (from_ to : Trace) (s : Span) : Prop :=
  ∃ later e t, to = later ++ e :: t ∧ from_ <:+ t ∧ h.Done e t s ∧
    ∀ x ∈ later, ∀ r v a words last, x ≠ .write r v ∧ x ≠ .store a words last

export DmaIsolation (Hardware.Released)

/-- What every driver promises, for every configuration it accepts and everything that can happen,
lies of the device, the cable, the card and the network included. -/
structure Driver.Promise (d : Driver) : Prop where
  /-- **The main theorem.** At every moment, after each single action, all memory that the
  controller may touch is memory that the driver was given for it. -/
  confined : ∀ c h, d.Valid c → d.Happens c h →
    ∀ t, t <:+ h.trace → (d.hardware c).Confined (d.memory c).grant t
  /-- The driver itself writes descriptors only where they belong. -/
  stores_inside : ∀ c h, d.Valid c → d.Happens c h → ∀ a words last,
    .store a words last ∈ h.trace → Span.Within ⟨a, 4 * words.length⟩ (d.memory c).grant.rings
  /-- A descriptor that changes hands is written alone and from its first word on, and the word that
  hands it over is written with it and comes last. So the device never finds half of one. -/
  handed_last : ∀ c h, d.Valid c → d.Happens c h → ∀ a words last,
    .store a words last ∈ h.trace → ∀ p s word, (d.hardware c).Follows h.trace p →
      (d.hardware c).Owner h.trace p s word → ¬ Span.Apart ⟨a, 4 * words.length⟩ s →
      a = s.start ∧ last = word ∧ last < words.length
  /-- **Nothing is written under the controller's eyes.** A store is several writes to memory, and a controller that reads
  in between finds a mix of old and new words. So the driver stores only where the controller is not at work: it was never
  there, it showed that it left, or a word of the descriptor says that it is the driver's. -/
  stores_free : ∀ c h, d.Valid c → d.Happens c h → ∀ a words last t, (.store a words last :: t) <:+ h.trace →
    ∀ p s, (d.hardware c).At t p → (d.hardware c).Uses t p s → Span.Apart ⟨a, 4 * words.length⟩ s
  /-- The driver writes only registers of which `Hardware` says what they do to memory. So none of them can lead the
  controller anywhere behind the back of the main theorem. -/
  writes_known : ∀ c h, d.Valid c → d.Happens c h → ∀ r v, .write r v ∈ h.trace → (d.hardware c).Known r
  /-- Where lines of the cache need care, writing one back never undoes what the device wrote. A
  descriptor's lines hold nothing the device writes, or nothing else. -/
  lines_apart : ∀ c h n, d.Valid c → d.Happens c h → (d.memory c).rings = .lines n →
    ∀ a words last, .store a words last ∈ h.trace → ∀ p s, (d.hardware c).Follows h.trace p →
      (d.hardware c).Writes p → (d.hardware c).Touches h.trace p s →
      let lines : Span := ⟨a / n * n, (a + 4 * words.length + n - 1) / n * n - a / n * n⟩
      lines.Apart s ∨ lines.Within s
  /-- A driver asks for one thing at a time, and at the end of its list. The Rust part gives it the answer
  before it does anything else. So what was read is in the trace where it was read, and not after
  something that the driver did later. -/
  asks_last : ∀ c h i, d.Valid c → d.Happens c h →
    ∀ a ∈ (d.step c h.state i).2.1.dropLast, a.asks = false
  /-- Each request that the caller makes is taken or refused at once, and once. No other is, so the
  driver invents none. -/
  answers : ∀ c h i, d.Valid c → d.Happens c h →
    (d.step c h.state i).2.2.filterMap News.answer = match i with
      | .submit q => [q]
      | _ => []
  /-- A request is taken only if each of its buffers lies whole in one part of the memory for
  buffers, and shares nothing with another that is lent. -/
  accepts_inside : ∀ c h k q t n, d.Valid c → d.Happens c h → h.Accepted k q t n →
    (∀ s ∈ d.buffers q, ∃ b ∈ (d.memory c).grant.buffers, s.Within b) ∧
    (d.buffers q).Pairwise Span.Apart ∧
    ∀ k' q' t' n', h.Accepted k' q' t' n' → k' ≠ k → k ∉ h.returned → k' ∉ h.returned →
      ∀ s ∈ d.buffers q, ∀ s' ∈ d.buffers q', s.Apart s'
  /-- No two requests have the same ticket. -/
  tickets_differ : ∀ c h, d.Valid c → d.Happens c h → h.accepted.Nodup
  /-- Each completion belongs to one request that was taken, and each request ends once. -/
  finishes_once : ∀ c h, d.Valid c → d.Happens c h →
    h.finished.Nodup ∧ ∀ k ∈ h.finished, k ∈ h.accepted
  /-- So with the buffers. -/
  returns_once : ∀ c h, d.Valid c → d.Happens c h →
    h.returned.Nodup ∧ ∀ k ∈ h.returned, k ∈ h.accepted
  /-- A buffer is handed back only after the controller showed, since it was lent, that it is done
  with it. -/
  returned_when_done : ∀ c h k q t n t' n', d.Valid c → d.Happens c h → h.Accepted k q t n →
    ⟨t', n', .returned k⟩ ∈ h.said → ∀ s ∈ d.buffers q, (d.hardware c).Released t t' s
  /-- A request succeeds only after that too, and never with more bytes than its buffers have. -/
  success_is_real : ∀ c h k q t n t' n' moved, d.Valid c → d.Happens c h → h.Accepted k q t n →
    ⟨t', n', .finished k (some moved)⟩ ∈ h.said →
      moved ≤ ((d.buffers q).map (·.length)).sum ∧ ∀ s ∈ d.buffers q, (d.hardware c).Released t t' s
  /-- No request with a limit stays open for ever. Once the driver is told that the time is over, the
  request has ended, whatever the device does or does not do. -/
  ends : ∀ c h k q t n most now, d.Valid c → d.Happens c h → h.Accepted k q t n →
    d.limit c q = some most → n + most ≤ now → k ∈ (h.next c (.time now)).finished

/-- What the core that judges a controller promises. It is given the memory and what the capability
registers held, each read once. The caller's wishes are the rest of what it says, such as how long a request
may take. -/
structure Judge.Promise {Wishes Config Refusal : Type} (Valid : Config → Prop) (memory : Config → Memory)
    (Agrees : Config → (Nat → Nat) → Prop)
    (judge : Wishes → Memory → (Nat → Nat) → Except Refusal Config) : Prop where
  /-- It accepts only what the driver can serve, and changes nothing about the memory. -/
  valid : ∀ w m registers c, judge w m registers = .ok c → Valid c ∧ memory c = m
  /-- It agrees with what the controller said of itself. -/
  agrees : ∀ w m registers c, judge w m registers = .ok c → Agrees c registers

/-! ## 4. SD card, on a controller that follows SDHCI -/

namespace Sdhci

/-- What the driver has to know of a controller. -/
structure Config where
  /-- Its memory. -/
  memory : Memory
  /-- How many bits of an address the controller can use, whatever it says of itself. -/
  reach : Nat
  /-- Whether its descriptors have addresses of 64 bits. -/
  wide : Bool
  /-- How many descriptors the table has. -/
  entries : Nat
  /-- How long a request may take, in microseconds, as all times here. -/
  limit : Nat
  /-- The clock that the controller divides for the card, in MHz. -/
  clock : Nat
  /-- Whether it can run the card at high speed, which is 50 MHz. -/
  fast : Bool
  /-- Whether the card may be asked for signals at 1.8 volts, and run at up to 100 MHz: the caller can switch the
  slot, and the controller has the modes. -/
  low : Bool
  /-- Whether the controller has the mode for up to 208 MHz too. -/
  top : Bool
  /-- What the board part wants written to the board's own registers after each reset: which, and what. -/
  board : List (Nat × Nat)

/-- The configurations that the driver accepts. -/
structure Config.Valid (c : Config) : Prop where
  /-- The memory is as every device's has to be. -/
  memory : c.memory.Valid
  /-- Short addresses reach only the first 4 GiB. -/
  short : c.wide = false → c.memory.addressBits = 32
  /-- The controller can use every address in the memory, and long descriptors if they are used. -/
  reach : c.memory.addressBits ≤ c.reach ∧ (c.wide = true → 32 < c.reach)
  /-- The table is there, fits, and is aligned as the standard asks. -/
  table : 1 ≤ c.entries ∧ c.entries * (if c.wide then 12 else 8) ≤ c.memory.grant.rings.length ∧
    c.memory.grant.rings.start % (if c.wide then 8 else 4) = 0
  /-- The controller can divide the clock down to the 400 kHz at which a card starts. -/
  clock : 1 ≤ c.clock ∧ c.clock ≤ 800

/-- What the controller has to say of itself. In the Capabilities register at `0x40`, bit 19 is ADMA2, bit
21 high speed, bit 24 a supply of 3.3 volts and bit 28 long addresses. In its second half at `0x44`, bit 0 is
SDR50 and bit 1 is SDR104, the fastest mode at 1.8 volts, which includes the other. The version of the standard is in bits
16 to 23 of the word at `0xfc`, and 2 stands for version 3.00. -/
def Config.Agrees (c : Config) (registers : Nat → Nat) : Prop :=
  bit (registers 0x40) 19 ∧ (c.wide = true → bit (registers 0x40) 28) ∧ bit (registers 0x40) 24 ∧
    (c.fast = true → bit (registers 0x40) 21) ∧ (c.low = true → bit (registers 0x44) 0 ∨ bit (registers 0x44) 1) ∧
    (c.top = true → bit (registers 0x44) 1) ∧ 2 ≤ bits (registers 0xfc) 16 8

/-- The registers that `Config.Agrees` reads. -/
def capabilities : List Nat := [0x40, 0x44, 0xfc]

/-- What the caller can ask of a card. A block has 512 bytes. -/
inductive Job where
  /-- Read blocks into the buffers. -/
  | read (first count : Nat) (buffers : List Span)
  /-- Write blocks from the buffers. -/
  | write (first count : Nat) (buffers : List Span)
  /-- Wait until everything written before is on the card. -/
  | flush

/-- The buffers of a job. -/
def Job.buffers : Job → List Span
  | .read _ _ b | .write _ _ b => b
  | .flush => []

/-- How many blocks a card has, from its CSD register as a number of 128 bits. Only cards of the kinds
SDHC and SDXC are served, whose CSD has version 2.0, which it states as 1 (decision D13). -/
def blocks (csd : Nat) : Option Nat :=
  if bits csd 126 2 = 1 then some ((bits csd 48 22 + 1) * 1024) else none

/-- The commands that the driver may send. Those that erase, lock or write a card's registers are
not among them. -/
def allowed : List Nat := [0, 2, 3, 6, 7, 8, 9, 11, 12, 13, 17, 18, 19, 24, 25, 41, 51, 55]

/-- What a value of Clock Control divides the clock by, as the number of which it takes twice. 0 is the clock as it is. -/
def divisor (v : Nat) : Nat := bits v 8 8 + 256 * bits v 6 2

/-- After this trace the card has a clock of more than 400 kHz: the last write to Clock Control gives it one. A reset takes it
away, and nothing is known at the start. -/
def Fast (c : Config) (t : Trace) : Prop :=
  ∀ v, Register t clockControl v → bit v 2 ∧ 4 * divisor v < 5 * c.clock

/-- How long the driver leaves the controller alone after a write while the card's clock is slow or off, in microseconds: four
cycles at 400 kHz. -/
def pause : Nat := 10

/-- What the slot has to give the card. The switches for it are outside of the controller, so they are the
caller's. -/
inductive Supply where
  /-- No power, and signals at 3.3 volts. -/
  | off
  /-- Power, and signals at 3.3 volts. -/
  | high
  /-- Power, and signals at 1.8 volts. -/
  | low
  deriving DecidableEq, Repr

/-- The SD card driver. -/
structure Card where
  /-- What it remembers. -/
  State : Type
  /-- How it starts. -/
  start : Config → State
  /-- One call. -/
  step : Config → State → Input Job → State × List Action × List (News Job)
  /-- The CSD of the card that is ready, if one is. -/
  ready : State → Option Nat
  /-- When the caller has to call again, if no interrupt comes before. -/
  wake : State → Nat
  /-- What the slot has to give the card from now on. -/
  supply : Config → State → Supply

/-- As one of the drivers of section 3. -/
def Card.driver (card : Card) : Driver where
  hardware c := hardware c.reach
  Config := Config
  Valid := Config.Valid
  capabilities := capabilities
  Agrees := Config.Agrees
  memory := Config.memory
  Request := Job
  buffers := Job.buffers
  limit c _ := some c.limit
  State := card.State
  start := card.start
  step := card.step

/-- What the SD card driver promises beside `Driver.Promise`. -/
structure Card.Promise (card : Card) : Prop where
  /-- A request outside the card is refused, and so is one whose buffers have another size. -/
  outside_refused : ∀ (c : Config) (h : History card.driver) (job : Job) (k : Nat), c.Valid →
    card.driver.Happens c h → .accepted k job ∈ (card.step c h.state (.submit job)).2.2 →
      match job with
      | .read first count buffers | .write first count buffers =>
        ∃ csd n, card.ready h.state = some csd ∧ blocks csd = some n ∧ 1 ≤ count ∧
          first + count ≤ n ∧ (buffers.map (·.length)).sum = 512 * count
      | .flush => True
  /-- The driver sends only the commands listed. A command that reads or writes blocks stays inside a
  request that was taken and is not over, and goes in the same direction. -/
  commands_inside : ∀ (c : Config) (h : History card.driver), c.Valid → card.driver.Happens c h →
    ∀ v t, (.write command v :: t) <:+ h.trace →
      bits v 24 6 ∈ allowed ∧
      (bits v 24 6 ∈ [17, 18, 24, 25] → ∃ first count b job k t' time,
        Register t argument first ∧ Register t block b ∧ bits b 0 12 = 512 ∧
        (if bits v 24 6 = 17 ∨ bits v 24 6 = 24 then count = 1
          -- The controller counts the blocks and stops: bit 1 of Transfer Mode.
          else count = bits b 16 16 ∧ bit v 1) ∧
        h.Accepted k job t' time ∧ t' <:+ t ∧
        (∀ s ∈ h.said, ∀ moved, s.news = .finished k moved → t <:+ s.trace) ∧
        match job with
        | .read first' count' _ => bits v 24 6 ∈ [17, 18] ∧ first' ≤ first ∧
            first + count ≤ first' + count'
        | .write first' count' _ => bits v 24 6 ∈ [24, 25] ∧ first' ≤ first ∧
            first + count ≤ first' + count'
        | .flush => False)
  /-- **No write is lost.** A controller can lose a write that comes within two cycles of the card's clock after another. So the
  driver writes without a pause only while that clock is fast, and it asks for no other pause than `pause`. -/
  writes_paced : ∀ (c : Config) (h : History card.driver) (i : Input Job), c.Valid → card.driver.Happens c h →
    ∀ before a after, (card.step c h.state i).2.1 = before ++ a :: after → match a with
      | .write _ _ => Fast c ((before.filterMap Action.event).reverse ++ (i.events ++ h.trace))
      | .paced _ _ long => long = pause
      | _ => True
  /-- A flush succeeds only when every write taken before it is over. -/
  flush_waits : ∀ (c : Config) (h : History card.driver) k k' first count buffers later middle
    earlier t n t' n' s moved, c.Valid → card.driver.Happens c h →
    h.said = later ++ ⟨t, n, .accepted k .flush⟩ :: middle ++
      ⟨t', n', .accepted k' (.write first count buffers)⟩ :: earlier →
    s ∈ later → s.news = .finished k (some moved) → k' ∈ h.finished
  /-- While a request is open, the driver asks to be called no later than at the end of its limit. -/
  wakes_in_time : ∀ (c : Config) (h : History card.driver) k job t n, c.Valid → card.driver.Happens c h →
    h.Accepted k job t n → k ∉ h.finished → card.wake h.state ≤ n + c.limit
  /-- A slot that cannot be switched never has to be. -/
  supply_fixed : ∀ (c : Config) (s : card.State), c.low = false → card.supply c s = .high
  /-- A card whose signals were at 1.8 volts gets others only after its power was cut: it would not follow. -/
  supply_cut : ∀ (c : Config) (s : card.State) (i : Input Job), card.supply c s = .low →
    card.supply c (card.step c s i).1 ≠ .high
  /-- The power comes back only when the driver hears the time. It hears that once in a call, at the begin, so a
  caller that looks after each call sees every cut. -/
  supply_seen : ∀ (c : Config) (s : card.State) (i : Input Job), card.supply c s = .off →
    card.supply c (card.step c s i).1 ≠ .off → ∃ now, i = .time now

end Sdhci

/-! ## 5. USB, on a controller that follows xHCI -/

namespace Xhci

/-- What the driver has to know of a controller. -/
structure Config where
  /-- Its memory. -/
  memory : Memory
  /-- What the chip does otherwise than the standard says. -/
  chip : Chip
  /-- Whether it takes addresses of 64 bits. -/
  wide : Bool
  /-- How many devices it is told to allow. -/
  slots : Nat
  /-- The ports that the driver serves, from 1 on. It leaves the others alone. -/
  ports : List Nat
  /-- How many devices each of them may take, those behind hubs included. -/
  perPort : Nat
  /-- The size of a context. -/
  context : Nat
  /-- The size of a page. -/
  page : Nat
  /-- How many scratchpad pages it wants. -/
  scratchpads : Nat
  /-- How long a device may take to answer. -/
  limit : Nat
  /-- Whether each slot has 64 KiB more for buffers, which an endpoint that moves data in bulk needs. -/
  large : Bool

/-- The configurations that the driver accepts. -/
structure Config.Valid (c : Config) : Prop where
  /-- The memory is as every device's has to be. -/
  memory : c.memory.Valid
  /-- Short addresses reach only the first 4 GiB. -/
  short : c.wide = false → c.memory.addressBits = 32
  /-- The chip can use every address in the memory. One that keeps upper halves gets only addresses whose upper half is zero. -/
  chip : c.memory.addressBits ≤ c.chip.reach ∧ (c.chip.keeps = true → c.memory.addressBits = 32)
  /-- There is a port, and a slot for every device that the ports may take. -/
  devices : c.ports ≠ [] ∧ c.ports.Nodup ∧ 1 ≤ c.perPort ∧
    c.ports.length * c.perPort ≤ c.slots ∧ c.slots ≤ 32
  /-- Contexts have one of the two sizes that there are. -/
  context : c.context = 32 ∨ c.context = 64
  /-- So do pages, and the memory begins with one. -/
  page : (∃ n < 16, c.page = 2 ^ (n + 12)) ∧ c.memory.grant.rings.start % c.page = 0
  /-- Everything that the controller follows fits: its own pages, and 6 KiB for the driver and for each slot. -/
  room : c.scratchpads ≤ 128 ∧
    c.scratchpads * c.page + (c.slots + 1) * 6144 ≤ c.memory.grant.rings.length
  /-- The buffers are one range, with 1 KiB for each slot and one more, and begin at such a step. So no
  buffer crosses a boundary of 64 KiB, which one entry of a ring may not do. -/
  buffers : ∃ data, c.memory.grant.buffers = [data] ∧ data.start % 1024 = 0 ∧
    (c.slots + 1) * 1024 ≤ data.length ∧
    -- The large buffers have 64 KiB for each slot, after the 64 KiB in which the small ones lie.
    (c.large = true → data.start % 65536 = 0 ∧ (c.slots + 1) * 65536 ≤ data.length)
  /-- If the cache needs care, its lines divide the 256 bytes at which the parts of the memory begin. -/
  lines : (∀ n, c.memory.rings = .lines n → 256 % n = 0) ∧
    ∀ n, c.memory.buffers = .lines n → 256 % n = 0

/-- What the capability registers have to say. -/
def Config.Agrees (c : Config) (registers : Nat → Nat) : Prop :=
  c.slots ≤ bits (registers structural1) 0 8 ∧
    (∀ p ∈ c.ports, 1 ≤ p ∧ p ≤ bits (registers structural1) 24 8) ∧
    c.scratchpads = 32 * bits (registers structural2) 21 5 + bits (registers structural2) 27 5 ∧
    c.context = (if bit (registers capabilities1) 2 then 64 else 32) ∧
    (c.wide = true → bit (registers capabilities1) 0) ∧
    ∃ n < 16, registers pageSize = 2 ^ n ∧ c.page = 2 ^ (n + 12)

/-- The registers that `Config.Agrees` reads. -/
def capabilities : List Nat := [structural1, structural2, capabilities1, pageSize]

/-- An endpoint beside the control endpoint, as a command describes it. -/
structure Endpoint where
  /-- Its number in the controller's contexts, 2 to 31, or 0 if there is none. -/
  number : Nat
  /-- How often it is asked, as the exponent that the context has. -/
  interval : Nat
  /-- The largest packet. -/
  packet : Nat
  /-- What it does, as the controller's contexts number it. 2: it takes data in bulk. 6: it sends data in bulk. 7: it sends
  by interrupts. -/
  type : Nat
  /-- How many more packets may follow a packet at once, for a device that is fast enough for that. -/
  burst : Nat
  deriving DecidableEq, Repr

/-- What a command tells the controller about a device. None of it is an address in memory. -/
structure Shape where
  /-- The first three words of the slot's context: the way to the device, its speed, its port and the hub
  that translates for it. -/
  slot : Nat × Nat × Nat
  /-- The largest packet of the control endpoint. -/
  packet : Nat
  /-- The two endpoints that a driver of keyboards, mice, hubs and disks may need. -/
  first : Endpoint
  /-- The second one. -/
  second : Endpoint
  deriving DecidableEq, Repr

/-- What the part above, which knows devices, can ask of a controller. -/
inductive Work where
  /-- Move data from an endpoint of the device in a slot: 0 is the control endpoint, 1 and 2 are the first and
  the second of its `Shape`. A control transfer has the eight bytes of its setup packet, and may have no data. -/
  | transfer (slot endpoint : Nat) (setup : Option Nat) (data : Option Span)
  /-- Carry out one of the controller's commands, such as giving a device its address. -/
  | command (kind slot : Nat) (shape : Shape)
  /-- Reset the port at this place of `Config.ports`. -/
  | reset (place : Nat)

/-- The buffers of a piece of work. -/
def Work.buffers : Work → List Span
  | .transfer _ _ _ (some data) => [data]
  | _ => []

/-- The xHCI driver. The USB devices of the next part are its caller. -/
structure Host where
  /-- What it remembers. -/
  State : Type
  /-- How it starts. -/
  start : Config → State
  /-- One call. -/
  step : Config → State → Input Work → State × List Action × List (News Work)
  /-- When the caller has to call again, if no interrupt comes before. -/
  wake : State → Nat

/-- As one of the drivers of section 3. That a keyboard sends nothing for a day is no fault, so a wait
for its next report has no limit. Nor has a transfer in bulk: how long a disk may take, the driver of the disk
knows. All other work has one. -/
abbrev Host.driver (host : Host) : Driver where
  hardware c := hardware c.chip
  Config := Config
  Valid := Config.Valid
  capabilities := capabilities
  Agrees := Config.Agrees
  memory := Config.memory
  Request := Work
  buffers := Work.buffers
  limit c
    | .transfer _ _ none _ => none
    | _ => some c.limit
  State := host.State
  start := host.start
  step := host.step

/-- What the xHCI driver promises beside `Driver.Promise`. -/
structure Host.Promise (host : Host) : Prop where
  /-- While work with a limit is open, the driver asks to be called no later than at its end. -/
  wakes_in_time : ∀ (c : Config) (h : History host.driver) k work t n most, c.Valid →
    host.driver.Happens c h → h.Accepted k work t n → host.driver.limit c work = some most →
      k ∉ h.finished → host.wake h.state ≤ n + most
  /-- A slot is given back only when none of its endpoints is at work, and none is asked for anything before the controller
  took the slot. The standard leaves open what a controller does otherwise. -/
  disables_idle : ∀ (c : Config) (h : History host.driver), c.Valid → host.driver.Happens c h → ∀ t, t <:+ h.trace →
    ∀ slot endpoint, 1 ≤ slot → Disables c.chip t slot → ¬ Busy t slot endpoint

end Xhci

namespace Usb

/-! ### What a device says of itself -/

/-- The descriptors in what a device sent, one after the other. The first byte of each is its length.
One that is shorter than two bytes, or longer than what is left, ends the list. -/
def descriptors (bytes : List UInt8) : List (List UInt8) :=
  match bytes with
  | [] => []
  | length :: rest =>
    if _h : 2 ≤ length.toNat ∧ length.toNat ≤ rest.length + 1 then
      (length :: rest).take length.toNat ::
        descriptors ((length :: rest).drop length.toNat)
    else []
termination_by bytes.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- A keyboard or a mouse that speaks the boot protocol. -/
structure Boot where
  /-- The number of its interface. -/
  interface : UInt8
  /-- Whether it is a keyboard. Otherwise it is a mouse. -/
  keyboard : Bool
  /-- Its endpoint, 1 to 15. -/
  endpoint : Nat
  /-- The largest packet it sends. -/
  packet : Nat
  deriving DecidableEq, Repr

/-- The keyboards and mice in a list of descriptors. An interface (type 4) of class 3, subclass 1 and
protocol 1 or 2, with alternate setting 0, is one. Its endpoint is the first one after it (type
5) that sends to the host by interrupts, if no other interface comes before. -/
def boots : Option (UInt8 × Bool) → List (List UInt8) → List Boot
  | _, [] => []
  | open_, d :: rest =>
    let byte := fun i => d.getD i 0
    if byte 1 = 4 then
      if 9 ≤ d.length ∧ byte 3 = 0 ∧ byte 5 = 3 ∧ byte 6 = 1 ∧ (byte 7 = 1 ∨ byte 7 = 2) then
        boots (some (byte 2, byte 7 = 1)) rest
      else boots none rest
    else match open_ with
      | some (interface, keyboard) =>
        let endpoint := (byte 2).toNat % 16
        let packet := ((byte 4).toNat + 256 * (byte 5).toNat) % 2048
        if byte 1 = 5 ∧ 7 ≤ d.length ∧ 128 ≤ byte 2 ∧ byte 3 % 4 = 3 ∧ 1 ≤ endpoint ∧
            1 ≤ packet ∧ packet ≤ 1024 then
          ⟨interface, keyboard, endpoint, packet⟩ :: boots none rest
        else boots open_ rest
      | none => boots none rest

/-- What the reader of a configuration promises. That it is total, on any bytes, its type says. -/
structure Configuration.Promise (most : Nat) (read : List UInt8 → List Boot) : Prop where
  /-- It finds the keyboards and mice that the device states, in order, up to a fixed number. -/
  right : ∀ bytes, read bytes = (boots none (descriptors bytes)).take most

/-! ### Reports -/

/-- What a user does. -/
inductive Act where
  /-- A key or button goes down. A key has its number in the HID usage tables. -/
  | down (key : UInt8)
  /-- It goes up. -/
  | up (key : UInt8)
  /-- The mouse moves, to the right and down. -/
  | move (x y : Int)
  deriving DecidableEq, Repr

/-- What is held down after some acts. -/
def after (held : List UInt8) (acts : List Act) : List UInt8 :=
  acts.foldl (init := held) fun held act => match act with
    | .down k => k :: held
    | .up k => held.erase k
    | .move _ _ => held

/-- The keys that a keyboard's report says are held, each once: 8 bits for the keys 224 to 231,
a byte to skip, and up to 6 other keys. `none` if it is too short, or if the keyboard says by the
numbers 1 to 3 that it cannot tell. -/
def keys (report : List UInt8) : Option (List UInt8) :=
  let others := (report.drop 2).take 6
  if report.length < 8 ∨ others.any fun k => 1 ≤ k ∧ k ≤ 3 then none
  else some (((List.range 8).filter fun i => bit (report.getD 0 0).toNat i).map
    (fun i => 224 + i.toUInt8) ++ (others.filter fun k => 4 ≤ k ∧ (k < 224 ∨ 231 < k)).eraseDups)

/-- The buttons that a mouse's report says are held, 1 to 3. `none` if it is too short. -/
def buttons (report : List UInt8) : Option (List UInt8) :=
  if report.length < 3 then none
  else some (((List.range 3).filter fun i => bit (report.getD 0 0).toNat i).map
    fun i => 1 + i.toUInt8)

/-- How far a mouse's report says that it moved. Its second and third byte are numbers from -128 to 127.
`none` if the report is too short, or if the mouse stood still. -/
def motion (report : List UInt8) : Option (Int × Int) :=
  let x := (report.getD 1 0).toInt8.toInt
  let y := (report.getD 2 0).toInt8.toInt
  if report.length < 3 ∨ (x = 0 ∧ y = 0) then none else some (x, y)

/-- The moves among some acts. -/
def moves (acts : List Act) : List (Int × Int) :=
  acts.filterMap fun act => match act with
    | .move x y => some (x, y)
    | _ => none

/-- Keys and buttons go down or up only where what is held changes. So none is pressed and let go again
within one report. -/
def Changes (held now : List UInt8) (acts : List Act) : Prop :=
  ∀ k, (.down k ∈ acts → k ∉ held ∧ k ∈ now) ∧ (.up k ∈ acts → k ∈ held ∧ k ∉ now)

/-- What the readers of reports promise. Each is given what was held before. -/
structure Report.Promise (keyboard mouse : List UInt8 → List UInt8 → List Act)
    (unplugged : List UInt8 → List Act) : Prop where
  /-- After a keyboard's report, what it says is held, and nothing else. A report that says nothing
  changes nothing. -/
  keyboard_right : ∀ held report, held.Nodup →
    (after held (keyboard held report)).Perm ((keys report).getD held)
  /-- A keyboard gives no act that its report does not call for, and never moves the mouse. -/
  keyboard_only : ∀ held report, held.Nodup →
    Changes held ((keys report).getD held) (keyboard held report) ∧
    moves (keyboard held report) = []
  /-- A keyboard's report gives at most 20 acts: 8 for the keys 224 to 231, 6 keys that go up
  and 6 that go down. -/
  keyboard_few : ∀ before held report, keys before = some held →
    (keyboard held report).length ≤ 20
  /-- So for a mouse. -/
  mouse_right : ∀ held report, held.Nodup →
    (after held (mouse held report)).Perm ((buttons report).getD held)
  /-- A mouse's buttons, too, change only as its report says. -/
  mouse_only : ∀ held report, held.Nodup →
    Changes held ((buttons report).getD held) (mouse held report)
  /-- The mouse moves as far as its report says, in one move, and otherwise not at all. -/
  mouse_moves : ∀ held report, moves (mouse held report) = (motion report).toList
  /-- A mouse's report gives at most 4 acts: one for each button and one move. -/
  mouse_few : ∀ before held report, buttons before = some held →
    (mouse held report).length ≤ 4
  /-- When a device is gone, everything it held goes up, and no more. -/
  unplugged_right : ∀ held, held.Nodup → after held (unplugged held) = [] ∧
    (unplugged held).length = held.length

/-! ### Devices -/

/-- A device that was plugged in. -/
structure Device where
  /-- A number that no other device ever has, not even the same one plugged in again. -/
  id : Nat
  /-- The hub that it is plugged into, or none if it is plugged into the controller. -/
  hub : Option Nat
  /-- The port of the controller that it is behind. -/
  port : Nat
  deriving DecidableEq

/-- The devices of one controller, as a machine. -/
structure Machine where
  /-- Everything it remembers. -/
  State : Type
  /-- How it may start. -/
  start : State → Prop
  /-- Something came from a device or its port: data, an error, silence, or that it is gone. With it
  come the acts for the caller, each with its device. -/
  hear : State → (device : Nat) → (what : List Nat) → State × List (Nat × Act)
  /-- A port of the controller says something. It may be that a device is there. -/
  port : State → (port : Nat) → (what : List Nat) → State × List (Nat × Act)
  /-- It is now this late. -/
  time : State → (now : Nat) → State × List (Nat × Act)
  /-- The driver of the controller says how it is. If the controller stands still, no device is left. -/
  controller : State → (what : List Nat) → State
  /-- The devices it serves, the one that is being set up included. -/
  serves : State → List Device
  /-- The device that is being set up, and since when. There is one at a time. -/
  setting : State → Option (Nat × Nat)
  /-- What it remembers of a device: what is held, what it waits for. -/
  view : State → (device : Nat) → List Nat
  /-- It would refuse one more device at this port for want of room. -/
  full : State → (port : Nat) → Bool

/-- The states that a machine can come to. -/
inductive Machine.Reaches (m : Machine) : m.State → Prop where
  /-- A start. -/
  | start {s : m.State} : m.start s → m.Reaches s
  /-- After a device. -/
  | hear {s : m.State} (d : Nat) (what : List Nat) : m.Reaches s → m.Reaches (m.hear s d what).1
  /-- After a port. -/
  | port {s : m.State} (p : Nat) (what : List Nat) : m.Reaches s → m.Reaches (m.port s p what).1
  /-- Later. -/
  | time {s : m.State} (now : Nat) : m.Reaches s → m.Reaches (m.time s now).1
  /-- After the controller. -/
  | controller {s : m.State} (what : List Nat) : m.Reaches s → m.Reaches (m.controller s what)

/-- A device is this one, or is plugged into it, or into a hub that is, and so on. -/
inductive Behind (devices : List Device) (top : Nat) : Nat → Prop where
  /-- The device itself. -/
  | self : Behind devices top top
  /-- One plugged into a hub that is behind it. -/
  | through {d : Device} {hub : Nat} : d ∈ devices → d.hub = some hub → Behind devices top hub →
      Behind devices top d.id

/-- What the devices promise. A device costs itself and what is plugged into it, and never more. -/
structure Machine.Promise (m : Machine) (perPort limit : Nat) : Prop where
  /-- Whatever comes from a device, every other device that is served and is not behind it is served
  as before, with nothing about it changed. -/
  others_kept : ∀ s d what x, m.Reaches s → x ∈ m.serves s → ¬ Behind (m.serves s) d x.id →
    x ∈ m.serves (m.hear s d what).1 ∧ m.view (m.hear s d what).1 x.id = m.view s x.id
  /-- The same for a port of the controller and the devices at other ports. -/
  ports_apart : ∀ s p what x, m.Reaches s → x ∈ m.serves s → x.port ≠ p →
    x ∈ m.serves (m.port s p what).1 ∧ m.view (m.port s p what).1 x.id = m.view s x.id
  /-- No device can act for another: an act comes from the device that was heard, or is the end of
  one behind it. -/
  acts_own : ∀ s d what a, m.Reaches s → a ∈ (m.hear s d what).2 → Behind (m.serves s) d a.1
  /-- No two devices have the same number. -/
  numbers_differ : ∀ s, m.Reaches s → ((m.serves s).map (·.id)).Nodup
  /-- A port never has more devices than it may have, whatever a hub claims. -/
  few : ∀ s p, m.Reaches s → ((m.serves s).filter (·.port = p)).length ≤ perPort
  /-- The device that is being set up counts as one of them. -/
  setting_served : ∀ s d since, m.Reaches s → m.setting s = some (d, since) →
    ∃ x ∈ m.serves s, x.id = d
  /-- A port is full only when it has all the devices it may have. So what is plugged into one port
  never takes the room of another. -/
  full_only : ∀ s p, m.Reaches s → m.full s p = true →
    perPort ≤ ((m.serves s).filter (·.port = p)).length
  /-- A device that does not get ready holds up the others for a limited time. -/
  setting_ends : ∀ s d since now, m.Reaches s → m.setting s = some (d, since) →
    since + limit ≤ now → ∀ since', m.setting (m.time s now).1 ≠ some (d, since')
  /-- As time goes on, only the device that is being set up can be given up, with what is behind it. -/
  time_keeps : ∀ s now x, m.Reaches s → x ∈ m.serves s →
    (∀ d since, m.setting s = some (d, since) → ¬ Behind (m.serves s) d x.id) → x ∈ m.serves (m.time s now).1
  /-- Time makes no act but the end of one: what a device held that is not served any more goes up. -/
  time_acts : ∀ s now a, m.Reaches s → a ∈ (m.time s now).2 →
    (∀ x ∈ m.serves s, x.id ≠ a.1) ∧ ∃ k, a.2 = .up k

/-! ### Disks

One disk, with the protocol of `OdoDrive.Storage`. The xHCI driver moves the bytes, and what it promises holds here too. This is about what is
said to the disk, and what the caller hears of it. -/

/-- What a caller can want of a disk. Its data is always at the start of the disk's buffer. -/
inductive Errand where
  /-- Read so many blocks from the first one on. -/
  | read (first count : UInt64)
  /-- Write them. -/
  | write (first count : UInt64)
  /-- Everything that was written before is to outlast a loss of power. -/
  | flush
  deriving DecidableEq

/-- The command for it. -/
def Errand.task : Errand → Storage.Task
  | .read first count => .read first.toNat count.toNat
  | .write first count => .write first.toNat count.toNat
  | .flush => .flush

/-- What the driver of a disk is told. Its numbers are words, so that all that can be said to the running code is here. -/
inductive Told where
  /-- It is now this late. -/
  | time (now : UInt64)
  /-- There is a new disk, with this number and in this slot. -/
  | plug (id slot : UInt64)
  /-- The device with this number is gone. -/
  | gone (id : UInt64)
  /-- The open transfer, to the disk or from it, is over, and its buffer is free. Either it failed, or so many bytes were moved. The first 64 of a short one
  from the disk are seen here, and after them, or if it was not short, there may be anything. -/
  | ended (out : Bool) (moved : Option UInt64) (bytes : Nat → UInt8)
  /-- The caller wants something. -/
  | wants (errand : Errand)

/-- A transfer that is asked for. -/
structure Transfer where
  /-- The slot of the disk. -/
  slot : Nat
  /-- Whether it goes to the disk. -/
  out : Bool
  /-- How long it is. -/
  length : Nat
  /-- The bytes that go there, if they are not the caller's. -/
  bytes : Option (List UInt8)

/-- What the caller hears of a disk. -/
inductive Tiding where
  /-- It can be used, and has so many blocks of this size. -/
  | ready (size blocks : Nat)
  /-- What the caller wanted was done. -/
  | done
  /-- It failed. -/
  | failed
  /-- The disk cannot be used any more, or its medium is perhaps another one. -/
  | unready
  /-- What the caller wants was taken. -/
  | taken
  /-- It was not. -/
  | refused
  deriving DecidableEq

/-- What the driver of a disk answers. -/
structure Says where
  /-- A transfer to begin. -/
  transfer : Option Transfer
  /-- Something for the caller. -/
  tiding : Option Tiding
  /-- The new disk was taken. -/
  took : Bool
  /-- The disk broke the rules or took too long, and is given up. -/
  gaveUp : Bool

/-- A driver of one disk. -/
structure Store where
  /-- Everything it remembers. -/
  State : Type
  /-- How it starts, if a command may take so long. -/
  start : (limit : UInt64) → State
  /-- One call. -/
  step : State → Told → State × Says
  /-- When it has to be told the time, if nothing happens before. -/
  wake : State → Nat

/-- A command that the disk has answered. -/
structure Answered where
  /-- The command. -/
  command : Storage.Command
  /-- Whether the disk says that it went well. -/
  well : Bool
  /-- Whether all of its data was moved, by the count of the transfer and by what the disk says. -/
  whole : Bool
  /-- How much was moved. -/
  moved : Nat
  /-- What the disk sent, as far as it was moved. -/
  bytes : Nat → UInt8

/-- What there was between a driver and a disk. It follows from what the driver was told and what it answered, and from nothing else. -/
structure Past where
  /-- The latest time. -/
  now : Nat := 0
  /-- The disk that was taken, until it is gone. -/
  disk : Option UInt64 := none
  /-- Its slot. -/
  slot : Nat := 0
  /-- Whether that disk still keeps the rules. -/
  good : Bool := false
  /-- The transfer that is open, and whether it goes to the disk. -/
  opened : Option Bool := none
  /-- The command at work, from its first transfer to the answer. -/
  command : Option Storage.Command := none
  /-- Since when. -/
  since : Nat := 0
  /-- How many of its transfers are over. -/
  over : Nat := 0
  /-- How much of its data was moved. -/
  moved : Nat := 0
  /-- What the disk sent as that. -/
  bytes : Nat → UInt8 := fun _ => 0
  /-- The command that was answered in this very call. -/
  answered : Option Answered := none
  /-- What the caller wants, from when it was taken until its end was said. -/
  errand : Option Errand := none
  /-- The size of a block and how many there are, as long as the caller can use the disk. -/
  size : Option (Nat × Nat) := none

/-- A transfer of a disk that keeps the rules is over. First goes the command, whole. Then its data moves, if it has any. Then comes the answer. -/
def Past.follows (p : Past) (moved : Nat) (bytes : Nat → UInt8) : Past :=
  match p.command with
  | none => p
  | some c =>
    if p.over = 0 then if moved = 31 then { p with over := 1 } else { p with good := false }
    else if p.over = 1 ∧ c.length ≠ 0 then { p with over := 2, moved, bytes }
    else
      match if moved = 13 then Storage.replyOf ((List.range 13).map bytes) else none with
      | none => { p with good := false }
      | some reply =>
        if reply.tag = c.tag ∧ reply.status < 2 then
          { p with command := none, answered := some ⟨c, reply.status = 0, p.moved = c.length ∧ reply.residue = 0, p.moved, p.bytes⟩ }
        else { p with good := false }

/-- The driver is told something. -/
def Past.hear (p : Past) (told : Told) : Past :=
  let p := { p with answered := none }
  match told with
  | .time now => { p with now := max p.now now.toNat }
  | .plug .. | .wants _ => p
  | .gone id => if p.disk = some id then { p with disk := none, good := false } else p
  | .ended out moved bytes =>
    if p.opened ≠ some out then p
    else if p.good = false then { p with opened := none }
    else match moved with
      | none => { p with opened := none, good := false }
      | some moved => { p with opened := none }.follows moved.toNat bytes

/-- It has answered. -/
def Past.say (p : Past) (told : Told) (says : Says) : Past :=
  let p := match says.transfer with
    | none => p
    | some t => match t.bytes with
      | none => { p with opened := some t.out }
      | some b => { p with opened := some t.out, command := Storage.commandOf b, since := p.now, over := 0, moved := 0, bytes := fun _ => 0 }
  let p := match says.tiding, told with
    | some (.ready size blocks), _ => { p with size := some (size, blocks) }
    | some .unready, _ => { p with size := none }
    | some .done, _ | some .failed, _ => { p with errand := none }
    | some .taken, .wants e => { p with errand := some e }
    | _, _ => p
  let p := if says.gaveUp then { p with good := false } else p
  match says.took, told with
  | true, .plug id slot => { now := p.now, disk := some id, slot := slot.toNat, good := true }
  | _, _ => p

/-- What can have come to pass. -/
inductive Store.Happens (store : Store) (limit : UInt64) : store.State → Past → Prop where
  /-- At the start, nothing. -/
  | start : store.Happens limit (store.start limit) {}
  /-- One call more. -/
  | step {s : store.State} {p : Past} (told : Told) : store.Happens limit s p →
      store.Happens limit (store.step s told).1 ((p.hear told).say told (store.step s told).2)

/-- What the driver may send as a command. Questions move at most 256 bytes. The caller's blocks move only while the caller waits for just that, and
as many bytes as the caller was told that they have. Nothing else is ever sent. -/
def Past.Allows (p : Past) (c : Storage.Command) : Prop :=
  match c.task with
  | .test => c.length = 0
  | .sense n | .identify n | .wideSize n => c.length = n ∧ n ≤ 256 ∧ c.sends = true
  | .size => c.length = 8 ∧ c.sends = true
  | .read _ count => (∃ e, p.errand = some e ∧ e.task = c.task) ∧ (∃ size blocks, p.size = some (size, blocks) ∧ c.length = count * size) ∧ c.sends = true
  | .write _ count => (∃ e, p.errand = some e ∧ e.task = c.task) ∧ (∃ size blocks, p.size = some (size, blocks) ∧ c.length = count * size) ∧ c.sends = false
  | .flush => p.errand = some .flush ∧ c.length = 0
  | .other => False

/-- What the driver of a disk promises, whatever the disk says. In each line, `p` is what there was until now, with what the driver was just told. -/
structure Store.Promise (store : Store) : Prop where
  /-- One transfer at a time, and only with a disk that keeps the rules and is there. It is that disk's slot; no controller has one above 63 here. -/
  one_transfer : ∀ limit s p told t, store.Happens limit s p → (store.step s told).2.transfer = some t →
    (p.hear told).opened = none ∧ (p.hear told).good = true ∧ (p.hear told).disk ≠ none ∧ t.slot = (p.hear told).slot % 64
  /-- A command begins only when the one before was answered. The disk understands it as one that is allowed. -/
  commands_allowed : ∀ limit s p told t bytes, store.Happens limit s p → (store.step s told).2.transfer = some t → t.bytes = some bytes →
    (p.hear told).command = none ∧ t.out = true ∧ t.length = bytes.length ∧ ∃ c, Storage.commandOf bytes = some c ∧ (p.hear told).Allows c
  /-- Every other transfer is the next one of the command at work: its data, as long as the disk was told and in the same direction, and then the answer. -/
  data_follows : ∀ limit s p told t, store.Happens limit s p → (store.step s told).2.transfer = some t → t.bytes = none →
    ∃ c, (p.hear told).command = some c ∧
      ((p.hear told).over = 1 ∧ c.length ≠ 0 ∧ t.length = c.length ∧ t.out = !c.sends ∨
        (p.hear told).over = (if c.length = 0 then 1 else 2) ∧ t.length = 13 ∧ t.out = false)
  /-- What is taken from the caller lies on the disk, moves at most 64 KiB, and is the only one. -/
  taken_inside : ∀ limit s p told, store.Happens limit s p → (store.step s told).2.tiding = some .taken →
    (p.hear told).errand = none ∧ (p.hear told).opened = none ∧ ∃ e, told = .wants e ∧ ∃ size blocks, (p.hear told).size = some (size, blocks) ∧
      match e with
      | .read first count | .write first count => 1 ≤ count.toNat ∧ first.toNat + count.toNat ≤ blocks ∧ count.toNat * size ≤ 65536
      | .flush => True
  /-- **Done means done.** The disk has answered just this command, says that it went well, and all of the data was moved. -/
  done_true : ∀ limit s p told, store.Happens limit s p → (store.step s told).2.tiding = some .done →
    ∃ e a, (p.hear told).errand = some e ∧ (p.hear told).answered = some a ∧ a.command.task = e.task ∧ a.well = true ∧ a.whole = true
  /-- The caller hears once how it ended, and no transfer is open then. So the buffer is free. -/
  ends_once : ∀ limit s p told, store.Happens limit s p →
    (store.step s told).2.tiding = some .done ∨ (store.step s told).2.tiding = some .failed →
    (p.hear told).errand ≠ none ∧ (p.hear told).opened = none
  /-- The size is what the disk has just said, in one of two ways, and one that the driver can use. -/
  size_said : ∀ limit s p told size blocks, store.Happens limit s p → (store.step s told).2.tiding = some (.ready size blocks) →
    size ∈ [512, 1024, 2048, 4096] ∧ ∃ a, (p.hear told).answered = some a ∧ a.well = true ∧
      (a.command.task = .size ∧ 8 ≤ a.moved ∧ blocks = Storage.big ((List.range' 0 4).map a.bytes) + 1 ∧ size = Storage.big ((List.range' 4 4).map a.bytes) ∨
        (∃ n, a.command.task = .wideSize n) ∧ 12 ≤ a.moved ∧ blocks = Storage.big ((List.range' 0 8).map a.bytes) + 1 ∧ size = Storage.big ((List.range' 8 4).map a.bytes))
  /-- The caller hears that a disk cannot be used only when nothing is wanted of it, and no transfer is open. -/
  unready_quiet : ∀ limit s p told, store.Happens limit s p → (store.step s told).2.tiding = some .unready →
    (p.hear told).size ≠ none ∧ (p.hear told).errand = none ∧ (p.hear told).opened = none
  /-- When a disk is gone or was given up and no transfer is open, the next look at the time says to the caller that it failed. -/
  given_back : ∀ limit s p now, store.Happens limit s p → (p.hear (.time now)).good = false → (p.hear (.time now)).opened = none →
    (p.hear (.time now)).errand ≠ none → (store.step s (.time now)).2.tiding = some .failed
  /-- A disk is taken only when there is nothing left of the one before. -/
  took_empty : ∀ limit s p told, store.Happens limit s p → (store.step s told).2.took = true →
    p.disk = none ∧ p.opened = none ∧ p.errand = none ∧ p.size = none
  /-- While a command is at work, the driver wants to be called no later than at the end of its limit. -/
  wakes_in_time : ∀ limit s p, store.Happens limit s p → p.good = true → p.command ≠ none → store.wake s ≤ max p.now (p.since + limit.toNat)
  /-- And then the disk is given up. -/
  gives_up : ∀ limit s p now, store.Happens limit s p → (p.hear (.time now)).good = true → p.opened ≠ none →
    p.since + limit.toNat ≤ (p.hear (.time now)).now → (store.step s (.time now)).2.gaveUp = true

end Usb

/-! ## 6. Ethernet, on a Cadence GEM -/

namespace Ethernet

/-- What a controller of any family says of a frame that came in. -/
structure Claim where
  /-- The frame begins and ends in this buffer. -/
  whole : Bool
  /-- Its length. -/
  length : Nat

/-- What the core that judges a frame promises. -/
structure Frame.Promise (accept : (buffer : Nat) → Claim → Option Nat) : Prop where
  /-- It accepts whole frames, of the length stated, that have a header and are no longer than the
  buffer. It accepts no others, whatever the controller says. -/
  right : ∀ buffer claim n, accept buffer claim = some n ↔
    claim.whole = true ∧ n = claim.length ∧ 14 ≤ n ∧ n ≤ buffer

end Ethernet

namespace Gem

/-- One thing that a board wants of its link chip before the first link: write `ask` to a register, read it, keep
some bits and set others, and write that back. -/
structure Fix where
  /-- The register, 0 to 31. -/
  register : Nat
  /-- What is written first. It selects what the register shows. -/
  ask : Nat
  /-- The bits that are kept. -/
  keep : Nat
  /-- The bits that are set. -/
  set : Nat
  deriving DecidableEq, Repr

/-- What the driver has to know of a controller. -/
structure Config where
  /-- Its memory. -/
  memory : Memory
  /-- Whether its descriptors have addresses of 64 bits. -/
  wide : Bool
  /-- How many queues it has. The driver uses the first. -/
  queues : Nat
  /-- How many descriptors it may read ahead. -/
  ahead : Nat
  /-- Whether reading the interrupts clears them. If not, they are written back. -/
  clears : Bool
  /-- The width of its way to memory, as the register wants it: 0 for 32 bits, 1 for 64, 2 for 128. -/
  bus : Nat
  /-- Whether it has the register for the pins to the link chip. -/
  hasPins : Bool
  /-- What the board part wants in that register. -/
  pins : Nat
  /-- The address of the link chip. -/
  chip : Nat
  /-- How the clock for talking to it is divided, as the register wants it. -/
  divider : Nat
  /-- What the board part wants of it. -/
  fixes : List Fix
  /-- How many descriptors the receive ring has. -/
  receives : Nat
  /-- How many descriptors the transmit ring has. -/
  sends : Nat
  /-- The size of a receive buffer, and of the shares into which the memory for buffers is divided. -/
  buffer : Nat
  /-- How many shares there are. -/
  shares : Nat
  /-- How long sending a frame may take. -/
  limit : Nat

/-- The size of a descriptor. -/
def Config.entry (c : Config) : Nat := if c.wide then 16 else 8

/-- The range lies within one block of 4 GiB, so all addresses in it have the same upper half. -/
def OneBlock (s : Span) : Prop := s.start % 2 ^ 32 + s.length ≤ 2 ^ 32

instance (s : Span) : Decidable (OneBlock s) := inferInstanceAs (Decidable (_ ≤ _))

/-- The configurations that the driver accepts. -/
structure Config.Valid (c : Config) : Prop where
  /-- The memory is as every device's has to be. -/
  memory : c.memory.Valid
  /-- Short addresses reach only the first 4 GiB. -/
  short : c.wide = false → c.memory.addressBits = 32
  /-- The controller marks descriptors that lie side by side. So a line of the cache may hold no more
  than one of them, or the rings must not need such care. -/
  marks : ∀ n, c.memory.rings = .lines n → n ≤ c.entry ∧ c.entry % n = 0
  /-- There is a first queue, and no more than have registers that are known. -/
  queues : 1 ≤ c.queues ∧ c.queues ≤ 8
  /-- Both rings fit, with one descriptor in each direction for the queues that are not used, and with those that
  the controller may read ahead behind them. -/
  rings : (1 ≤ c.receives ∧ c.receives ≤ 256) ∧ (1 ≤ c.sends ∧ c.sends ≤ 256) ∧
    (c.receives + c.sends + 2 + c.ahead) * c.entry ≤ c.memory.grant.rings.length ∧
    c.memory.grant.rings.start % c.entry = 0
  /-- One register holds the upper half of the address of all rings of one direction. -/
  block : OneBlock c.memory.grant.rings
  /-- A buffer holds the largest frame without a tag, and has a size that the register can state. -/
  buffer : c.buffer % 64 = 0 ∧ 1536 ≤ c.buffer ∧ c.buffer ≤ 64 * 255
  /-- The buffers are one range in one block, which holds the shares. Two shares have no line in common. -/
  shares : ∃ data, c.memory.grant.buffers = [data] ∧ data.start % 64 = 0 ∧ OneBlock data ∧
    (1 ≤ c.shares ∧ c.shares ≤ 1024) ∧ c.shares * c.buffer ≤ data.length ∧
    ∀ n, c.memory.buffers = .lines n → c.buffer % n = 0
  /-- What the board part says has room in the registers. -/
  board : c.bus ≤ 2 ∧ c.pins < 2 ^ 32 ∧ c.chip < 32 ∧ c.divider < 8 ∧ c.fixes.length ≤ 4 ∧
    ∀ f ∈ c.fixes, f.register < 32 ∧ f.ask < 2 ^ 16 ∧ f.keep < 2 ^ 16 ∧ f.set < 2 ^ 16

/-- What the design registers have to say: the queues have no gap, bit 23 of the sixth is long addresses, and the
controller reads no further ahead than there is room. -/
def Config.Agrees (c : Config) (registers : Nat → Nat) : Prop :=
  (∀ q, 1 ≤ q → q < 16 → (bit (registers design) q ↔ q < c.queues)) ∧
    (c.wide = true → bit (registers design) 23) ∧
    (∀ receives, Gem.ahead (registers design10) receives ≤ c.ahead) ∧
    c.clears = bit (registers design1) 23 ∧ c.hasPins = bit (registers design1) 9 ∧
    c.bus = (if bits (registers design1) 25 3 = 4 then 2 else if bits (registers design1) 25 3 = 2 then 1 else 0)

/-- The registers that `Config.Agrees` reads. -/
def capabilities : List Nat := [design, design1, design10]

/-- What the caller can ask of a network port. -/
inductive Job where
  /-- Put the next frame that comes in into this buffer. -/
  | receive (buffer : Span)
  /-- Send this frame. The controller adds its checksum. -/
  | send (frame : Span)
  deriving DecidableEq

/-- What the controller says of a frame that came in, in the second word of a descriptor. -/
def claim (word : Nat) : Ethernet.Claim := ⟨bit word 14 && bit word 15, bits word 0 13⟩

/-- The GEM driver. -/
structure Port where
  /-- What it remembers. -/
  State : Type
  /-- How it starts. -/
  start : Config → State
  /-- One call. -/
  step : Config → State → Input Job → State × List Action × List (News Job)
  /-- When the caller has to call again, if no interrupt comes before. -/
  wake : State → Nat
  /-- How it judges a frame that came in. -/
  accept : (buffer : Nat) → Ethernet.Claim → Option Nat

/-- As one of the drivers of section 3. A wait for a frame has no limit. -/
abbrev Port.driver (port : Port) : Driver where
  hardware _ := hardware
  Config := Config
  Valid := Config.Valid
  capabilities := capabilities
  Agrees := Config.Agrees
  memory := Config.memory
  Request := Job
  buffers
    | .receive b | .send b => [b]
  limit c
    | .receive _ => none
    | .send _ => some c.limit
  State := port.State
  start := port.start
  step := port.step

/-- What the GEM driver promises beside `Driver.Promise`. -/
structure Port.Promise (port : Port) : Prop where
  /-- It takes only buffers of the size that the controller was told, and only frames with a header
  and no longer than Ethernet's largest without a tag. -/
  sizes : ∀ (c : Config) (h : History port.driver) (job : Job) (k : Nat), c.Valid →
    port.driver.Happens c h → .accepted k job ∈ (port.step c h.state (.submit job)).2.2 →
      match job with
      | .receive b => b.length = c.buffer
      | .send f => 14 ≤ f.length ∧ f.length ≤ 1514
  /-- What it says of a frame that came in is what the controller has just said in a descriptor, if that can be
  accepted. A frame that was sent has the length that the caller gave it. -/
  lengths : ∀ (c : Config) (h : History port.driver) i k job t n moved, c.Valid → port.driver.Happens c h →
    h.Accepted k job t n → .finished k (some moved) ∈ (port.step c h.state i).2.2 →
      match job with
      | .receive _ => ∃ a words, i = .words a words 0 ∧ port.accept c.buffer (claim (words.getD 1 0)) = some moved
      | .send f => moved = f.length
  /-- It accepts frames as `Ethernet.Frame.Promise` says. -/
  accepts : Ethernet.Frame.Promise port.accept
  /-- While a frame is being sent, the driver asks to be called no later than at the end of its time. -/
  wakes_in_time : ∀ (c : Config) (h : History port.driver) k job t n most, c.Valid →
    port.driver.Happens c h → h.Accepted k job t n → port.driver.limit c job = some most →
      k ∉ h.finished → port.wake h.state ≤ n + most

end Gem

/-! ## 7. NVMe disk, on a controller that follows NVM Express -/

namespace Nvme

/-- What the driver has to know of a controller and its disk. -/
structure Config where
  /-- Its memory. -/
  memory : Memory
  /-- What is known of the controller, and the size of a block of the disk. -/
  chip : Chip
  /-- How many entries the queues have that the driver uses for requests. -/
  depth : Nat
  /-- How many pages of 4 KiB the buffers have. -/
  pages : Nat
  /-- How long the controller may take to get ready. -/
  patience : Nat
  /-- How long a request may take. -/
  limit : Nat

/-- How many pages there are for lists of pages. Each has the addresses of 512 pages, the last 256 of them the first ones of
the next. -/
def Config.tables (c : Config) : Nat := (c.pages + 255) / 256

/-- The configurations that the driver accepts. -/
structure Config.Valid (c : Config) : Prop where
  /-- The memory is as every device's has to be. -/
  memory : c.memory.Valid
  /-- The controller can use every address in the memory. -/
  reach : c.memory.addressBits ≤ c.chip.reach
  /-- The distance of the doorbells is one that the register can say. -/
  stride : c.chip.stride < 16
  /-- A block has from 512 to 4096 bytes. -/
  shift : 9 ≤ c.chip.shift ∧ c.chip.shift ≤ 12
  /-- The queues have 16, 32, 48 or 64 entries. -/
  depth : c.depth % 16 = 0 ∧ 16 ≤ c.depth ∧ c.depth ≤ 64
  /-- Everything that the controller follows fits, and begins with a page: six pages, and the lists. -/
  room : 4096 * (6 + c.tables) ≤ c.memory.grant.rings.length ∧ c.memory.grant.rings.start % 4096 = 0
  /-- The buffers are one range that begins with a page, and has so many. The end of the addresses is left free. -/
  buffers : ∃ data, c.memory.grant.buffers = [data] ∧ data.start % 4096 = 0 ∧ (1 ≤ c.pages ∧ c.pages ≤ 65536) ∧
    4096 * c.pages ≤ data.length ∧ data.start ≤ 2 ^ 64 - 2 ^ 29
  /-- If the cache needs care, its lines divide 256 bytes. -/
  lines : (∀ n, c.memory.rings = .lines n → 256 % n = 0) ∧ ∀ n, c.memory.buffers = .lines n → 256 % n = 0

/-- What the controller has to say of itself: its queues can be so long, it takes NVM commands and pages of 4 KiB, and its
doorbells are where the driver thinks. -/
def Config.Agrees (c : Config) (registers : Nat → Nat) : Prop :=
  c.depth ≤ bits (registers capabilitiesLow) 0 16 + 1 ∧ bit (registers capabilitiesHigh) 5 ∧
    bits (registers capabilitiesHigh) 16 4 = 0 ∧ c.chip.stride = bits (registers capabilitiesHigh) 0 4

/-- The registers that `Config.Agrees` reads. -/
def capabilities : List Nat := [capabilitiesLow, capabilitiesHigh]

/-- What the caller can ask of a disk. -/
inductive Job where
  /-- Read blocks into this buffer. -/
  | read (first count : Nat) (buffer : Span)
  /-- Write blocks from this buffer. -/
  | write (first count : Nat) (buffer : Span)
  /-- Everything that was written before is to outlast a loss of power. This is about writes that were over when the flush
  was taken. -/
  | flush
  deriving DecidableEq

/-- The buffers of a job. -/
def Job.buffers : Job → List Span
  | .read _ _ b | .write _ _ b => [b]
  | .flush => []

/-- The disk said so: its first namespace has blocks of this size, and keeps no other bytes with them. The driver asked it
to write what it is to a page, and read there which of the formats is in use (bits 16 to 19 of word 6), and then that
format (from byte 128 on, 4 bytes each: bits 0 to 15 count the other bytes, bits 16 to 23 are the size). -/
def Formatted (c : Config) (t : Trace) : Prop :=
  ∃ page words format, (hardware c.chip).Follows t (.page page) ∧ .load page words 0 ∈ t ∧
    .load (page + 128 + 4 * bits (words.getD 6 0) 16 4) [format] 0 ∈ t ∧
    bits format 0 16 = 0 ∧ bits format 16 8 = c.chip.shift

/-- This command, as the driver wrote it, is this job's. Flush is 0, Write 1 and Read 2. The first block is in words 10
and 11, and one less than their number in word 12. -/
def Asks (w : Nat → Nat) : Job → Prop
  | .read first count _ => kind w = 2 ∧ OdoDrive.wide (w 10) (w 11) = first ∧ bits (w 12) 0 16 + 1 = count
  | .write first count _ => kind w = 1 ∧ OdoDrive.wide (w 10) (w 11) = first ∧ bits (w 12) 0 16 + 1 = count
  | .flush => kind w = 0

/-- The NVMe driver. -/
structure Disk where
  /-- What it remembers. -/
  State : Type
  /-- How it starts. -/
  start : Config → State
  /-- One call. -/
  step : Config → State → Input Job → State × List Action × List (News Job)
  /-- How many blocks the disk has, if it is ready. -/
  ready : State → Option Nat
  /-- When the caller has to call again, if no interrupt comes before. -/
  wake : State → Nat

/-- As one of the drivers of section 3. -/
abbrev Disk.driver (disk : Disk) : Driver where
  hardware c := hardware c.chip
  Config := Config
  Valid := Config.Valid
  capabilities := capabilities
  Agrees := Config.Agrees
  memory := Config.memory
  Request := Job
  buffers := Job.buffers
  limit c _ := some c.limit
  State := disk.State
  start := disk.start
  step := disk.step

/-- What the NVMe driver promises beside `Driver.Promise`. -/
structure Disk.Promise (disk : Disk) : Prop where
  /-- A request outside the disk is refused, and so is one whose buffer has another size. -/
  outside_refused : ∀ (c : Config) (h : History disk.driver) (job : Job) (k : Nat), c.Valid →
    disk.driver.Happens c h → .accepted k job ∈ (disk.step c h.state (.submit job)).2.2 →
      match job with
      | .read first count buffer | .write first count buffer =>
        ∃ n, disk.ready h.state = some n ∧ 1 ≤ count ∧ first + count ≤ n ∧ buffer.length = count * 2 ^ c.chip.shift
      | .flush => True
  /-- A request is taken only after the disk said that its blocks have the size that the caller stated. The controller goes
  by the size that the disk has, so with another one it would come past the end of a buffer. -/
  format_checked : ∀ (c : Config) (h : History disk.driver) (job : Job) k t n, c.Valid → disk.driver.Happens c h →
    h.Accepted k job t n → Formatted c t
  /-- Whatever command the controller may have, other than those of the start, is that of a request that was taken and whose
  buffer is not back. It asks for the same, of the same blocks. -/
  commands_inside : ∀ (c : Config) (h : History disk.driver), c.Valid → disk.driver.Happens c h →
    ∀ queue a, queue ≠ 0 → (hardware c.chip).At h.trace (.command queue a) →
      ∃ w k job t n, Sent h.trace a w ∧ h.Accepted k job t n ∧ k ∉ h.returned ∧ Asks w job
  /-- While a request is open, the driver asks to be called no later than at the end of its limit. -/
  wakes_in_time : ∀ (c : Config) (h : History disk.driver) k job t n, c.Valid → disk.driver.Happens c h →
    h.Accepted k job t n → k ∉ h.finished → disk.wake h.state ≤ n + c.limit

end Nvme

/-! ## 8. What a device behind a bridge reaches

A device on PCI Express is its own controller. One that is hostile goes where it likes, whatever its driver told it. So this
is not about what a driver asks for, but about what the bridge lets through.
-/

namespace Bridge

/-- What the registers of the bridge hold after these actions. -/
def after (registers : Nat → Nat) : List Action → Nat → Nat
  | [] => registers
  | .write r v :: rest => after (fun x => if x = r then v else registers x) rest
  | _ :: rest => after registers rest

/-- This address of the bus is in one of the two ranges, and leads to the byte that the caller means. -/
def Meant (above : Nat) (rings data : Span) (bus main : Nat) : Prop :=
  bus = main + above ∧ (rings.Holds bus ∨ data.Holds bus)

/-- What is promised of the windows: `plan` gets how far the main memory is above its own addresses on the bus and the two ranges of a
driver's memory. It says whether the device has them, and what has to be done. -/
structure Promise (plan : (above : Nat) → (rings data : Span) → Bool × List Action) : Prop where
  /-- **The device reaches its own memory and nothing else.** That holds whatever the registers held before, whether the answer is yes or no, and
  at each moment from the time when the first ten actions are done, which shut all windows. -/
  inside : ∀ above rings data registers k bus main, windows ≤ k →
    Reaches (after registers ((plan above rings data).2.take k)) bus main → Meant above rings data bus main
  /-- After the first ten actions, nothing is reached at all. -/
  shut_first : ∀ above rings data registers bus main,
    ¬ Reaches (after registers ((plan above rings data).2.take windows)) bus main
  /-- If the answer is yes, the device reaches all of its memory in the end. -/
  whole : ∀ above rings data registers bus main, (plan above rings data).1 = true → Meant above rings data bus main →
    Reaches (after registers (plan above rings data).2) bus main
  /-- If it is no, or both ranges are empty, nothing is reached in the end. So this cuts a device off, too. -/
  cut_off : ∀ above rings data registers bus main,
    (plan above rings data).1 = false ∨ rings.length = 0 ∧ data.length = 0 →
      ¬ Reaches (after registers (plan above rings data).2) bus main

end Bridge

/-! ## 9. What the devices behind an SMMU reach

An SMMU confines devices as a bridge does, but each device by itself, and on boards of many makers. Its driver is one of section 3, and
the main theorem is about more here than elsewhere: what an SMMU may touch is its own tables, and all that the devices behind it reach.
The tables lie in the memory for rings, which shares nothing with the memory for devices. So no device can change them.

A request lends memory to a device. It is over when the device was cut off, and only then does the memory come back.
-/

namespace Smmu

/-- What the driver has to know of an SMMU. -/
structure Config where
  /-- Its memory: that for the tables, and all of the memory that devices can be given. -/
  memory : Memory
  /-- What is known of the SMMU. -/
  chip : Chip
  /-- The table of streams is for those below `2 ^ depth`. All others are refused. -/
  depth : Nat
  /-- How many devices can have memory at a time. -/
  devices : Nat
  /-- Whether the SMMU reads its tables with the caches. -/
  cached : Bool
  /-- How long the SMMU may take for one thing. -/
  limit : Nat

/-- How many pages the first table of a device has. -/
def Config.roots (c : Config) : Nat := 2 ^ (c.memory.addressBits - 39)

/-- The configurations that the driver accepts. -/
structure Config.Valid (c : Config) : Prop where
  /-- The memory is as every device's has to be. -/
  memory : c.memory.Valid
  /-- Three levels of tables are enough, and the SMMU can use every address in the memory. -/
  bits : c.memory.addressBits ≤ 43 ∧ c.memory.addressBits ≤ c.chip.reach
  /-- How many bits its addresses have is one of the numbers that an entry can say. -/
  reach : c.chip.reach ∈ [32, 36, 40, 42, 44, 48]
  /-- Its tables and queue have no fixed place, its queue of orders can have four places, and it takes in every stream of the table. -/
  chip : c.chip.preset = false ∧ 2 ≤ c.chip.orderBits ∧ c.depth ≤ c.chip.streamBits
  /-- The table of streams is whole pages. -/
  depth : 6 ≤ c.depth ∧ c.depth ≤ 20
  /-- There are places for some devices. -/
  devices : 1 ≤ c.devices ∧ c.devices ≤ 16
  /-- The tables fit: that of streams, for each device its first table and eight others, and a page for the orders. -/
  room : 64 * 2 ^ c.depth + 4096 * ((c.roots + 8) * c.devices + 1) ≤ c.memory.grant.rings.length
  /-- They begin at a multiple of their size. -/
  aligned : c.memory.grant.rings.start % (64 * 2 ^ c.depth) = 0 ∧ (c.memory.grant.rings.start + 64 * 2 ^ c.depth) % (4096 * c.roots) = 0
  /-- The memory for devices is one range. -/
  buffers : ∃ data, c.memory.grant.buffers = [data]

/-- What the SMMU has to say of itself. It has stage 2, tables for 64 bits and pages of 4 KiB, little-endian, and does not hold requests that
fail. Its streams and its queue can be so large, at least as large as the driver takes them to be, and its tables have no fixed place. If its devices can ask for translations, the driver knows.
**And it is shut:** it translates nothing and has no queue, it refuses every request meanwhile, and it sends no interrupts. -/
def Config.Agrees (c : Config) (registers : Nat → Nat) : Prop :=
  (bit (registers abilities) 0 ∧ bit (registers abilities) 3 ∧ bits (registers abilities) 21 2 ≠ 3 ∧ bits (registers abilities) 24 2 ≠ 2 ∧
    (bit (registers abilities) 10 → c.chip.ats) ∧ (c.cached → bit (registers abilities) 4)) ∧
  (c.depth ≤ bits (registers sizes) 0 6 ∧ 2 ≤ bits (registers sizes) 21 5 ∧ bits (registers sizes) 29 2 = 0 ∧
    c.chip.streamBits ≤ bits (registers sizes) 0 6 ∧ c.chip.orderBits ≤ bits (registers sizes) 21 5) ∧
  (bit (registers addresses) 4 ∧ c.chip.reach ≤ [32, 36, 40, 42, 44, 48].getD (bits (registers addresses) 0 3) 48) ∧
  registers control = 0 ∧ registers controlDone = 0 ∧ bits (registers bypass) 20 12 = 1 ∧ registers interrupts = 0 ∧ registers interruptsDone = 0

/-- The registers that `Config.Agrees` reads. -/
def capabilities : List Nat := [abilities, sizes, addresses, control, controlDone, bypass, interrupts, interruptsDone]

/-- What the caller can ask of an SMMU. -/
inductive Job where
  /-- Let the device with this stream reach these two ranges, until it is cut off. They are the rings and the buffers of its driver. -/
  | lend (stream : Nat) (rings data : Span)
  /-- Cut the device with this stream off. -/
  | cut (stream : Nat)
  deriving DecidableEq

/-- The buffers of a job. -/
def Job.buffers : Job → List Span
  | .lend _ rings data => [rings, data]
  | .cut _ => []

/-- The driver of an SMMU. -/
structure Guard where
  /-- What it remembers. -/
  State : Type
  /-- How it starts. -/
  start : Config → State
  /-- One call. -/
  step : Config → State → Input Job → State × List Action × List (News Job)
  /-- Whether the device with this stream has its memory, so that it can be used. -/
  opened : Config → State → (stream : Nat) → Bool
  /-- When the caller has to call again, if no interrupt comes before. -/
  wake : State → Nat

/-- As one of the drivers of section 3. A device may keep its memory for as long as the caller likes. -/
abbrev Guard.driver (guard : Guard) : Driver where
  hardware c := hardware c.chip
  Config := Config
  Valid := Config.Valid
  capabilities := capabilities
  Agrees := Config.Agrees
  memory := Config.memory
  Request := Job
  buffers := Job.buffers
  limit c job := match job with
    | .lend _ _ _ => none
    | .cut _ => some c.limit
  State := guard.State
  start := guard.start
  step := guard.step

/-- What the driver of an SMMU promises beside `Driver.Promise`. -/
structure Guard.Promise (guard : Guard) : Prop where
  /-- **Each device reaches its own memory and nothing else.** Whatever a device does, an address that leads anywhere leads to itself, and that lies
  in memory that was lent to this device and is not back yet. -/
  own : ∀ (c : Config) (h : History guard.driver) stream from_ to, c.Valid → guard.driver.Happens c h →
    Reaches c.chip h.trace stream from_ to →
      to = from_ ∧ ∃ k rings data t n, h.Accepted k (.lend stream rings data) t n ∧ k ∉ h.returned ∧ (rings.Holds to ∨ data.Holds to)
  /-- When the driver says that a device has its memory, the device reaches all of it. -/
  whole : ∀ (c : Config) (h : History guard.driver) stream, c.Valid → guard.driver.Happens c h → guard.opened c h.state stream = true →
    ∃ k rings data t n, h.Accepted k (.lend stream rings data) t n ∧ k ∉ h.returned ∧
      ∀ a, rings.Holds a ∨ data.Holds a → Reaches c.chip h.trace stream a a
  /-- Once a device was cut off, it reaches nothing. -/
  cut_off : ∀ (c : Config) (h : History guard.driver) i stream k moved t n, c.Valid → guard.driver.Happens c h →
    h.Accepted k (.cut stream) t n → .finished k (some moved) ∈ (guard.step c h.state i).2.2 →
      ∀ from_ to, ¬ Reaches c.chip (h.next c i).trace stream from_ to
  /-- While a device is to be cut off, the driver asks to be called no later than at the end of the limit. -/
  wakes_in_time : ∀ (c : Config) (h : History guard.driver) k stream t n, c.Valid → guard.driver.Happens c h →
    h.Accepted k (.cut stream) t n → k ∉ h.finished → guard.wake h.state ≤ n + c.limit

/-- What has to happen next before an SMMU is shut. -/
inductive Closing where
  /-- A value has to be written to a register. -/
  | write (register value : Nat)
  /-- The SMMU has not done yet what it was told. -/
  | wait
  /-- It is shut. -/
  | done
  deriving DecidableEq

/-- The registers that say whether an SMMU is shut. -/
def closing : List Nat := [bypass, control, controlDone, interrupts, interruptsDone]

/-- What the function promises that shuts an SMMU which firmware may have left open. It is given what the registers of `closing` hold, says what to do, and is asked
again. -/
structure Closing.Promise (next : (Nat → Nat) → Closing) : Prop where
  /-- It says that the SMMU is shut when `Config.Agrees` asks no more. -/
  shut : ∀ registers, next registers = .done ↔ registers control = 0 ∧ registers controlDone = 0 ∧ bits (registers bypass) 20 12 = 1 ∧
    registers interrupts = 0 ∧ registers interruptsDone = 0
  /-- **No device gets free on the way:** the SMMU is told to stop only when it has taken in that it has to refuse every request then. -/
  guarded : ∀ registers value, next registers = .write control value → value = 0 ∧ bits (registers bypass) 20 12 = 1
  /-- Nothing else is written, and nothing that is there already. While a change to a register has not taken effect, it is left alone. -/
  only : ∀ registers register value, next registers = .write register value →
    register = control ∧ registers control ≠ 0 ∧ registers controlDone = registers control ∨
      register = interrupts ∧ value = 0 ∧ registers interrupts ≠ 0 ∧ registers interruptsDone = registers interrupts ∨
      register = bypass ∧ value = 2 ^ 31 + 2 ^ 20 ∧ ¬ bit (registers bypass) 31 ∧ bits (registers bypass) 20 12 ≠ 1

end Smmu

/-! ## 10. Drivers of devices that reach no memory

Some devices are registers and nothing else. No address goes to them, so nothing has to be lent and there are no tickets. The caller calls such a driver, and during
the call the driver asks for registers, one after the other, until it has none to ask for.
-/

/-- What such a driver is told. -/
inductive Told (Request : Type) where
  /-- The caller calls, at this time, and wants this. -/
  | call (now : Nat) (request : Request)
  /-- The register that the driver asked for held this value. -/
  | value (register value : Nat)

/-- A driver of a device that reaches no memory. -/
structure Plain where
  /-- What it is told at the start. -/
  Config : Type
  /-- The configurations it accepts. -/
  Valid : Config → Prop
  /-- The registers that it may use. -/
  registers : List Nat
  /-- The most registers that it reads in one call. -/
  questions : Nat
  /-- What the caller can want. -/
  Request : Type
  /-- What it tells the caller. -/
  News : Type
  /-- What it remembers. -/
  State : Type
  /-- How it starts. -/
  start : Config → State
  /-- One step. -/
  step : Config → State → Told Request → State × List Action × List News

namespace Plain

/-- All that happened to such a driver. -/
structure History (d : Plain) where
  /-- What it remembers. -/
  state : d.State
  /-- What happened between it and the device, and when, the newest first. The time is that of the call. -/
  log : List (Nat × Event)
  /-- The time of the last call. -/
  now : Nat
  /-- The register that it asked for and was not told yet. -/
  asked : Option Nat
  /-- What the caller wanted last. -/
  request : Option d.Request
  /-- How many registers were read since the last call. -/
  reads : Nat
  /-- All news so far, the oldest first. -/
  said : List d.News

/-- What happened, without the times. -/
def History.trace {d : Plain} (h : History d) : Trace := h.log.map (·.2)

/-- What the driver asks for with a list of actions. -/
def question (actions : List Action) : Option Nat := match actions.getLast? with
  | some (.read r) => some r
  | _ => none

/-- One more step. -/
def History.next {d : Plain} (c : d.Config) (h : History d) (i : Told d.Request) : History d :=
  let (state, actions, news) := d.step c h.state i
  let now := match i with
    | .call now _ => now
    | _ => h.now
  let log := match i with
    | .value r v => (now, .read r v) :: h.log
    | _ => h.log
  { state, now
    log := ((actions.filterMap Action.event).map (now, ·)).reverse ++ log
    asked := question actions
    request := match i with
      | .call _ q => some q
      | _ => h.request
    reads := match i with
      | .call _ _ => 0
      | _ => h.reads + 1
    said := h.said ++ news }

/-- What can come next. The Rust part answers a question with what that register held, and before the next call. -/
def History.Takes {d : Plain} (h : History d) : Told d.Request → Prop
  | .call _ _ => h.asked = none
  | .value r _ => h.asked = some r

/-- Everything that can happen to such a driver. The device may answer anything, and calls may come at any time. -/
inductive Happens (d : Plain) (c : d.Config) : History d → Prop where
  /-- Nothing happened yet. -/
  | start : d.Happens c ⟨d.start c, [], 0, none, none, 0, []⟩
  /-- One more step. -/
  | next {h : History d} (i : Told d.Request) : d.Happens c h → h.Takes i → d.Happens c (h.next c i)

/-- From the first history the second can come about by one call, with some answers or all of them. -/
inductive Calls (d : Plain) (c : d.Config) (h : History d) (now : Nat) (q : d.Request) : History d → Prop where
  /-- The call. -/
  | call : d.Calls c h now q (h.next c (.call now q))
  /-- An answer. -/
  | value {h' : History d} (r v : Nat) : d.Calls c h now q h' → h'.asked = some r → d.Calls c h now q (h'.next c (.value r v))

/-- What every such driver promises, whatever the device answers. -/
structure Promise (d : Plain) : Prop where
  /-- **The device is given no address.** The driver writes and reads the registers in its list and does nothing else. None of them takes an address. -/
  registers_only : ∀ c h i, d.Valid c → d.Happens c h → h.Takes i → ∀ a ∈ (d.step c h.state i).2.1,
    (∃ r ∈ d.registers, a = .read r) ∨ ∃ r ∈ d.registers, ∃ v, a = .write r v
  /-- It asks for one thing at a time, and at the end of its list. -/
  asks_last : ∀ c h i, d.Valid c → d.Happens c h → h.Takes i → ∀ a ∈ (d.step c h.state i).2.1.dropLast, a.asks = false
  /-- A call ends after so many answers, whatever they are. -/
  ends : ∀ c h, d.Valid c → d.Happens c h → h.reads ≤ d.questions

end Plain

namespace Pl011

/-- What the driver has to know of a serial port. All times are in microseconds. -/
structure Config where
  /-- How many characters each queue holds. -/
  depth : Nat
  /-- By what the clock is divided: the whole part. -/
  whole : Nat
  /-- And 64ths of one. -/
  fraction : Nat
  /-- How long the port may go on to send what firmware left in its queue. -/
  drain : Nat
  /-- How long a character lasts at the speed that firmware chose. -/
  settle : Nat
  /-- How long a full queue takes to become empty at the new speed. -/
  refill : Nat
  deriving DecidableEq

/-- The configurations that the driver accepts. -/
structure Config.Valid (c : Config) : Prop where
  /-- There are two kinds of ports. -/
  depth : c.depth = 16 ∨ c.depth = 32
  /-- The port can divide by this. -/
  divisor : 1 ≤ c.whole ∧ c.fraction < 64 ∧ 64 * c.whole + c.fraction ≤ 64 * 65535
  /-- The times are such that no sum overflows. -/
  times : c.drain < 2 ^ 62 ∧ c.settle < 2 ^ 62 ∧ c.refill < 2 ^ 62

/-- What the caller says of a port beside its registers. -/
structure Wishes where
  /-- The clock of the port, in Hz. -/
  clock : Nat
  /-- How many bits it shall move in a second. -/
  speed : Nat
  /-- What the port is, if the caller knows that better than the port does. Some device trees say so. -/
  identity : Option Nat

/-- Why a port cannot be served. -/
inductive Refusal where
  /-- It is no PL011 of Arm's. A port that is not there says that too. -/
  | identity
  /-- Its clock cannot be divided so that it has this speed. -/
  | speed
  deriving DecidableEq, Repr

/-- The registers that are read before the start. -/
def described : List Nat := [identity, identity + 4, identity + 8, identity + 12, whole]

/-- What the port is, by the caller or by itself. -/
def Wishes.identified (w : Wishes) (registers : Nat → Nat) : Nat :=
  w.identity.getD (identityOf (registers Pl011.identity) (registers (Pl011.identity + 4)) (registers (Pl011.identity + 8)) (registers (Pl011.identity + 12)))

/-- What the function promises that judges a port. -/
structure Judge.Promise (judge : Wishes → (Nat → Nat) → Except Refusal Config) : Prop where
  /-- It accepts only what the driver can serve. -/
  valid : ∀ w registers c, judge w registers = .ok c → c.Valid
  /-- The queues are taken to be as long as the port or the caller says, and no longer. -/
  depth : ∀ w registers c, judge w registers = .ok c → IsPl011 (w.identified registers) ∧ c.depth = depthOf (w.identified registers)
  /-- **The speed is the nearest that the port has.** A bit lasts 16 steps of the divided clock, so 64ths are to be `4 * clock / speed`, and they are off by a
  half at most. -/
  speed : ∀ w registers c, judge w registers = .ok c →
    2 * (4 * w.clock) ≤ (2 * (64 * c.whole + c.fraction) + 1) * w.speed ∧ (2 * (64 * c.whole + c.fraction)) * w.speed ≤ 2 * (4 * w.clock) + w.speed
  /-- A character that was under way at the old speed is over after `settle`, and all that can be in the queue after `drain`. The longest character has 12 bits. -/
  settle : ∀ w registers c, judge w registers = .ok c →
    12 * 16 * (bits (registers whole) 0 16 + 1) * 10 ^ 6 ≤ c.settle * w.clock ∧ (c.depth + 1) * c.settle ≤ c.drain
  /-- And at the new one, where a character has 10 bits, after `refill`. -/
  refill : ∀ w registers c, judge w registers = .ok c → (c.depth + 1) * 10 * (64 * c.whole + c.fraction) * 10 ^ 6 ≤ c.refill * (4 * w.clock)

/-- What the caller wants with a call. -/
structure Offer where
  /-- The next bytes to send. -/
  bytes : List Nat
  /-- Whether there are more after these. -/
  more : Bool

/-- What the driver says. -/
inductive News where
  /-- This character came. -/
  | heard (character : Heard)
  /-- The port has taken so many of the bytes that were offered with this call, from the first on. -/
  | sent (count : Nat)
  deriving DecidableEq

/-- How many bytes were taken, by the news. -/
def taken (news : List News) : Nat := (news.map fun | .sent n => n | _ => 0).sum

/-- The characters in the news. -/
def came (news : List News) : List Heard := news.filterMap fun | .heard x => some x | _ => none

/-- The bytes that a list of actions sends. -/
def sends (actions : List Action) : List Nat := actions.filterMap fun
  | .write r v => if r = data then some v else none
  | _ => none

/-- The interrupts for characters that came: bit 4 when the queue is half full, bit 6 when nothing more came for a while. -/
abbrev receiving : Nat := 0x50
/-- These, and bit 5 for when there is room again. -/
abbrev both : Nat := 0x70

/-- The driver of a serial port. -/
structure Line where
  /-- What it remembers. -/
  State : Type
  /-- How it starts. -/
  start : Config → State
  /-- One step. -/
  step : Config → State → Told Offer → State × List Action × List News
  /-- Whether the port is set up. -/
  ready : State → Bool
  /-- When the caller has to call again, if no interrupt comes before. -/
  wake : State → Nat

/-- As one of the drivers above. In a call it may take in as many characters as two queues of 32 hold. -/
abbrev Line.driver (line : Line) : Plain where
  Config := Config
  Valid := Config.Valid
  registers := registers
  questions := 130
  Request := Offer
  News := News
  State := line.State
  start := line.start
  step := line.step

/-- The value of `flags` that was read last. -/
def seen : Trace → Option Nat
  | [] => none
  | .read r v :: t => if r = flags then some v else seen t
  | _ :: t => seen t

/-- The port is set up for the configuration: 8 bits without parity and one stop bit, the queues in use, and everything runs. It asks no DMA controller for
anything. -/
def SetUp (c : Config) (t : Trace) : Prop :=
  last control t = some 0xf01 ∧ last shape t = some 0x70 ∧ last whole t = some c.whole ∧ last fraction t = some c.fraction ∧ last dma t = some 0

/-- What the driver of a serial port promises beside `Plain.Promise`. -/
structure Line.Promise (line : Line) : Prop where
  /-- **No byte is written to a full queue,** where it would be lost. What is written to `data` is a byte, and the port is set up. -/
  room : ∀ (c : Config) (h : Plain.History line.driver), c.Valid → line.driver.Happens c h → ∀ v t, (.write data v :: t) <:+ h.trace →
    0 < space c.depth t ∧ v < 256 ∧ SetUp c t
  /-- **The bytes that the driver says are sent are those that it sent.** They are the first of what was offered with this call, in order, and the news comes
  once, at the end of the call. -/
  sent : ∀ (c : Config) (h : Plain.History line.driver) i, c.Valid → line.driver.Happens c h → h.Takes i →
    let n := taken (line.step c h.state i).2.2
    sends (line.step c h.state i).2.1 = match (h.next c i).request with
        | some q => (q.bytes.take n).map (· % 256)
        | none => []
  /-- The news about bytes comes once, at the end of a call. -/
  sent_once : ∀ (c : Config) (h : Plain.History line.driver) i n, c.Valid → line.driver.Happens c h → h.Takes i → .sent n ∈ (line.step c h.state i).2.2 →
    (line.step c h.state i).2.2 = [.sent n] ∧ (h.next c i).asked = none ∧ ∀ q, (h.next c i).request = some q → n ≤ q.bytes.length
  /-- **Every character that is taken from the port is told, as it came, and no other is.** -/
  heard : ∀ (c : Config) (h : Plain.History line.driver) i, c.Valid → line.driver.Happens c h → h.Takes i →
    came (line.step c h.state i).2.2 = match i with
      | .value r v => if r = data then [Pl011.heard v] else []
      | _ => []
  /-- A character is taken only when the port has just said that there is one. -/
  there : ∀ (c : Config) (h : Plain.History line.driver), c.Valid → line.driver.Happens c h → ∀ v t, (.read data v :: t) <:+ h.trace →
    ∃ f t', t = .read flags f :: t' ∧ ¬ bit f 4 ∧ SetUp c t
  /-- **No character is forgotten.** When a call ends, the port has said that no more are there, or the driver wants to be called again at once. -/
  attentive : ∀ (c : Config) (h : Plain.History line.driver) i, c.Valid → line.driver.Happens c h → h.Takes i → (h.next c i).asked = none → line.ready h.state = true →
    (∃ f, seen (h.next c i).trace = some f ∧ bit f 4) ∨ line.wake (h.next c i).state ≤ (h.next c i).now
  /-- An interrupt is ended before the driver looks, so none that comes later gets lost. That there is room is never ended once the port is set up. -/
  looks_after : ∀ (c : Config) (h : Plain.History line.driver) i v, c.Valid → line.driver.Happens c h → h.Takes i → .write clear v ∈ (line.step c h.state i).2.1 →
    ((h.next c i).asked = some flags ∧ ¬ bit v 5) ∨ line.ready h.state = false ∧ line.wake (h.next c i).state ≤ (h.next c i).now
  /-- **The port interrupts when it is needed.** At the end of a call, the interrupts for characters that come are on, and the one for room is on exactly while bytes
  are left. Then the driver also asks to be called when the queue has to be empty, because the port does not interrupt if the queue was never fuller
  than its level. -/
  interrupts : ∀ (c : Config) (h : Plain.History line.driver) i q, c.Valid → line.driver.Happens c h → h.Takes i → (h.next c i).asked = none → line.ready h.state = true →
    (h.next c i).request = some q →
      let left := q.more = true ∨ taken (line.step c h.state i).2.2 < q.bytes.length
      (left → last Pl011.interrupts (h.next c i).trace = some both ∧ line.wake (h.next c i).state ≤ (h.next c i).now + c.refill) ∧
      (¬ left → last Pl011.interrupts (h.next c i).trace = some receiving)
  /-- The speed and the shape of a character change only while the port is off, and has been for as long as a character lasts. -/
  settled : ∀ (c : Config) (h : Plain.History line.driver), c.Valid → line.driver.Happens c h → ∀ n r v t, ((n, .write r v) :: t) <:+ h.log →
    r = whole ∨ r = fraction ∨ r = shape →
      ∃ n' later before, t = later ++ (n', .write control 0) :: before ∧ (∀ x v, (x, .write control v) ∉ later) ∧ n' + c.settle ≤ n
  /-- **The port gets ready, whatever it says.** `n` is the time of the first call. One call after `drain` is over, and another one when `settle` is over too, are
  enough, if time does not run backwards. -/
  soon : ∀ (c : Config) (h h' h'' : Plain.History line.driver) n e n' q' n'' q'', c.Valid → line.driver.Happens c h → h.asked = none →
    h.log.getLast? = some (n, e) → (∀ x ∈ h.log, x.1 ≤ n') → n + c.drain ≤ n' → n' + c.settle ≤ n'' →
      line.driver.Calls c h n' q' h' → h'.asked = none → line.driver.Calls c h' n'' q'' h'' → line.ready h''.state = true

end Pl011

namespace Rng200

/-- What the driver says. -/
inductive News where
  /-- These words are random, as far as the chip and the driver can tell. -/
  | given (words : List Nat)
  /-- The chip failed a test, or made nothing for a second. What it gave last was thrown away, and it is started anew. -/
  | failed
  deriving DecidableEq

/-- The words in the news. -/
def News.words : News → List Nat
  | .given ws => ws
  | .failed => []

/-- How many words the driver throws away after a start. -/
abbrev skipped : Nat := 32

/-- How long the chip may give nothing, in microseconds. -/
abbrev patience : Nat := 1000000

/-- The driver of a random number generator. -/
structure Source where
  /-- What it remembers. -/
  State : Type
  /-- How it starts. -/
  start : State
  /-- One step. The caller says for how many words it has room. -/
  step : State → Told Nat → State × List Action × List News
  /-- When the caller has to call again if it wants more. The chip does not interrupt. -/
  wake : State → Nat

/-- As one of the drivers above. There is nothing to tell it at the start, and the caller has room for 16 words at most. -/
abbrev Source.driver (source : Source) : Plain where
  Config := Unit
  Valid _ := True
  registers := registers
  questions := 20
  Request := Nat
  News := News
  State := source.State
  start _ := source.start
  step _ := source.step

/-- What the driver of a random number generator promises beside `Plain.Promise`. -/
structure Source.Promise (source : Source) : Prop where
  /-- **Each word is given out once.** The words that were given are words from the chip, in order, each taken from another reading. -/
  once : ∀ (h : Plain.History source.driver), source.driver.Happens () h → (h.said.flatMap News.words).Sublist (drawn h.trace)
  /-- **Only tested words are given out.** The chip has just said that its tests found nothing. Since it was switched on it never said anything else, its source
  is past its begin, the first 32 words were thrown away, and no word was the same as the one before it. This holds for the word after the last one that is given
  too. -/
  tested : ∀ (h : Plain.History source.driver) i ws, source.driver.Happens () h → h.Takes i → .given ws ∈ (source.step h.state i).2.2 →
    (∃ v, i = .value status v ∧ h.asked = some status ∧ ¬ Bad v) ∧ (health h.trace).on = true ∧ (health h.trace).warm = true ∧
      ws.Sublist ((health h.trace).words.drop skipped).dropLast ∧ ∀ a b before after, (health h.trace).words = before ++ a :: b :: after → a ≠ b
  /-- The caller gets no more words than it has room for. -/
  fits : ∀ (h : Plain.History source.driver) i ws q, source.driver.Happens () h → h.Takes i → .given ws ∈ (source.step h.state i).2.2 →
    (h.next () i).request = some q → ws.length ≤ q
  /-- **A chip that says that its noise is bad is believed,** and the caller hears it. -/
  believed : ∀ (h : Plain.History source.driver) v, source.driver.Happens () h → h.asked = some status → Bad v →
    (source.step h.state (.value status v)).2.2 = [.failed]
  /-- So is one that makes nothing for too long. -/
  silence : ∀ (h : Plain.History source.driver) v, source.driver.Happens () h → h.asked = some count → bits v 0 8 = 0 →
    (∀ n e, (n, e) ∈ h.log → (∃ v, e = .read data v ∨ e = .write control v) → n + patience ≤ h.now) →
    (source.step h.state (.value count v)).2.2 = [.failed]
  /-- **The driver never gives up:** after each call it asks for the next one within a second. -/
  tireless : ∀ (h : Plain.History source.driver), source.driver.Happens () h → h.asked = none → h.request ≠ none →
    source.wake h.state ≤ h.now + patience

end Rng200

end OdoDrive
