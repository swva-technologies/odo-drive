-- SPDX-License-Identifier: MIT

/-!
# What the controllers do

This file is the assumption about the hardware, written out. Nothing here is an axiom: a
`Contract` is plain data, and the promises in `OdoDrive.Promises` are about whatever contract
they are given. The three contracts at the end say what an SDHCI, an xHCI and a Cadence GEM
controller do with the registers and the shared memory that a driver writes. If one of them is
wrong about the hardware, the theorems still hold and mean less. So these definitions are the
ones to review against the standards; `docs/CONTROLLERS.md` names the source of each.

**How a contract speaks.** A controller is told *things*: a table, a ring, a buffer, each at an
address. It learns the first ones from its registers (`learns`). It finds more by reading memory
through those it has (`leads`). Each thing has the bytes that the controller may touch for it
(`span`), and says how it may change them (`writes`).

**A thing is never forgotten.** A real controller moves on from a buffer. The model lets it come
back to anything it was ever told, at any time. So a driver cannot rely on a controller having
finished, or on its saying so, to keep it inside the driver's memory.

**What the drivers do not use fails closed.** A register or a descriptor of a kind that no driver
here uses leads to `anything`, whose span fits in no memory.
-/

namespace OdoDrive

/-! ## Bytes and ranges -/

/-- A range of addresses: where it starts and how many bytes it has. -/
structure Span where
  /-- Its first address. -/
  start : Nat
  /-- How many bytes it has. -/
  length : Nat
  deriving DecidableEq, Repr

/-- The range holds this address. -/
def Span.Holds (s : Span) (a : Nat) : Prop := s.start ≤ a ∧ a < s.start + s.length

/-- The first range lies inside the second. A range without bytes lies inside every range. -/
def Span.Inside (s t : Span) : Prop :=
  s.length = 0 ∨ t.start ≤ s.start ∧ s.start + s.length ≤ t.start + t.length

/-- Two ranges share no address. -/
def Span.Apart (a b : Span) : Prop :=
  a.start + a.length ≤ b.start ∨ b.start + b.length ≤ a.start

/-- Every address holds a byte: memory by bus address, or a block of registers by offset. -/
abbrev Bytes := Nat → UInt8

/-- The little-endian number in `count` bytes from `start` on. -/
def Bytes.number (b : Bytes) (start : Nat) : (count : Nat) → Nat
  | 0 => 0
  | count + 1 => (b start).toNat + 256 * b.number (start + 1) count

/-- The bytes after a little-endian number was put in `count` bytes from `start` on. -/
def Bytes.put (b : Bytes) (start count value : Nat) : Bytes := fun a =>
  if start ≤ a ∧ a < start + count then UInt8.ofNat (value / 256 ^ (a - start)) else b a

/-- Nothing outside the range differs. -/
def Bytes.SameOutside (s : Span) (b b' : Bytes) : Prop := ∀ a, ¬ s.Holds a → b' a = b a

/-- Bit `i` of a number. -/
def bit (n i : Nat) : Bool := n / 2 ^ i % 2 == 1

/-- A number with its low bits cleared, down to a multiple of `unit`. -/
def down (n unit : Nat) : Nat := n / unit * unit

/-! ## Contracts -/

/-- Something a driver read, once. The value can be anything. -/
inductive Heard where
  /-- A register: its offset, how many bytes were read, and what they held. -/
  | register (offset width value : Nat)
  /-- One descriptor or event in shared memory: its address, and its 32-bit words. -/
  | memory (address : Nat) (words : List UInt32)

/-- Where the controller says that it is done with a request. -/
structure Mark where
  /-- The address of the descriptor that carries the request. -/
  descriptor : Nat
  /-- The queue that it is in, numbered as the contract says. -/
  queue : Nat
  deriving DecidableEq, Repr

/-- What one kind of controller does. -/
structure Contract where
  /-- What differs from one controller of this kind to another. -/
  Facts : Type
  /-- The facts that a controller states in its capability registers. -/
  stated : Bytes → Facts
  /-- The facts that the driver serves. It refuses all others. -/
  serves : Facts → Prop
  /-- How many bits a bus address has. -/
  addressBits : Facts → Nat
  /-- The most requests that the driver keeps open at once. -/
  most : Nat
  /-- Something the controller can be told. -/
  Thing : Type
  /-- What the controller learns from a register write: the registers after it, and the offset
  and the width of the write. -/
  learns : Facts → Bytes → (offset width : Nat) → List Thing
  /-- What the controller finds when it reads memory for something it was told. The model reads
  the descriptor at one instant. -/
  leads : Facts → Bytes → Thing → List Thing
  /-- The bytes that it may read or write for this. -/
  span : Facts → Thing → Span
  /-- How it may change memory for this, from the first contents to the second. -/
  writes : Facts → Thing → Bytes → Bytes → Prop
  /-- It changes nothing outside the span. -/
  stays : ∀ facts thing before after, writes facts thing before after →
    before.SameOutside (span facts thing) after
  /-- The register bytes that hold an address, or make the controller act on one. A board's own
  part may write none of them. -/
  pointers : Facts → Nat → Bool
  /-- Whether this register write asks the controller to stop everything. -/
  stops : Facts → (offset width value : Nat) → Bool
  /-- Whether this says that the controller has stopped, once it was asked to. -/
  quiet : Facts → Heard → Bool
  /-- Whether this says that the controller will not touch the request's buffers again. It is
  given shared memory too, because a report may point to the command that it is about. -/
  done : Facts → Bytes → Heard → Mark → Bool

/-- A span that no memory of any controller holds. -/
def everywhere : Span := ⟨0, 2 ^ 65⟩

/-- A write covers this register byte. -/
def covers (offset width byte : Nat) : Bool := offset ≤ byte && byte < offset + width

/-! ## SDHCI: controllers for SD cards

SD Host Controller Standard, with ADMA2 as the only way to move data. All three forms of its
descriptor are here: 8 bytes with a 32-bit address, 12 bytes with a 64-bit one (version 3), and
16 bytes with a 64-bit one (version 4).
-/

namespace Sdhci

/-- What differs between SDHCI controllers, as far as addresses go. -/
structure Facts where
  /-- It has ADMA2. -/
  adma2 : Bool
  /-- It takes 64-bit addresses in version 3's way, with descriptors of 12 bytes. -/
  wide3 : Bool
  /-- It takes 64-bit addresses in version 4's way, with descriptors of 16 bytes. -/
  wide4 : Bool
  deriving DecidableEq, Repr

/-- The capabilities at 0x40, and the version at 0xfe: 2 is version 3, 3 is version 4. -/
def stated (r : Bytes) : Facts :=
  let version := (r 0xfe).toNat
  { adma2 := bit (r.number 0x40 4) 19
    wide3 := bit (r.number 0x40 4) 28 && 2 ≤ version
    wide4 := bit (r.number 0x40 4) 27 && 3 ≤ version }

/-- What an SDHCI controller can be told. -/
inductive Thing where
  /-- A descriptor of this many bytes. `card` says that data goes from the card to memory. -/
  | descriptor (address bytes : Nat) (card : Bool)
  /-- A buffer. -/
  | data (buffer : Span) (card : Bool)
  /-- Whatever a feature that no driver here uses would reach. -/
  | anything
  deriving DecidableEq, Repr

/-- The size of the descriptors that Host Control 1 (0x28) and Host Control 2 (0x3e) select, if
it is one that the driver uses. -/
def descriptorBytes (r : Bytes) : Option Nat :=
  let select := (r 0x28).toNat / 8 % 4
  let control := r.number 0x3e 2
  if bit control 10 then none           -- 26-bit lengths
  else if bit control 12 then           -- version 4 mode
    if select = 2 then some (if bit control 13 then 16 else 8) else none
  else if select = 2 then some 8
  else if select = 3 then some 12
  else none

/-- A command starts when the upper byte of the command register, 0x0f, is written. It uses the
descriptors if bit 5 of the command says that there is data and bit 0 of the transfer mode, 0x0c,
says that DMA moves it. Offsets from 0x78 to 0x7f start ADMA3, and those from 0x100 on are no
part of the standard. -/
def learns (_ : Facts) (r : Bytes) (offset width : Nat) : List Thing :=
  if (List.range 8).any (fun i => covers offset width (0x78 + i)) || 0x100 < offset + width then
    [.anything]
  else if covers offset width 0x0f && bit (r 0x0e).toNat 5 && bit (r 0x0c).toNat 0 then
    match descriptorBytes r with
    | none => [.anything]
    | some bytes =>
      let address := r.number 0x58 (if bytes = 8 then 4 else 8)
      if address % (if bytes = 8 then 4 else 8) = 0 then
        [.descriptor address bytes (bit (r 0x0c).toNat 4)]
      else [.anything]
  else []

/-- A descriptor: bit 0 valid, bit 1 end, bits 4 and 5 what it is, then a 16-bit length where 0
means 65,536, and then the address. Bit 3 marks the descriptors of ADMA3. -/
def leads (_ : Facts) (m : Bytes) : Thing → List Thing
  | .descriptor a bytes card =>
    let head := m.number a 2
    let length := m.number (a + 2) 2
    let address := m.number (a + 4) (if bytes = 8 then 4 else 8)
    let next := if bit head 1 then [] else [.descriptor (a + bytes) bytes card]
    let aligned := address % (if bytes = 8 then 4 else 8) = 0
    if !bit head 0 then []
    else if bit head 3 then [.anything]
    else match head / 16 % 4 with
      | 2 => if aligned then
          .data ⟨address, if length = 0 then 65536 else length⟩ card :: next else [.anything]
      | 3 => if aligned then [.descriptor address bytes card] else [.anything]
      | _ => next
  | _ => []

/-- The bytes of each. -/
def span (_ : Facts) : Thing → Span
  | .descriptor a bytes _ => ⟨a, bytes⟩
  | .data buffer _ => buffer
  | .anything => everywhere

/-- It writes only to the buffers of a read. -/
def writes (_ : Facts) : Thing → Bytes → Bytes → Prop
  | .descriptor .., before, after => after = before
  | .data buffer card, before, after => if card then before.SameOutside buffer after else after = before
  | .anything, before, after => before.SameOutside everywhere after

/-- The contract. -/
def contract : Contract where
  Facts := Facts
  stated := stated
  serves f := f.adma2 = true
  addressBits f := if f.wide3 || f.wide4 then 64 else 32
  most := 1
  Thing := Thing
  learns := learns
  leads := leads
  span := span
  writes := writes
  stays := by
    intro f t b a h
    cases t with
    | descriptor => cases h; intro _ _; rfl
    | data buffer card =>
      cases card with
      | false => cases h; intro _ _; rfl
      | true => exact h
    | anything => exact h
  pointers _ o := o < 0x10 || o == 0x28 || o == 0x2f || o == 0x3e || o == 0x3f ||
    (0x58 ≤ o && o < 0x60) || 0x78 ≤ o && o < 0x80 || 0x100 ≤ o
  -- Software reset, 0x2f: bit 0 resets all, bits 1 and 2 the command and the data part.
  stops _ offset width value := covers offset width 0x2f &&
    (bit (value / 256 ^ (0x2f - offset)) 0 ||
      bit (value / 256 ^ (0x2f - offset)) 1 && bit (value / 256 ^ (0x2f - offset)) 2)
  -- Those bits read as 0 once the reset is done.
  quiet _ heard := match heard with
    | .register 0x2f 1 value => value % 8 == 0
    | _ => false
  -- Normal interrupt status, 0x30: bit 1 is transfer complete, bit 15 any error.
  done _ _ heard _ := match heard with
    | .register 0x30 2 value => bit value 1 && !bit value 15
    | _ => false

end Sdhci

/-! ## xHCI: USB controllers

xHCI 1.2. Offsets here count from the start of the capability registers. The ownership (cycle)
bits of rings are left out: the model lets a controller take an entry whether or not it was
handed over yet, which is more than a real one does.
-/

namespace Xhci

/-- What differs between xHCI controllers. -/
structure Facts where
  /-- Where the operational registers start. -/
  operational : Nat
  /-- Where the runtime registers start. -/
  runtime : Nat
  /-- Where the doorbells start. -/
  doorbells : Nat
  /-- How many device slots it has. -/
  slots : Nat
  /-- How many interrupters it has. -/
  interrupters : Nat
  /-- How many root ports it has. -/
  ports : Nat
  /-- How many pages of memory it wants for itself. -/
  scratchpads : Nat
  /-- The size of such a page. -/
  pageBytes : Nat
  /-- The size of a context: 32 or 64. -/
  contextBytes : Nat
  /-- It takes 64-bit addresses. -/
  wide : Bool
  deriving DecidableEq, Repr

/-- The capability registers, and the page size register of the operational ones. -/
def stated (r : Bytes) : Facts :=
  let operational := (r 0).toNat
  { operational
    runtime := down (r.number 0x18 4) 32
    doorbells := down (r.number 0x14 4) 4
    slots := r.number 4 4 % 256
    interrupters := r.number 4 4 / 2 ^ 8 % 2 ^ 11
    ports := r.number 4 4 / 2 ^ 24
    scratchpads := r.number 8 4 / 2 ^ 21 % 32 * 32 + r.number 8 4 / 2 ^ 27
    pageBytes := r.number (operational + 8) 4 % 2 ^ 16 * 4096
    contextBytes := if bit (r.number 0x10 4) 2 then 64 else 32
    wide := bit (r.number 0x10 4) 0 }

/-- The controllers that are served: every number is one the standard allows, a page has 4 KiB to
64 KiB, and the register sets do not lie over one another. -/
def serves (f : Facts) : Prop :=
  0x20 ≤ f.operational ∧ 0 < f.slots ∧ f.slots < 256 ∧ 0 < f.interrupters ∧ f.interrupters ≤ 1024 ∧
    0 < f.ports ∧ f.ports < 256 ∧ f.scratchpads < 1024 ∧ f.pageBytes ∈ [4096, 8192, 16384, 32768, 65536] ∧
    (f.contextBytes = 32 ∨ f.contextBytes = 64) ∧
    [(⟨f.operational, 0x400 + 16 * f.ports⟩ : Span), ⟨f.runtime, 0x20 + 32 * f.interrupters⟩,
      ⟨f.doorbells, 4 * (f.slots + 1)⟩].Pairwise Span.Apart

/-- What an xHCI controller can be told. -/
inductive Thing where
  /-- The array of context addresses, for so many slots. -/
  | contextArray (address slots : Nat)
  /-- The array of the addresses of its own pages. -/
  | pageArray (address : Nat)
  /-- A page of its own. -/
  | page (address : Nat)
  /-- The context that it keeps of a device. -/
  | deviceContext (address : Nat)
  /-- The table that says where the event ring is, with so many rows. -/
  | eventTable (address rows : Nat)
  /-- A part of the event ring. -/
  | events (part : Span)
  /-- A place in the command ring, beside the address of the context array. -/
  | command (address array : Nat)
  /-- The context that a command reads. -/
  | inputContext (address : Nat)
  /-- A place in a transfer ring. -/
  | transfer (address : Nat)
  /-- A buffer. `device` says that data goes from the device to memory. -/
  | data (buffer : Span) (device : Bool)
  /-- Whatever a feature that no driver here uses would reach. -/
  | anything
  deriving DecidableEq, Repr

/-- The register sets that the driver uses. Others, such as the debug capability, have address
registers of their own. -/
def listed (f : Facts) (o : Nat) : Bool :=
  covers f.operational (0x400 + 16 * f.ports) o || covers f.runtime (0x20 + 32 * f.interrupters) o ||
    covers f.doorbells (4 * (f.slots + 1)) o

/-- While the controller runs (bit 0 of the command register), it uses what these registers hold
after any write: the context array (0x30), the command ring (0x18), the number of slots (0x38),
and each interrupter's event table. -/
def learns (f : Facts) (r : Bytes) (offset width : Nat) : List Thing :=
  if (List.range width).any fun i => !listed f (offset + i) then [.anything]
  else if bit (r.number f.operational 4) 0 then
    let array := down (r.number (f.operational + 0x30) 8) 64
    [.contextArray array (r.number (f.operational + 0x38) 4 % 256),
      .command (down (r.number (f.operational + 0x18) 8) 64) array] ++
    (List.range f.interrupters).flatMap fun i =>
      let set := f.runtime + 0x20 + 32 * i
      let rows := r.number (set + 8) 4 % 2 ^ 16
      if rows = 0 then (if i = 0 then [.anything] else [])
      else [.eventTable (down (r.number (set + 0x10) 8) 64) rows]
  else []

/-- What the controller finds. A ring's entry has 16 bytes: an address or data, a length, and a
word whose bits 10 to 15 say what it is. -/
def leads (f : Facts) (m : Bytes) : Thing → List Thing
  | .contextArray a slots => (List.range (slots + 1)).flatMap fun i =>
      let address := down (m.number (a + 8 * i) 8) 64
      if i = 0 then (if f.scratchpads = 0 then [] else [.pageArray address])
      else if address = 0 then [] else [.deviceContext address]
  | .pageArray a => (List.range f.scratchpads).map fun i =>
      .page (down (m.number (a + 8 * i) 8) f.pageBytes)
  | .eventTable a rows => (List.range rows).map fun i =>
      .events ⟨down (m.number (a + 16 * i) 8) 64, 16 * (m.number (a + 16 * i + 8) 4 % 2 ^ 16)⟩
  | .command a array =>
    let address := m.number a 8
    let word := m.number (a + 12) 4
    let context := .deviceContext (down (m.number (array + 8 * (word / 2 ^ 24)) 8) 64)
    let next := .command (a + 16) array
    match word / 2 ^ 10 % 64 with
    | 6 => [.command (down address 16) array]                                -- link
    | 0 | 9 | 10 | 14 | 15 | 17 | 23 => [next]                               -- without an address
    | 11 | 12 | 13 => [.inputContext (down address 16), context, next]       -- set a device up
    | 16 => if address / 2 % 8 = 0 then [.transfer (down address 16), next]  -- move a transfer ring
      else [.anything]
    | _ => [.anything]
  | .inputContext a => (List.range 31).flatMap fun i =>
      -- Bit `i + 1` of the second word says that endpoint context `i + 1` is given.
      let endpoint := a + f.contextBytes * (i + 2)
      if !bit (m.number (a + 4) 4) (i + 1) then []
      else if m.number endpoint 4 / 2 ^ 10 % 32 ≠ 0 then [.anything]          -- streams
      else [.transfer (down (m.number (endpoint + 8) 8) 16)]
  | .transfer a =>
    let address := m.number a 8
    let word := m.number (a + 12) 4
    let buffer := fun device =>
      if bit word 6 then [] else [.data ⟨address, m.number (a + 8) 4 % 2 ^ 17⟩ device]
    let next := .transfer (a + 16)
    match word / 2 ^ 10 % 64 with
    | 6 => [.transfer (down address 16)]          -- link
    | 0 | 4 | 8 => [next]                         -- without an address
    | 1 => buffer true ++ [next]                  -- normal
    | 2 => buffer false ++ [next]                 -- setup
    | 3 => buffer (bit word 16) ++ [next]         -- data, one way or the other
    | _ => [.anything]
  | _ => []

/-- The bytes of each. -/
def span (f : Facts) : Thing → Span
  | .contextArray a slots => ⟨a, 8 * (slots + 1)⟩
  | .pageArray a => ⟨a, 8 * f.scratchpads⟩
  | .page a => ⟨a, f.pageBytes⟩
  | .deviceContext a => ⟨a, 32 * f.contextBytes⟩
  | .eventTable a rows => ⟨a, 16 * rows⟩
  | .events part => part
  | .command a _ => ⟨a, 16⟩
  | .inputContext a => ⟨a, 33 * f.contextBytes⟩
  | .transfer a => ⟨a, 16⟩
  | .data buffer _ => buffer
  | .anything => everywhere

/-- Whether it writes there. -/
def mayWrite : Thing → Bool
  | .page _ | .deviceContext _ | .events _ | .anything => true
  | .data _ device => device
  | _ => false

/-- It writes whatever it likes to its own pages, the device contexts, the event ring and the
buffers of an input. -/
def writes (f : Facts) (t : Thing) (before after : Bytes) : Prop :=
  if mayWrite t then before.SameOutside (span f t) after else after = before

/-- The queue number of an endpoint of a slot. -/
def queue (slot endpoint : Nat) : Nat := 32 * slot + endpoint

/-- The contract. -/
def contract : Contract where
  Facts := Facts
  stated := stated
  serves := serves
  addressBits f := if f.wide then 64 else 32
  most := 1024
  Thing := Thing
  learns := learns
  leads := leads
  span := span
  writes := writes
  stays := by
    intro f t b a h
    unfold writes at h
    split at h
    · exact h
    · cases h; intro _ _; rfl
  pointers f o := listed f o
  -- Host controller reset, bit 1 of the command register, with the run bit clear.
  stops f offset width value := offset == f.operational && width == 4 && bit value 1 && !bit value 0
  -- The status register: bit 0 says halted, bit 11 not ready yet.
  quiet f heard := match heard with
    | .register offset 4 value => offset == f.operational + 4 && bit value 0 && !bit value 11
    | _ => false
  -- An event: a transfer event (32) names the entry; a completed command (33) names the command,
  -- and moving the ring of an endpoint (16) or closing a slot (10) ends all that was in them.
  done _ m heard mark := match heard with
    | .memory _ [low, high, status, word] =>
      let entry := low.toNat + 2 ^ 32 * high.toNat
      let kind := word.toNat / 2 ^ 10 % 64
      let command := m.number (entry + 12) 4
      kind == 32 && entry == mark.descriptor ||
        kind == 33 && status.toNat / 2 ^ 24 == 1 &&
          (command / 2 ^ 10 % 64 == 16 && mark.queue == queue (command / 2 ^ 24) (command / 2 ^ 16 % 32) ||
            command / 2 ^ 10 % 64 == 10 && mark.queue / 32 == command / 2 ^ 24)
    | _ => false

end Xhci

/-! ## Cadence GEM: Ethernet controllers

A family with no public standard. This follows AMD's register reference for its own parts and the
facts in Linux's driver. Descriptors have 8 bytes, or 16 with 64-bit addresses.
-/

namespace Gem

/-- What differs between GEM controllers. -/
structure Facts where
  /-- The queues it has, one bit each. Queue 0 is always there. -/
  queues : Nat
  /-- It takes 64-bit addresses. -/
  wide : Bool
  deriving DecidableEq, Repr

/-- The design configuration register 6, at 0x294. -/
def stated (r : Bytes) : Facts :=
  { queues := r.number 0x294 4 % 2 ^ 16 / 2 * 2 + 1
    wide := bit (r.number 0x294 4) 23 }

/-- What a GEM controller can be told. -/
inductive Thing where
  /-- A place in a transmit ring that starts at `base`, with descriptors of so many bytes. -/
  | transmit (address base bytes : Nat)
  /-- A place in a receive ring, and the most bytes that it writes to each buffer. -/
  | receive (address base bytes room : Nat)
  /-- A buffer. `wire` says that data goes from the wire to memory. -/
  | data (buffer : Span) (wire : Bool)
  /-- Whatever a feature that no driver here uses would reach. -/
  | anything
  deriving DecidableEq, Repr

/-- The register that holds the low half of a queue's ring address: `first` for queue 0, and
`others` with one after the other for queues 1 to 7. -/
def ringRegister (first others q : Nat) : Nat := if q = 0 then first else others + 4 * (q - 1)

/-- Whether this register holds the low or the high half of a ring's address. -/
def ringPointer (o : Nat) : Bool :=
  covers 0x18 8 o || covers 0x440 28 o || covers 0x480 28 o || covers 0x4c8 4 o || covers 0x4d4 4 o

/-- While sending is on (bit 3 of the control register, 0) the controller uses every queue's
transmit ring, and while receiving is on (bit 2) every queue's receive ring. The DMA register,
0x10, says how large a buffer of queue 0 is, in units of 64 bytes, and whether descriptors have
64-bit addresses (bit 30) or time stamps (bits 28 and 29). The other queues have a size register
each, from 0x4a0 on. Bits 14 and 15 of the configuration, 4, shift the data in the buffer. -/
def learns (f : Facts) (r : Bytes) (_ _ : Nat) : List Thing :=
  let control := r.number 0 4
  let dma := r.number 0x10 4
  let wide := bit dma 30
  let bytes := if wide then 16 else 8
  let high := fun o => if wide then 2 ^ 32 * r.number o 4 else 0
  if !bit control 2 && !bit control 3 then []
  else if bit dma 28 || bit dma 29 || 256 ≤ f.queues then [.anything]
  else ((List.range 8).filter (bit f.queues)).flatMap fun q =>
    (if bit control 3 then
      let base := down (r.number (ringRegister 0x1c 0x440 q) 4) 4 + high 0x4c8
      [.transmit base base bytes]
    else []) ++
    (if bit control 2 then
      let base := down (r.number (ringRegister 0x18 0x480 q) 4) 4 + high 0x4d4
      let units := (if q = 0 then dma / 2 ^ 16 else r.number (0x4a0 + 4 * (q - 1)) 4) % 256
      if units = 0 then [.anything]
      else [.receive base base bytes (64 * units + r.number 4 4 / 2 ^ 14 % 4)]
    else [])

/-- The upper half of the address in a descriptor of this size. -/
def upper (m : Bytes) (a bytes : Nat) : Nat := if bytes = 16 then 2 ^ 32 * m.number (a + 8) 4 else 0

/-- A descriptor that is marked used stops the controller. In a transmit ring that is bit 31 of
the second word, and bit 30 marks the last one. In a receive ring they are bits 0 and 1 of the
address. -/
def leads (_ : Facts) (m : Bytes) : Thing → List Thing
  | .transmit a base bytes =>
    let word := m.number (a + 4) 4
    if bit word 31 then []
    else [.data ⟨m.number a 4 + upper m a bytes, word % 2 ^ 14⟩ false,
      .transmit (if bit word 30 then base else a + bytes) base bytes]
  | .receive a base bytes room =>
    let word := m.number a 4
    if bit word 0 then []
    else [.data ⟨down word 4 + upper m a bytes, room⟩ true,
      .receive (if bit word 1 then base else a + bytes) base bytes room]
  | _ => []

/-- The bytes of each. -/
def span (_ : Facts) : Thing → Span
  | .transmit a _ bytes | .receive a _ bytes _ => ⟨a, bytes⟩
  | .data buffer _ => buffer
  | .anything => everywhere

/-- It fills the buffers of received frames, and says in a descriptor that it has used it. It
leaves the address as it was. -/
def writes (_ : Facts) : Thing → Bytes → Bytes → Prop
  | .transmit a _ bytes, before, after => before.SameOutside ⟨a, bytes⟩ after ∧
      before.SameOutside ⟨a + 4, 4⟩ after ∧ bit (after.number (a + 4) 4) 31 = true
  | .receive a _ bytes _, before, after => before.SameOutside ⟨a, bytes⟩ after ∧
      before.SameOutside ⟨a, 8⟩ after ∧ after.number a 4 = before.number a 4 / 2 * 2 + 1
  | .data buffer wire, before, after => if wire then before.SameOutside buffer after else after = before
  | .anything, before, after => before.SameOutside everywhere after

/-- The queue numbers of marks: a ring for receiving, or one for sending. -/
def queue (q : Nat) (receiving : Bool) : Nat := 2 * q + if receiving then 1 else 0

/-- The contract. -/
def contract : Contract where
  Facts := Facts
  stated := stated
  serves f := f.queues < 256
  addressBits f := if f.wide then 64 else 32
  most := 4096
  Thing := Thing
  learns := learns
  leads := leads
  span := span
  writes := writes
  stays := by
    intro f t b a h
    cases t with
    | transmit => exact h.1
    | receive => exact h.1
    | data buffer wire =>
      cases wire with
      | false => cases h; intro _ _; rfl
      | true => exact h
    | anything => exact h
  pointers _ o := o < 8 || covers 0x10 4 o || ringPointer o || covers 0x4a0 28 o
  -- Clearing both enable bits of the control register.
  stops _ offset width value := offset == 0 && width == 4 && !bit value 2 && !bit value 3
  -- The transmit status, 0x14: bit 3 says that sending goes on. The driver waits out a frame
  -- that is being received first; see `docs/CONTROLLERS.md`.
  quiet _ heard := match heard with
    | .register 0x14 4 value => !bit value 3
    | _ => false
  -- The request's own descriptor, read back, is marked used.
  done _ _ heard mark := match heard with
    | .memory a (first :: second :: _) => a == mark.descriptor &&
        if mark.queue % 2 = 1 then bit first.toNat 0 else bit second.toNat 31
    | _ => false

end Gem

end OdoDrive
