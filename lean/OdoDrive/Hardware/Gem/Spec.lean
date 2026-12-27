-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Bus.Spec

/-!
# What a Cadence GEM follows

From the register descriptions that AMD publishes for the GEM of its Zynq UltraScale+ and Versal
parts, checked against the names and offsets in Linux's `macb.h` and QEMU's `cadence_gem.c`.

Each queue has a ring of descriptors in each direction. A register holds the ring's address, and a bit
in the last descriptor leads back to it.

**A queue that nobody uses is still followed.** The controller reads the first descriptor of every queue
that it has once receiving or sending is on. So here a queue counts unless the driver read the
register that lists the queues and found it missing.

**It reads ahead.** Newer controllers fetch the next descriptors before they need them, and go straight on past
the one that leads back. Design Configuration 10 says how many. Linux leaves that much room behind each ring.

**An address has two halves,** and all rings of one direction share the upper one. Nothing says whether the
controller counts on from the lower half into the upper one. So here it may do either.
-/

namespace OdoDrive.Gem

/-! ## Registers, by their offset -/

/-- Network Control: bit 2 turns receiving on, bit 3 sending. -/
def control : Nat := 0x000
/-- DMA Configuration: bits 16 to 23 are the size of a receive buffer in units of 64 bytes, bits 28
and 29 turn on longer descriptors, bit 30 addresses of 64 bits. -/
def dma : Nat := 0x010
/-- Transmit Status: bit 3 says that sending goes on. -/
def transmitStatus : Nat := 0x014
/-- Design Configuration 6: bits 1 to 15 say which other queues there are. -/
def design : Nat := 0x294
/-- Design Configuration 1: bit 9 says that there is a register for the pins, bit 23 that reading the interrupts
clears them. Bits 25 to 27 are the width of the way to memory, in units of 32 bits. -/
def design1 : Nat := 0x280
/-- Design Configuration 10: how far the controller reads ahead, bits 8 to 11 for receiving and 12 to 15 for
sending. -/
def design10 : Nat := 0x2a4
/-- The address of a queue's receive ring, low half. Known for the queues 0 to 7. -/
def receiveRing (queue : Nat) : Nat := if queue = 0 then 0x018 else 0x480 + 4 * (queue - 1)
/-- The address of a queue's transmit ring, low half. Known for the same queues. -/
def transmitRing (queue : Nat) : Nat := if queue = 0 then 0x01c else 0x440 + 4 * (queue - 1)
/-- The size of a receive buffer of a queue other than the first, in units of 64 bytes. -/
def bufferUnits (queue : Nat) : Nat := 0x4a0 + 4 * (queue - 1)
/-- The high half of the address of every receive ring. -/
def receiveHigh : Nat := 0x4d4
/-- The high half of the address of every transmit ring. -/
def transmitHigh : Nat := 0x4c8

/-! These say nothing about memory. -/

/-- Network Configuration: speed, what is received, and the clock for the link chip. -/
def configuration : Nat := 0x004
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

/-- The registers whose part in this is known. Those of the queues are known for the queues 0 to 7. -/
def Known (r : Nat) : Prop :=
  r ∈ [control, dma, transmitStatus, receiveHigh, transmitHigh, configuration, userPins, receiveStatus, interrupts, enable,
    management] ∨
    ∃ queue, queue < 8 ∧ (r = receiveRing queue ∨ r = transmitRing queue ∨ r = disable queue ∨
      1 ≤ queue ∧ r = bufferUnits queue)

/-- What a register may hold. The caller hands the controller over with receiving and sending
off (duty C1), and there is no reset. -/
abbrev Register (t : Trace) := t.Register (fun _ => false) (· == control)

/-- A descriptor of one ring. -/
structure Place where
  /-- Whether it is for receiving. -/
  receives : Bool
  /-- Its queue. -/
  queue : Nat
  /-- The address of its ring. -/
  ring : Nat
  /-- Its own address. -/
  entry : Nat

/-- The controller may have this queue: the driver has not read that it is missing. -/
def Has (t : Trace) (queue : Nat) : Prop :=
  queue = 0 ∨ queue < 16 ∧ ∀ v, .read design v ∈ t → bit v queue

/-- How many bytes a descriptor may have: 8, and 8 more for long addresses. -/
def Size (t : Trace) (size : Nat) : Prop :=
  ∃ d, Register t dma d ∧ if bit d 28 ∨ bit d 29 then True else size = if bit d 30 then 16 else 8

/-- The high half of a descriptor's address may be this. -/
def High (t : Trace) (entry high : Nat) : Prop :=
  ∃ d, Register t dma d ∧ if bit d 30 then t.Word (entry + 8) high else high = 0

/-- How many descriptors after the one that it needs the controller reads at most, by Design Configuration 10. -/
def ahead (says : Nat) (receives : Bool) : Nat :=
  let n := bits says (if receives then 8 else 12) 4
  if n = 0 then 0 else 2 ^ n

/-- It may read so many ahead: the driver has not read that it does not. -/
def Ahead (t : Trace) (receives : Bool) (n : Nat) : Prop := ∀ v, .read design10 v ∈ t → n ≤ ahead v receives

/-- What it may touch when it goes through `size` bytes from this address on: the bytes that follow, and if the lower
half of the address comes to its end, those at the start of the same 4 GiB. -/
def Runs (address size : Nat) (s : Span) : Prop :=
  s = ⟨address, size⟩ ∨ s = ⟨address / 2 ^ 32 * 2 ^ 32, address % 2 ^ 32 + size - 2 ^ 32⟩

/-- A receive buffer of this queue may have this size. Zero is reserved, so it means any. -/
def BufferSize (t : Trace) (queue size : Nat) : Prop :=
  ∃ units, (if queue = 0 then ∃ d, Register t dma d ∧ units = bits d 16 8
      else ∃ v, Register t (bufferUnits queue) v ∧ units = bits v 0 8) ∧
    (units = 0 ∨ size = 64 * units)

/-- The controller shows receiving and sending off, and nothing more on its way out. `hardware` uses it twice. -/
def Stands (e : Event) (t : Trace) : Prop :=
  ∃ v c, e = .read transmitStatus v ∧ ¬ bit v 3 ∧ Register t control c ∧
    ¬ bit c 2 ∧ ¬ bit c 3 ∧ .read control c ∈ t.takeWhile fun e => e != .write control c

/-- What a Cadence GEM follows. -/
def hardware : Hardware where
  Place := Place
  Begins t p := ∃ c low d high, Register t control c ∧ bit c (if p.receives then 2 else 3) ∧
    Has t p.queue ∧
    -- Where the registers of the other queues are is not known here, so their rings may be anywhere.
    (p.queue < 8 → Register t (if p.receives then receiveRing p.queue else transmitRing p.queue) low) ∧
    Register t dma d ∧ Register t (if p.receives then receiveHigh else transmitHigh) high ∧
    p.ring = OdoDrive.wide (low / 4 * 4) (if bit d 30 then high else 0) ∧ p.entry = p.ring
  Moves t p q := q.receives = p.receives ∧ q.queue = p.queue ∧ q.ring = p.ring ∧
    ∃ word size, Size t size ∧
      -- The bit that leads back to the ring's start is in the first word or the second.
      (if p.receives then t.Word p.entry word else t.Word (p.entry + 4) word) ∧
      if bit word (if p.receives then 1 else 30) then q.entry = p.ring
      else q.entry = p.entry + size ∨ q.entry = p.entry / 2 ^ 32 * 2 ^ 32 + (p.entry + size) % 2 ^ 32
  Touches t p s := (∃ size n, Size t size ∧ Ahead t p.receives n ∧ Runs p.entry (size * (1 + n)) s) ∨
    ∃ first second high, t.Word p.entry first ∧ t.Word (p.entry + 4) second ∧
      High t p.entry high ∧
      if p.receives then
        -- Bit 0 of the first word says that the buffer is the driver's.
        ¬ bit first 0 ∧ ∃ size, BufferSize t p.queue size ∧
          Runs (OdoDrive.wide (first / 4 * 4) high) size s
      else
        -- Bit 31 of the second word says the same.
        ¬ bit second 31 ∧ Runs (OdoDrive.wide first high) (bits second 0 14) s
  Writes _ := True
  Owner t p s word := (∃ size, Size t size ∧ s = ⟨p.entry, size⟩) ∧
    word = if p.receives then 0 else 1
  Done e t s :=
    -- The controller marked the descriptor of a buffer that holds this range.
    (∃ entry words read first second, e = .load entry words read ∧
      t.Wrote entry first ∧ t.Wrote (entry + 4) second ∧ ∀ high, High t entry high →
      (read = 0 ∧ ∃ queue, bit (words.getD 0 0) 0 ∧ ¬ bit first 0 ∧ ∀ size, BufferSize t queue size →
          s.Within ⟨OdoDrive.wide (first / 4 * 4) high, size⟩) ∨
        read = 1 ∧ bit (words.getD 1 0) 31 ∧ ¬ bit second 31 ∧
          s.Within ⟨OdoDrive.wide first high, bits second 0 14⟩) ∨
    -- Or it stands still.
    Stands e t
  -- It goes round its rings until it stands still. A descriptor in them is not left, but it changes hands.
  Leaves e t _ := Stands e t
  Uses t p s := (∃ size, Size t size ∧ s = ⟨p.entry, size⟩) ∧
    -- The word that says whose it is did not say that it is the driver's, neither when it was written nor since.
    ¬ t.Said (bit · (if p.receives then 0 else 31)) (if p.receives then p.entry else p.entry + 4)
  Known := Known

end OdoDrive.Gem
