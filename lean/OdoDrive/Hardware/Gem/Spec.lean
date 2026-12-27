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
/-- The address of a queue's receive ring, low half. -/
def receiveRing (queue : Nat) : Nat := if queue = 0 then 0x018 else 0x480 + 4 * (queue - 1)
/-- The address of a queue's transmit ring, low half. -/
def transmitRing (queue : Nat) : Nat := if queue = 0 then 0x01c else 0x440 + 4 * (queue - 1)
/-- The size of a receive buffer of a queue other than the first, in units of 64 bytes. -/
def bufferUnits (queue : Nat) : Nat := 0x4a0 + 4 * (queue - 1)
/-- The high half of the address of every receive ring. -/
def receiveHigh : Nat := 0x4d4
/-- The high half of the address of every transmit ring. -/
def transmitHigh : Nat := 0x4c8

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

/-- A receive buffer of this queue may have this size. Zero is reserved, so it means any. -/
def BufferSize (t : Trace) (queue size : Nat) : Prop :=
  ∃ units, (if queue = 0 then ∃ d, Register t dma d ∧ units = bits d 16 8
      else ∃ v, Register t (bufferUnits queue) v ∧ units = bits v 0 8) ∧
    (units = 0 ∨ size = 64 * units)

/-- What a Cadence GEM follows. -/
def hardware : Hardware where
  Place := Place
  Begins t p := ∃ c low d high, Register t control c ∧ bit c (if p.receives then 2 else 3) ∧
    Has t p.queue ∧
    Register t (if p.receives then receiveRing p.queue else transmitRing p.queue) low ∧
    Register t dma d ∧ Register t (if p.receives then receiveHigh else transmitHigh) high ∧
    p.ring = OdoDrive.wide (low / 4 * 4) (if bit d 30 then high else 0) ∧ p.entry = p.ring
  Moves t p q := q.receives = p.receives ∧ q.queue = p.queue ∧ q.ring = p.ring ∧
    ∃ word size, Size t size ∧
      -- The bit that leads back to the ring's start is in the first word or the second.
      (if p.receives then t.Word p.entry word else t.Word (p.entry + 4) word) ∧
      q.entry = if bit word (if p.receives then 1 else 30) then p.ring else p.entry + size
  Touches t p s := (∃ size, Size t size ∧ s = ⟨p.entry, size⟩) ∨
    ∃ first second high, t.Word p.entry first ∧ t.Word (p.entry + 4) second ∧
      High t p.entry high ∧
      if p.receives then
        -- Bit 0 of the first word says that the buffer is the driver's.
        ¬ bit first 0 ∧ ∃ size, BufferSize t p.queue size ∧
          s = ⟨OdoDrive.wide (first / 4 * 4) high, size⟩
      else
        -- Bit 31 of the second word says the same.
        ¬ bit second 31 ∧ s = ⟨OdoDrive.wide first high, bits second 0 14⟩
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
    -- Or it shows receiving and sending off, and nothing more on its way out.
    ∃ v c, e = .read transmitStatus v ∧ ¬ bit v 3 ∧ Register t control c ∧
      ¬ bit c 2 ∧ ¬ bit c 3 ∧ .read control c ∈ t.takeWhile fun e => e != .write control c

end OdoDrive.Gem
