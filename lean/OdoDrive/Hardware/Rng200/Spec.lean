-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Bus.Spec

/-!
# Broadcom's random number generator RNG200

There is no public manual. What is here is what Linux and Raspberry Pi's changes to it rely on (`docs/SOURCES.md`). A source of noise fills a queue
of 32-bit words, and the chip tests the noise by itself. It reaches no memory.

What the chip says is input like any other. `health` is what may be concluded from it.
-/

namespace OdoDrive.Rng200

/-- What runs: bits 0 to 12. The others say how fast. -/
abbrev control : Nat := 0x00
/-- Bit 0 holds the queue and the tests in their reset. -/
abbrev queueReset : Nat := 0x04
/-- Bit 0 holds the source of noise in its reset. -/
abbrev sourceReset : Nat := 0x08
/-- How many bits the source has made since the start. -/
abbrev made : Nat := 0x0c
/-- How many of the first bits the chip throws away. -/
abbrev wasted : Nat := 0x10
/-- What the chip found. A bit that is written ends what it says. -/
abbrev status : Nat := 0x18
/-- Which interrupts are on. -/
abbrev interrupts : Nat := 0x1c
/-- The next word of the queue. -/
abbrev data : Nat := 0x20
/-- How many words are in the queue: bits 0 to 7. -/
abbrev count : Nat := 0x24

/-- The registers that the driver uses. -/
def registers : List Nat := [control, queueReset, sourceReset, made, wasted, status, interrupts, data, count]

/-- The chip says that its noise is not random: bit 5 if a test failed, and bit 31 if so many did that it has locked itself. -/
def Bad (v : Nat) : Prop := bit v 5 ∨ bit v 31

instance (v : Nat) : Decidable (Bad v) := inferInstanceAs (Decidable (_ ∨ _))

/-- What is known of the chip since it was last switched on. -/
structure Health where
  /-- It was switched on, and has not said since that its noise is bad. -/
  on : Bool
  /-- Its source has made more than the few bits with which it begins. -/
  warm : Bool
  /-- The words that were taken from the queue since then, the oldest first. -/
  words : List Nat

/-- It has to be switched on anew. -/
def Health.none : Health := ⟨false, false, []⟩

/-- What the trace says. -/
def health : Trace → Health
  | [] => .none
  | .write r v :: t => if r = control then ⟨bit v 0, false, []⟩ else health t
  | .read r v :: t =>
    if r = status then if Bad v then .none else health t
    else if r = made then { health t with warm := (health t).warm || (health t).on && decide (16 < v) }
    else if r = data ∧ (health t).warm then { health t with words := (health t).words ++ [v] }
    else health t
  | _ :: t => health t

/-- All words that were ever taken from the queue, the oldest first. -/
def drawn : Trace → List Nat
  | [] => []
  | .read r v :: t => if r = data then drawn t ++ [v] else drawn t
  | _ :: t => drawn t

end OdoDrive.Rng200
