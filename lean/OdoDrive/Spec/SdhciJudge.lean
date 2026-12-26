-- SPDX-License-Identifier: MIT
import OdoDrive.Promises

/-!
# Whether a controller and its memory can be served

What an SD host controller says of itself is input: it can be wrong, and it can be more or less than the
driver needs. The registers are read once, before the start, and this decides.
-/

namespace OdoDrive.Sdhci

/-- What the caller and the board part say beside the memory. -/
structure Wishes where
  /-- How long a request may take, in microseconds. -/
  limit : Nat
  /-- The controller's clock in MHz, where the board knows better than the controller. Otherwise 0. -/
  clock : Nat
  /-- What the board wants written to its own registers after each reset. -/
  board : List (Nat × Nat)

/-- Why a controller or its memory cannot be served. -/
inductive Refusal where
  /-- There are more than 15 ranges for buffers, or more than 8 writes to the board. -/
  | many
  /-- The controller follows a version of the standard before 3.00. -/
  | version
  /-- It has no ADMA2. -/
  | descriptors
  /-- It cannot supply a card with 3.3 volts. -/
  | voltage
  /-- Its clock is not known, or cannot be divided for a new card. -/
  | clock
  /-- Addresses have more than 32 bits, and it has no long ones. -/
  | reach
  /-- The memory is not as `Memory.Valid` asks. -/
  | memory
  /-- There is no room for a table, or its place is not aligned. -/
  | table
  deriving DecidableEq, Repr

instance (sharing : Sharing) (s : Span) : Decidable (sharing.Whole s) := by
  unfold Sharing.Whole; split <;> infer_instance

/-- Whether memory is as `Memory.Valid` asks. -/
def sound (m : Memory) : Bool :=
  decide (32 ≤ m.addressBits ∧ m.addressBits ≤ 64) &&
    (m.grant.rings :: m.grant.buffers).all (fun s => decide (s.start + s.length ≤ 2 ^ m.addressBits)) &&
    decide ((m.grant.rings :: m.grant.buffers).Pairwise Span.Apart) &&
    decide (m.rings.Whole m.grant.rings) && m.grant.buffers.all fun b => decide (m.buffers.Whole b)

/-- The most descriptors that a table has. -/
abbrev most : Nat := 128

/-- Judges a controller. -/
def judge (w : Wishes) (m : Memory) (registers : Nat → Nat) : Except Refusal Config :=
  let says := registers 0x40
  let clock := if w.clock = 0 then bits says 8 8 else w.clock
  let wide := decide (32 < m.addressBits)
  let entries := min (m.grant.rings.length / if wide then 12 else 8) most
  if 15 < m.grant.buffers.length ∨ 8 < w.board.length then .error .many
  else if bits (registers 0xfe) 0 8 < 2 then .error .version
  else if ¬ bit says 19 then .error .descriptors
  else if ¬ bit says 24 then .error .voltage
  else if ¬ (1 ≤ clock ∧ clock ≤ 800) then .error .clock
  else if wide ∧ ¬ bit says 28 then .error .reach
  else if ¬ sound m then .error .memory
  else if entries = 0 ∨ m.grant.rings.start % (if wide then 8 else 4) ≠ 0 then .error .table
  else .ok { memory := m, wide, entries, limit := w.limit, clock, fast := bit says 21, board := w.board }

end OdoDrive.Sdhci
