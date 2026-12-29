-- SPDX-License-Identifier: MIT
import OdoDrive.Pl011.Driver.Spec

/-!
# Whether a serial port can be served, and how

It looks at what the port says it is, or what the caller knows better, and finds the divisor for the speed. The port's old divisor says how long the characters of
firmware last.
-/

namespace OdoDrive.Pl011

/-- By how many 64ths the clock is to be divided: the nearest to `4 * clock / speed`. -/
def divisorOf (clock speed : Nat) : Nat := (8 * clock / speed + 1) / 2

/-- How long the longest character lasts at the divisor that the port has, in microseconds, and a little more: 12 bits of 16 steps each. -/
def settleOf (clock old : Nat) : Nat := 192000000 * (old + 1) / clock + 1

/-- How long `count` characters of 10 bits last at the new divisor, and a little more. -/
def refillOf (clock divisor count : Nat) : Nat := count * 2500000 * divisor / clock + 1

/-- Judges a port. A clock has 32 bits. The largest divisor is 65535, without a fraction. -/
def judge (w : Wishes) (registers : Nat → Nat) : Except Refusal Config :=
  let id := w.identified registers
  let d := divisorOf w.clock w.speed
  let settle := settleOf w.clock (bits (registers whole) 0 16)
  if ¬ IsPl011 id then .error .identity
  else if w.clock = 0 ∨ 2 ^ 32 ≤ w.clock ∨ w.speed = 0 ∨ d < 64 ∨ 64 * 65535 < d then .error .speed
  else .ok ⟨depthOf id, d / 64, d % 64, (depthOf id + 1) * settle, settle, refillOf w.clock d (depthOf id + 1)⟩

/-! ## The words of the core's memory

The caller fills words 80 to 88 and the judge leaves the driver at its start, in the words that `OdoDrive.Pl011.Driver.Spec` has.

| Word | Holds |
|---|---|
| 68 | 0 if the port is accepted, 1 if it is no PL011, and 2 if it cannot have this speed |
| 80 and 81 | `clock` and `speed` |
| 82 and 83 | 1 and the identity, if the caller knows it |
| 84 to 88 | what the registers of `described` held |
-/

/-- What the caller says. -/
def wishesOf (w : Nat → UInt64) : Wishes := ⟨(w 80).toNat, (w 81).toNat, if w 82 = 1 then some (w 83).toNat else none⟩

/-- What the registers held. -/
def describedOf (w : Nat → UInt64) (register : Nat) : Nat :=
  if register = identity then (w 84).toNat else if register = identity + 4 then (w 85).toNat else if register = identity + 8 then (w 86).toNat
  else if register = identity + 12 then (w 87).toNat else (w 88).toNat

/-- What the judge has to answer, on any words at all, and the driver at its start. -/
def judged (w : Nat → UInt64) : Except Refusal (Config × State) := (judge (wishesOf w) (describedOf w)).map fun c => (c, start c)

/-- What the words say after the judge. -/
def verdictOf (w : Nat → UInt64) : Except Refusal (Config × State) :=
  if w 68 = 0 then .ok (configOf w, stateOf w) else if w 68 = 1 then .error .identity else .error .speed

end OdoDrive.Pl011
