-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# Shutting an SMMU

Firmware may leave an SMMU at work, or stopped in such a way that every request passes. The driver takes only one that is shut. So the caller
reads the registers of `closing`, asks what to do, does it, and asks again until the SMMU is shut. A register whose last change has not taken effect must not be
changed again (section 6.3.9 of Arm's standard), so the answer is to wait then.

| Word | Holds |
|---|---|
| 0 to 4 | what the registers of `closing` hold, in their order |
| 5 | the answer: 0 if the SMMU is shut, 1 to wait, 2 to write |
| 6 and 7 | the register to write, and what |
-/

namespace OdoDrive.Smmu

/-- What has to happen next. -/
def close (registers : Nat → Nat) : Closing :=
  if bits (registers bypass) 20 12 ≠ 1 then
    if bit (registers bypass) 31 = true then .wait else .write bypass (2 ^ 31 + 2 ^ 20)
  else if registers control ≠ 0 then
    if registers controlDone = registers control then .write control 0 else .wait
  else if registers interrupts ≠ 0 then
    if registers interruptsDone = registers interrupts then .write interrupts 0 else .wait
  else if registers controlDone ≠ 0 ∨ registers interruptsDone ≠ 0 then .wait
  else .done

/-- The registers in some words. -/
def closingOf (words : Nat → UInt64) (register : Nat) : Nat :=
  if register = bypass then (words 0).toNat
  else if register = control then (words 1).toNat
  else if register = controlDone then (words 2).toNat
  else if register = interrupts then (words 3).toNat
  else (words 4).toNat

end OdoDrive.Smmu
