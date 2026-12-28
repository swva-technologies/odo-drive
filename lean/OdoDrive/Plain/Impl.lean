-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl
import OdoDrive.Words.Impl

/-!
# What the cores of devices that reach no memory share

Such a core writes and reads registers and does nothing else. It knows in advance where in its list an action goes, so it keeps no place in memory.
`OdoDrive.Actions.Spec` says what the words of an action mean.
-/

namespace OdoDrive.Core.Plain

variable {size : UInt64}

theorem next_place {place : UInt64} (h : place.toNat + 3 ≤ size.toNat) :
    (place + 1).toNat = place.toNat + 1 ∧ (place + 2).toNat = place.toNat + 2 :=
  ⟨toNat_add_of_le (z := size) (by simp; omega), toNat_add_of_le (z := size) (by simp; omega)⟩

/-- Writes the three words of an action. -/
@[inline] def put (m : Mem size) (place w a : UInt64) (h : place.toNat + 3 ≤ size.toNat) : Mem size :=
  ((m.set place w (by omega)).set (place + 1) a (by rw [(next_place h).1]; omega)).set (place + 2) 0 (by rw [(next_place h).2]; omega)

/-- Asks for a value to be written to a register. -/
@[inline] def write (m : Mem size) (place register value : UInt64) (h : place.toNat + 3 ≤ size.toNat) : Mem size :=
  put m place (1 + 4294967296 * register) value h

/-- Asks for a register. -/
@[inline] def read (m : Mem size) (place register : UInt64) (h : place.toNat + 3 ≤ size.toNat) : Mem size := put m place (2 + 4294967296 * register) 0 h

/-- The list goes from the first of these places to the other. -/
@[inline] def finish (m : Mem size) (from_ to : UInt64) (h : 2 ≤ size.toNat) : Mem size :=
  (m.set 0 from_ (by simp; omega)).set 1 to (by simp; omega)

end OdoDrive.Core.Plain
