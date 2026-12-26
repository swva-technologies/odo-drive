-- SPDX-License-Identifier: MIT

/-!
# Facts about machine words that cores share
-/

namespace OdoDrive.Core

theorem toNat_add_of_le {x y z : UInt64} (h : x.toNat + y.toNat ≤ z.toNat) :
    (x + y).toNat = x.toNat + y.toNat := by
  have := z.toNat_lt
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

/-- The range of `length` bytes from `start` on lies in the one of `room` bytes from `from_` on. No sum is
made, so none can overflow. -/
@[inline] def inside (start length from_ room : UInt64) : Bool :=
  length ≤ room && (from_ ≤ start && start - from_ ≤ room - length)

theorem inside_iff (start length from_ room : UInt64) :
    inside start length from_ room = true ↔
      from_.toNat ≤ start.toNat ∧ start.toNat + length.toNat ≤ from_.toNat + room.toNat := by
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [UInt64.toNat_sub_of_le _ _ h2, UInt64.toNat_sub_of_le _ _ h1] at h3
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, h1, ?_⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1), UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

end OdoDrive.Core
