-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Impl
import OdoDrive.Grant.Spec

/-!
# Whether a driver can use its memory: the code answers what the specification says
-/

namespace OdoDrive.Core.Grant

open OdoDrive.Grant (Lined roof)

theorem lined_iff (line start length : UInt64) :
    lined line start length = true ↔ Lined (sharingOf line.toNat) ⟨start.toNat, length.toNat⟩ := by
  unfold lined sharingOf
  by_cases h : line = 0
  · simp [h, Lined]
  · have h' : line.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
    rw [ite_eq_right h, ite_eq_right h']
    simp only [Lined, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.reduceToNat]

theorem under_iff (start length top : UInt64) : under start length top = true ↔ start.toNat + length.toNat ≤ top.toNat := by
  unfold under
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  constructor
  · rintro ⟨a, b⟩; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr a)] at b; omega
  · intro a; refine ⟨by omega, ?_⟩; rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega

theorem roof_toNat (b : UInt64) (h : 32 ≤ b.toNat ∧ b.toNat ≤ 64) :
    (if b = 64 then 18446744073709289472 else (1 : UInt64) <<< b).toNat = roof b.toNat ∧ roof b.toNat ≤ 2 ^ 64 - 2 ^ 18 := by
  unfold roof
  by_cases c : b = 64
  · subst c; decide
  · have c' : b.toNat ≠ 64 := fun e => c (UInt64.toNat_inj.mp e)
    rw [ite_eq_right c, ite_eq_right c', UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show b.toNat < 64 by omega), Nat.shiftLeft_eq, UInt64.toNat_one,
      Nat.one_mul]
    have : 2 ^ b.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨Nat.mod_eq_of_lt (by omega), by omega⟩

/-- **The code and the specification agree.** -/
theorem sound_iff (bits start length data size rings buffers : UInt64) : sound bits start length data size rings buffers = true ↔
    OdoDrive.Grant.sound ⟨⟨⟨start.toNat, length.toNat⟩, [⟨data.toNat, size.toNat⟩]⟩, bits.toNat, sharingOf rings.toNat, sharingOf buffers.toNat⟩
      ⟨data.toNat, size.toNat⟩ := by
  unfold sound OdoDrive.Grant.sound
  dsimp only
  have w : (32 ≤ bits ∧ bits ≤ 64) ↔ 32 ≤ bits.toNat ∧ bits.toNat ≤ 64 := by
    rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; rfl
  by_cases c : 32 ≤ bits.toNat ∧ bits.toNat ≤ 64
  rotate_left
  · rw [ite_eq_right (fun x => c (w.mp x))]
    simp [c]
  rw [ite_eq_left (w.mpr c)]
  obtain ⟨r1, r2⟩ := roof_toNat bits c
  generalize (if bits = 64 then 18446744073709289472 else (1 : UInt64) <<< bits) = top at r1 ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, under_iff, lined_iff, r1, c, true_and, and_true]
  refine and_congr_right fun a => and_congr_right fun b => and_congr_left fun _ => ?_
  rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_add, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt a (Nat.lt_of_le_of_lt r2 (by decide))),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt b (Nat.lt_of_le_of_lt r2 (by decide)))]

end OdoDrive.Core.Grant
