-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Devices.Spec

/-!
# Masks of places, as sets of numbers
-/

namespace OdoDrive.Usb.Devices

/-- A bit of a mask. -/
def On (m : UInt64) (k : Nat) : Prop := m.toNat.testBit k = true

theorem on_ext {a b : UInt64} (h : ∀ k, On a k ↔ On b k) : a = b :=
  UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun k => Bool.eq_iff_iff.mpr (h k))

theorem on_zero (k : Nat) : ¬ On 0 k := by simp [On]

theorem on_lt {m : UInt64} {n k : Nat} (h : m.toNat < 2 ^ n) (o : On m k) : k < n :=
  Nat.lt_of_not_le fun g => by
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) g))
    unfold On at o; rw [this] at o; cases o

theorem ne_zero_iff {m : UInt64} : m ≠ 0 ↔ ∃ k, On m k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro g
    exact h (on_ext fun k => ⟨fun o => (g ⟨k, o⟩).elim, fun o => (on_zero k o).elim⟩)
  · rintro ⟨k, o⟩ rfl; exact on_zero k o

theorem on_and {a b : UInt64} {k : Nat} : On (a &&& b) k ↔ On a k ∧ On b k := by
  unfold On; rw [UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true]

theorem on_or {a b : UInt64} {k : Nat} : On (a ||| b) k ↔ On a k ∨ On b k := by
  unfold On; rw [UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]

theorem one_toNat (i : UInt64) : (one i).toNat = 2 ^ (i.toNat % 32) := by
  unfold one
  have h : i.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_mod]
  simp only [UInt64.reduceToNat]
  rw [Nat.mod_eq_of_lt (show i.toNat % 32 < 64 by omega), Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem on_one {i : UInt64} {k : Nat} : On (one i) k ↔ k = i.toNat % 32 := by
  unfold On; rw [one_toNat, Nat.testBit_two_pow]; simp [eq_comm]

theorem has_iff {m i : UInt64} : has m i = true ↔ On m (i.toNat % 32) := by
  unfold has
  rw [decide_eq_true_eq, ne_zero_iff]
  constructor
  · rintro ⟨k, o⟩; rw [on_and, on_one] at o; rw [← o.2]; exact o.1
  · intro o; exact ⟨_, on_and.mpr ⟨o, on_one.mpr rfl⟩⟩

/-- Taking a bit away that is there. -/
theorem testBit_sub {a n : Nat} (h : a.testBit n = true) (k : Nat) :
    (a - 2 ^ n).testBit k = (a.testBit k && decide (k ≠ n)) := by
  have split : a = 2 ^ (n + 1) * (a / 2 ^ (n + 1)) + (2 ^ n + a % 2 ^ n) := by
    have h1 := Nat.div_add_mod a (2 ^ (n + 1))
    have h2 : a % 2 ^ (n + 1) = 2 ^ n + a % 2 ^ n := by
      rw [Nat.pow_succ, Nat.mod_mul]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
      rw [h]; omega
    omega
  have small : a % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have p : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  have e : a - 2 ^ n = 2 ^ (n + 1) * (a / 2 ^ (n + 1)) + a % 2 ^ n := by omega
  rw [e, Nat.testBit_two_pow_mul_add _ (by omega)]
  conv => rhs; rw [split, Nat.testBit_two_pow_mul_add _ (by omega)]
  by_cases h1 : k < n + 1
  · simp only [ite_eq_left h1]
    by_cases h2 : k = n
    · subst h2; simp [Nat.testBit_lt_two_pow small]
    · have h3 : k < n := by omega
      rw [Nat.testBit_two_pow_add_gt h3]; simp [h2]
  · simp only [ite_eq_right h1]
    simp [show k ≠ n by omega]

theorem on_drop {m i : UInt64} {k : Nat} : On (drop m i) k ↔ On m k ∧ k ≠ i.toNat % 32 := by
  unfold drop
  split
  · next h =>
    rw [has_iff] at h
    have le : one i ≤ m := by
      rw [UInt64.le_iff_toNat_le, one_toNat]; exact Nat.ge_two_pow_of_testBit h
    unfold On at h ⊢
    rw [UInt64.toNat_sub_of_le _ _ le, one_toNat, testBit_sub h, Bool.and_eq_true, decide_eq_true_eq]
  · next h =>
    rw [has_iff] at h
    constructor
    · intro o; exact ⟨o, by rintro rfl; exact h o⟩
    · exact fun o => o.1

end OdoDrive.Usb.Devices
