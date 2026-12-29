-- SPDX-License-Identifier: MIT
import OdoDrive.Pl011.Judge.Spec

/-!
# The promises of the judge of a serial port
-/

namespace OdoDrive.Pl011

theorem judge_ok {w : Wishes} {registers : Nat → Nat} {c : Config} (h : judge w registers = .ok c) :
    ∃ d s, d = divisorOf w.clock w.speed ∧ s = settleOf w.clock (bits (registers whole) 0 16) ∧ IsPl011 (w.identified registers) ∧
      0 < w.clock ∧ w.clock < 2 ^ 32 ∧ 0 < w.speed ∧ 64 ≤ d ∧ d ≤ 64 * 65535 ∧
      c = ⟨depthOf (w.identified registers), d / 64, d % 64, (depthOf (w.identified registers) + 1) * s, s,
        refillOf w.clock d (depthOf (w.identified registers) + 1)⟩ := by
  unfold judge at h
  simp only at h
  split at h
  · cases h
  · next a =>
    split at h
    · cases h
    · next b =>
      cases h
      refine ⟨_, _, rfl, rfl, Decidable.not_not.mp a, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> omega

theorem depthOf_or (id : Nat) : depthOf id = 16 ∨ depthOf id = 32 := by unfold depthOf; split <;> simp

theorem over_lt {a b n : Nat} (h : a < n) : a / b + 1 ≤ n := by
  have := Nat.div_le_self a b; omega

theorem more (a : Nat) {b : Nat} (hb : 0 < b) : a < (a / b + 1) * b := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  rw [Nat.add_mul, Nat.mul_comm (a / b)]; omega

theorem more_than (a : Nat) {b : Nat} (hb : 0 < b) : a ≤ (a / b + 1) * b := Nat.le_of_lt (more a hb)

/-- **The judge keeps its promises.** -/
theorem judge_keeps : Judge.Promise judge where
  valid w registers c h := by
    obtain ⟨d, s, -, hs, -, h1, h2, -, h4, h5, rfl⟩ := judge_ok h
    have o : bits (registers whole) 0 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    have s1 : s ≤ 2 ^ 44 := by rw [hs]; exact over_lt (by omega)
    have r1 : ∀ n, n ≤ 33 → refillOf w.clock d n ≤ 2 ^ 60 := fun n hn => over_lt (by
      have : n * 2500000 * d ≤ 33 * 2500000 * (64 * 65535) := Nat.mul_le_mul (by omega) (by omega)
      omega)
    refine ⟨depthOf_or _, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · show 1 ≤ d / 64; omega
    · show d % 64 < _; omega
    · show 64 * (d / 64) + d % 64 ≤ _; omega
    · show (depthOf _ + 1) * s < _
      rcases depthOf_or (w.identified registers) with e | e <;> rw [e] <;> omega
    · show s < _; omega
    · show refillOf _ _ _ < _
      have := r1 (depthOf (w.identified registers) + 1) (by rcases depthOf_or (w.identified registers) with e | e <;> omega)
      omega
  depth w registers c h := by
    obtain ⟨d, s, -, -, hi, -, -, -, -, -, rfl⟩ := judge_ok h
    exact ⟨hi, rfl⟩
  speed w registers c h := by
    obtain ⟨d, s, hd, -, -, -, -, h3, -, -, rfl⟩ := judge_ok h
    show 2 * (4 * w.clock) ≤ (2 * (64 * (d / 64) + d % 64) + 1) * w.speed ∧ 2 * (64 * (d / 64) + d % 64) * w.speed ≤ _
    rw [Nat.div_add_mod]
    have e : 8 * w.clock / w.speed ≤ 2 * d ∧ 2 * d ≤ 8 * w.clock / w.speed + 1 := by rw [hd]; unfold divisorOf; omega
    have u := more (8 * w.clock) h3
    have l := Nat.div_mul_le_self (8 * w.clock) w.speed
    generalize 8 * w.clock / w.speed = q at e u l
    have a1 : (q + 1) * w.speed ≤ (2 * d + 1) * w.speed := Nat.mul_le_mul_right _ (by omega)
    have a2 : 2 * d * w.speed ≤ (q + 1) * w.speed := Nat.mul_le_mul_right _ e.2
    rw [Nat.add_mul q] at a2
    constructor <;> omega
  settle w registers c h := by
    obtain ⟨d, s, -, hs, -, h1, -, -, -, -, rfl⟩ := judge_ok h
    refine ⟨?_, Nat.le_refl _⟩
    show _ ≤ s * w.clock
    rw [hs]
    refine Nat.le_trans (Nat.le_of_eq ?_) (more_than _ h1)
    omega
  refill w registers c h := by
    obtain ⟨d, s, -, -, -, h1, -, -, -, -, rfl⟩ := judge_ok h
    show (depthOf _ + 1) * 10 * (64 * (d / 64) + d % 64) * 10 ^ 6 ≤ refillOf _ _ _ * _
    rw [Nat.div_add_mod]
    have := more_than ((depthOf (w.identified registers) + 1) * 2500000 * d) h1
    unfold refillOf
    generalize depthOf (w.identified registers) + 1 = n at *
    have e : n * 10 * d * 10 ^ 6 = 4 * (n * 2500000 * d) := by
      rw [Nat.mul_right_comm n 10, Nat.mul_right_comm n 2500000]; generalize n * d = x; omega
    rw [e]
    generalize n * 2500000 * d = y at this ⊢
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ this

end OdoDrive.Pl011
