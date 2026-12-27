-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Judge.Spec
import OdoDrive.Grant.Theorems

/-!
# The promises of the GEM judge
-/

namespace OdoDrive.Gem

theorem pass {p : Prop} [Decidable p] {why : Refusal} {rest : Except Refusal Config} {c : Config}
    (h : (if p then .error why else rest) = .ok c) : ¬ p ∧ rest = .ok c := by
  split at h
  · cases h
  · next hp => exact ⟨hp, h⟩

theorem entry_pos (c : Config) : 0 < c.entry := by unfold Config.entry; split <;> decide

/-- The queues that are counted are those that there are. -/
theorem queuesOf_says {says : Nat} (h : queuesOf says ≠ 0) : (1 ≤ queuesOf says ∧ queuesOf says ≤ 8) ∧
    ∀ q, 1 ≤ q → q < 16 → (bit says q ↔ q < queuesOf says) := by
  have b : ∀ q, 1 ≤ q → q < 16 → bit says q = (bits says 1 15).testBit (q - 1) := by
    intro q h1 h2
    unfold bit bits
    rw [Nat.testBit_mod_two_pow, decide_eq_true (show q - 1 < 15 by omega), Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      show 1 + (q - 1) = q by omega]
  have all : ∀ q, 1 ≤ q → q < 16 → q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨
      q = 13 ∨ q = 14 ∨ q = 15 := by omega
  unfold queuesOf at h ⊢
  dsimp only at h ⊢
  generalize bits says 1 15 = others at b h ⊢
  repeat' split at h
  all_goals first
    | exact absurd rfl h
    | subst_vars
      refine ⟨by simp, fun q h1 h2 => ?_⟩
      rw [b q h1 h2]
      rcases all q h1 h2 with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> simp <;> decide

/-- A line of the cache that needs care for the buffers divides 256 bytes, if the judge accepts it. -/
theorem judge_lined {w : Wishes} {m : Memory} {registers : Nat → Nat} {c : Config} (h : judge w m registers = .ok c) :
    ∀ n, c.memory.buffers = .lines n → 256 % n = 0 := by
  unfold judge at h
  dsimp only at h
  obtain ⟨-, h⟩ := pass h
  obtain ⟨-, h⟩ := pass h
  obtain ⟨-, h⟩ := pass h
  obtain ⟨-, h⟩ := pass h
  split at h
  rotate_left
  · cases h
  obtain ⟨h5, h⟩ := pass h
  obtain ⟨-, h⟩ := pass h
  cases h
  intro n hn
  have s := (Decidable.not_not.mp h5).1
  have l := s.2.2.2.2.2
  have hn : m.buffers = .lines n := hn
  rw [hn] at l
  exact l.2.1

/-- **What is accepted can be served, and is what the controller said.** -/
theorem judge_keeps : Judge.Promise Config.Valid Config.memory Config.Agrees judge := by
  have all : ∀ w m registers c, judge w m registers = .ok c → (c.Valid ∧ c.memory = m) ∧ c.Agrees registers := by
    intro w m registers c h
    unfold judge at h
    dsimp only at h
    obtain ⟨h1, h⟩ := pass h
    obtain ⟨h2, h⟩ := pass h
    obtain ⟨h3, h⟩ := pass h
    obtain ⟨h4, h⟩ := pass h
    split at h
    rotate_left
    · cases h
    next data hb =>
    obtain ⟨h5, h⟩ := pass h
    obtain ⟨h6, h⟩ := pass h
    cases h
    obtain ⟨q1, q2⟩ := queuesOf_says h1
    obtain ⟨r1, r2, b1, b2, b3⟩ := Decidable.not_not.mp h3
    obtain ⟨p1, p2, p3, p4, p5⟩ := Decidable.not_not.mp h4
    obtain ⟨sd, -, d1, d2⟩ := Decidable.not_not.mp h5
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := Decidable.not_not.mp h6
    have bits := sd.1
    have sh : 1 ≤ data.length / w.buffer := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    refine ⟨⟨{ memory := Grant.sound_valid hb sd
               short := fun hw => ?_
               marks := fun n hn => ?_
               queues := q1
               rings := ⟨r1, r2, m1, m2⟩
               block := m3
               buffer := ⟨b1, b2, by omega⟩
               shares := ⟨data, hb, m4, m5, ⟨by show 1 ≤ min _ _; omega, Nat.min_le_left _ _⟩, ?_, fun n hn => ?_⟩
               board := ⟨?_, p1, p2, ?_, p4, p5⟩ }, rfl⟩, q2, fun hw => ?_, ?_, rfl, rfl, rfl⟩
    · have hw : decide (32 < m.addressBits) = false := hw
      simp only [decide_eq_false_iff_not] at hw; show m.addressBits = 32; omega
    · have hn : m.rings = .lines n := hn
      rw [hn] at d1
      exact ⟨Nat.le_of_dvd (entry_pos _) (Nat.dvd_of_mod_eq_zero d1), d1⟩
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
    · have hn : m.buffers = .lines n := hn
      rw [hn] at d2; exact d2
    · show (if _ then 2 else if _ then 1 else 0) ≤ 2; repeat' split
      all_goals decide
    · show dividerOf _ < 8; unfold dividerOf; repeat' split
      all_goals decide
    · exact Decidable.not_not.mp fun e => h2 ⟨hw, e⟩
    · intro receives
      cases receives
      · exact Nat.le_max_right _ _
      · exact Nat.le_max_left _ _
  exact ⟨fun w m r c h => (all w m r c h).1, fun w m r c h => (all w m r c h).2⟩

end OdoDrive.Gem
