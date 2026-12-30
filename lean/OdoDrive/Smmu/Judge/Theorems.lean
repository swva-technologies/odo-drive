-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Theorems
import OdoDrive.Smmu.Judge.Spec

/-!
# The promises of the judge of an SMMU
-/

namespace OdoDrive.Smmu

theorem pass {p : Prop} [Decidable p] {why : Refusal} {rest : Except Refusal Config} {c : Config}
    (h : (if p then .error why else rest) = .ok c) : ¬ p ∧ rest = .ok c := by
  split at h
  · cases h
  · next hp => exact ⟨hp, h⟩

theorem reachOf_is (n : Nat) : reachOf n ∈ [32, 36, 40, 42, 44, 48] ∧ reachOf n ≤ [32, 36, 40, 42, 44, 48].getD n 48 := by
  unfold reachOf
  by_cases h : n < 6
  · have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · iterate 5 rw [ite_eq_right (by omega)]
    have e : [32, 36, 40, 42, 44, 48].getD n 48 = 48 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]; rfl
    rw [e]; decide

/-- **What is accepted can be served, and is what the SMMU said.** -/
theorem judge_keeps : Judge.Promise Config.Valid Config.memory Config.Agrees judge := by
  have all : ∀ w m registers c, judge w m registers = .ok c → (c.Valid ∧ c.memory = m) ∧ c.Agrees registers := by
    intro w m registers c h
    unfold judge at h
    dsimp only at h
    obtain ⟨h1, h⟩ := pass h
    obtain ⟨h2, h⟩ := pass h
    obtain ⟨h3, h⟩ := pass h
    obtain ⟨h4, h⟩ := pass h
    obtain ⟨h5, h⟩ := pass h
    obtain ⟨h6, h⟩ := pass h
    split at h
    rotate_left
    · cases h
    next data hb =>
    obtain ⟨h7, h⟩ := pass h
    obtain ⟨h8, h⟩ := pass h
    cases h
    obtain ⟨a1, a2, a3⟩ := Decidable.not_not.mp h1
    obtain ⟨d1, d2⟩ := Decidable.not_not.mp h2
    obtain ⟨m1, m2⟩ := Decidable.not_not.mp h8
    have r := reachOf_is (bits (registers addresses) 0 3)
    exact ⟨⟨{ memory := Grant.sound_valid hb (Decidable.not_not.mp h7)
              bits := Decidable.not_not.mp h5
              reach := r.1
              chip := ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩
              depth := d1
              devices := Decidable.not_not.mp h3
              room := m1
              aligned := m2
              buffers := ⟨data, hb⟩ }, rfl⟩,
      ⟨a1.1, a1.2.1, a1.2.2.1, a1.2.2.2, id, fun x => Decidable.not_not.mp fun y => h4 ⟨x, y⟩⟩, ⟨d2, a2.1, a2.2, d2, a2.1⟩, ⟨a3, r.2⟩, Decidable.not_not.mp h6⟩
  exact ⟨fun w m r c h => (all w m r c h).1, fun w m r c h => (all w m r c h).2⟩

end OdoDrive.Smmu
