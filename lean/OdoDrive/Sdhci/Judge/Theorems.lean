-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Judge.Spec

/-!
# The promises of the judge
-/

namespace OdoDrive.Sdhci

theorem sound_valid {m : Memory} (h : sound m = true) : m.Valid := by
  simp only [sound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem pass {p : Prop} [Decidable p] {why : Refusal} {rest : Except Refusal Config} {c : Config}
    (h : (if p then .error why else rest) = .ok c) : ¬ p ∧ rest = .ok c := by
  split at h
  · cases h
  · next hp => exact ⟨hp, h⟩

/-- **What is accepted can be served, and is what the controller said.** -/
theorem judge_keeps : Judge.Promise Config.Valid Config.memory Config.Agrees judge := by
  have all : ∀ w m registers c, judge w m registers = .ok c →
      (c.Valid ∧ c.memory = m) ∧ c.Agrees registers := by
    intro w m registers c h
    unfold judge at h
    obtain ⟨-, h⟩ := pass h
    obtain ⟨h1, h⟩ := pass h
    obtain ⟨h2, h⟩ := pass h
    obtain ⟨h3, h⟩ := pass h
    obtain ⟨h4, h⟩ := pass h
    obtain ⟨h5, h⟩ := pass h
    obtain ⟨h6, h⟩ := pass h
    obtain ⟨h7, h⟩ := pass h
    cases h
    have valid := sound_valid (Decidable.not_not.mp h6)
    have w1 : m.addressBits ≤ w.reach := Nat.le_of_not_lt fun e => h5 (.inl e)
    refine ⟨⟨⟨valid, fun hw => ?_, ⟨w1, fun hw => ?_⟩, ⟨?_, ?_, ?_⟩, Decidable.not_not.mp h4⟩, rfl⟩, Decidable.not_not.mp h2,
      fun hw => ?_, Decidable.not_not.mp h3, id,
      fun hl => Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hl).2, id, Nat.le_of_not_lt h1⟩
    · have := valid.bits; simp at hw; exact Nat.le_antisymm hw this.1
    · exact Nat.lt_of_lt_of_le (of_decide_eq_true hw) w1
    · exact Nat.pos_of_ne_zero fun e => h7 (.inl e)
    · refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) ?_
      exact Nat.div_mul_le_self _ _
    · exact Decidable.not_not.mp fun e => h7 (.inr e)
    · exact Decidable.not_not.mp fun e => h5 (.inr ⟨hw, e⟩)
  exact ⟨fun w m r c h => (all w m r c h).1, fun w m r c h => (all w m r c h).2⟩

end OdoDrive.Sdhci
