-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Closing.Spec

/-!
# The promises about shutting an SMMU
-/

namespace OdoDrive.Smmu

/-- **An SMMU is shut without a moment in which its devices are free.** -/
theorem close_keeps : Closing.Promise close := by
  refine ⟨fun r => ?_, fun r v h => ?_, fun r g v h => ?_⟩
  · unfold close
    by_cases a : bits (r bypass) 20 12 = 1
    · by_cases b : r control = 0
      · by_cases c : r interrupts = 0
        · simp [a, b, c]
        · simp only [ne_eq, a, b, c, not_true_eq_false, not_false_eq_true, ite_true, ite_false, false_and, and_false, iff_false]
          split <;> nofun
      · simp only [ne_eq, a, b, not_true_eq_false, not_false_eq_true, ite_true, ite_false, false_and, iff_false]
        split <;> nofun
    · simp only [ne_eq, a, not_false_eq_true, ite_true, false_and, and_false, iff_false]
      split <;> nofun
  · unfold close at h
    split at h
    · split at h <;> cases h
    · next a =>
      split at h
      · split at h <;> cases h
        exact ⟨rfl, Decidable.not_not.mp a⟩
      · split at h
        · split at h <;> cases h
        · split at h <;> cases h
  · unfold close at h
    split at h
    · next a =>
      split at h
      · cases h
      · next b => cases h; exact .inr (.inr ⟨rfl, rfl, b, a⟩)
    · split at h
      · next b =>
        split at h
        · next d => cases h; exact .inl ⟨rfl, b, d⟩
        · cases h
      · split at h
        · next c =>
          split at h
          · next d => cases h; exact .inr (.inl ⟨rfl, rfl, c, d⟩)
          · cases h
        · split at h <;> cases h

end OdoDrive.Smmu
