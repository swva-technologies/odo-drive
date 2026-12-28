-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Refinement
import OdoDrive.Smmu.Closing.Impl
import OdoDrive.Smmu.Closing.Spec

/-!
# Shutting an SMMU: the core answers what the specification says
-/

namespace OdoDrive.Core.Smmu.Closing

open OdoDrive.Smmu (Closing closingOf)

/-- What the memory says after a call. -/
def said (words : Nat → UInt64) : Closing :=
  if words 5 = 0 then .done else if words 5 = 1 then .wait else .write (words 6).toNat (words 7).toNat

/-- The call, as a core. Its input is the whole memory, with anything in it. -/
def closer : Core Unit (Nat → UInt64) Closing where
  specification _ words := OdoDrive.Smmu.close (closingOf words)
  running _ words := said (close ⟨words, 0⟩).words
  rounds _ words := (close ⟨words, 0⟩).rounds
  budget _ := 0

theorem same {p p' : Prop} [Decidable p] [Decidable p'] (e : p ↔ p') {x y : M} {a b : Closing} (h1 : said x.words = a ∧ x.rounds = 0)
    (h2 : said y.words = b ∧ y.rounds = 0) : said (if p then x else y).words = (if p' then a else b) ∧ (if p then x else y).rounds = 0 := by
  by_cases h : p
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]; exact h1
  · rw [ite_eq_right h, ite_eq_right (mt e.mpr h)]; exact h2

/-- **It keeps the promises of a core.** -/
theorem closer_keeps : closer.Promise := by
  have both : ∀ words : Nat → UInt64, said (close ⟨words, 0⟩).words = OdoDrive.Smmu.close (closingOf words) ∧ (close ⟨words, 0⟩).rounds = 0 := by
    intro words
    have z : ∀ x : UInt64, x ≠ 0 ↔ x.toNat ≠ 0 := fun x => not_congr UInt64.toNat_inj.symm
    refine same (not_congr ?_) (same ?_ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (same (z _) (same UInt64.toNat_inj.symm ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (same (z _) (same UInt64.toNat_inj.symm ⟨rfl, rfl⟩ ⟨rfl, rfl⟩) (same ?_ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)))
    · rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; exact .rfl
    · show words 0 / 2147483648 % 2 = 1 ↔ (words 0).toNat.testBit 31 = true
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; exact .rfl
    · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact or_congr (z _) (z _)
  exact ⟨fun _ i => (both i).1, fun _ i => Nat.le_of_eq (both i).2⟩

end OdoDrive.Core.Smmu.Closing
