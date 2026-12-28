-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Theorems
import OdoDrive.Nvme.Judge.Spec

/-!
# The promises of the NVMe judge
-/

namespace OdoDrive.Nvme

theorem pass {p : Prop} [Decidable p] {why : Refusal} {rest : Except Refusal Config} {c : Config}
    (h : (if p then .error why else rest) = .ok c) : ¬ p ∧ rest = .ok c := by
  split at h
  · cases h
  · next hp => exact ⟨hp, h⟩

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
    obtain ⟨a1, a2⟩ := Decidable.not_not.mp h1
    obtain ⟨d1, d2, d3⟩ := Decidable.not_not.mp h2
    obtain ⟨sd, -, top⟩ := Decidable.not_not.mp h5
    obtain ⟨m1, m2, m3, m4⟩ := Decidable.not_not.mp h6
    have long : 4096 * min 65536 (data.length / 4096) ≤ data.length := by omega
    exact ⟨⟨{ memory := Grant.sound_valid hb sd
              reach := Decidable.not_not.mp h4
              stride := Nat.mod_lt _ (by decide)
              shift := Decidable.not_not.mp h3
              depth := ⟨d1, d2⟩
              room := ⟨m1, m2⟩
              buffers := ⟨data, hb, m3, ⟨m4, Nat.min_le_left _ _⟩, long, top⟩
              lines := ⟨(Grant.lined_whole sd.2.2.2.2.1).2, (Grant.lined_whole sd.2.2.2.2.2).2⟩ }, rfl⟩, d3, a1, a2, rfl⟩
  exact ⟨fun w m r c h => (all w m r c h).1, fun w m r c h => (all w m r c h).2⟩

end OdoDrive.Nvme
