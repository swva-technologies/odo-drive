-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Theorems
import OdoDrive.Xhci.Judge.Spec

/-!
# The promises of the xHCI judge
-/

namespace OdoDrive.Xhci

theorem pass {p : Prop} [Decidable p] {why : Refusal} {rest : Except Refusal Config} {c : Config}
    (h : (if p then .error why else rest) = .ok c) : ¬ p ∧ rest = .ok c := by
  split at h
  · cases h
  · next hp => exact ⟨hp, h⟩

theorem rising_says {top : Nat} : ∀ {ps : List Nat} {last : Nat}, rising top last ps = true →
    ps.Nodup ∧ ∀ p ∈ ps, last < p ∧ p ≤ top
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | p :: ps, last, h => by
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := rising_says h.2
    refine ⟨List.nodup_cons.mpr ⟨fun m => ?_, h1⟩, fun x hx => ?_⟩
    · have := h2 p m; omega
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · have := h2 x hx; omega

/-- **What is accepted can be served, and is what the controller said.** -/
theorem judge_keeps : Judge.Promise Config.Valid Config.memory Config.Agrees judge := by
  have all : ∀ w m registers c, judge w m registers = .ok c → (c.Valid ∧ c.memory = m) ∧ c.Agrees registers := by
    intro w m registers c h
    unfold judge at h
    obtain ⟨h1, h⟩ := pass h
    obtain ⟨h2, h⟩ := pass h
    obtain ⟨h3, h⟩ := pass h
    obtain ⟨h4, h⟩ := pass h
    obtain ⟨h5, h⟩ := pass h
    split at h
    rotate_left
    · cases h
    next data hb =>
    obtain ⟨h6, h⟩ := pass h
    obtain ⟨h7, h⟩ := pass h
    cases h
    obtain ⟨n, hn, h3⟩ := Decidable.not_not.mp h3
    obtain ⟨sb, -, -, -, l1, l2⟩ := Decidable.not_not.mp h6
    obtain ⟨r1, r2⟩ := rising_says (by simpa using fun e => h1 (.inr (.inr e)) : rising (bits (registers structural1) 24 8) 0 w.ports = true)
    have pg : 4096 * registers pageSize = 2 ^ (n + 12) := by rw [h3, Nat.pow_add, Nat.mul_comm]
    have pp : 1 ≤ w.perPort := Nat.pos_of_ne_zero fun e => h2 (.inl (by rw [e, Nat.mul_zero]))
    refine ⟨⟨⟨Grant.sound_valid hb (Decidable.not_not.mp h6), fun hw => ?_, ⟨?_, fun hk => ?_⟩, ⟨fun e => h1 (.inl (by simp only at e; rw [e]; rfl)), r1, pp, Nat.le_refl _, ?_⟩, ?_, ⟨⟨n, hn, pg⟩, ?_⟩,
      ⟨?_, ?_⟩, ⟨data, hb, ?_, ?_, fun hl => ?_⟩, (Grant.lined_whole l1).2, (Grant.lined_whole l2).2⟩, rfl⟩, ?_, ?_, rfl, rfl, fun hw => ?_, ⟨n, hn, h3, pg⟩⟩
    · simp only [decide_eq_false_iff_not] at hw; show m.addressBits = 32; omega
    · exact Nat.le_of_not_lt fun e => h4 (.inl e)
    · exact Nat.le_antisymm (Nat.le_of_not_lt fun e => h4 (.inr ⟨e, .inl hk⟩)) (Grant.sound_valid hb (Decidable.not_not.mp h6)).bits.1
    · show w.ports.length * w.perPort ≤ 32; omega
    · show (if bit (registers capabilities1) 2 = true then 64 else 32) = 32 ∨ _; split <;> simp
    · show m.grant.rings.start % (4096 * registers pageSize) = 0; omega
    · show 32 * _ + _ ≤ 128; omega
    · show (32 * bits (registers structural2) 21 5 + bits (registers structural2) 27 5) * (4096 * registers pageSize) +
        (w.ports.length * w.perPort + 1) * 6144 ≤ m.grant.rings.length
      rw [Nat.mul_comm _ (4096 * registers pageSize)]; omega
    · omega
    · show (w.ports.length * w.perPort + 1) * 1024 ≤ _; omega
    · show _ ∧ (w.ports.length * w.perPort + 1) * 65536 ≤ _
      have hl : w.large = true := hl
      simp only [hl, true_and] at h7
      omega
    · show w.ports.length * w.perPort ≤ _; omega
    · exact fun p hp => r2 p hp
    · simp only [decide_eq_true_eq] at hw
      exact Decidable.not_not.mp fun e => h4 (.inr ⟨hw, .inr e⟩)
  exact ⟨fun w m r c h => (all w m r c h).1, fun w m r c h => (all w m r c h).2⟩

end OdoDrive.Xhci
