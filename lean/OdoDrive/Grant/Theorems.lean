-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Spec

/-!
# Memory that a driver can use is valid
-/

namespace OdoDrive.Grant

theorem roof_le {n : Nat} : roof n ≤ 2 ^ n := by unfold roof; split <;> simp_all

theorem lined_whole {sharing : Sharing} {s : Span} (h : Lined sharing s) :
    sharing.Whole s ∧ ∀ n, sharing = .lines n → 256 % n = 0 := by
  unfold Lined at h
  split at h
  · exact ⟨trivial, fun _ e => by cases e⟩
  · exact ⟨⟨h.1, h.2.2.1, h.2.2.2⟩, fun _ e => by cases e; exact h.2.1⟩

/-- **Memory with one range for buffers that is sound is valid.** -/
theorem sound_valid {m : Memory} {data : Span} (hb : m.grant.buffers = [data]) (h : sound m data) : m.Valid := by
  obtain ⟨sb, s1, s2, sa, l1, l2⟩ := h
  have rf := @roof_le m.addressBits
  refine ⟨sb, ?_, ?_, (lined_whole l1).1, ?_⟩
  · intro s hs
    rw [hb] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact Nat.le_trans s1 rf
    · exact Nat.le_trans s2 rf
  · rw [hb]
    refine List.pairwise_cons.mpr ⟨fun s hs => ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hs]
    exact .inr (.inr sa)
  · intro b hb'
    rw [hb] at hb'
    rw [List.mem_singleton.mp hb']; exact (lined_whole l2).1

end OdoDrive.Grant
