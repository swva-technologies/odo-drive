-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Pipes.Spec

/-!
# The endpoints of a disk are ones that the device stated
-/

namespace OdoDrive.Usb

/-- A word is 0, or that of an endpoint for bulk data in the list, on the right side. Only how many packets it takes at once is added. -/
def Stated (l : List (List UInt8)) (sends : Bool) (w : UInt64) : Prop :=
  w = 0 ∨ ∃ d ∈ l, d.getD 1 0 = 5 ∧ 7 ≤ d.length ∧ Bulk d ∧ (d.getD 2 0 < 128 ↔ sends = false) ∧
    ∃ n : UInt64, n < 16 ∧ (w = pipeWord d ∨ w = pipeWord d + 281474976710656 * n)

/-- Where the reader is, and what it found. After an endpoint without more packets there may be a number of them. -/
def Fair (l : List (List UInt8)) (p : Pipes) : Prop :=
  Stated l false p.out ∧ Stated l true p.into ∧
    (p.at_ = 2 → ∃ d ∈ l, d.getD 1 0 = 5 ∧ 7 ≤ d.length ∧ Bulk d ∧ d.getD 2 0 < 128 ∧ p.out = pipeWord d) ∧
    (p.at_ = 3 → ∃ d ∈ l, d.getD 1 0 = 5 ∧ 7 ≤ d.length ∧ Bulk d ∧ ¬ d.getD 2 0 < 128 ∧ p.into = pipeWord d)

theorem few_more (x : UInt64) : x % 16 < 16 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)

theorem see_fair {l : List (List UInt8)} {p : Pipes} {d : List UInt8} (hd : d ∈ l) (h : Fair l p) : Fair l (p.see d) := by
  obtain ⟨a, b, c, e⟩ := h
  have still : ∀ x : UInt64, x ≠ 2 ∧ x ≠ 3 → Fair l { p with at_ := x } := fun x hx =>
    ⟨a, b, fun y => absurd y hx.1, fun y => absurd y hx.2⟩
  unfold Pipes.see
  split
  · exact still _ (by split <;> decide)
  split
  · next t =>
    split
    · exact ⟨a, b, c, e⟩
    split
    · exact still 1 (by decide)
    next k =>
    have k := Classical.not_not.mp k
    split
    · next s =>
      split
      · exact ⟨.inr ⟨d, hd, t.1, t.2, k, iff_of_true s rfl, 0, by decide, .inl rfl⟩, b, fun _ => ⟨d, hd, t.1, t.2, k, s, rfl⟩,
          fun y => absurd (show (2 : UInt64) = 3 from y) (by decide)⟩
      · exact still 1 (by decide)
    · next s =>
      split
      · exact ⟨a, .inr ⟨d, hd, t.1, t.2, k, iff_of_false s (by decide), 0, by decide, .inl rfl⟩, fun y => absurd (show (3 : UInt64) = 2 from y) (by decide),
          fun _ => ⟨d, hd, t.1, t.2, k, s, rfl⟩⟩
      · exact still 1 (by decide)
  split
  · split
    · next o =>
      obtain ⟨f, hf, f1, f2, f3, f4, f5⟩ := c o
      refine ⟨.inr ⟨f, hf, f1, f2, f3, iff_of_true f4 rfl, (d.getD 2 0).toUInt64 % 16, few_more _, .inr ?_⟩, b, fun y => absurd (show (1 : UInt64) = 2 from y) (by decide),
        fun y => absurd (show (1 : UInt64) = 3 from y) (by decide)⟩
      show p.out + burstWord d = _; rw [f5]; rfl
    split
    · next o =>
      obtain ⟨f, hf, f1, f2, f3, f4, f5⟩ := e o
      refine ⟨a, .inr ⟨f, hf, f1, f2, f3, iff_of_false f4 (by decide), (d.getD 2 0).toUInt64 % 16, few_more _, .inr ?_⟩, fun y => absurd (show (1 : UInt64) = 2 from y) (by decide),
        fun y => absurd (show (1 : UInt64) = 3 from y) (by decide)⟩
      show p.into + burstWord d = _; rw [f5]; rfl
    · exact ⟨a, b, c, e⟩
  · exact ⟨a, b, c, e⟩

/-- **Both endpoints are ones that the device stated,** for data in bulk and in the right direction. -/
theorem pipes_stated (bytes : List UInt8) :
    Stated (descriptors bytes) false (readPipes bytes).out ∧ Stated (descriptors bytes) true (readPipes bytes).into := by
  have go : ∀ (l r : List (List UInt8)) (p : Pipes), (∀ d ∈ r, d ∈ l) → Fair l p → Fair l (r.foldl Pipes.see p) := by
    intro l r
    induction r with
    | nil => exact fun _ _ h => h
    | cons d r ih => exact fun p s h => ih _ (fun x hx => s x (List.mem_cons_of_mem _ hx)) (see_fair (s d List.mem_cons_self) h)
  have := go _ (descriptors bytes) ⟨0, 0, 0⟩ (fun _ h => h) ⟨.inl rfl, .inl rfl, fun y => absurd y (by decide), fun y => absurd y (by decide)⟩
  exact ⟨this.1, this.2.1⟩

end OdoDrive.Usb
