-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Refinement
import OdoDrive.Plain.Impl

/-!
# What the cores of devices that reach no memory share: the proof

`Draft` says that some words hold a list of actions. Writing an action adds it to the list, and at the end the list is one that the reader reads.
-/

namespace OdoDrive.Core.Plain

open OdoDrive.Core.Actions (between_cons between_self between_append between_congr Listed)
open OdoDrive.Actions (between encode Fits)

variable {size : UInt64}

/-! ## Numbers -/

/-- A number that is written out is what it says. -/
theorem lit (v : UInt64) : v.toNat = v.toNat := rfl

/-- Words are equal if their numbers are. -/
theorem eq_iff {a b : UInt64} : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm

/-- Turns questions about words into questions about numbers. -/
macro "to_nat" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [eq_iff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat, $hs,*])

theorem pick_toNat {p : Prop} [Decidable p] {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) :
    (if p then a else b).toNat = if p then A else B := by split <;> assumption

/-- The sum of two numbers that are not too large. -/
theorem sum_toNat {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) (h : A + B < 2 ^ 64) : (a + b).toNat = A + B := by
  rw [UInt64.toNat_add, ha, hb]; exact Nat.mod_eq_of_lt h

theorem pred_toNat {a : UInt64} {A : Nat} (ha : a.toNat = A) (h : 0 < A) : (a - 1).toNat = A - 1 := by
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [ha]; exact h)), ha]; rfl

theorem min_toNat {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) : (if a ≤ b then a else b).toNat = min A B := by
  simp only [UInt64.le_iff_toNat_le, ha, hb, Nat.min_def]; exact pick_toNat ha hb

theorem word_toNat {k r : UInt64} (hk : k.toNat < 256) (hr : r.toNat < 2 ^ 32) : (k + 4294967296 * r).toNat = k.toNat + 2 ^ 32 * r.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega

/-! ## The list of actions -/

theorem put_words (m : Mem size) (p w a : UInt64) (h : p.toNat + 3 ≤ size.toNat) (j : Nat) :
    (put m p w a h).words j = if j = p.toNat + 2 then 0 else if j = p.toNat + 1 then a else if j = p.toNat then w else m.words j := by
  simp only [put, Mem.words_set, (next_place h).1, (next_place h).2]

theorem put_apart {m : Mem size} {p w a : UInt64} {h : p.toNat + 3 ≤ size.toNat} {j : Nat} (hj : j < p.toNat ∨ p.toNat + 3 ≤ j) :
    (put m p w a h).words j = m.words j := by
  rw [put_words, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem finish_words (m : Mem size) (b e : UInt64) (h : 2 ≤ size.toNat) (j : Nat) :
    (finish m b e h).words j = if j = 1 then e else if j = 0 then b else m.words j := by
  simp only [finish, Mem.words_set]; rfl

/-- From one place up to another, the words are those of these actions. -/
structure Draft (m : Mem size) (b e : Nat) (l : List Action) : Prop where
  /-- The places. -/
  place : b ≤ e ∧ e ≤ size.toNat
  /-- The words. -/
  holds : between m.words b e = l.flatMap encode
  /-- The Rust part can carry them out. -/
  fits : ∀ a ∈ l, Fits a

variable {m m' : Mem size} {b e : Nat} {l : List Action}

theorem draft_nil (m : Mem size) (h : b ≤ size.toNat) : Draft m b b [] := ⟨⟨Nat.le_refl _, h⟩, between_self _ _, by simp⟩

theorem Draft.same (h : Draft m b e l) (s : ∀ j, b ≤ j → j < e → m'.words j = m.words j) : Draft m' b e l :=
  ⟨h.place, by rw [← h.holds]; exact between_congr s, h.fits⟩

theorem Draft.put {p w a : UInt64} (h : Draft m b e l) (he : p.toNat = e) (x : Action) {hp : p.toNat + 3 ≤ size.toNat} (hx : Fits x)
    (en : encode x = [w.toNat, a.toNat, 0]) : Draft (put m p w a hp) b (e + 3) (l ++ [x]) := by
  subst he
  have pl := h.place
  have w' := put_words m p w a hp
  refine ⟨⟨by omega, hp⟩, ?_, ?_⟩
  · rw [between_append _ (k := p.toNat) h.place.1 (by omega), List.flatMap_append, ← h.holds, between_congr fun j _ h2 => put_apart (.inl h2),
      between_cons (i := p.toNat) (by omega), between_cons (i := p.toNat + 1) (by omega), between_cons (i := p.toNat + 1 + 1) (by omega), between_self,
      w', w', w', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega)]
    simp [en]
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.fits y hy
    · rw [List.mem_singleton.mp hy]; exact hx

theorem Draft.write {p r v : UInt64} (h : Draft m b e l) (he : p.toNat = e) {hp : p.toNat + 3 ≤ size.toNat} {R V : Nat} (hr : r.toNat = R) (hv : v.toNat = V)
    (bR : R < 2 ^ 32) (bV : V < 2 ^ 32) : Draft (write m p r v hp) b (e + 3) (l ++ [.write R V]) := by
  subst hr hv
  exact h.put he _ ⟨bR, bV⟩ (by rw [word_toNat (by decide) bR]; rfl)

theorem Draft.read {p r : UInt64} (h : Draft m b e l) (he : p.toNat = e) {hp : p.toNat + 3 ≤ size.toNat} {R : Nat} (hr : r.toNat = R) (bR : R < 2 ^ 32) :
    Draft (read m p r hp) b (e + 3) (l ++ [.read R]) := by
  subst hr
  exact h.put he _ bR (by rw [word_toNat (by decide) bR]; rfl)

/-- When the list is over, the reader reads it. -/
theorem Draft.listed {f t : UInt64} (h : Draft m b e l) (hf : f.toNat = b) (ht : t.toNat = e) (h8 : OdoDrive.Actions.head ≤ b) {hs : 2 ≤ size.toNat} :
    Listed (finish m f t hs) l := by
  have w0 : (finish m f t hs).words 0 = f := by rw [finish_words]; rfl
  have w1 : (finish m f t hs).words 1 = t := by rw [finish_words]; rfl
  have h8' : 8 ≤ b := h8
  refine ⟨by rw [w0, w1, hf, ht]; exact ⟨h8, h.place⟩, ?_, h.fits⟩
  rw [w0, w1, hf, ht, ← h.holds]
  exact between_congr fun j h1 _ => by rw [finish_words, ite_eq_right (by omega), ite_eq_right (by omega)]

end OdoDrive.Core.Plain
