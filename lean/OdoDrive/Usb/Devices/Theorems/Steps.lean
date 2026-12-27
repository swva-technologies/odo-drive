-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Devices.Theorems.Rules

/-!
# What becomes of the other devices

`Good B V s t` says that a step from `s` to `t` keeps the rules, and which devices it may touch: those in `B` may be
lost, and of those in `V` any word may change. All others are served as before.
-/

namespace OdoDrive.Usb.Devices

variable {perPort limit i : Nat} {s t u : Words} {B V : Nat → Prop}

/-- A step that touches only some devices. -/
structure Good (perPort limit : Nat) (B V : Nat → Prop) (s t : Words) : Prop where
  /-- The rules hold. -/
  rules : Rules perPort limit t
  /-- Every device that was served has its number. -/
  id : ∀ k, k < 32 → Live s k → Id t k = Id s k
  /-- The others are served as before, at the same place of the tree. -/
  kept : ∀ k, k < 32 → Live s k → ¬ B k → Live t k ∧ Ab t k = Ab s k ∧ Pa t k = Pa s k
  /-- And nothing about them changed. -/
  view : ∀ k, k < 32 → Live s k → ¬ V k → ∀ f, f < 24 → t (128 + 24 * k + f) = s (128 + 24 * k + f)

theorem Good.rfl (r : Rules perPort limit s) : Good perPort limit B V s s :=
  ⟨r, fun _ _ _ => .refl _, fun _ _ l _ => ⟨l, .refl _, .refl _⟩, fun _ _ _ _ _ _ => .refl _⟩

theorem Good.mild (g : Good perPort limit B V s t) (m : Mild i t u) (hi : i < 32) (hv : Live s i → V i) : Good perPort limit B V s u where
  rules := m.rules hi g.rules
  id k hk l := (m.id hk).trans (g.id k hk l)
  kept k hk l n := by
    obtain ⟨a, b, c⟩ := g.kept k hk l n
    exact ⟨(m.live hk).mpr a, (m.ab hk).trans b, (m.pa hk).trans c⟩
  view k hk l n f hf := (m.word hk (.inr (by rintro rfl; exact n (hv l))) hf).trans (g.view k hk l n f hf)

theorem Good.mark {j : Nat} (g : Good perPort limit B V s t) (m : Marked j t u)
    (h : ∀ k, k < 32 → Live s k → Live t k → On (Ab t k) j → B k) : Good perPort limit B V s u where
  rules := m.1.rules g.rules
  id k hk l := (m.1.table.id k hk).trans (g.id k hk l)
  kept k hk l n := by
    obtain ⟨a, b, c⟩ := g.kept k hk l n
    exact ⟨(m.live hk).mpr ⟨a, fun o => n (h k hk l a o)⟩, (m.1.table.ab k hk).trans b, (m.1.table.pa k hk).trans c⟩
  view k hk l n f hf := (m.1.at_ (by omega)).trans (g.view k hk l n f hf)

/-! ## A new device -/

/-- A device appeared at a free place. -/
structure Made (q : Nat) (s t : Words) : Prop where
  /-- Its number. -/
  id : Id t q = s 8 + 1
  /-- It is the last one. -/
  serial : t 8 = s 8 + 1
  /-- The place does not wait any more. -/
  back : ∀ b, On (t 16) b ↔ On (s 16) b ∧ b ≠ q
  /-- A new round begins. -/
  round : t 3 = 32
  /-- All else is the same. -/
  same : ∀ j, j ∉ [3, 8, 16] → ¬ (128 + 24 * q ≤ j ∧ j < 152 + 24 * q) → t j = s j

theorem Made.word {q k f : Nat} (m : Made q s t) (hk : k ≠ q) (hf : f < 24) : t (128 + 24 * k + f) = s (128 + 24 * k + f) :=
  m.same _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)

theorem Made.shape {q k : Nat} (m : Made q s t) (h0 : Id s q = 0) (hk : k ≠ q) (h : Shape s k) : Shape t k := by
  have a : Ab t k = Ab s k := m.same _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)
  have b : Pa t k = Pa s k := m.same _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)
  have c : t 12 = s 12 := m.same _ (by decide) (by omega)
  unfold Shape
  rw [a, b, c]
  rcases h with h | ⟨p, hp, h1, h2, h3, h4, h5⟩
  · exact .inl h
  · have n : p ≠ q := by rintro rfl; exact h2 h0
    have d : Ab t p = Ab s p := m.same _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)
    have e : Id t p = Id s p := m.word (f := 0) n (by decide)
    exact .inr ⟨p, hp, h1, by rw [e]; exact h2, h3, by rw [d]; exact h4, by rw [d]; exact h5⟩

theorem Made.rules {q : Nat} (m : Made q s t) (r : Rules perPort limit s) (h0 : Id s q = 0) (g0 : s 1 = 0) (hs : s 8 < most)
    (sh : Shape t q) (hq : q < 32) : Rules perPort limit t := by
  have lit : ∀ j, j < 128 → j ∉ [3, 8, 16] → t j = s j := fun j h h' => m.same j h' (by omega)
  have idk : ∀ k, k ≠ q → Id t k = Id s k := fun k h => m.word (f := 0) h (by decide)
  have top : (s 8 + 1).toNat = (s 8).toNat + 1 := by
    have := UInt64.lt_iff_toNat_lt.mp hs
    have m : most.toNat = 2 ^ 62 := by decide
    rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have fresh : ∀ k, k < 32 → Id s k ≠ s 8 + 1 := fun k hk e => by
    have := UInt64.le_iff_toNat_le.mp (r.serial k hk); rw [e, top] at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lit 11 (by decide) (by decide), lit 12 (by decide) (by decide), lit 14 (by decide) (by decide)]; exact r.known
  · rw [lit 1 (by decide) (by decide), lit 2 (by decide) (by decide)]; exact r.few
  · intro a ha b hb
    by_cases ea : a = q <;> by_cases eb : b = q
    · intros; omega
    · subst ea; rw [m.id, idk b eb]; exact fun _ e => absurd e.symm (fresh b hb)
    · subst eb; rw [m.id, idk a ea]; exact fun _ e => absurd e (fresh a ha)
    · rw [idk a ea, idk b eb]; exact r.differ a ha b hb
  · intro a ha
    rw [m.serial]
    by_cases ea : a = q
    · subst ea; rw [m.id]; exact UInt64.le_refl _
    · rw [idk a ea]; have := UInt64.le_iff_toNat_le.mp (r.serial a ha)
      rw [UInt64.le_iff_toNat_le, top]; omega
  · intro k hk h
    by_cases e : k = q
    · subst e; exact sh
    · refine m.shape h0 e (r.shape k hk ⟨?_, fun b _ _ => by rw [g0]; exact on_zero b⟩)
      rcases h.1 with h | h
      · exact .inl (by rwa [idk k e] at h)
      · exact .inr ((m.back k).mp h).1
  · intro n hn h; rw [m.round] at h; simp only [UInt64.reduceToNat] at h; omega
  · rw [lit 6 (by decide) (by decide)]
    intro h
    obtain ⟨a, b⟩ := r.cur h
    exact ⟨a, by rw [idk _ (by rintro e; rw [e] at b; exact b h0)]; exact b⟩
  · rw [lit 4 (by decide) (by decide), lit 5 (by decide) (by decide)]
    intro h
    obtain ⟨a, b⟩ := r.work h
    exact ⟨a, by rw [idk _ (by rintro e; rw [e] at b; exact b h0)]; exact b⟩
  · intro k hk
    by_cases c : 128 + 24 * q ≤ 960 + k ∧ 960 + k < 152 + 24 * q
    · omega
    · rw [m.same _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) c]; exact r.holds k hk

theorem give_other {q f v : UInt64} (hf : f.toNat < 24) {j : Nat} (hj : ¬ (128 + 24 * (q.toNat % 32) ≤ j ∧ j < 152 + 24 * (q.toNat % 32))) :
    give s q f v j = s j := by
  unfold give; exact put_other (by rw [place_toNat q hf]; omega)

theorem give_at {q f v : UInt64} (hf : f.toNat < 24) (g : Nat) :
    give s q f v (128 + 24 * (q.toNat % 32) + g) = if g = f.toNat then v else s (128 + 24 * (q.toNat % 32) + g) := by
  unfold give put; rw [place_toNat q hf]; simp only [Nat.add_left_cancel_iff]

theorem give_at1 {q f v : UInt64} (hf : f.toNat < 24) : give s q f v (129 + 24 * (q.toNat % 32)) = if 1 = f.toNat then v else s (129 + 24 * (q.toNat % 32)) := by
  have := give_at (s := s) (q := q) (v := v) hf 1
  rwa [show 128 + 24 * (q.toNat % 32) + 1 = 129 + 24 * (q.toNat % 32) by omega] at this

theorem give_at2 {q f v : UInt64} (hf : f.toNat < 24) : give s q f v (130 + 24 * (q.toNat % 32)) = if 2 = f.toNat then v else s (130 + 24 * (q.toNat % 32)) := by
  have := give_at (s := s) (q := q) (v := v) hf 2
  rwa [show 128 + 24 * (q.toNat % 32) + 2 = 130 + 24 * (q.toNat % 32) by omega] at this

theorem give_at0 {q f v : UInt64} (hf : f.toNat < 24) : give s q f v (128 + 24 * (q.toNat % 32)) = if 0 = f.toNat then v else s (128 + 24 * (q.toNat % 32)) :=
  give_at hf 0

theorem create_made (s : Words) (i parent port tries : UInt64) : Made (i.toNat % 32) s (create s i parent port tries) := by
  refine ⟨?_, ?_, fun b => ?_, ?_, fun j hj hn => ?_⟩
  · unfold create restart
    simp only [Id]
    rw [put_other (by show _ ≠ 3; omega)]
    repeat rw [give_at0 (by decide), ite_eq_right (by decide)]
    rw [give_at0 (by decide), ite_eq_left (by decide)]
    rfl
  · unfold create restart
    rw [put_other (by decide)]
    repeat rw [give_other (by decide) (by omega)]
    rw [put_other (by decide)]; exact put_same s At.serial _
  · unfold create restart
    rw [put_other (by decide)]
    repeat rw [give_other (by decide) (by omega)]
    rw [show put (put s At.serial (get s At.serial + 1)) At.back (drop (get s At.back) i) 16 = drop (get s At.back) i from put_same _ At.back _]
    exact on_drop
  · unfold create restart; exact put_same _ At.left _
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    unfold create restart
    rw [put_other hj.1]
    repeat rw [give_other (by decide) hn]
    rw [put_other hj.2.2, put_other hj.2.1]

theorem create_above (s : Words) (i parent port tries : UInt64) : Ab (create s i parent port tries) (i.toNat % 32) =
      (if parent = 0 then one i else of s (parent - 1) Of.above ||| one i) ∧ Pa (create s i parent port tries) (i.toNat % 32) = parent := by
  constructor
  · unfold create restart
    simp only [Ab]
    rw [put_other (by show _ ≠ 3; omega)]
    repeat rw [give_at1 (by decide), ite_eq_right (by decide)]
    rw [give_at1 (by decide), ite_eq_left (by decide)]
  · unfold create restart
    simp only [Pa]
    rw [put_other (by show _ ≠ 3; omega)]
    repeat rw [give_at2 (by decide), ite_eq_right (by decide)]
    rw [give_at2 (by decide), ite_eq_left (by decide)]

/-- A place at which a device may appear. -/
def Site (s : Words) (q : Nat) (parent : UInt64) : Prop :=
  parent = 0 ∨ ∃ p, p < 32 ∧ parent.toNat = p + 1 ∧ Id s p ≠ 0 ∧ p / (s 12).toNat = q / (s 12).toNat

theorem less_one {q : UInt64} {p : Nat} (h : q.toNat = p + 1) : (q - 1).toNat = p := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega

theorem create_shape (r : Rules perPort limit s) {i parent : UInt64} (h0 : Id s (i.toNat % 32) = 0) (g0 : s 1 = 0)
    (site : Site s (i.toNat % 32) parent) (port tries : UInt64) :
    Shape (create s i parent port tries) (i.toNat % 32) := by
  have m := create_made s i parent port tries
  obtain ⟨a, b⟩ := create_above s i parent port tries
  have c : create s i parent port tries 12 = s 12 := m.same _ (by decide) (by omega)
  unfold Shape
  rw [a, b, c]
  rcases site with e | ⟨p, hp, h1, h2, h3⟩
  · subst e; exact .inl ⟨rfl, fun b => on_one⟩
  · have ne : p ≠ i.toNat % 32 := by rintro e; rw [e] at h2; exact h2 h0
    have np : parent ≠ 0 := by rintro rfl; simp only [UInt64.reduceToNat] at h1; omega
    have d : Ab (create s i parent port tries) p = Ab s p := m.same _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)
    have e : Id (create s i parent port tries) p = Id s p := m.word (f := 0) ne (by decide)
    have f : of s (parent - 1) Of.above = Ab s p := by rw [of_above, less_one h1, Nat.mod_eq_of_lt hp]
    have l : Live s p := ⟨h2, fun ⟨b, _, o⟩ => by rw [g0] at o; exact on_zero b o⟩
    refine .inr ⟨p, hp, h1, by rw [e]; exact h2, h3, ?_, fun b => ?_⟩
    · rw [d]; intro o; exact (r.up hp l o).2.1.1 h0
    · rw [d, ite_eq_right np, f, on_or, on_one]

theorem Good.made {q : Nat} (g : Good perPort limit B V s t) (m : Made q t u) (h0 : Id t q = 0) (g0 : t 1 = 0) (hs : t 8 < most)
    (sh : Shape u q) (hq : q < 32) : Good perPort limit B V s u := by
  have ne : ∀ k, k < 32 → Live s k → k ≠ q := fun k hk l e => by
    subst e; have := g.id k hk l; rw [h0] at this; exact l.1 this.symm
  have w : ∀ k, k < 32 → k ≠ q → ∀ f, f < 24 → u (128 + 24 * k + f) = t (128 + 24 * k + f) := fun k _ n f hf => m.word n hf
  have g1 : u 1 = 0 := (m.same 1 (by decide) (by omega)).trans g0
  refine ⟨m.rules g.rules h0 g0 hs sh hq, fun k hk l => (w k hk (ne k hk l) 0 (by decide)).trans (g.id k hk l), fun k hk l n => ?_,
    fun k hk l n f hf => (w k hk (ne k hk l) f hf).trans (g.view k hk l n f hf)⟩
  obtain ⟨a, b, c⟩ := g.kept k hk l n
  have ab : Ab u k = Ab t k := m.same _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by have := ne k hk l; omega)
  have pa : Pa u k = Pa t k := m.same _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by have := ne k hk l; omega)
  exact ⟨⟨by rw [show Id u k = Id t k from w k hk (ne k hk l) 0 (by decide)]; exact a.1, fun ⟨b, _, o⟩ => by rw [g1] at o; exact on_zero b o⟩, ab.trans b, pa.trans c⟩

/-- A device appears at a place that is free. -/
theorem Good.create (g : Good perPort limit B V s t) {i parent : UInt64} (h0 : Id t (i.toNat % 32) = 0) (g0 : t 1 = 0) (hs : t 8 < most)
    (site : Site t (i.toNat % 32) parent) (port tries : UInt64) : Good perPort limit B V s (create t i parent port tries) :=
  g.made (create_made ..) h0 g0 hs (create_shape g.rules h0 g0 site port tries) (Nat.mod_lt _ (by decide))

/-! ## Steps that change no word of a device -/

theorem Good.even (g : Good perPort limit B V s t) (m : Mild 0 t u) (h : ∀ j, 128 ≤ j → j < 896 → u j = t j) : Good perPort limit B V s u where
  rules := m.rules (by decide) g.rules
  id k hk l := (m.id hk).trans (g.id k hk l)
  kept k hk l n := by
    obtain ⟨a, b, c⟩ := g.kept k hk l n
    exact ⟨(m.live hk).mpr a, (m.ab hk).trans b, (m.pa hk).trans c⟩
  view k hk l n f hf := (h _ (by omega) (by omega)).trans (g.view k hk l n f hf)

theorem Good.loose (g : Good perPort limit B V s t) (h : ∀ j, ¬ Loose j → u j = t j) : Good perPort limit B V s u :=
  g.even (.loose h) fun j h1 h2 => h j (by unfold Loose; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem Good.put (g : Good perPort limit B V s t) {a v : UInt64} (ha : Loose a.toNat) : Good perPort limit B V s (put t a v) :=
  g.loose fun j hj => put_other (by rintro rfl; exact hj ha)

theorem Good.restart (g : Good perPort limit B V s t) : Good perPort limit B V s (restart t) :=
  g.even (Mild.rfl.restart (by decide)) fun j _ _ => put_other (by show _ ≠ 3; omega)

theorem Good.idle (g : Good perPort limit B V s t) : Good perPort limit B V s (Devices.put t At.busy 0) :=
  g.even (Mild.rfl.idle (by decide)) fun j _ _ => put_other (by show _ ≠ 4; omega)

theorem Good.hold (g : Good perPort limit B V s t) (k : UInt64) {v : UInt64} (hv : v.toNat ≤ 32) : Good perPort limit B V s (hold t k v) :=
  g.even (Mild.rfl.hold (by decide) hv) fun j _ _ => put_other (by
    simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat]; omega)

theorem Good.stay (g : Good perPort limit B V s t) : Good perPort limit B V s (stay t) := g.put (by decide)

theorem Good.soon (g : Good perPort limit B V s t) (x : UInt64) : Good perPort limit B V s (soon t x) := by
  unfold Devices.soon; split
  · exact g.put (by decide)
  · exact g

theorem Good.ite {p : Prop} [Decidable p] {a b : Words} (h : p → Good perPort limit B V s a) (g : ¬ p → Good perPort limit B V s b) :
    Good perPort limit B V s (if p then a else b) := by
  split
  · next c => exact h c
  · next c => exact g c

/-- What came before does not matter when it changed only loose words. -/
theorem Good.after (h : ∀ j, ¬ Loose j → t j = s j) (g : Good perPort limit B V t u) : Good perPort limit B V s u := by
  have m : Mild 0 s t := .loose h
  have w : ∀ k, k < 32 → ∀ f, f < 24 → t (128 + 24 * k + f) = s (128 + 24 * k + f) := fun k hk f hf =>
    h _ (by unfold Loose; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  refine ⟨g.rules, fun k hk l => (g.id k hk ((m.live hk).mpr l)).trans (m.id hk), fun k hk l n => ?_,
    fun k hk l n f hf => (g.view k hk ((m.live hk).mpr l) n f hf).trans (w k hk f hf)⟩
  obtain ⟨a, b, c⟩ := g.kept k hk ((m.live hk).mpr l) n
  exact ⟨a, b.trans (m.ab hk), c.trans (m.pa hk)⟩

/-! ## Searching -/

theorem small {k : Nat} (h : k < 32) : k.toUInt64.toNat = k := by simp [Nat.toUInt64]; omega

theorem small_eq {q : UInt64} : q.toNat.toUInt64 = q := by simp [Nat.toUInt64]

theorem search_cases (p : UInt64 → Bool) :
    ((search p).toNat < 32 ∧ p (search p) = true) ∨ (search p = 32 ∧ ∀ q : UInt64, q.toNat < 32 → p q = false) := by
  unfold search
  cases h : (List.range 32).find? fun i => p i.toUInt64 with
  | none =>
    refine .inr ⟨rfl, fun q hq => ?_⟩
    have := List.find?_eq_none.mp h q.toNat (List.mem_range.mpr hq)
    simpa [small_eq] using this
  | some k =>
    have a := List.find?_some h
    have b := List.mem_range.mp (List.mem_of_find?_eq_some h)
    exact .inl ⟨by simpa [small b] using b, by simpa using a⟩

end OdoDrive.Usb.Devices
