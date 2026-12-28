-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Devices.Theorems.Hear

/-!
# A round takes out what is gone, and touches nothing that is served
-/

namespace OdoDrive.Usb.Devices

variable {perPort limit i : Nat} {s t u : Words} {B V : Nat → Prop}

theorem Good.same (g : Good perPort limit B V s t) (r : Rules perPort limit u) (h : ∀ j, 128 ≤ j → j < 896 → u j = t j)
    (h1 : ∀ b, On (u 1) b → On (t 1) b) : Good perPort limit B V s u := by
  have w : ∀ k, k < 32 → ∀ f, f < 24 → u (128 + 24 * k + f) = t (128 + 24 * k + f) := fun k hk f hf => h _ (by omega) (by omega)
  refine ⟨r, fun k hk l => (w k hk 0 (by decide)).trans (g.id k hk l), fun k hk l n => ?_, fun k hk l n f hf => (w k hk f hf).trans (g.view k hk l n f hf)⟩
  obtain ⟨a, b, c⟩ := g.kept k hk l n
  have ab : Ab u k = Ab t k := h _ (by omega) (by omega)
  have pa : Pa u k = Pa t k := h _ (by omega) (by omega)
  exact ⟨⟨by rw [show Id u k = Id t k from w k hk 0 (by decide)]; exact a.1, fun ⟨b, o, m⟩ => a.2 ⟨b, by rwa [ab] at o, h1 b m⟩⟩, ab.trans b, pa.trans c⟩

/-- Words that say how the table is, all the same. -/
theorem same_table (h : ∀ j, 128 ≤ j → j < 896 → u j = t j) (h12 : u 12 = t 12) (h16 : u 16 = t 16) : Same t u :=
  ⟨fun _ _ => h _ (by omega) (by omega), fun _ _ => h _ (by omega) (by omega), fun _ _ => h _ (by omega) (by omega), h12, h16⟩

/-- On to the next place, when this one is clean. -/
theorem Good.next (g : Good perPort limit B V s t) (hl : t 3 ≠ 0) (hc : Clean t (t 2).toNat) : Good perPort limit B V s (Devices.next t) := by
  have w : ∀ j, Devices.next t j = if j = 30 then _ else if j = 3 then t 3 - 1 else if j = 2 then (t 2 + 1) % 32 else t j := fun _ => Eq.refl _
  have o : ∀ j, j ∉ [2, 3, 30] → Devices.next t j = t j := fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    rw [w, ite_eq_right hj.2.2, ite_eq_right hj.2.1, ite_eq_right hj.1]
  have h2 : Devices.next t 2 = (t 2 + 1) % 32 := w 2
  have h3 : Devices.next t 3 = t 3 - 1 := w 3
  generalize Devices.next t = u at o h2 h3
  have h : ∀ j, 128 ≤ j → j < 896 → u j = t j := fun j a b => o j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have T := same_table h (o 12 (by decide)) (o 16 (by decide))
  have h1 : u 1 = t 1 := o 1 (by decide)
  have r := g.rules
  have few := r.few.2
  have c2 : (u 2).toNat = ((t 2).toNat + 1) % 32 := by
    rw [h2]; simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat]; omega
  have c3 : (u 3).toNat + 1 = (t 3).toNat := by
    have : (t 3).toNat ≠ 0 := fun e => hl (UInt64.toNat_inj.mp e)
    rw [h3, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat]; omega
  have clean : ∀ k, k < 32 → Clean t k → Clean u k := fun k hk c => by
    unfold Clean Gone; rw [T.id k hk, T.ab k hk, T.back, h1]; exact c
  refine g.same ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ h fun b x => by rwa [h1] at x
  · rw [o 11 (by decide), o 12 (by decide), o 14 (by decide)]; exact r.known
  · rw [h1, c2]; exact ⟨r.few.1, Nat.mod_lt _ (by decide)⟩
  · intro a ha b hb; rw [T.id a ha, T.id b hb]; exact r.differ a ha b hb
  · intro a ha; rw [T.id a ha, o 8 (by decide)]; exact r.serial a ha
  · intro k hk f; unfold Firm at f; rw [T.id k hk, T.ab k hk, T.back, h1] at f; exact T.shape hk (r.shape k hk f)
  · intro n hn hr
    refine clean _ (Nat.mod_lt _ (by decide)) ?_
    rw [c2]
    cases n with
    | zero => rwa [show (((t 2).toNat + 1) % 32 + 31 - 0) % 32 = (t 2).toNat by omega]
    | succ n =>
      rw [show (((t 2).toNat + 1) % 32 + 31 - (n + 1)) % 32 = ((t 2).toNat + 31 - n) % 32 by omega]
      exact r.round n (by omega) (by omega)
  · rw [o 6 (by decide)]; intro x; obtain ⟨a, b⟩ := r.cur x; exact ⟨a, by rw [T.id _ (by omega)]; exact b⟩
  · rw [o 4 (by decide), o 5 (by decide)]; intro x; obtain ⟨a, b⟩ := r.work x; exact ⟨a, by rw [T.id _ a]; exact b⟩
  · intro k hk; rw [o _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]; exact r.holds k hk

/-- A round is over, and the marks go. -/
theorem Good.unmark (g : Good perPort limit B V s t) (hl : t 3 = 0) : Good perPort limit B V s (Devices.put t At.gone 0) := by
  have o : ∀ j, j ≠ 1 → Devices.put t At.gone 0 j = t j := fun j hj => put_other hj
  have h1 : Devices.put t At.gone 0 1 = 0 := put_same _ At.gone _
  generalize Devices.put t At.gone 0 = u at o h1
  have h : ∀ j, 128 ≤ j → j < 896 → u j = t j := fun j a b => o j (by omega)
  have T := same_table h (o 12 (by decide)) (o 16 (by decide))
  have r := g.rules
  refine g.same ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ h fun b x => by rw [h1] at x; exact absurd x (on_zero b)
  · rw [o 11 (by decide), o 12 (by decide), o 14 (by decide)]; exact r.known
  · rw [h1, o 2 (by decide)]; exact ⟨by decide, r.few.2⟩
  · intro a ha b hb; rw [T.id a ha, T.id b hb]; exact r.differ a ha b hb
  · intro a ha; rw [T.id a ha, o 8 (by decide)]; exact r.serial a ha
  · intro k hk f
    refine T.shape hk (r.shape k hk ?_)
    unfold Firm at f; rw [T.id k hk, T.back] at f
    refine ⟨f.1, ?_⟩
    have c := r.round (((t 2).toNat + 31 - k) % 32) (Nat.mod_lt _ (by decide)) (by rw [hl]; simp only [UInt64.reduceToNat]; omega)
    have few := r.few.2
    rw [show ((t 2).toNat + 31 - ((t 2).toNat + 31 - k) % 32) % 32 = k by omega] at c
    by_cases d : Gone t k
    · have := c d
      exact this.2 (f.1.resolve_left (fun x => x this.1))
    · exact fun b _ x y => d ⟨b, x, y⟩
  · intro n hn hr ⟨b, _, x⟩; rw [h1] at x; exact absurd x (on_zero b)
  · rw [o 6 (by decide)]; intro x; obtain ⟨a, b⟩ := r.cur x; exact ⟨a, by rw [T.id _ (by omega)]; exact b⟩
  · rw [o 4 (by decide), o 5 (by decide)]; intro x; obtain ⟨a, b⟩ := r.work x; exact ⟨a, by rw [T.id _ a]; exact b⟩
  · intro k hk; rw [o _ (by omega)]; exact r.holds k hk

/-- The turn of a device to be set up. -/
theorem Good.began (g : Good perPort limit B V s t) {q : UInt64} (hq : q.toNat < 32) (h0 : Id t q.toNat ≠ 0) :
    Good perPort limit B V s (Devices.put t At.cur (q % 32 + 1)) := by
  have o : ∀ j, j ≠ 6 → Devices.put t At.cur (q % 32 + 1) j = t j := fun j hj => put_other hj
  have h6 : Devices.put t At.cur (q % 32 + 1) 6 = q % 32 + 1 := put_same _ At.cur _
  generalize Devices.put t At.cur (q % 32 + 1) = u at o h6
  have h : ∀ j, 128 ≤ j → j < 896 → u j = t j := fun j a b => o j (by omega)
  have T := same_table h (o 12 (by decide)) (o 16 (by decide))
  have r := g.rules
  have h1 := o 1 (by decide)
  refine g.same ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ h fun b x => by rwa [h1] at x
  · rw [o 11 (by decide), o 12 (by decide), o 14 (by decide)]; exact r.known
  · rw [h1, o 2 (by decide)]; exact r.few
  · intro a ha b hb; rw [T.id a ha, T.id b hb]; exact r.differ a ha b hb
  · intro a ha; rw [T.id a ha, o 8 (by decide)]; exact r.serial a ha
  · intro k hk f; unfold Firm at f; rw [T.id k hk, T.ab k hk, T.back, h1] at f; exact T.shape hk (r.shape k hk f)
  · intro n hn hr
    rw [o 3 (by decide)] at hr; rw [o 2 (by decide)]
    have := r.round n hn hr
    unfold Clean Gone at this ⊢
    rwa [T.id _ (Nat.mod_lt _ (by decide)), T.ab _ (Nat.mod_lt _ (by decide)), T.back, h1]
  · intro _; rw [h6, place1 hq]; exact ⟨by omega, by rw [Nat.add_sub_cancel, T.id _ hq]; exact h0⟩
  · rw [o 4 (by decide), o 5 (by decide)]; intro x; obtain ⟨a, b⟩ := r.work x; exact ⟨a, by rw [T.id _ a]; exact b⟩
  · intro k hk; rw [o _ (by omega)]; exact r.holds k hk

/-- The last step for a device that is gone. -/
structure Buried (i : Nat) (t u : Words) : Prop where
  /-- The place is free. -/
  id : Id u i = 0
  /-- It waits for its device only if no hub above it is gone. -/
  back : ∀ b, On (u 16) b → (b ≠ i ∧ On (t 16) b) ∨ (b = i ∧ Firm t i)
  /-- It is not the device that is being set up. -/
  cur : u 6 = 0 ∨ (u 6 = t 6 ∧ (t 6).toNat ≠ i + 1)
  /-- All else is the same. -/
  same : ∀ j, j ∉ [6, 16, 128 + 24 * i] → u j = t j

theorem Good.buried (g : Good perPort limit B V s t) (b : Buried i t u) (hi : i < 32) (gone : Gone t i)
    (hw : ¬ (t 4 ≠ 0 ∧ (t 5).toNat = i)) (hs : ¬ Live s i) : Good perPort limit B V s u ∧ Clean u i := by
  have r := g.rules
  have o := b.same
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at o
  have o' : ∀ j, j < 128 → j ≠ 6 → j ≠ 16 → u j = t j := fun j h1 h2 h3 => o j ⟨h2, h3, by omega⟩
  have ab : ∀ k, Ab u k = Ab t k := fun k => o _ ⟨by omega, by omega, by omega⟩
  have pa : ∀ k, Pa u k = Pa t k := fun k => o _ ⟨by omega, by omega, by omega⟩
  have idk : ∀ k, k ≠ i → Id u k = Id t k := fun k h => o _ ⟨by omega, by omega, by omega⟩
  have h1 : u 1 = t 1 := o' 1 (by decide) (by decide) (by decide)
  have h12 : u 12 = t 12 := o' 12 (by decide) (by decide) (by decide)
  have goneu : ∀ k, Gone u k ↔ Gone t k := fun k => by unfold Gone; rw [ab, h1]
  -- A place whose hub is `i` is not firm, so what is said of its shape stays true.
  have carry : ∀ k, k < 32 → Firm t k → Shape t k → Shape u k := fun k hk f sh => by
    unfold Shape
    rw [ab, pa, h12]
    rcases sh with h | ⟨p, hp, a1, a2, a3, a4, a5⟩
    · exact .inl h
    · have ne : p ≠ i := by
        rintro rfl
        obtain ⟨c, x, y⟩ := gone
        exact f.2 c (by rintro rfl; exact a4 x) ((a5 c).mpr (.inl x)) y
      exact .inr ⟨p, hp, a1, by rw [idk p ne]; exact a2, a3, by rw [ab]; exact a4, fun c => by rw [ab]; exact a5 c⟩
  have cleani : Clean u i := fun _ => ⟨b.id, fun x c hc y => by
    rcases b.back i x with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd (.refl _) h
    · rw [ab] at y; rw [h1]; exact h.2 c hc y⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, cleani⟩
  · rw [o' 11 (by decide) (by decide) (by decide), h12, o' 14 (by decide) (by decide) (by decide)]; exact r.known
  · rw [h1, o' 2 (by decide) (by decide) (by decide)]; exact r.few
  · intro a ha c hc x
    have na : a ≠ i := by rintro rfl; exact x b.id
    rw [idk a na] at x ⊢
    by_cases nc : c = i
    · subst nc; rw [b.id]; exact fun e => absurd e x
    · rw [idk c nc]; exact r.differ a ha c hc x
  · intro a ha
    rw [o' 8 (by decide) (by decide) (by decide)]
    by_cases na : a = i
    · subst na; rw [b.id, UInt64.le_iff_toNat_le]; exact Nat.zero_le _
    · rw [idk a na]; exact r.serial a ha
  · intro k hk f
    by_cases nk : k = i
    · subst nk
      have f' : Firm t k := by
        rcases f.1 with x | x
        · exact absurd b.id x
        · rcases b.back k x with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd (.refl _) h
          · exact h
      exact carry k hk f' (r.shape k hk f')
    · have f' : Firm t k := by
        refine ⟨?_, fun c hc x y => f.2 c hc (by rw [ab]; exact x) (by rw [h1]; exact y)⟩
        rcases f.1 with x | x
        · exact .inl (by rwa [idk k nk] at x)
        · rcases b.back k x with ⟨_, h⟩ | ⟨h, _⟩
          · exact .inr h
          · exact absurd h nk
      exact carry k hk f' (r.shape k hk f')
  · intro n hn hr
    rw [o' 3 (by decide) (by decide) (by decide)] at hr; rw [o' 2 (by decide) (by decide) (by decide)]
    have c := r.round n hn hr
    generalize ((t 2).toNat + 31 - n) % 32 = k at c
    by_cases nk : k = i
    · subst nk; exact cleani
    · intro x
      obtain ⟨a1, a2⟩ := c ((goneu k).mp x)
      refine ⟨by rw [idk k nk]; exact a1, fun y => ?_⟩
      rw [ab, h1]
      rcases b.back k y with ⟨_, h⟩ | ⟨h, _⟩
      · exact a2 h
      · exact absurd h nk
  · intro x
    rcases b.cur with y | ⟨y, z⟩
    · exact absurd y x
    · rw [y] at x ⊢
      obtain ⟨a1, a2⟩ := r.cur x
      have : (t 6).toNat ≠ 0 := fun e => x (UInt64.toNat_inj.mp e)
      exact ⟨a1, by rw [idk _ (by omega)]; exact a2⟩
  · rw [o' 4 (by decide) (by decide) (by decide), o' 5 (by decide) (by decide) (by decide)]
    intro x
    obtain ⟨a1, a2⟩ := r.work x
    refine ⟨a1, ?_⟩
    rw [idk _ fun e => hw ⟨by rcases x with x | x | x <;> rw [x] <;> decide, e⟩]; exact a2
  · intro k hk; rw [o _ ⟨by omega, by omega, by omega⟩]; exact r.holds k hk
  · intro k hk l; rw [idk k (by rintro rfl; exact hs l)]; exact g.id k hk l
  · intro k hk l n
    obtain ⟨a, c, d⟩ := g.kept k hk l n
    exact ⟨⟨by rw [idk k (by rintro rfl; exact hs l)]; exact a.1, by rw [goneu]; exact a.2⟩, (ab k).trans c, (pa k).trans d⟩
  · intro k hk l n f hf
    have : k ≠ i := by rintro rfl; exact hs l
    exact (o _ ⟨by omega, by omega, by omega⟩).trans (g.view k hk l n f hf)

/-! ## Looking at one place -/

theorem Good.of_mild (r : Rules perPort limit s) (m : Mild i s t) (hi : i < 32) : Good perPort limit (fun _ => False) (fun _ => True) s t :=
  (Good.rfl r).mild m hi fun _ => trivial

theorem and_id {a b c d : UInt64} : (a ≠ 0 && b &&& c = d) = true ↔ a ≠ 0 ∧ b &&& c = d := by simp

theorem bury_good (r : Rules perPort limit s) {q : UInt64} (hq : q = s 2) (hl : s 3 ≠ 0) (gone : Gone s q.toNat) :
    Good perPort limit (fun _ => False) (fun _ => True) s (bury s q) := by
  have lt : q.toNat < 32 := by rw [hq]; exact r.few.2
  have mq := Nat.mod_eq_of_lt lt
  have g := Good.rfl (B := fun _ => False) (V := fun _ => True) r
  unfold bury
  refine Good.ite (fun _ => Good.of_mild r (Mild.rfl.announce mq _) lt) fun _ => ?_
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · refine Good.stay (Good.of_mild r ((Mild.rfl.tell lt q _ _).give ?_ mq) lt)
    split <;> decide
  refine Good.ite (fun _ => g.put (by decide)) fun idle => ?_
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · refine Good.ite (fun _ => ?_) fun _ => g.put (by decide)
    exact Good.stay (Good.of_mild r ((Mild.rfl.command lt 10 q false).busied lt rfl (.inl rfl)) lt)
  · dsimp only
    generalize hb : (if (decide (of s q Of.id ≠ 0) && has (get s At.failed) q || has (get s At.back) q) &&
      decide (of s q Of.above &&& get s At.gone = one q) then drop (get s At.back) q ||| one q else drop (get s At.back) q) = back
    generalize hu : give (put (if get s At.cur = q % 32 + 1 then put s At.cur 0 else s) At.back back) q Of.id 0 = u
    have eq0 : (place q Of.id).toNat = 128 + 24 * q.toNat := by rw [place_toNat q (by decide), mq]; rfl
    have b : Buried q.toNat s u := by
      subst hu
      have w : ∀ j, give (put (if get s At.cur = q % 32 + 1 then put s At.cur 0 else s) At.back back) q Of.id 0 j =
          if j = 128 + 24 * q.toNat then 0 else if j = 16 then back else (if get s At.cur = q % 32 + 1 then put s At.cur 0 else s) j := fun j => by
        unfold give; rw [← eq0]; rfl
      refine ⟨(w _).trans (ite_eq_left (.refl _)), fun b x => ?_, ?_, fun j hj => ?_⟩
      · rw [w, ite_eq_right (by omega), ite_eq_left (.refl _)] at x
        subst hb
        split at x
        · next c =>
          rw [on_or, on_drop, on_one, mq] at x
          rcases x with x | x
          · exact .inl ⟨x.2, x.1⟩
          · refine .inr ⟨x, ?_, fun c' hc y z => ?_⟩
            · rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, has_iff, has_iff, of_id, mq] at c
              exact c.1.elim (fun h => .inl h.1) .inr
            · rw [Bool.and_eq_true, decide_eq_true_eq, of_above, mq] at c
              have := on_and.mpr ⟨y, z⟩
              rw [show s 1 = get s At.gone from rfl, c.2, on_one, mq] at this
              exact hc this
        · rw [on_drop, mq] at x; exact .inl ⟨x.2, x.1⟩
      · rw [w, ite_eq_right (by omega), ite_eq_right (by decide)]
        split
        · exact .inl rfl
        · next c =>
          refine .inr ⟨rfl, fun e => c (UInt64.toNat_inj.mp ?_)⟩
          rw [place1 lt]; exact e
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        rw [w, ite_eq_right hj.2.2, ite_eq_right hj.2.1]
        split
        · exact put_other hj.1
        · rfl
    obtain ⟨g', c⟩ := g.buried b lt gone (fun h => idle ⟨h.1, UInt64.toNat_inj.mp h.2⟩) (fun l => l.2 gone)
    have e2 : u 2 = s 2 := b.same 2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    have e3 : u 3 = s 3 := b.same 3 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    exact g'.next (by rw [e3]; exact hl) (by rw [e2, ← hq]; exact c)

theorem soon_other {x : UInt64} {j : Nat} (h : j ≠ 31) : soon s x j = s j := by
  unfold soon; split
  · exact put_other h
  · rfl

/-- What is needed to go on from a place. -/
def Passed (t : Words) : Prop := t 3 ≠ 0 ∧ ¬ Gone t (t 2).toNat

theorem Good.pass (g : Good perPort limit B V s t) (p : Passed t) : Good perPort limit B V s (Devices.next t) := g.next p.1 fun h => absurd h p.2

theorem Passed.soon (p : Passed t) (x : UInt64) : Passed (soon t x) := by
  unfold Passed Gone Ab at *
  have o := fun j (h : j ≠ 31) => soon_other (s := t) (x := x) h
  rw [o 3 (by decide), o 2 (by decide), o 1 (by decide), o _ (by omega)]; exact p

theorem nurse_good (r : Rules perPort limit s) {q : UInt64} (hq : q.toNat < 32) (p : Passed s) (h0 : Id s q.toNat ≠ 0) :
    Good perPort limit (fun _ => False) (fun _ => True) s (nurse s q) := by
  have mq := Nat.mod_eq_of_lt hq
  have g := Good.rfl (B := fun _ => False) (V := fun _ => True) r
  unfold nurse
  dsimp only
  refine Good.ite (fun _ => (g.soon _).pass (p.soon _)) fun _ => ?_
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · exact Good.stay (Good.of_mild r (((Mild.rfl.give (by decide) mq).control hq ..).busied hq rfl (.inr h0)) hq)
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · exact Good.stay (Good.of_mild r ((Mild.rfl.fetch hq ..).busied hq rfl (.inr h0)) hq)
  · exact Good.stay (Good.of_mild r (Mild.rfl.give (by decide) mq) hq)

theorem visit_good (r : Rules perPort limit s) {q : UInt64} (hq : q.toNat < 32) (p : Passed s) (here : ¬ Gone s q.toNat) :
    Good perPort limit (fun _ => False) (fun _ => True) s (visit s q) := by
  have mq := Nat.mod_eq_of_lt hq
  have g := Good.rfl (B := fun _ => False) (V := fun _ => True) r
  unfold visit
  dsimp only
  rw [of_id, mq]
  refine Good.ite (fun h0 => ?_) fun h0 => ?_
  · refine Good.ite (fun c => ?_) fun _ => g.pass p
    obtain ⟨c1, c2, c3⟩ := c
    rw [has_iff, mq] at c2
    refine Good.stay (g.create (by rw [mq]; exact h0) c1 c3 ?_ _ _)
    rw [of_parent, mq]
    rcases r.shape _ hq ⟨.inr c2, fun b _ x y => here ⟨b, x, y⟩⟩ with ⟨a, _⟩ | ⟨p, hp, a1, a2, a3, _⟩
    · exact .inl a
    · exact .inr ⟨p, hp, a1, a2, a3⟩
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · refine Good.ite (fun _ => ?_) fun _ => g.pass p
    exact Good.stay (((g.began hq h0).put (by decide)).mild (Mild.rfl.goes mq _ _) hq fun _ => trivial)
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · refine Good.ite (fun _ => g.pass p) fun _ => ?_
    have m := (Mild.rfl (i := q.toNat) (s := s)).soon hq (later (get s At.since) (get s At.limit))
    have p' := p.soon (later (get s At.since) (get s At.limit))
    have g' := g.soon (later (get s At.since) (get s At.limit))
    refine Good.ite (fun _ => (g'.soon _).pass (p'.soon _)) fun _ => ?_
    refine Good.ite (fun _ => ?_) fun _ => g'.pass p'
    exact Good.stay (g'.mild (Mild.rfl.perform rfl hq (by rw [show soon s _ (128 + 24 * q.toNat) = Id s q.toNat from m.id hq]; exact h0)) hq fun _ => trivial)
  refine Good.ite (fun _ => ?_) fun _ => g.pass p
  refine Good.ite (fun _ => Good.of_mild r (Mild.rfl.announce mq _) hq) fun _ => ?_
  refine Good.ite (fun _ => Good.stay (Good.of_mild r (Mild.rfl.listen mq _) hq)) fun _ => ?_
  refine Good.ite (fun _ => Good.stay (Good.of_mild r (Mild.rfl.listen mq _) hq)) fun _ => ?_
  exact Good.ite (fun _ => nurse_good r hq p h0) fun _ => g.pass p

theorem Passed.found (p : Passed t) (x : UInt64) : Passed (put t At.found x) := by
  unfold Passed Gone Ab at *
  have o := fun j (h : j ≠ 41) => put_other (s := t) (a := At.found) (v := x) h
  rw [o 3 (by decide), o 2 (by decide), o 1 (by decide), o _ (by omega)]; exact p

theorem welcome_good (r : Rules perPort limit s) {q : UInt64} (hq : q.toNat < 32) (p : Passed s) (g0 : s 1 = 0) :
    Good perPort limit (fun _ => False) (fun _ => True) s (welcome s q) := by
  have g := Good.rfl (B := fun _ => False) (V := fun _ => True) r
  unfold welcome
  dsimp only
  generalize find s q 0 0 = known
  have g1 : Good perPort limit (fun _ => False) (fun _ => True) s (put s At.found known) := g.put (by decide)
  have p1 := p.found known
  refine Good.ite (fun _ => (g1.put (by decide)).stay) fun room => ?_
  have U := unused_cases (put s At.found known) q
  generalize unused (put s At.found known) q = i at U
  have g2 := g1.put (a := At.found) (v := i) (by decide)
  have p2 := p1.found i
  have h1 : put (put s At.found known) At.found i 1 = 0 := g0
  have h1' : put s At.found known 1 = 0 := g0
  refine Good.ite (fun lt => ?_) fun _ => ?_
  · have hi : i.toNat < 32 := by simpa using UInt64.lt_iff_toNat_lt.mp lt
    rcases U with ⟨_, _, u3⟩ | ⟨u, _⟩
    · refine Good.stay ((g2.put (by decide)).create ?_ ?_ ?_ (.inl rfl) _ _)
      · rw [Nat.mod_eq_of_lt hi]
        exact ((put_other (by show _ ≠ 15; omega)).trans (put_other (by show _ ≠ 41; omega))).trans u3
      · exact h1
      · rw [UInt64.lt_iff_toNat_lt]; have := fun x => room (.inr x)
        rw [UInt64.le_iff_toNat_le] at this; exact Nat.lt_of_not_le this
    · subst u; simp at hi
  · refine .after (fun j hj => ?_) (visit_good g2.rules hq p2 fun ⟨b, _, x⟩ => by rw [h1] at x; exact on_zero b x)
    have : j ≠ 41 := by rintro rfl; exact hj (by decide)
    exact (put_other this).trans (put_other this)

theorem tend_good (r : Rules perPort limit s) (hl : s 3 ≠ 0) :
    Good perPort limit (fun _ => False) (fun _ => True) s (tend s (get s At.cursor)) := by
  have lt : (s 2).toNat < 32 := r.few.2
  have d := dying_iff (s := s) (s 2)
  rw [Nat.mod_eq_of_lt lt] at d
  unfold tend
  refine Good.ite (fun h => bury_good r rfl hl (d.mp h)) fun h => ?_
  have h := fun x => h (d.mpr x)
  exact Good.ite (fun c => welcome_good r lt ⟨hl, h⟩ c.1.1) fun _ => visit_good r lt ⟨hl, h⟩ h

/-! ## Time -/

/-- The device that is being set up is there, and its place is found through its word. -/
theorem Rules.setting (r : Rules perPort limit s) (h : s 6 ≠ 0) (d : dying s (s 6 - 1) = false) :
    (s 6 - 1).toNat < 32 ∧ Live s (s 6 - 1).toNat := by
  obtain ⟨a, b⟩ := r.cur h
  have n : (s 6).toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  have e := less_one (q := s 6) (p := (s 6).toNat - 1) (by omega)
  rw [e]
  rw [not_dying, e, Nat.mod_eq_of_lt (by omega)] at d
  exact ⟨by omega, b, d⟩

/-- Time costs at most the device that is being set up, and what is plugged into it. -/
theorem time_good (r : Rules perPort limit s) (now : UInt64) :
    Good perPort limit (fun k => s 6 ≠ 0 ∧ dying s (s 6 - 1) = false ∧ Under s (s 6 - 1).toNat k) (fun _ => True) s (time s now) := by
  unfold time
  dsimp only
  generalize (if now < get s At.now then get s At.now else now) = now
  generalize hs1 : put s At.now now = s1
  have l1 : ∀ j, ¬ Loose j → s1 j = s j := fun j hj => by subst hs1; exact put_other (by rintro rfl; exact hj (by decide))
  have m1 : Mild 0 s s1 := .loose l1
  have g1 := (Good.rfl (B := fun k => s 6 ≠ 0 ∧ dying s (s 6 - 1) = false ∧ Under s (s 6 - 1).toNat k) (V := fun _ => True) r).loose l1
  have c6 : get s1 At.cur = s 6 := l1 6 (by decide)
  rw [c6]
  refine Good.ite (fun c => ?_) fun _ => ?_
  · have d : dying s (s 6 - 1) = false := by
      have := c.2.1
      rw [not_dying] at this ⊢; rwa [m1.gone (Nat.mod_lt _ (by decide))] at this
    obtain ⟨a, _⟩ := r.setting c.1 d
    refine Good.stay (g1.mark (fail_marked g1.rules _) fun k hk _ _ o => ⟨c.1, d, ?_⟩)
    rwa [Nat.mod_eq_of_lt a, m1.ab hk] at o
  have weak : ∀ {t}, Good perPort limit (fun _ => False) (fun _ => True) s t →
      Good perPort limit (fun k => s 6 ≠ 0 ∧ dying s (s 6 - 1) = false ∧ Under s (s 6 - 1).toNat k) (fun _ => True) s t :=
    fun g => ⟨g.rules, g.id, fun k hk l _ => g.kept k hk l id, g.view⟩
  refine weak ?_
  have g1 := (Good.rfl (B := fun _ => False) (V := fun _ => True) r).loose l1
  have g2 : Good perPort limit (fun _ => False) (fun _ => True) s (if get s1 At.wake ≤ now then restart (put s1 At.wake never) else s1) :=
    Good.ite (fun _ => (g1.put (by decide)).restart) fun _ => g1
  generalize (if get s1 At.wake ≤ now then restart (put s1 At.wake never) else s1) = s2 at g2
  refine Good.ite (fun hl => ?_) fun hl => ?_
  · have t := tend_good g2.rules hl
    refine ⟨t.rules, fun k hk l => ?_, fun k hk l n => ?_, fun _ _ _ n => absurd trivial n⟩
    · exact (t.id k hk (g2.kept k hk l not_false).1).trans (g2.id k hk l)
    · obtain ⟨a, b, c⟩ := g2.kept k hk l n
      obtain ⟨a', b', c'⟩ := t.kept k hk a n
      exact ⟨a', b'.trans b, c'.trans c⟩
  refine Good.ite (fun _ => ?_) fun _ => g2.put (by decide)
  exact (((g2.unmark (Classical.not_not.mp hl)).put (by decide)).restart).stay

/-! ## Ports and the controller -/

theorem port_good (r : Rules perPort limit s) (p status : UInt64) :
    Good perPort limit (fun k => k / (s 12).toNat = p.toNat) (fun _ => False) s (port s p status) := by
  have g := Good.rfl (B := fun k => k / (s 12).toNat = p.toNat) (V := fun _ => False) r
  unfold port
  refine Good.ite (fun _ => g) fun _ => ?_
  dsimp only
  have a : Loose (96 + p % 32 : UInt64).toNat := by
    unfold Loose; simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat, List.mem_cons, List.not_mem_nil, or_false]; omega
  have g1 := (g.put (v := status) a).restart
  have e : ∀ j, 128 ≤ j ∨ j = 1 ∨ j = 12 ∨ j = 16 → restart (put s (96 + p % 32) status) j = s j := fun j hj => by
    refine (put_other (by show _ ≠ 3; omega)).trans (put_other ?_)
    simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat]; omega
  generalize restart (put s (96 + p % 32) status) = s1 at g1 e
  have F := find_cases s1 p 0 0
  generalize find s1 p 0 0 = c at F
  have g2 := g1.put (a := At.found) (v := c) (by decide)
  refine Good.ite (fun lt => ?_) fun _ => g2.put (by decide)
  refine Good.ite (fun _ => ?_) fun _ => g2
  have hc : c.toNat < 32 := by simpa using UInt64.lt_iff_toNat_lt.mp lt
  rcases F with ⟨_, f2, _⟩ | f
  · refine Good.put (g2.mark (lose_marked g2.rules c) fun k hk l _ o => ?_) (by decide)
    rw [Nat.mod_eq_of_lt hc, show Ab (put s1 At.found c) k = Ab s k from (put_other (by show _ ≠ 41; omega)).trans (e _ (.inl (by omega)))] at o
    rw [← (r.up hk l o).2.2.2.2, ← f2, UInt64.toNat_div, show get s1 At.perPort = s 12 from e 12 (by decide)]
  · subst f; simp at hc

theorem controller_rules (r : Rules perPort limit s) (phase work : UInt64) : Rules perPort limit (controller s phase work) := by
  have g := Good.rfl (B := fun _ => False) (V := fun _ => False) r
  unfold controller
  dsimp only
  generalize (if phase ≠ 5 then (0 : UInt64) else if work = 0 then 2 else 1) = up
  have g1 := g.put (a := At.up) (v := up) (by decide)
  generalize put s At.up up = s1 at g1
  split
  · refine Marks.rules ⟨fun j hj => ?_, fun b h => ?_, by show (0xffffffff : UInt64).toNat < 2 ^ 32; decide, put_same _ _ _⟩ g1.rules
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      exact (put_other hj.2.1).trans ((put_other hj.2.2.2).trans ((put_other hj.2.2.1).trans (put_other hj.1)))
    · have := g1.rules.on_gone h
      show On 0xffffffff b
      have : ∀ b, b < 32 → On 0xffffffff b := by unfold On; decide
      exact this b ‹_›
  · split
    · exact g1.restart.rules
    · exact g1.rules

end OdoDrive.Usb.Devices
