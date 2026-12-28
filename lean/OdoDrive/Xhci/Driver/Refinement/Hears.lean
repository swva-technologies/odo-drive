-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Refinement.Asks

/-!
# The xHCI driver's core: events, ports and time
-/

namespace OdoDrive.Core.Xhci

open OdoDrive.Xhci (Config State Lane Shape Answer Work configOf stateOf laneOf closed tickets)

variable {w : Nat → UInt64} {q : Work} {m : M} {s : State} {e : Nat} {l : List Action} {n : Tidings}

/-! ## Transfers -/

theorem over_is (h : Is w q m s e l {}) {kind ticket moved : UInt64} {x : List (News Work)}
    (hx : tiding q kind.toNat ticket.toNat moved.toNat = x) : Is w q (over m kind ticket moved) s e l { a := x } := h.tell57 hx

theorem Is.free (h : Is w q m s e l n) (E : Nat) :
    Is w q (if E = 0 then Xhci.work m 0 else m) { s with work := if E = 0 then 0 else s.work } e l n := by
  split
  · exact h.work (lit 0)
  · exact h

theorem pick_toNat {p : Prop} [Decidable p] {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) :
    (if p then a else b).toNat = if p then A else B := by split <;> assumption

theorem transferred_ends (h : Is w q m s 800 [] {}) (k : Known w) {x y entry code left : UInt64} {N E T C L : Nat}
    (hx : x.toNat = N) (hy : y.toNat = E) (he : entry.toNat = T) (hc : code.toNat = C) (hl : left.toNat = L) (hS : N ≤ (configOf w).slots) (hE : E < 3)
    {most : Nat} (hm : 803 ≤ most) :
    Ends w q most (transferred m x y entry code left) (OdoDrive.Xhci.transferred (configOf w) s N E T C L) := by
  have hN : N ≤ 32 := Nat.le_trans hS k.slots
  have K : (4 * x + y).toNat = 4 * N + E := by rw [UInt64.toNat_add, four_toNat hx hN, hy]; omega
  have hk : 4 * N + E < 132 := by omega
  have t := h.l_ticket K hk
  have len := h.l_length K hk
  have o : (if E = 0 then (0 : UInt64) else 256 + 256 * y).toNat = OdoDrive.Xhci.shareStart E := by
    unfold OdoDrive.Xhci.shareStart
    refine pick_toNat rfl ?_
    rw [UInt64.toNat_add, UInt64.toNat_mul, hy]; simp only [UInt64.reduceToNat]; omega
  have o' : OdoDrive.Xhci.shareStart E < 1024 := by unfold OdoDrive.Xhci.shareStart; split <;> omega
  unfold transferred OdoDrive.Xhci.transferred
  to_nat [h.l_mode K hk, len, hy, he, hc, hl, pick_toNat (p := E = 0) (lit 1) (lit 0)]
  by_cases m2 : (s.lanes (4 * N + E)).mode = 2
  · simp only [ite_eq_left m2]
    by_cases c1 : ¬ (s.lanes (4 * N + E)).length = 0 ∧ T = if E = 0 then 1 else 0
    · simp only [ite_eq_left c1]
      have g : Is w q (if (C = 1 ∨ C = 13) ∧ L ≤ (s.lanes (4 * N + E)).length then
          over m 6 (of m (4 * x + y) 2 (by decide)) (of m (4 * x + y) 3 (by decide) - left)
          else over m 5 (of m (4 * x + y) 2 (by decide)) 0) s 800 []
          { a := closed (s.lanes (4 * N + E)).ticket
              (if (C = 1 ∨ C = 13) ∧ L ≤ (s.lanes (4 * N + E)).length then some ((s.lanes (4 * N + E)).length - L) else none) } := by
        by_cases c : (C = 1 ∨ C = 13) ∧ L ≤ (s.lanes (4 * N + E)).length
        · simp only [ite_eq_left c]
          refine over_is h ?_
          rw [t, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [len, hl]; exact c.2)), len, hl]; rfl
        · simp only [ite_eq_right c]
          exact over_is h (by rw [t]; rfl)
      revert g
      generalize (if (C = 1 ∨ C = 13) ∧ L ≤ (s.lanes (4 * N + E)).length then
          over m 6 (of m (4 * x + y) 2 (by decide)) (of m (4 * x + y) 3 (by decide) - left)
          else over m 5 (of m (4 * x + y) 2 (by decide)) 0) = m1
      intro g
      have sh1 : (if ¬ E = 0 ∧ big m1 (of m (4 * x + y) 3 (by decide)) = true then m1.words 21 + 65536 * x
          else m1.words 21 + 1024 * x + (if E = 0 then 0 else 256 + 256 * y)).toNat =
          ((configOf w).place N E (s.lanes (4 * N + E)).length).start := by
        unfold OdoDrive.Xhci.Config.place
        by_cases b : (configOf w).Big E (s.lanes (4 * N + E)).length
        · rw [ite_eq_left ⟨b.2.1, (big_iff g len b.2.1).mpr b⟩, ite_eq_left b]; exact window_toNat g k hx hS b.large
        · rw [ite_eq_right (fun x => b ((big_iff g len x.1).mp x.2)), ite_eq_right b]; exact share_toNat g k hx hN o o'
      have r := g.refresh (hp := by decide) (t := ⟨_, (s.lanes (4 * N + E)).length⟩) (lit 800) sh1 len
      by_cases c2 : (C = 1 ∨ C = 13) ∧ E = 0
      · simp only [ite_eq_left c2]
        exact ((r.work (lit 6)).mode K hk (lit 3)).finish (lit 803) (by rw [all_a]; rfl) hm
      · simp only [ite_eq_right c2]
        exact ((r.free E).mode K hk (pick_toNat (lit 1) (lit 4))).finish (lit 803) (by rw [all_a]; rfl) hm
    · simp only [ite_eq_right c1]
      have f := h.free E
      have tt := f.l_ticket K hk
      have f2 : ∀ {j c v : UInt64} {X : Nat} {z : List (News Work)}, j.toNat = X →
          tiding q c.toNat (s.lanes (4 * N + E)).ticket v.toNat = z →
          Is w q (mode (over (if E = 0 then work m 0 else m) c (of m (4 * x + y) 2 (by decide)) v) (4 * x + y) j)
            (({ s with work := if E = 0 then 0 else s.work } : State).set (4 * N + E) { s.lanes (4 * N + E) with mode := X }) 800 []
            { a := z } := fun hj hz => (over_is f (by rw [t]; exact hz)).mode K hk hj
      by_cases c2 : (s.lanes (4 * N + E)).length = 0 ∧ T = 2
      · simp only [ite_eq_left c2]
        by_cases c3 : C = 1
        · simp only [ite_eq_left c3]; exact (f2 (lit 1) rfl).quiet rfl (by omega)
        · simp only [ite_eq_right c3]; exact (f2 (lit 4) rfl).quiet rfl (by omega)
      · simp only [ite_eq_right c2]; exact (f2 (lit 5) rfl).quiet rfl (by omega)
  · simp only [ite_eq_right m2]
    by_cases c : (s.lanes (4 * N + E)).mode = 3 ∧ T = 2
    · simp only [ite_eq_left c]
      exact ((h.free E).mode K hk (pick_toNat (lit 1) (lit 4))).quiet rfl (by omega)
    · simp only [ite_eq_right c]; exact h.quiet rfl (by omega)

/-! ## Commands -/

theorem opens_is (h : Is w q m s e l n) {key door : UInt64} {K D : Nat} (hK : key.toNat = K) (hk : K < 132) (hD : door.toNat = D)
    (hd : D < 256) : Is w q (opens m key door) (s.opens K D) e l n := by
  unfold opens OdoDrive.Xhci.State.opens
  to_nat [hD]
  split
  · exact h
  · have g := (h.mode hK hk (lit 1)).l_set_door hK hk hD hd
    simp only [set_set, set_same] at g
    exact g

theorem opens_ticket (s : State) (K D : Nat) : (s.opens K D).ticket = s.ticket := by
  unfold OdoDrive.Xhci.State.opens; split <;> rfl

theorem completed_ends (h : Is w q m s 800 [] {}) (k : Known w) {code x : UInt64} {C N : Nat} (hc : code.toNat = C) (hx : x.toNat = N)
    {most : Nat} (hm : 817 ≤ most) :
    Ends w q most (completed m code x) (OdoDrive.Xhci.completed (configOf w) s C N) := by
  have sl := k.slots
  have bs := h.bounded.slot
  have b1 := h.bounded.first
  have b2 := h.bounded.second
  have mine : (4 * m.words 31).toNat = 4 * s.slot + 0 := four_toNat h.g_slot bs
  have at_ : ∀ {i : UInt64} {I : Nat}, i.toNat = I → I < 4 → (4 * m.words 31 + i).toNat = 4 * s.slot + I := fun hi hI => by
    rw [UInt64.toNat_add, mine, hi]; omega
  have o : ∀ {c v : UInt64} {y : List (News Work)}, tiding q c.toNat s.ticket v.toNat = y →
      Is w q (over (work m 0) c (m.words 32) v) { s with work := 0 } 800 [] { a := y } := fun hy =>
    over_is (h.work (lit 0)) (by rw [h.g_ticket]; exact hy)
  unfold completed OdoDrive.Xhci.completed
  to_nat [h.g_kind, hc, hx, h.c_slots]
  by_cases k9 : s.kind = 9
  · simp only [ite_eq_left k9]
    by_cases c1 : C = 1
    rotate_left
    · simp only [ite_eq_left c1]; exact (o rfl).quiet rfl (by omega)
    simp only [ite_eq_right (not_not_intro c1)]
    by_cases hN : N ≤ (configOf w).slots
    rotate_left
    · rw [ite_eq_right (fun c => hN c.2.1), ite_eq_right (fun c => hN c.2.1)]; exact fail_ends h (by omega)
    have hN' : N ≤ 32 := by omega
    rw [mode_iff0 h hx hN', mode_iff h hx hN' (I := 1) rfl (by decide), mode_iff h hx hN' (I := 2) rfl (by decide),
      mode_iff h hx hN' (I := 3) rfl (by decide)]
    by_cases c : 1 ≤ N ∧ N ≤ (configOf w).slots ∧ (s.lanes (4 * N + 0)).mode = 0 ∧ (s.lanes (4 * N + 1)).mode = 0 ∧
        (s.lanes (4 * N + 2)).mode = 0 ∧ (s.lanes (4 * N + 3)).mode = 0
    · rw [ite_eq_left c, ite_eq_left c]
      have K : (4 * x + 3).toNat = 4 * N + 3 := by
        rw [UInt64.toNat_add, four_toNat hx hN']; simp only [UInt64.reduceToNat]; omega
      exact (over_is (((h.work (lit 0)).given hx).mode K (by omega) (lit 1)) (by rw [h.g_ticket])).quiet rfl (by omega)
    · rw [ite_eq_right c, ite_eq_right c]; exact fail_ends h (by omega)
  simp only [ite_eq_right k9]
  by_cases k10 : s.kind = 10
  · simp only [ite_eq_left k10]
    by_cases c1 : C = 1
    rotate_left
    · simp only [ite_eq_left c1]; exact fail_ends h (by omega)
    simp only [ite_eq_right (not_not_intro c1)]
    have step : ∀ {m : M} {n : Tidings} (_ : Is w q m s 800 [] n), True := fun _ => trivial
    have g0 : Is w q (freed m 57 (4 * m.words 31) (by decide)) s 800 [] { a := OdoDrive.Xhci.freed (s.lanes (4 * s.slot + 0)) } := by
      rcases freed_tiding h (p := 57) (hp := by decide) mine (by omega) with ⟨e1, e2⟩ | ⟨c, t, e1, e2⟩
      · rw [e1, e2]; exact h
      · rw [e1]; exact h.tell57 e2
    generalize freed m 57 (4 * m.words 31) (by decide) = m0 at g0 ⊢
    have g1 : Is w q (freed m0 60 (4 * m.words 31 + 1) (by decide)) s 800 [] { a := OdoDrive.Xhci.freed (s.lanes (4 * s.slot + 0)), b := OdoDrive.Xhci.freed (s.lanes (4 * s.slot + 1)) } := by
      rcases freed_tiding g0 (p := 60) (hp := by decide) (at_ (i := 1) (I := 1) rfl (by decide)) (by omega) with ⟨e1, e2⟩ | ⟨c, t, e1, e2⟩
      · rw [e1, e2]; exact g0
      · rw [e1]; exact g0.tell60 e2
    generalize freed m0 60 (4 * m.words 31 + 1) (by decide) = m1 at g1 ⊢
    have g2 : Is w q (freed m1 63 (4 * m.words 31 + 2) (by decide)) s 800 [] { a := OdoDrive.Xhci.freed (s.lanes (4 * s.slot + 0)), b := OdoDrive.Xhci.freed (s.lanes (4 * s.slot + 1)), d := OdoDrive.Xhci.freed (s.lanes (4 * s.slot + 2)) } := by
      rcases freed_tiding g1 (p := 63) (hp := by decide) (at_ (i := 2) (I := 2) rfl (by decide)) (by omega) with ⟨e1, e2⟩ | ⟨c, t, e1, e2⟩
      · rw [e1, e2]; exact g1
      · rw [e1]; exact g1.tell63 e2
    generalize freed m1 63 (4 * m.words 31 + 2) (by decide) = m2 at g2 ⊢
    have g3 := g2.tell66 (k := 6) (t := m.words 32) (v := 0) (x := closed s.ticket (some 0)) (by rw [h.g_ticket]; rfl)
    have g4 := ((((g3.work (lit 0)).mode mine (by omega) (lit 0)).mode (at_ (i := 1) (I := 1) rfl (by decide)) (by omega) (lit 0)).mode
      (at_ (i := 2) (I := 2) rfl (by decide)) (by omega) (lit 0)).mode (at_ (i := 3) (I := 3) rfl (by decide)) (by omega) (lit 0)
    refine g4.quiet ?_ (by omega)
    simp only [set_other _ _ (show 4 * s.slot + 1 ≠ 4 * s.slot + 0 by omega), set_other _ _ (show 4 * s.slot + 2 ≠ 4 * s.slot + 0 by omega),
      set_other _ _ (show 4 * s.slot + 3 ≠ 4 * s.slot + 0 by omega), set_other _ _ (show 4 * s.slot + 2 ≠ 4 * s.slot + 1 by omega),
      set_other _ _ (show 4 * s.slot + 3 ≠ 4 * s.slot + 1 by omega), set_other _ _ (show 4 * s.slot + 3 ≠ 4 * s.slot + 2 by omega),
      Tidings.all, List.append_assoc]
    rfl
  simp only [ite_eq_right k10]
  by_cases k15 : s.kind = 15
  · simp only [ite_eq_left k15]
    by_cases c1 : C = 1 ∨ C = 12 ∨ C = 19
    rotate_left
    · simp only [ite_eq_right c1]; exact fail_ends h (by omega)
    simp only [ite_eq_left c1]
    have un : ∀ {a b : Nat}, (a = b ∨ 3 ≤ a ∧ 3 ≤ b) →
        OdoDrive.Xhci.closing (configOf w) { s with cleared := a } = OdoDrive.Xhci.closing (configOf w) { s with cleared := b } := by
      rintro a b (rfl | ⟨h1, h2⟩)
      · rfl
      have : ∀ {a}, 3 ≤ a → ({ s with cleared := a } : State).unstopped = 3 := fun ha => by
        unfold State.unstopped; simp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      unfold OdoDrive.Xhci.closing
      dsimp only
      rw [this h1, this h2]
    obtain ⟨F, hF, eF⟩ : ∃ F, (if m.words 33 < 3 then m.words 33 + 1 else 3).toNat = F ∧ (F = s.cleared + 1 ∨ 3 ≤ F ∧ 3 ≤ s.cleared + 1) := by
      refine ⟨_, rfl, ?_⟩
      have g := h.g_cleared
      split
      · next c => rw [UInt64.lt_iff_toNat_lt] at c; left; rw [UInt64.toNat_add, g]; simp only [UInt64.reduceToNat] at c ⊢; omega
      · next c => rw [UInt64.lt_iff_toNat_lt] at c; right; simp only [UInt64.reduceToNat] at c ⊢; omega
    rw [← un eF]
    have r := closing_ends h k hF hm
    exact r
  simp only [ite_eq_right k15]
  by_cases c1 : C = 1
  rotate_left
  · simp only [ite_eq_left c1]
    by_cases k11 : s.kind = 11
    · simp only [ite_eq_left k11]; exact ((o rfl).mode mine (by omega) (lit 4)).quiet rfl (by omega)
    · simp only [ite_eq_right k11]; exact (o rfl).quiet rfl (by omega)
  simp only [ite_eq_right (not_not_intro c1)]
  by_cases k11 : s.kind = 11
  · simp only [ite_eq_left k11]
    exact (opens_is (o rfl) mine (by omega) (lit 1) (by decide)).quiet (by rw [opens_ticket]; rfl) (by omega)
  simp only [ite_eq_right k11]
  by_cases k12 : s.kind = 12
  · simp only [ite_eq_left k12]
    exact (opens_is (opens_is (o rfl) (at_ (i := 1) (I := 1) rfl (by decide)) (by omega) h.g_one (by omega))
      (at_ (i := 2) (I := 2) rfl (by decide)) (by omega) h.g_two (by omega)).quiet (by rw [opens_ticket, opens_ticket]; rfl) (by omega)
  · simp only [ite_eq_right k12]
    exact (o rfl).quiet rfl (by omega)

theorem restarts_ends (h : Is w q m s 800 [] {}) (k : Known w) {most : Nat} (hm : 813 ≤ most) :
    Ends w q most (restarts m) ({ s with work := 0, cycle := 1 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := 4 },
        [.store ((configOf w).base + 2048) [0, 0, 0, 0] 3, .write OdoDrive.Xhci.commandLow (OdoDrive.Xhci.low ((configOf w).base + 2048) + 1),
          .write OdoDrive.Xhci.commandHigh (OdoDrive.Xhci.high ((configOf w).base + 2048))], []) := by
  have b1 := h.address k (lit 2048) (by decide)
  have lo := low_add k.aligned (d := 1) (by decide) 2048 (by decide)
  have o1 : (low (base m + 2048) + 1).toNat = OdoDrive.Xhci.low ((configOf w).base + 2048) + 1 := by
    rw [UInt64.toNat_add, low_toNat, b1]; simp only [UInt64.reduceToNat]; omega
  have h1 := (h.work (lit 0)).cycle (lit 1) (by decide)
  have h2 := h1.mode (four_toNat h1.g_slot h.bounded.slot) (by have := h.bounded.slot; simp only; omega) (lit 4)
  exact (((h2.store (lit 800) b1 (lit 0) (lit 0) (lit 0) (lit 0) (by decide)).write (lit 807)
    (lit 0x10018) o1 (by decide) lo).write (lit 810) (lit 0x1001c) ((high_toNat _).trans (congrArg _ b1)) (by decide)
    (high_lt (base_lt k (by decide)))).finish (lit 813) rfl hm

/-! ## Events -/

/-- Whether an event about a transfer names an entry of a ring. `place` is how far it is from the first ring's page. -/
theorem names_entry {b : Bool} {C place S : Nat} :
    (b = true ∨ C = 14 ∨ C = 15 ∨ C = 26 ∨ C = 27 ∨ C = 28 ∨ S < place / 4096 + 1 ∨ place % 4096 < 3072 ∨
        192 ≤ place % 4096 - 3072 ∨ ¬ (place % 4096 - 3072) % 16 = 0) ↔
      ¬ (¬ b = true ∧ C ∉ [14, 15, 26, 27, 28] ∧ place / 4096 + 1 ≤ S ∧ 3072 ≤ place % 4096 ∧ place % 4096 - 3072 < 192 ∧
        (place % 4096 - 3072) % 16 = 0) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  cases b <;> simp <;> omega

theorem event_ends (h : Is w q m s 800 [] {}) (k : Known w) {entry d c : UInt64} {A B : Nat} (hT : entry.toNat = wide A B)
    {most : Nat} (hm : 817 ≤ most) :
    Ends w q most (event m entry d c) (OdoDrive.Xhci.event (configOf w) s A B d.toNat c.toNat) := by
  have sl := k.slots
  have bs := k.base
  have ty : (c / 1024 % 64).toNat = OdoDrive.Xhci.kind c.toNat := by
    rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have cd : (d / 16777216 % 256).toNat = bits d.toNat 24 8 := by rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have sd : (c / 16777216 % 256).toNat = bits c.toNat 24 8 := by rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have lf : (d % 16777216).toNat = bits d.toNat 0 24 := by
    rw [UInt64.toNat_mod]; unfold bits; simp only [UInt64.reduceToNat]; omega
  have b1 : (base m + 2048).toNat = (configOf w).base + 2048 := h.address k (lit 2048) (by decide)
  have b2 := h.address k (lit 4096) (by decide)
  unfold event OdoDrive.Xhci.event
  to_nat [ty]
  by_cases t32 : OdoDrive.Xhci.kind c.toNat = 32
  · simp only [ite_eq_left t32]
    by_cases before : wide A B < (configOf w).base + 4096
    · rw [ite_eq_left (by rw [hT, b2]; simp only [UInt64.reduceToNat]; simp [before]), ite_eq_right (fun c => by omega)]
      exact h.quiet rfl (by omega)
    have pl : (entry - (base m + 4096)).toNat = wide A B - ((configOf w).base + 4096) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hT, b2]; simp only [UInt64.reduceToNat]; omega)), hT, b2]; rfl
    have lt := entry.toNat_lt
    rw [hT] at lt
    obtain ⟨P, hP⟩ : ∃ P, P = wide A B - ((configOf w).base + 4096) := ⟨_, rfl⟩
    obtain ⟨pw, hp⟩ : ∃ pw, pw = entry - (base m + 4096) := ⟨_, rfl⟩
    rw [← hP, ← hp] at pl
    simp only [← hP, ← hp]
    have sn : (pw / 4096 + 1).toNat = P / 4096 + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_div, pl]; simp only [UInt64.reduceToNat]; omega
    have pm : (pw % 4096).toNat = P % 4096 := by rw [UInt64.toNat_mod, pl]; rfl
    by_cases short : P % 4096 < 3072
    · rw [ite_eq_left (by rw [pm]; simp [short]), ite_eq_right (fun c => by omega)]
      exact h.quiet rfl (by omega)
    have ins : (pw % 4096 - 3072).toNat = P % 4096 - 3072 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [pm]; simp only [UInt64.reduceToNat]; omega)), pm]; rfl
    have im : ((pw % 4096 - 3072) % 16).toNat = (P % 4096 - 3072) % 16 := by rw [UInt64.toNat_mod, ins]; rfl
    rw [sn, pm, ins, im, cd, hT, b2, h.c_slots, set_eq (v := c) (p := 4) 2 rfl]
    have ab : (wide A B < (configOf w).base + UInt64.toNat 4096) = False := eq_false before
    have bf : ((configOf w).base + 4096 ≤ wide A B) = True := eq_true (by omega)
    simp only [ab, bf, false_or, true_and, names_entry]
    by_cases g : ¬ bit c.toNat 2 = true ∧ bits d.toNat 24 8 ∉ [14, 15, 26, 27, 28] ∧ P / 4096 + 1 ≤ (configOf w).slots ∧
        3072 ≤ P % 4096 ∧ P % 4096 - 3072 < 192 ∧ (P % 4096 - 3072) % 16 = 0
    · rw [ite_eq_right (not_not_intro g), ite_eq_left g]
      exact transferred_ends h k sn (by rw [UInt64.toNat_div, ins]; rfl) (by rw [UInt64.toNat_div, UInt64.toNat_mod, ins]; rfl) cd lf
        (by omega) (by omega) (by omega)
    · rw [ite_eq_left g, ite_eq_right g]; exact h.quiet rfl (by omega)
  simp only [ite_eq_right t32]
  by_cases t33 : OdoDrive.Xhci.kind c.toNat = 33
  · simp only [ite_eq_left t33, h.g_work, hT, b1, cd]
    by_cases w1 : s.work = 1
    · simp only [ite_eq_left w1]
      by_cases e0 : wide A B = (configOf w).base + 2048
      · rw [ite_eq_left e0, ite_eq_left e0]
        by_cases c25 : bits d.toNat 24 8 = 24
        · simp only [ite_eq_left c25]; exact fail_ends h (by omega)
        · simp only [ite_eq_right c25]; exact completed_ends h k cd sd (by omega)
      · rw [ite_eq_right e0, ite_eq_right e0]; exact h.quiet rfl (by omega)
    · simp only [ite_eq_right w1]
      by_cases w3 : s.work = 3 ∧ bits d.toNat 24 8 = 24
      · simp only [ite_eq_left w3]; exact restarts_ends h k (by omega)
      · simp only [ite_eq_right w3]; exact h.quiet rfl (by omega)
  simp only [ite_eq_right t33]
  by_cases t34 : OdoDrive.Xhci.kind c.toNat = 34
  · simp only [ite_eq_left t34]; exact (h.look h.c_ports).quiet rfl (by omega)
  simp only [ite_eq_right t34]
  by_cases t37 : OdoDrive.Xhci.kind c.toNat = 37
  · simp only [ite_eq_left t37]; exact fail_ends h (by omega)
  · simp only [ite_eq_right t37]; exact h.quiet rfl (by omega)

theorem counted_ends {a : Answer} (h : Ends w q 817 m a) (k : Known w) {most : Nat} (hm : 826 ≤ most) :
    Ends w q most (counted m)
      (let (s, actions, news) := a
       let turn := (s.turn + 1) % OdoDrive.Xhci.events
       let s := { s with turn, lap := if turn = 0 then 1 - s.lap else s.lap, batch := s.batch - 1 }
       let actions := actions ++ [.write OdoDrive.Xhci.dequeueLow (OdoDrive.Xhci.low ((configOf w).event turn) + 8),
            .write OdoDrive.Xhci.dequeueHigh (OdoDrive.Xhci.high ((configOf w).event turn))]
       if s.batch = 0 then
         let (s, actions, _) := OdoDrive.Xhci.onward (configOf w) { s with rest := s.now } actions
         (s, actions, news)
       else (s, actions ++ [.load ((configOf w).event turn) 4 3], news)) := by
  obtain ⟨s, l, news⟩ := a
  obtain ⟨⟨n, hn, h⟩, -, pm⟩ := h
  simp only at hn h ⊢
  subst hn
  have p860 : m.words 1 ≤ 860 := UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega)
  have t : ((m.words 45 % 32 + 1) % 32).toNat = (s.turn + 1) % 32 := by
    rw [UInt64.toNat_mod, UInt64.toNat_add, h.g_turn']; have := h.turn_lt; simp only [UInt64.reduceToNat]; omega
  have t' : (s.turn + 1) % 32 < 32 := Nat.mod_lt _ (by decide)
  have lp : (m.words 46 % 2).toNat = s.lap := by rw [UInt64.toNat_mod]; exact h.g_lap
  have ll : s.lap < 2 := by rw [← h.g_lap]; omega
  have lp2 : (if (s.turn + 1) % 32 = 0 then other (m.words 46 % 2) else m.words 46 % 2).toNat =
      if (s.turn + 1) % 32 = 0 then 1 - s.lap else s.lap := pick_toNat (by rw [other_toNat (by omega), lp]) lp
  have bt : (less (m.words 47)).toNat = s.batch - 1 := by rw [less_toNat, h.g_batch]
  have b := k.base
  have al := k.aligned
  unfold counted
  dsimp only
  rw [dite_eq_left (show m.get 1 (by decide) ≤ 860 from p860)]
  simp only [Mem.get_eq, UInt64.reduceToNat]
  have cz : ((m.words 45 % 32 + 1) % 32 = 0) = ((s.turn + 1) % 32 = 0) := by rw [eq_iff, t]; rfl
  have cb : (less (m.words 47) = 0) = (s.batch - 1 = 0) := by rw [eq_iff, bt]; rfl
  simp only [cz, cb]
  have g := ((h.turn t t').lap lp2 (by split <;> omega)).batch bt
  have ev := eventAt_toNat g k t t'
  have p3 := add_place (p := m.words 1) (d := 3) (D := 3) rfl rfl (by omega)
  have p6 := add_place (p := m.words 1) (d := 6) (D := 6) rfl rfl (by omega)
  have p9 := add_place (p := m.words 1) (d := 9) (D := 9) rfl rfl (by omega)
  have lo : OdoDrive.Xhci.low ((configOf w).event ((s.turn + 1) % 32)) + 8 < 2 ^ 32 := by
    unfold OdoDrive.Xhci.Config.event OdoDrive.Xhci.low; omega
  have hi : OdoDrive.Xhci.high ((configOf w).event ((s.turn + 1) % 32)) < 2 ^ 32 :=
    high_lt (by unfold OdoDrive.Xhci.Config.event; omega)
  have lo' := congrArg OdoDrive.Xhci.low ev
  have g2 := (g.write (hp := by omega) rfl (lit 0x20038) (v := low _ + 8) (V := _ + 8)
    (by rw [UInt64.toNat_add, low_toNat, lo']; simp only [UInt64.reduceToNat]; omega) (by decide) lo).write (hp := by omega) p3 (lit 0x2003c)
    ((high_toNat _).trans (congrArg _ ev)) (by decide) hi
  rw [List.append_assoc] at g2
  by_cases c : s.batch - 1 = 0
  · simp only [ite_eq_left c]
    exact onward_ends (g2.rest (show _ = s.now from g2.g_now)) k (by omega) p6 (by omega)
  · simp only [ite_eq_right c]
    have r := (g2.load (hp := by omega) p6 ev).finish p9 rfl (show _ ≤ most by omega)
    exact r

end OdoDrive.Core.Xhci
