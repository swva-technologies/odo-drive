-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Refinement.Words

/-!
# The GEM driver's core: failure, the link and the start

Each function of the core ends with the answer of the function of the specification that has the same name.
-/

namespace OdoDrive.Core.Gem

open OdoDrive.Gem (Config State Slot Answer Job configOf stateOf closed)

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat}

theorem later_now (h : Is w m s e l n) (x : UInt64) : (later (now m) x).toNat = OdoDrive.Gem.later s.now x.toNat := by
  rw [later_toNat]; unfold now; rw [Mem.get_eq]; exact congrArg (OdoDrive.Gem.later · x.toNat) h.g_now

theorem min_toNat {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) : (if a ≤ b then a else b).toNat = min A B := by
  subst ha hb
  split
  · next h => rw [UInt64.le_iff_toNat_le] at h; omega
  · next h => rw [UInt64.le_iff_toNat_le] at h; omega

theorem fail_ends (h : Is w m s 96 [] n) : Ends w q (fail m) (OdoDrive.Gem.fail (configOf w) s) := by
  have g := h.tell (k := 3) h.g_receiving h.g_sending
  exact ((((((g.phase (lit 0)).far (lit 0)).asks (lit 0)).rest (later_now h 1000)).write (lit 96) (by decide) (lit 0) (lit 0x10) (by decide)
    (by decide)).write (lit 99) (by decide) (lit 0x2c) (lit 0xffffffff) (by decide) (by decide)).read (lit 102) (by decide) (lit 0) (by decide)
    |>.finish (lit 105) rfl

theorem again_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) : Ends w q (again m) (OdoDrive.Gem.again s) := by
  obtain ⟨_, _⟩ := n; cases hn
  exact (h.rest (later_now h 1000)).quiet rfl

theorem settled_is (h : Is w m s e l n) : Is w (settled m) s.settled e l n := by
  unfold settled
  dsimp only
  refine h.rest ?_
  to_nat [h.g_sending]
  refine pick_toNat h.g_look ?_
  have := min_toNat h.g_look (later_now h 1000)
  simp only [UInt64.le_iff_toNat_le] at this; exact this

/-! ## The link chip -/

theorem reads_toNat (h : Is w m s e l n) (k : Known w) {r : UInt64} {R : Nat} (hr : r.toNat = R) (bR : R < 32) :
    (reads m r).toNat = OdoDrive.Gem.reads (configOf w) R ∧ OdoDrive.Gem.reads (configOf w) R < 2 ^ 32 := by
  have := k.chip
  unfold reads OdoDrive.Gem.reads
  simp only [UInt64.toNat_add, UInt64.toNat_mul, Mem.get_eq, UInt64.reduceToNat, h.c_chip, hr]; omega

theorem writes_toNat (h : Is w m s e l n) (k : Known w) {r v : UInt64} {R V : Nat} (hr : r.toNat = R) (bR : R < 32) (hv : v.toNat = V) :
    (writes m r v).toNat = OdoDrive.Gem.writes (configOf w) R V ∧ OdoDrive.Gem.writes (configOf w) R V < 2 ^ 32 := by
  have := k.chip
  unfold writes OdoDrive.Gem.writes
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, Mem.get_eq, UInt64.reduceToNat, h.c_chip, hr, hv]; omega

theorem fix_toNat (h : Is w m s e l n) (k : Known w) {i j : UInt64} (hi : i.toNat < 4) (hj : j.toNat < 4) :
    (fix m i j hi hj).toNat = if i.toNat < (w 22).toNat then (w (72 + 4 * i.toNat + j.toNat)).toNat else 0 := by
  have := k.fixes
  unfold fix
  rw [Mem.get_eq, Mem.get_eq]
  have e : (72 + 4 * i + j).toNat = 72 + 4 * i.toNat + j.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  rw [e, h.fixed (72 + 4 * i.toNat + j.toNat) (by unfold Fixed; omega)]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  rw [h.fixed 22 (by unfold Fixed; omega)]
  exact pick_toNat rfl rfl

theorem fixes_get (w : Nat → UInt64) (i : Nat) : (configOf w).fixes.getD i ⟨0, 0, 0, 0⟩ = if i < (w 22).toNat then
    ⟨(w (72 + 4 * i)).toNat % 32, (w (73 + 4 * i)).toNat, (w (74 + 4 * i)).toNat, (w (75 + 4 * i)).toNat⟩ else ⟨0, 0, 0, 0⟩ := by
  rw [List.getD_eq_getElem?_getD]
  simp only [configOf, List.getElem?_map]
  split
  · next h => rw [List.getElem?_range h]; rfl
  · next h => rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem says_toNat (h : Is w m s e l n) (k : Known w) {x : UInt64} {X : Nat} (hx : x.toNat = X) :
    (says m x).toNat = OdoDrive.Gem.says (configOf w) s X ∧ OdoDrive.Gem.says (configOf w) s X < 2 ^ 32 := by
  subst hx
  have pick : ∀ {p : Prop} [Decidable p] {a b : UInt64} {A B : Nat}, a.toNat = A ∧ A < 2 ^ 32 → b.toNat = B ∧ B < 2 ^ 32 →
      (if p then a else b).toNat = (if p then A else B) ∧ (if p then A else B) < 2 ^ 32 := by
    intro p _ a b A B h1 h2; split <;> assumption
  unfold says OdoDrive.Gem.says
  to_nat []
  by_cases c : x.toNat < 16
  · rw [dite_eq_left c]
    simp only [ite_eq_left c]
    have d : (x / 4).toNat = x.toNat / 4 := by rw [UInt64.toNat_div]; rfl
    have d4 : (x / 4).toNat < 4 := by rw [d]; omega
    have dm : (x % 4).toNat = x.toNat % 4 := by rw [UInt64.toNat_mod]; rfl
    have f := fun j hj => fix_toNat h k (i := x / 4) (j := j) d4 hj
    have f0 := f 0 (by decide)
    have f1 := f 1 (by decide)
    have f2 := f 2 (by decide)
    have f3 := f 3 (by decide)
    simp only [d, UInt64.reduceToNat, Nat.add_zero] at f0 f1 f2 f3
    rw [fixes_get]
    have r : (fix m (x / 4) 0 d4 (by decide) % 32).toNat < 32 := by rw [UInt64.toNat_mod]; simp only [UInt64.reduceToNat]; omega
    have rv : (fix m (x / 4) 0 d4 (by decide) % 32).toNat =
        (if x.toNat / 4 < (w 22).toNat then (⟨(w (72 + 4 * (x.toNat / 4))).toNat % 32, (w (73 + 4 * (x.toNat / 4))).toNat,
          (w (74 + 4 * (x.toNat / 4))).toNat, (w (75 + 4 * (x.toNat / 4))).toNat⟩ : OdoDrive.Gem.Fix) else ⟨0, 0, 0, 0⟩).register := by
      rw [UInt64.toNat_mod, f0]; split <;> rfl
    simp only [dm]
    refine pick (writes_toNat h k rv (rv ▸ r) ?_) (pick (reads_toNat h k rv (rv ▸ r)) (writes_toNat h k rv (rv ▸ r) ?_))
    · rw [f1, show 72 + 4 * (x.toNat / 4) + 1 = 73 + 4 * (x.toNat / 4) by omega]; split <;> rfl
    · rw [UInt64.toNat_or, UInt64.toNat_and, f2, f3, h.g_value, show 72 + 4 * (x.toNat / 4) + 2 = 74 + 4 * (x.toNat / 4) by omega,
        show 72 + 4 * (x.toNat / 4) + 3 = 75 + 4 * (x.toNat / 4) by omega]
      split <;> rfl
  · rw [dite_eq_right c]
    simp only [ite_eq_right c]
    refine reads_toNat h k ?_ (by repeat' split
                                  all_goals decide)
    exact pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl rfl)))

theorem say_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) {x : UInt64} {X : Nat} (hx : x.toNat = X) (bX : X < 32) :
    Ends w q (say m x) (OdoDrive.Gem.say (configOf w) s X) := by
  obtain ⟨_, _⟩ := n; cases hn
  have len : (configOf w).fixes.length = (w 22).toNat := by simp [configOf]
  have k4 := k.fixes
  have v : (if x < 16 ∧ 4 * m.get 22 (by decide) ≤ x then 16 else x).toNat = if X < 16 ∧ 4 * (configOf w).fixes.length ≤ X then 16 else X := by
    rw [len]
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_mul, Mem.get_eq, UInt64.reduceToNat, hx]
    rw [h.fixed 22 (by unfold Fixed; omega), Nat.mod_eq_of_lt (by omega)]
    exact pick_toNat rfl hx
  obtain ⟨g1, g2⟩ := says_toNat h k v
  exact ((((h.talk v (by split <;> omega)).asks (lit 1)).rest (later_now h 1000)).write (lit 96) (by decide) (lit 0x34) g1 (by decide) g2).finish
    (lit 99) rfl

theorem down_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) : Ends w q (down m) (OdoDrive.Gem.down s) := by
  obtain ⟨_, _⟩ := n; cases hn
  have g := ((h.talk (lit 16) (by decide)).rest (later_now h 100000)).quiet (q := q) rfl
  unfold OdoDrive.Gem.down OdoDrive.Gem.quiet
  exact g

theorem setup_toNat (h : Is w m s e l n) (k : Known w) {x : UInt64} {X : Nat} (hx : x.toNat = X) :
    (setup m x).toNat = (configOf w).setup X ∧ (configOf w).setup X < 2 ^ 32 := by
  have := k.divider
  have := k.bus
  unfold setup OdoDrive.Gem.Config.setup
  have t : (if x = 5 then (0x402 : UInt64) else if x = 4 then 3 else if x = 3 then 1 else if x = 2 then 2 else 0).toNat =
      if X = 5 then 0x402 else if X = 4 then 3 else if X = 3 then 1 else if X = 2 then 2 else 0 := by
    to_nat [hx]
    exact pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl rfl)))
  have b : (if X = 5 then 0x402 else if X = 4 then 3 else if X = 3 then 1 else if X = 2 then 2 else 0) ≤ 0x402 := by
    repeat' split
    all_goals decide
  rw [UInt64.toNat_add, t]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, Mem.get_eq, UInt64.reduceToNat, h.c_divider, h.c_bus]
  omega

theorem decided_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) : Ends w q (decided m) (OdoDrive.Gem.decided (configOf w) s) := by
  have hn' := hn
  obtain ⟨_, _⟩ := n; cases hn'
  unfold decided OdoDrive.Gem.decided
  to_nat [h.g_mode]
  by_cases c : s.mode = 0
  · simp only [ite_eq_left c]; exact down_ends h rfl
  · simp only [ite_eq_right c]
    obtain ⟨g1, g2⟩ := setup_toNat h k h.g_mode
    have r := h.bounded.receive
    have r' := h.bounded.send
    exact (((((((h.phase (lit 2)).far (lit 0)).talk (lit 16) (by decide)).receive (lit 0) (show 0 < _ by omega)).send (lit 0) (show 0 < _ by omega)).write
      (lit 96) (by decide) (lit 0x4) g1 (by decide) g2).read (lit 99) (by decide) (lit 0x8) (by decide)).finish (lit 102) rfl

theorem isDown_iff {v : UInt64} {V : Nat} (hv : v.toNat = V) : isDown v = true ↔ OdoDrive.Gem.Down V := by
  subst hv
  unfold isDown OdoDrive.Gem.Down
  rw [set_eq (v := v) (p := 4) 2 rfl]
  simp [eq_iff]

theorem common_toNat {a b : UInt64} : (common a b).toNat = OdoDrive.Gem.common a.toNat b.toNat := by
  unfold common OdoDrive.Gem.common
  simp only [fun v => set_eq (v := v) (p := 256) 8 rfl, fun v => set_eq (v := v) (p := 128) 7 rfl, fun v => set_eq (v := v) (p := 64) 6 rfl,
    fun v => set_eq (v := v) (p := 32) 5 rfl]
  exact pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl rfl)))

theorem told_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) {x : UInt64} {X : Nat} (hx : x.toNat = X) :
    Ends w q (told m x) (OdoDrive.Gem.told (configOf w) s X) := by
  have hn' := hn
  obtain ⟨_, _⟩ := n; cases hn'
  have v : (x % 65536).toNat = X % 2 ^ 16 := by rw [UInt64.toNat_mod, hx]; rfl
  unfold told OdoDrive.Gem.told
  dsimp only
  generalize x % 65536 = y at v ⊢
  generalize X % 2 ^ 16 = Y at v ⊢
  to_nat [h.g_asked, h.g_phase]
  by_cases c1 : ¬ s.asked = 1
  · simp only [ite_eq_left c1]; exact h.quiet rfl
  simp only [ite_eq_right c1]
  by_cases p4 : s.phase = 4
  · simp only [ite_eq_left p4]
    have g := h.asks (lit 0)
    by_cases d : OdoDrive.Gem.Down Y
    · rw [ite_eq_left ((isDown_iff v).mpr d), ite_eq_left d]; exact fail_ends g
    · rw [ite_eq_right (mt (isDown_iff v).mp d), ite_eq_right d]
      have r := (settled_is (g.look (later_now g 1000000))).quiet (q := q) rfl
      exact r
  simp only [ite_eq_right p4]
  by_cases p1 : s.phase = 1
  rotate_left
  · simp only [ite_eq_right p1]; exact h.quiet rfl
  simp only [ite_eq_left p1]
  have g := (h.asks (lit 0)).value v
  have gt := g.g_talk
  have gf := g.g_offer
  have gl := g.g_link
  have gm := g.g_mode
  revert g gt gf gl gm
  generalize ((asks m 0).set 37 y (by decide)) = m1
  intro g gt gf gl gm
  have m4 : (m1.words 36 % 4).toNat = s.talk % 4 := by rw [UInt64.toNat_mod, gt]; rfl
  simp only [gt, m4]
  by_cases t16 : s.talk < 16
  · simp only [ite_eq_left t16]
    refine say_ends g rfl k (pick_toNat ?_ ?_) (by split <;> omega)
    · rw [UInt64.toNat_add, gt]; simp only [UInt64.reduceToNat]; omega
    · rw [UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_div, gt]; simp only [UInt64.reduceToNat]; omega
  simp only [ite_eq_right t16]
  by_cases t : s.talk = 16
  · simp only [ite_eq_left t]; exact say_ends g rfl k (lit 17) (by decide)
  simp only [ite_eq_right t]
  by_cases t : s.talk = 17
  · simp only [ite_eq_left t, set_eq (v := y) (p := 32) 5 rfl, isDown_iff v, v]
    by_cases d : OdoDrive.Gem.Down Y ∨ ¬ bit Y 5 = true
    · simp only [ite_eq_left d]; exact down_ends g rfl
    · simp only [ite_eq_right d]; exact say_ends (g.link v) rfl k (lit 18) (by decide)
  simp only [ite_eq_right t]
  by_cases t : s.talk = 18
  · simp only [ite_eq_left t]; exact say_ends (g.offer v) rfl k (lit 19) (by decide)
  simp only [ite_eq_right t]
  by_cases t : s.talk = 19
  · simp only [ite_eq_left t, set_eq (v := m1.words 38) (p := 256) 8 rfl, gl]
    have g2 := g.mode (x := OdoDrive.Gem.common s.offer Y) (v := common (m1.words 39) y) (by rw [common_toNat, gf, v])
    by_cases b : bit s.link 8 = true
    · simp only [ite_eq_left b]; exact say_ends g2 rfl k (lit 20) (by decide)
    · simp only [ite_eq_right b]; exact decided_ends g2 rfl k
  simp only [ite_eq_right t]
  by_cases t : s.talk = 20
  · simp only [ite_eq_left t]; exact say_ends (g.offer v) rfl k (lit 21) (by decide)
  simp only [ite_eq_right t]
  refine decided_ends (g.mode ?_) rfl k
  simp only [set_eq (v := m1.words 39) (p := 512) 9 rfl, set_eq (v := y) (p := 2048) 11 rfl, gf, v]
  exact pick_toNat rfl gm

/-! ## The start -/

theorem fill_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) {x : UInt64} (hx : x.toNat = s.step) (hs : s.step < (configOf w).entries) :
    Ends w q (fill m x) ({ s with step := s.step + 1 }, [.store ((configOf w).place s.step) (OdoDrive.Gem.initial (configOf w) s.step)
      (if s.step < (configOf w).receives ∨ s.step = (configOf w).receives + (configOf w).sends then 0 else 1), .read OdoDrive.Gem.status], []) := by
  obtain ⟨_, _⟩ := n; cases hn
  have cn := k.counts
  unfold OdoDrive.Gem.Config.entries at hs
  have x1 : (x + 1).toNat = s.step + 1 := by rw [UInt64.toNat_add, hx]; simp only [UInt64.reduceToNat]; omega
  have rs : (m.words 23 + m.words 24).toNat = (configOf w).receives + (configOf w).sends := by
    rw [UInt64.toNat_add, h.c_receives, h.c_sends]; omega
  have pl := (h.place k hx (by omega)).1
  have cw := h.c_wide
  unfold fill
  to_nat [h.c_receives, hx, x1, rs, (h.far x1).c_wide]
  generalize hR : (configOf w).receives = R at *
  generalize hA : R + (configOf w).sends = A at *
  have g := (h.far x1).store (lit 96) (by decide) (hp := by decide) pl
    (a := if s.step < R then (if s.step + 1 = R then 3 else 1) else if s.step < A then 0 else if s.step = A then 3 else 0)
    (b := if s.step < R then 0 else if s.step < A then (if s.step + 1 = A then 0xc0000000 else 0x80000000) else if s.step = A then 0 else 0xc0000000)
    (d := 0) (last := if s.step < R ∨ s.step = A then 0 else 1)
    (A := if s.step < R then (if s.step + 1 = R then 3 else 1) else if s.step < A then 0 else if s.step = A then 3 else 0)
    (B := if s.step < R then 0 else if s.step < A then (if s.step + 1 = A then 0xc0000000 else 0x80000000) else if s.step = A then 0 else 0xc0000000)
    (pick_toNat (pick_toNat rfl rfl) (pick_toNat rfl (pick_toNat rfl rfl)))
    (pick_toNat rfl (pick_toNat (pick_toNat rfl rfl) (pick_toNat rfl rfl))) (lit 0) (pick_toNat rfl rfl)
    (by
      refine ⟨⟨?_, ?_, by decide⟩, by split <;> decide⟩
      · repeat' split
        all_goals decide
      · repeat' split
        all_goals decide)
  have ini : OdoDrive.Gem.initial (configOf w) s.step = (configOf w).words
      (if s.step < R then (if s.step + 1 = R then 3 else 1) else if s.step < A then 0 else if s.step = A then 3 else 0)
      (if s.step < R then 0 else if s.step < A then (if s.step + 1 = A then 0xc0000000 else 0x80000000) else if s.step = A then 0 else 0xc0000000) 0 := by
    unfold OdoDrive.Gem.initial; rw [hR, hA]
    by_cases a1 : s.step < R
    · simp only [ite_eq_left a1]
    by_cases a2 : s.step < A
    · simp only [ite_eq_right a1, ite_eq_left a2]
    by_cases a3 : s.step = A
    · simp only [ite_eq_right a1, ite_eq_right a2, ite_eq_left a3]
    · simp only [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3]
  rw [ini]
  have gw := g.c_wide
  revert g gw
  generalize store _ _ _ _ _ _ _ _ = m1
  intro g gw
  simp only [gw]
  by_cases wd : (configOf w).wide = true
  · simp only [wd, ite_true] at g ⊢
    exact (g.read (lit 103) (by decide) (lit 0x8) (by decide)).finish (lit 106) rfl
  · simp only [wd, ite_false, Bool.false_eq_true] at g ⊢
    exact (g.read (lit 101) (by decide) (lit 0x8) (by decide)).finish (lit 104) rfl

theorem ring_toNat (h : Is w m s e l n) (k : Known w) {x a b : UInt64} {X : Nat} (hx : x.toNat = X) (r : Bool)
    (ha : a.toNat = if r then 0 else (configOf w).receives) (hb : b.toNat = if r then 0 else 1) :
    (ring m x a b).toNat = (configOf w).ring r X := by
  have cn := k.counts
  unfold ring OdoDrive.Gem.Config.ring
  refine (h.place k (i := if x = 0 then a else m.get 23 (by decide) + m.get 24 (by decide) + b)
    (I := if X = 0 then (if r then 0 else (configOf w).receives) else (configOf w).receives + (configOf w).sends + if r then 0 else 1) ?_ ?_).1
  · to_nat [hx]
    refine pick_toNat ha ?_
    rw [UInt64.toNat_add, UInt64.toNat_add, h.c_receives, h.c_sends, hb]; cases r <;> simp <;> omega
  · cases r <;> simp <;> split <;> omega

theorem points_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) {x : UInt64} (hx : x.toNat = s.step) (hs : s.step < (configOf w).queues) :
    Ends w q (points m x) ({ s with step := s.step + 1 }, [.write (OdoDrive.Gem.receiveRing s.step) (OdoDrive.Gem.low ((configOf w).ring true s.step)),
      .write (OdoDrive.Gem.transmitRing s.step) (OdoDrive.Gem.low ((configOf w).ring false s.step)),
      .write (OdoDrive.Gem.disable s.step) 0xffff_ffff, .read OdoDrive.Gem.status], []) := by
  obtain ⟨_, _⟩ := n; cases hn
  have hq := k.queues
  have x1 : (x + 1).toNat = s.step + 1 := by rw [UInt64.toNat_add, hx]; simp only [UInt64.reduceToNat]; omega
  have reg : ∀ {a b : UInt64} {A B : Nat}, a.toNat = A → b.toNat = B → A < 0x1000 → B < 0x1000 →
      (if x = 0 then a else b + 4 * (x - 1)).toNat = (if s.step = 0 then A else B + 4 * (s.step - 1)) ∧
        (if s.step = 0 then A else B + 4 * (s.step - 1)) < 2 ^ 32 := by
    intro a b A B ha hb bA bB
    by_cases z : s.step = 0
    · have : x = 0 := eq_iff.mpr (hx.trans z)
      rw [ite_eq_left this, ite_eq_left z]; exact ⟨ha, by omega⟩
    · have : x ≠ 0 := fun e => z (hx ▸ eq_iff.mp e)
      rw [ite_eq_right this, ite_eq_right z, UInt64.toNat_add, UInt64.toNat_mul,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hx]; simp only [UInt64.reduceToNat]; omega)), hx, hb]
      simp only [UInt64.reduceToNat]; omega
  have r1 := ring_toNat h k hx true (a := 0) (b := 0) rfl rfl
  have r2 := ring_toNat h k hx false (a := m.get 23 (by decide)) (b := 1) h.c_receives rfl
  obtain ⟨a1, b1⟩ := reg (lit 0x18) (lit 0x480) (by decide) (by decide)
  obtain ⟨a2, b2⟩ := reg (lit 0x1c) (lit 0x440) (by decide) (by decide)
  obtain ⟨a3, b3⟩ := reg (lit 0x2c) (lit 0x620) (by decide) (by decide)
  exact ((((h.far x1).write (lit 96) (by decide) a1 ((low_toNat _).trans (congrArg _ r1)) b1 (low_lt _)).write (lit 99) (by decide) a2
    ((low_toNat _).trans (congrArg _ r2)) b2 (low_lt _)).write (lit 102) (by decide) a3 (lit 0xffffffff) b3 (by decide)).read (lit 105) (by decide)
    (lit 0x8) (by decide) |>.finish (lit 108) rfl

theorem transfers_toNat (h : Is w m s e l n) (k : Known w) : (transfers m).toNat = (configOf w).transfers ∧ (configOf w).transfers < 2 ^ 32 := by
  have := k.buffer
  have cw := h.c_wide
  unfold transfers OdoDrive.Gem.Config.transfers
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, Mem.get_eq, UInt64.reduceToNat, h.c_buffer, eq_iff, cw]
  split <;> simp only [UInt64.reduceToNat] <;> omega

theorem lasts_ends (h : Is w m s e l n) (hn : n.1 = 0) (k : Known w) {p : UInt64} (hp : p.toNat ≤ 102) (he : p.toNat = e) :
    Ends w q (lasts m p hp) (s, l ++ [.write OdoDrive.Gem.dma (configOf w).transfers, .write OdoDrive.Gem.transmitStatus 0xffff_ffff,
      .write OdoDrive.Gem.receiveStatus 0xffff_ffff, .write OdoDrive.Gem.interrupts 0xffff_ffff, .read OdoDrive.Gem.interrupts], []) := by
  obtain ⟨_, _⟩ := n; cases hn
  have a : ∀ x : UInt64, x.toNat ≤ 15 → (p + x).toNat = e + x.toNat := fun x hx => he ▸ toNat_add_of_le (z := 3232) (by simp; omega)
  obtain ⟨t1, t2⟩ := transfers_toNat h k
  have b : ∀ x : UInt64, x.toNat ≤ 15 → e + x.toNat + 3 ≤ 3232 → (p + x).toNat + 3 ≤ 3232 := fun x hx hy => by rw [a x hx]; exact hy
  have g := ((((h.write he (hp := by omega) (by omega) (lit 0x10) t1 (by decide) t2).write (a 3 (by decide)) (hp := b _ (by decide) (by simp; omega))
    (by simp; omega) (lit 0x14) (lit 0xffffffff) (by decide) (by decide)).write (a 6 (by decide)) (hp := b _ (by decide) (by simp; omega))
    (by simp; omega) (lit 0x20) (lit 0xffffffff) (by decide) (by decide)).write (a 9 (by decide)) (hp := b _ (by decide) (by simp; omega))
    (by simp; omega) (lit 0x24) (lit 0xffffffff) (by decide) (by decide)).read (a 12 (by decide)) (hp := b _ (by decide) (by simp; omega))
    (by simp; omega) (lit 0x24) (by decide)
  refine g.finish (a 15 (by decide)) ?_
  simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl

theorem ready_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (v : UInt64) :
    Ends w q (ready m v) (OdoDrive.Gem.ready (configOf w) s v.toNat) := by
  have hn' := hn
  obtain ⟨_, _⟩ := n; cases hn'
  have cn := k.counts
  have en : (m.words 23 + m.words 24 + 2).toNat = (configOf w).entries := by
    rw [UInt64.toNat_add, UInt64.toNat_add, h.c_receives, h.c_sends]
    unfold OdoDrive.Gem.Config.entries; simp only [UInt64.reduceToNat]; omega
  unfold ready OdoDrive.Gem.ready
  to_nat [h.g_phase, h.g_asked, h.g_step, h.c_queues, en, set_eq (v := v) (p := 4) 2 rfl, Bool.not_eq_true]
  have P : ∀ {a b : Nat} {X : Type} {x y : X}, a = b → (if s.phase = a then x else y) = if s.phase = b then x else y := by
    intro a b X x y e; rw [e]
  by_cases p : s.phase = 1
  · simp only [ite_eq_left p]
    by_cases b : bit v.toNat 2 = false
    · simp only [ite_eq_left b]; exact again_ends h rfl
    simp only [ite_eq_right b]
    by_cases a : s.asked = 1
    · simp only [ite_eq_left a]; exact h.ask (lit 0x34) (by decide) rfl
    · simp only [ite_eq_right a]; exact say_ends h rfl k h.g_talk h.bounded.talk
  simp only [ite_eq_right p]
  by_cases p : s.phase = 2
  · simp only [ite_eq_left p]
    by_cases c : s.step < (configOf w).entries
    · simp only [ite_eq_left c]; exact fill_ends h rfl k h.g_step c
    · simp only [ite_eq_right c]; exact ((h.phase (lit 3)).far (lit 0)).ask (lit 0x8) (by decide) rfl
  simp only [ite_eq_right p]
  by_cases p : s.phase = 3
  · simp only [ite_eq_left p]
    by_cases c : s.step < (configOf w).queues
    · simp only [ite_eq_left c]; exact points_ends h rfl k h.g_step c
    · simp only [ite_eq_right c]
      have hq := k.queues
      have q1 : (m.words 14 + 1).toNat = (configOf w).queues + 1 := by
        rw [UInt64.toNat_add, h.c_queues]; simp only [UInt64.reduceToNat]; omega
      have g := h.far q1
      unfold OdoDrive.Gem.Config.lasts
      have gw := g.c_wide
      have gs := g.c_start
      revert g gw gs
      generalize far m (m.words 14 + 1) = m1
      intro g gw gs
      simp only [gw]
      by_cases wd : (configOf w).wide = true
      · simp only [ite_eq_left wd]
        have hh := (high_toNat (m1.words 8)).trans (congrArg _ gs)
        have hl := high_lt (gs ▸ (m1.words 8).toNat_lt)
        exact lasts_ends ((g.write (lit 96) (by decide) (lit 0x4d4) hh (by decide) hl).write (lit 99) (by decide) (lit 0x4c8) hh (by decide) hl) rfl k
          (by decide) (lit 102)
      · simp only [ite_eq_right wd]; exact lasts_ends g rfl k (by decide) (lit 96)
  simp only [ite_eq_right p]
  by_cases p : s.phase = 4
  · simp only [ite_eq_left p]
    have g := settled_is (h.look (later_now h 1000))
    have ga := g.g_asked
    revert g ga
    generalize settled (look m (later (now m) 1000)) = m1
    intro g ga
    have ga : (m1.words 35).toNat = s.asked := ga
    simp only [ga]
    by_cases b : bit v.toNat 2 = false
    · simp only [ite_eq_left b]; exact g.quiet rfl
    simp only [ite_eq_right b]
    by_cases a : s.asked = 1
    · simp only [ite_eq_left a]; exact g.ask (lit 0x34) (by decide) rfl
    · simp only [ite_eq_right a]
      obtain ⟨r1, r2⟩ := reads_toNat g k (lit 1) (by decide)
      exact ((g.asks (lit 1)).write (lit 96) (by decide) (lit 0x34) r1 (by decide) r2).finish (lit 99) rfl
  · simp only [ite_eq_right p]; exact h.quiet rfl

theorem halted_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (v : UInt64) :
    Ends w q (halted m v) (OdoDrive.Gem.halted (configOf w) s v.toNat) := by
  have hn' := hn
  obtain ⟨_, _⟩ := n; cases hn'
  unfold halted OdoDrive.Gem.halted
  to_nat [h.g_phase, h.g_step, set_eq (v := v) (p := 8) 3 rfl]
  by_cases p : s.phase = 0 ∧ s.step = 1
  rotate_left
  · simp only [ite_eq_right p]; exact h.quiet rfl
  simp only [ite_eq_left p]
  by_cases b : bit v.toNat 3 = true
  · simp only [ite_eq_left b]; exact again_ends h rfl
  simp only [ite_eq_right b]
  obtain ⟨s1, s2⟩ := setup_toNat h k (lit 0)
  have g := ((((((((h.tell (k := 4) h.g_receiving h.g_sending).phase (lit 1)).far (lit 0)).asks (lit 0)).rest (later_now h 1000)).since h.g_serial).receiving
    (lit 0) (Nat.zero_le _)).sending (lit 0) (Nat.zero_le _)).write (lit 96) (by decide) (hp := by decide) (lit 0x4) s1 (by decide) s2
  have gp := g.c_hasPins
  have gv := g.c_pins
  revert g gp gv
  generalize write _ _ _ _ _ = m1
  intro g gp gv
  simp only [gp]
  by_cases hp : (configOf w).hasPins = true
  · simp only [ite_eq_left hp]
    exact ((g.write (lit 99) (by decide) (lit 0xc) gv (by decide) k.pins).read (lit 102) (by decide) (lit 0x8) (by decide)).finish (lit 105) rfl
  · simp only [ite_eq_right hp]
    exact (g.read (lit 99) (by decide) (lit 0x8) (by decide)).finish (lit 102) rfl

end OdoDrive.Core.Gem
