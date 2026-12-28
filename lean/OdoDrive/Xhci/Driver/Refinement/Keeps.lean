-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Refinement.Hears

/-!
# The xHCI driver's core: a call

`stepper_keeps`: on any content of its memory, the core that runs answers what the specification says.
-/

namespace OdoDrive.Core.Xhci

open OdoDrive.Core.Actions (Listed)
open OdoDrive.Xhci (Config State Lane Shape Answer Work configOf stateOf laneOf closed tickets)

variable {w : Nat → UInt64} {q : Work} {m : M} {s : State} {e : Nat} {l : List Action} {n : Tidings}

theorem Ends.more {a : Answer} {x y : Nat} (h : Ends w q x m a) (hy : x ≤ y) : Ends w q y m a :=
  ⟨h.is_, h.first, Nat.le_trans h.most hy⟩

theorem loaded_ends (h : Is w q m s 800 [] {}) (k : Known w) {at_ first a b d c : UInt64} {most : Nat} (hm : 826 ≤ most) :
    Ends w q most (loaded m at_ first a b d c)
      (OdoDrive.Xhci.loaded (configOf w) s at_.toNat [a.toNat, b.toNat, d.toNat, c.toNat] first.toNat) := by
  have ev := eventAt_toNat h k h.g_turn' h.turn_lt
  have pc : (c % 2).toNat = c.toNat % 2 := by rw [UInt64.toNat_mod]; rfl
  have lp : (m.words 46 % 2).toNat = s.lap := by rw [UInt64.toNat_mod]; exact h.g_lap
  unfold loaded OdoDrive.Xhci.loaded
  to_nat [h.g_phase, ev, pc, lp]
  by_cases p3 : s.phase < 3
  · simp only [ite_eq_left p3]; exact h.quiet rfl (by omega)
  simp only [ite_eq_right p3]
  by_cases p5 : s.phase = 5
  rotate_left
  · simp only [ite_eq_left p5]; exact fail_ends h (by omega)
  simp only [ite_eq_right (not_not_intro p5)]
  by_cases g : ¬ at_.toNat = (configOf w).event s.turn ∨ ¬ first.toNat = 3 ∨ 4294967296 ≤ a.toNat ∨ 4294967296 ≤ b.toNat ∨
      4294967296 ≤ d.toNat ∨ 4294967296 ≤ c.toNat
  · simp only [Nat.reducePow, ite_eq_left g]; exact fail_ends h (by omega)
  simp only [Nat.reducePow, ite_eq_right g]
  by_cases lap : c.toNat % 2 = s.lap
  rotate_left
  · simp only [ite_eq_left lap]
    have r := onward_ends h k (by decide) (lit 800) (show 803 ≤ most by omega)
    have no : OdoDrive.Xhci.onward (configOf w) s [] = ((OdoDrive.Xhci.onward (configOf w) s []).1,
        (OdoDrive.Xhci.onward (configOf w) s []).2.1, ({} : Tidings).all) := by
      unfold OdoDrive.Xhci.onward; split <;> rfl
    rw [no]; exact r
  simp only [ite_eq_right (not_not_intro lap)]
  have entry : (a + 4294967296 * b).toNat = wide a.toNat b.toNat := by
    unfold wide; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have r := event_ends h k (d := d) (c := c) entry (Nat.le_refl 817)
  obtain ⟨n, hn, i⟩ := r.is_
  have ph := i.g_phase
  simp only [ph]
  by_cases p : (OdoDrive.Xhci.event (configOf w) s a.toNat b.toNat d.toNat c.toNat).1.phase = 5
  · simp only [ite_eq_right (not_not_intro p)]; exact counted_ends r k hm
  · simp only [ite_eq_left p]; exact r.more (by omega)

/-! ## Ports and registers -/

theorem looked_ends (h : Is w q m s 800 [] {}) (k : Known w) {register v : UInt64} (hl : s.look ≠ 0)
    (hr : register.toNat = OdoDrive.Xhci.portStatus ((configOf w).ports.getD (s.look - 1) 1)) {most : Nat} (hm : 806 ≤ most) :
    Ends w q most (looked m register v) (OdoDrive.Xhci.looked (configOf w) s v.toNat) := by
  have e1 : (m.words 48 - 1).toNat = s.look - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.g_look]; simp; omega)), h.g_look]; rfl
  have e2 : (m.words 48 - 1 + 1).toNat = s.look - 1 + 1 := by
    have := (m.words 48).toNat_lt
    rw [h.g_look] at this
    rw [UInt64.toNat_add, e1]; simp only [UInt64.reduceToNat]; omega
  have p := (h.portStatus k (m.words 48 - 1)).2
  rw [e1] at p
  have val : (512 + 131072 * (v / 131072 % 128)).toNat = 512 + 131072 * bits v.toNat 17 7 := by
    unfold bits
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat]; omega
  have g := (((h.look e1).port e2).status (low_toNat v)).write (hp := by decide) (lit 800) hr val p (by unfold bits; omega)
  unfold looked OdoDrive.Xhci.looked
  dsimp only
  have c' : ((write (((look m (m.get 48 (by decide) - 1)).set 51 (m.get 48 (by decide) - 1 + 1) (by decide)).set 52 (low v) (by decide)) 800
      register (512 + 131072 * (v / 131072 % 128)) (by decide)).get 28 (by decide) = 4 ∧
      (write (((look m (m.get 48 (by decide) - 1)).set 51 (m.get 48 (by decide) - 1 + 1) (by decide)).set 52 (low v) (by decide)) 800
      register (512 + 131072 * (v / 131072 % 128)) (by decide)).get 31 (by decide) = m.get 48 (by decide) - 1 ∧ set v 2097152 = true) ↔
      (s.work = 4 ∧ s.slot = s.look - 1 ∧ bit v.toNat 21 = true) := by
    have gw := g.g_work
    have gs := g.g_slot
    rw [set_eq (v := v) (p := 2097152) 21 rfl, eq_iff, eq_iff]
    refine and_congr ⟨fun x => gw.symm.trans x, fun x => gw.trans x⟩ (and_congr_left fun _ => ?_)
    exact ⟨fun x => gs.symm.trans (x.trans e1), fun x => (gs.trans x).trans e1.symm⟩
  by_cases c : s.work = 4 ∧ s.slot = s.look - 1 ∧ bit v.toNat 21 = true
  · rw [ite_eq_left (c'.mpr c)]
    simp only [ite_eq_left c]
    have o : ∀ {x y : UInt64} {z : List (News Work)}, tiding q x.toNat s.ticket y.toNat = z → _ := fun {x y z} hz =>
      onward_ends (most := most) (over_is (kind := x) (moved := y) (x := z) (g.work (lit 0)) (ticket := m.words 32) (by rw [h.g_ticket]; exact hz)) k
        (place := 803) (by decide) (lit 803) (show 806 ≤ most by omega)
    by_cases c1 : bit v.toNat 1 = true
    · rw [ite_eq_left (by rw [set_eq (v := v) (p := 2) 1 rfl]; exact c1)]
      simp only [ite_eq_left c1]
      exact o (x := 6) (y := 0) rfl
    · rw [ite_eq_right (by rw [set_eq (v := v) (p := 2) 1 rfl]; exact c1)]
      simp only [ite_eq_right c1]
      exact o (x := 5) (y := 0) rfl
  · rw [ite_eq_right (fun x => c (c'.mp x))]
    simp only [ite_eq_right c]
    exact onward_ends g k (by decide) (lit 803) (show 806 ≤ most by omega)

theorem clears_ends (h : Is w q m s 800 [] {}) (k : Known w) (hc : s.cleared < 32) {x : UInt64} (hx : x.toNat = s.cleared)
    {most : Nat} (hm : 831 ≤ most) :
    Ends w q most (clears m x) ({ s with cleared := s.cleared + 1 },
          OdoDrive.Xhci.store4 ((configOf w).device s.slot + 64 * s.cleared) (fun _ => [0, 0, 0, 0]) ++ [.read OdoDrive.Xhci.usbStatus], []) := by
  obtain ⟨d1, d2⟩ := device_toNat h k h.g_slot h.bounded.slot
  have a0 : (device m (m.words 31) + 64 * x).toNat = (configOf w).device s.slot + 64 * s.cleared := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, d1, hx]; omega
  have ai : ∀ {i : UInt64} {I : Nat}, i.toNat = I → I < 64 →
      (device m (m.words 31) + 64 * x + i).toNat = (configOf w).device s.slot + 64 * s.cleared + I := fun hi h64 => by
    rw [UInt64.toNat_add, a0, hi]; omega
  have n1 : (x + 1).toNat = s.cleared + 1 := by rw [UInt64.toNat_add, hx]; simp only [UInt64.reduceToNat]; omega
  exact (((((h.cleared n1).store (lit 800) a0 (lit 0) (lit 0) (lit 0) (lit 0) (by decide)).store (lit 807) (ai (lit 16) (by decide)) (lit 0) (lit 0)
    (lit 0) (lit 0) (by decide)).store (lit 814) (ai (lit 32) (by decide)) (lit 0) (lit 0) (lit 0) (lit 0) (by decide)).store (lit 821)
    (ai (lit 48) (by decide)) (lit 0) (lit 0) (lit 0) (lit 0) (by decide)).read (lit 828) (lit 0x10004) (by decide)
    |>.finish (lit 831) rfl hm

theorem heard_ends (h : Is w q m s 800 [] {}) (k : Known w) {register v : UInt64} {most : Nat} (hm : 859 ≤ most) :
    Ends w q most (heard m register v) (OdoDrive.Xhci.heard (configOf w) s register.toNat v.toNat) := by
  unfold heard OdoDrive.Xhci.heard
  to_nat [h.g_phase, h.g_work, h.g_cleared, h.g_look, set_eq (v := v) (p := 2) 1 rfl,
    set_eq (v := v) (p := 4) 2 rfl, set_eq (v := v) (p := 4096) 12 rfl]
  by_cases r1 : register.toNat = 0x10004
  · have r1' : register.toNat = OdoDrive.Xhci.usbStatus := r1
    simp only [ite_eq_left r1, ite_eq_left r1']
    by_cases c : s.phase = 5 ∧ s.work = 2
    · simp only [ite_eq_left c]
      by_cases b : bit v.toNat 2 = true ∨ bit v.toNat 12 = true
      · simp only [ite_eq_left b]; exact fail_ends h (by omega)
      · simp only [ite_eq_right b]
        by_cases n32 : s.cleared < 32
        · simp only [ite_eq_left n32]; exact clears_ends h k n32 h.g_cleared (by omega)
        · simp only [ite_eq_right n32]; exact send_ends h k hm
    · simp only [ite_eq_right c]; exact status_ends h k v (by omega)
  have r1' : ¬ register.toNat = OdoDrive.Xhci.usbStatus := r1
  simp only [ite_eq_right r1, ite_eq_right r1']
  by_cases r2 : register.toNat = 0x10000
  · have r2' : register.toNat = OdoDrive.Xhci.usbCommand := r2
    simp only [ite_eq_left r2, ite_eq_left r2']
    by_cases p : s.phase = 1
    · simp only [ite_eq_left p]
      by_cases b : bit v.toNat 1 = true
      · simp only [ite_eq_left b]; exact again_ends h (by omega) rfl
      · simp only [ite_eq_right b]; exact (h.phase (lit 2)).ask (lit 0x10004) (by decide) rfl (by omega)
    · simp only [ite_eq_right p]; exact h.quiet rfl (by omega)
  have r2' : ¬ register.toNat = OdoDrive.Xhci.usbCommand := r2
  simp only [ite_eq_right r2, ite_eq_right r2']
  by_cases l0 : s.look = 0
  · rw [ite_eq_right (fun c => c.2.1 l0), ite_eq_right (fun c => c.2.1 l0)]; exact h.quiet rfl (by omega)
  have e1 : (m.words 48 - 1).toNat = s.look - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.g_look]; simp; omega)), h.g_look]; rfl
  have p := (h.portStatus k (m.words 48 - 1)).1
  rw [e1] at p
  rw [p]
  by_cases c : s.phase = 5 ∧ ¬ s.look = 0 ∧ register.toNat = OdoDrive.Xhci.portStatus ((configOf w).ports.getD (s.look - 1) 1)
  · simp only [ite_eq_left c]; exact looked_ends h k l0 c.2.2 (by omega)
  · simp only [ite_eq_right c]; exact h.quiet rfl (by omega)

/-! ## Time -/

theorem poll_ends (h : Is w q m s 800 [] n) {most : Nat} (hm : 806 ≤ most) :
    Ends w q most (poll m) ((OdoDrive.Xhci.poll s).1, (OdoDrive.Xhci.poll s).2.1, n.all) := by
  unfold poll OdoDrive.Xhci.poll
  to_nat [h.g_phase]
  by_cases p6 : s.phase = 6
  · simp only [ite_eq_left p6]
    exact ((((h.phase (lit 0)).far (lit 0)).rest (later_now h)).write (lit 800) (lit 0x10000) (lit 0) (by decide) (by decide)).read (lit 803)
      (lit 0x10004) (by decide) |>.finish (lit 806) rfl hm
  simp only [ite_eq_right p6]
  by_cases p1 : s.phase = 1
  · simp only [ite_eq_left p1]
    exact ((h.rest (later_now h)).read (lit 800) (lit 0x10000) (by decide)).finish (lit 803) rfl (by omega)
  simp only [ite_eq_right p1]
  exact ((h.rest (pick_toNat (p := s.phase = 5) (lit never) (later_now h))).read (lit 800) (lit 0x10004) (by decide)).finish (lit 803) rfl (by omega)

theorem tick_ends (h : Is w q m s 800 [] {}) (k : Known w) {late : UInt64} {most : Nat} (hm : 806 ≤ most) :
    Ends w q most (tick m late) (OdoDrive.Xhci.tick (configOf w) s late.toNat) := by
  have mx : (if now m < late then late else now m).toNat = max late.toNat s.now := by
    have g := h.g_now
    unfold now
    simp only [UInt64.lt_iff_toNat_lt, Mem.get_eq, UInt64.reduceToNat, g]
    rw [pick_toNat (p := s.now < late.toNat) (lit late) g]
    split <;> omega
  have g := h.clock mx
  obtain ⟨t, ht⟩ : ∃ t : State, t = { s with now := max late.toNat s.now } := ⟨_, rfl⟩
  have spec : OdoDrive.Xhci.tick (configOf w) s late.toNat =
      if t.work = 0 ∨ t.now < t.due then OdoDrive.Xhci.poll t
      else if t.work = 1 ∧ t.kind = 11 then
        ({ t with work := 3, due := OdoDrive.Xhci.later t.now (configOf w).limit },
          [.write OdoDrive.Xhci.commandLow (OdoDrive.Xhci.low ((configOf w).base + 2048) + 4 + (1 - t.cycle)),
            .write OdoDrive.Xhci.commandHigh (OdoDrive.Xhci.high ((configOf w).base + 2048))], closed t.ticket none)
      else if t.work = 1 ∨ t.work = 3 then OdoDrive.Xhci.fail t
      else ((OdoDrive.Xhci.poll (OdoDrive.Xhci.giveUp t).1).1, (OdoDrive.Xhci.poll (OdoDrive.Xhci.giveUp t).1).2.1,
        (OdoDrive.Xhci.giveUp t).2) := by rw [ht]; rfl
  rw [spec]
  unfold tick
  dsimp only
  generalize (if now m < late then late else now m) = time at mx g ⊢
  generalize m.set 26 time (by decide) = m1 at g ⊢
  rw [← ht] at g
  have nw : time.toNat = t.now := by rw [mx, ht]
  clear spec ht mx h
  to_nat [g.g_work, g.g_due, g.g_kind, nw]
  by_cases c0 : t.work = 0 ∨ t.now < t.due
  · simp only [ite_eq_left c0]
    have r := poll_ends g hm
    have no : OdoDrive.Xhci.poll t = ((OdoDrive.Xhci.poll t).1, (OdoDrive.Xhci.poll t).2.1, ({} : Tidings).all) := by
      unfold OdoDrive.Xhci.poll; repeat' split
      all_goals rfl
    rw [no]; exact r
  simp only [ite_eq_right c0]
  by_cases c1 : t.work = 1 ∧ t.kind = 11
  · simp only [ite_eq_left c1]
    have b1 := g.address k (lit 2048) (by decide)
    have oc : (other (m1.words 44 % 2)).toNat = 1 - t.cycle := by rw [other_toNat (by rw [g.g_cycle']; exact g.cycle_lt), g.g_cycle']
    have lo := low_add k.aligned (d := 4 + 1) (by decide) 2048 (by decide)
    have v : (low (base m1 + 2048) + 4 + other (m1.words 44 % 2)).toNat = OdoDrive.Xhci.low ((configOf w).base + 2048) + 4 + (1 - t.cycle) := by
      rw [UInt64.toNat_add, UInt64.toNat_add, low_toNat, b1, oc]; simp only [UInt64.reduceToNat]; omega
    have dl : (later time (m1.words 20)).toNat = OdoDrive.Xhci.later t.now (configOf w).limit := by
      rw [later_toNat, nw, g.c_limit]
    exact (((over_is ((g.work (lit 3)).due dl) (kind := 5) (ticket := m1.words 32) (moved := 0) (by rw [g.g_ticket])).write (lit 800) (lit 0x10018) v
      (by decide) (by omega)).write (lit 803) (lit 0x1001c) ((high_toNat _).trans (congrArg _ b1)) (by decide)
      (high_lt (base_lt k (by decide)))).finish (lit 806) rfl hm
  simp only [ite_eq_right c1]
  by_cases c2 : t.work = 1 ∨ t.work = 3
  · simp only [ite_eq_left c2]; exact fail_ends g hm
  · simp only [ite_eq_right c2]
    have r := poll_ends (giveUp_is g) hm
    rw [all_a] at r
    exact r

/-! ## A call -/

theorem shapes_iff : shapes m = true ↔ OdoDrive.Xhci.Shaped m.words := by
  unfold shapes OdoDrive.Xhci.Shaped
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, eq_iff, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat, Nat.reducePow, Nat.reduceSub, UInt64.toNat_mod]
  refine and_congr_right fun h0 => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  have : (m.words 18).toNat * (m.words 19).toNat ≤ 134217728 * 128 := Nat.mul_le_mul h1 h2
  have lg : (18446744073709289472 - 65536 * m.words 14).toNat = 18446744073709289472 - 65536 * (m.words 14).toNat := by
    have e : (65536 * m.words 14).toNat = 65536 * (m.words 14).toNat := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e]; simp only [UInt64.reduceToNat]; omega)), e]; rfl
  have z : m.words 55 ≠ 0 ↔ ¬ (m.words 55).toNat = 0 := not_congr (by rw [eq_iff]; rfl)
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega), lg, z]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ Iff.rfl
  omega

/-- **A call that has an answer:** it is the one of the specification. -/
theorem step_ends (hr : m.rounds = 0) {i : OdoDrive.Input Work} (hi : OdoDrive.Xhci.callOf m.words = some i)
    (hs : OdoDrive.Xhci.Shaped m.words) :
    Ends m.words (OdoDrive.Xhci.asked i) 880 (step m) (OdoDrive.Xhci.step (configOf m.words) (stateOf m.words) i) := by
  obtain ⟨k, b⟩ := known hs
  have w7 : (m.words 72).toNat ≤ 7 := by
    refine Decidable.byContradiction fun c => ?_
    unfold OdoDrive.Xhci.callOf at hi
    simp only at hi
    split at hi <;> first | omega | cases hi
  have start : Is m.words (OdoDrive.Xhci.asked i) (((((((m.set 56 1 (by decide)).set 57 0 (by decide)).set 60 0 (by decide)).set 63 0
      (by decide)).set 66 0 (by decide)).set 51 0 (by decide))) { stateOf m.words with port := 0 } 800 [] {} := by
    refine Is.port (s := stateOf m.words) ?_ (lit 0)
    have o : ∀ j, j ≠ 56 → j ≠ 57 → j ≠ 60 → j ≠ 63 → j ≠ 66 → ((((((m.set 56 1 (by decide)).set 57 0 (by decide)).set 60 0 (by decide)).set 63 0
      (by decide)).set 66 0 (by decide))).words j = m.words j := fun j h1 h2 h3 h4 h5 => by
      simp only [Mem.words_set, UInt64.reduceToNat]
      rw [ite_eq_right h5, ite_eq_right h4, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
    exact {
      fixed := fun j hj => by unfold Fixed at hj; exact o j (by omega) (by omega) (by omega) (by omega) (by omega)
      answer := rfl
      state := state_congr fun j hj => by unfold Own at hj; exact o j (by omega) (by omega) (by omega) (by omega) (by omega)
      bounded := b
      draft := draft_nil _
      news := ⟨rfl, rfl, rfl, rfl⟩
      rounds := hr }
  unfold step
  rw [ite_eq_left ⟨UInt64.le_iff_toNat_le.mpr w7, shapes_iff.mpr hs⟩]
  have f := fun j hj => start.fixed j hj
  dsimp only
  generalize (((((((m.set 56 1 (by decide)).set 57 0 (by decide)).set 60 0 (by decide)).set 63 0
      (by decide)).set 66 0 (by decide)).set 51 0 (by decide))) = m1 at start f ⊢
  have cases8 : (m.words 72).toNat = 0 ∨ (m.words 72).toNat = 1 ∨ (m.words 72).toNat = 2 ∨
      3 ≤ (m.words 72).toNat := by omega
  unfold OdoDrive.Xhci.callOf at hi
  simp only at hi
  simp only [eq_iff, Mem.get_eq, UInt64.reduceToNat]
  rw [f 75 (by unfold Fixed; omega), f 76 (by unfold Fixed; omega), f 77 (by unfold Fixed; omega), f 78 (by unfold Fixed; omega)]
  rcases cases8 with e | e | e | e
  · rw [e] at hi
    cases hi
    simp only [e, ite_true]
    exact tick_ends start k (by decide)
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_true, ite_false]
    exact heard_ends start k (by decide)
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_true, ite_false]
    exact loaded_ends start k (by decide)
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have ex : ∃ q, i = .submit q := by
      have : (m.words 72).toNat = 3 ∨ (m.words 72).toNat = 4 ∨ (m.words 72).toNat = 5 ∨ (m.words 72).toNat = 6 ∨ (m.words 72).toNat = 7 := by omega
      rcases this with e | e | e | e | e <;> rw [e] at hi <;> cases hi <;> exact ⟨_, rfl⟩
    have r := submit_ends k (what := m.words 72) (a := m.words 73) (b := m.words 74) ⟨e, w7⟩ (i := i) (by
      have : (m.words 72).toNat = 3 ∨ (m.words 72).toNat = 4 ∨ (m.words 72).toNat = 5 ∨ (m.words 72).toNat = 6 ∨ (m.words 72).toNat = 7 := by omega
      rcases this with e | e | e | e | e <;> rw [e] at hi ⊢ <;> cases hi <;> rfl) start (most := 880) (by decide)
    obtain ⟨q, rfl⟩ := ex
    exact r

/-- A call that has none leaves a 0. -/
theorem step_refuses (hr : m.rounds = 0) (h : OdoDrive.Xhci.stepped m.words = none) : (step m).words 56 = 0 ∧ (step m).rounds = 0 := by
  unfold step
  dsimp only
  split
  · next c =>
    exfalso
    have sh := shapes_iff.mp c.2
    have w7 : (m.words 72).toNat ≤ 7 := UInt64.le_iff_toNat_le.mp c.1
    have ex : ∃ i, OdoDrive.Xhci.callOf m.words = some i := by
      unfold OdoDrive.Xhci.callOf; simp only
      have : (m.words 72).toNat = 0 ∨ (m.words 72).toNat = 1 ∨ (m.words 72).toNat = 2 ∨ (m.words 72).toNat = 3 ∨ (m.words 72).toNat = 4 ∨
        (m.words 72).toNat = 5 ∨ (m.words 72).toNat = 6 ∨ (m.words 72).toNat = 7 := by omega
      rcases this with e | e | e | e | e | e | e | e <;> rw [e] <;> exact ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := ex
    unfold OdoDrive.Xhci.stepped at h
    rw [hi] at h
    simp only [ite_eq_left sh] at h
    cases h
  · exact ⟨by simp, hr⟩

/-- What the memory says after a call. -/
def told (m : M) (q : Work) : Option (Config × Answer) :=
  if m.words 56 = 1 then
    (OdoDrive.Actions.listIn 880 m.words).map fun l => (configOf m.words, stateOf m.words, l, OdoDrive.Xhci.newsOf m.words q)
  else none

/-- One call, as a core. Its input is the whole memory, with anything in it. -/
def stepper : Core Unit (Nat → UInt64) (Option (Config × Answer)) where
  specification _ words := OdoDrive.Xhci.stepped words
  running _ words := told (step ⟨words, 0⟩) (((OdoDrive.Xhci.callOf words).map OdoDrive.Xhci.asked).getD (.reset 0))
  rounds _ words := (step ⟨words, 0⟩).rounds
  budget _ := 0

theorem Is.config (h : Is w q m s e l n) (k : Known w) : configOf m.words = configOf w := by
  have f := fun j hj => h.fixed j hj
  have wp : (w 15).toNat ≤ 32 := by have := k.ports; simpa [configOf] using this
  unfold configOf OdoDrive.Xhci.chipOf
  rw [f 53 (by unfold Fixed; omega), f 54 (by unfold Fixed; omega), f 55 (by unfold Fixed; omega), f 9 (by unfold Fixed; omega), f 10 (by unfold Fixed; omega), f 11 (by unfold Fixed; omega), f 12 (by unfold Fixed; omega),
    f 13 (by unfold Fixed; omega), f 14 (by unfold Fixed; omega), f 15 (by unfold Fixed; omega), f 16 (by unfold Fixed; omega),
    f 17 (by unfold Fixed; omega), f 18 (by unfold Fixed; omega), f 19 (by unfold Fixed; omega), f 20 (by unfold Fixed; omega),
    f 21 (by unfold Fixed; omega), f 22 (by unfold Fixed; omega), f 23 (by unfold Fixed; omega)]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [f _ (by unfold Fixed; omega)]

/-- **A call keeps the promises of a core:** on any content of the memory. -/
theorem stepper_keeps : stepper.Promise := by
  have both : ∀ words : Nat → UInt64, stepper.running () words = OdoDrive.Xhci.stepped words ∧ stepper.rounds () words ≤ 0 := by
    intro words
    cases hs : OdoDrive.Xhci.stepped words with
    | none =>
      obtain ⟨r1, r2⟩ := step_refuses (m := ⟨words, 0⟩) rfl hs
      refine ⟨?_, Nat.le_of_eq r2⟩
      show told _ _ = _
      unfold told; rw [r1]; rfl
    | some y =>
      unfold OdoDrive.Xhci.stepped at hs
      split at hs
      · next i hi =>
        split at hs
        · next sh =>
          cases hs
          have r := step_ends (m := ⟨words, 0⟩) rfl hi sh
          obtain ⟨n, hn, x⟩ := r.is_
          refine ⟨?_, Nat.le_of_eq x.rounds⟩
          show told _ _ = _
          rw [hi]
          have li : Listed (step ⟨words, 0⟩) (OdoDrive.Xhci.step (configOf words) (stateOf words) i).2.1 :=
            ⟨by rw [r.first]; have := x.draft.place; exact ⟨by decide, this.1, this.2⟩, by rw [r.first]; exact x.draft.holds, x.draft.fits⟩
          have l := li.read
          simp only [UInt64.reduceToNat] at l
          unfold told
          rw [ite_eq_left x.answer, l, x.config (known sh).1, x.state]
          simp only [Option.map_some, Option.getD_some]
          have nw : OdoDrive.Xhci.newsOf (step ⟨words, 0⟩).words (OdoDrive.Xhci.asked i) = (OdoDrive.Xhci.step (configOf words) (stateOf words) i).2.2 := by
            rw [← hn]; unfold OdoDrive.Xhci.newsOf Tidings.all; rw [x.news.1, x.news.2.1, x.news.2.2.1, x.news.2.2.2]
          rw [nw]
        · cases hs
      · cases hs
  exact ⟨fun _ i => (both i).1, fun _ i => (both i).2⟩

/-- **After a call the memory is still a driver's,** so the next call has an answer too. -/
theorem step_shaped {words : Nat → UInt64} {i : Input Work} (hi : OdoDrive.Xhci.callOf words = some i)
    (sh : OdoDrive.Xhci.Shaped words) : OdoDrive.Xhci.Shaped (step ⟨words, 0⟩).words := by
  obtain ⟨n, -, x⟩ := (step_ends (m := ⟨words, 0⟩) rfl hi sh).is_
  have b := x.bounded
  rw [← x.state] at b
  have f := fun j hj => x.fixed j hj
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hL, -⟩ := sh
  unfold OdoDrive.Xhci.Shaped
  rw [f 14 (by unfold Fixed; omega), f 15 (by unfold Fixed; omega), f 17 (by unfold Fixed; omega), f 18 (by unfold Fixed; omega),
    f 19 (by unfold Fixed; omega), f 21 (by unfold Fixed; omega), f 23 (by unfold Fixed; omega), f 55 (by unfold Fixed; omega)]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hL, b.kind, b.slot, b.first, b.second, b.serial⟩

end OdoDrive.Core.Xhci
