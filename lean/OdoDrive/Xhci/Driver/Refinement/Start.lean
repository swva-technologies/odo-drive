-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Refinement.Words

/-!
# The xHCI driver's core: failure and start

Each function of the core ends with the answer of the function of the specification that has the same name.
-/

namespace OdoDrive.Core.Xhci

open OdoDrive.Xhci (Config State Lane Shape Answer Work configOf stateOf laneOf closed)

/-- A number that is written out is what it says. -/
theorem lit (v : UInt64) : v.toNat = v.toNat := rfl

/-- Turns questions about words into questions about numbers. -/
macro "to_nat" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [eq_iff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat,
    ge_iff_le, gt_iff_lt, ne_eq, $hs,*])

variable {w : Nat → UInt64} {q : Work} {m : M} {s : State} {e : Nat} {l : List Action} {n : Tidings}

theorem four_toNat {a : UInt64} {n : Nat} (h : a.toNat = n) (hn : n ≤ 32) : (4 * a).toNat = 4 * n := by
  subst h; rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega

theorem giveUp_is (h : Is w q m s e l {}) :
    Is w q (giveUp m) (OdoDrive.Xhci.giveUp s).1 e l { a := (OdoDrive.Xhci.giveUp s).2 } := by
  have b := h.bounded.slot
  have k : (4 * m.words 31).toNat = 4 * s.slot := four_toNat h.g_slot b
  unfold giveUp OdoDrive.Xhci.giveUp
  to_nat [h.g_work]
  by_cases c1 : s.work = 1 ∨ s.work = 2 ∨ s.work = 4
  · simp only [ite_eq_left c1]
    exact (h.work (lit 0)).tell57 (by rw [h.g_ticket]; rfl)
  simp only [ite_eq_right c1]
  by_cases c2 : s.work = 5
  · simp only [ite_eq_left c2]
    exact ((h.work (lit 0)).mode k (by omega) (lit 5)).tell57 (by rw [h.l_ticket k (by omega)]; rfl)
  simp only [ite_eq_right c2]
  by_cases c3 : s.work = 6
  · simp only [ite_eq_left c3]
    exact (h.work (lit 0)).mode k (by omega) (lit 4)
  · simp only [ite_eq_right c3]
    exact h.work (lit 0)

@[simp] theorem all_a (x : List (OdoDrive.News Work)) : ({ a := x } : Tidings).all = x := by simp [Tidings.all]

theorem later_now (h : Is w q m s e l n) : (later (now m) 1000).toNat = OdoDrive.Xhci.later s.now 1000 := by
  rw [later_toNat]; unfold now; rw [Mem.get_eq]; exact congrArg (OdoDrive.Xhci.later · 1000) h.g_now

theorem fail_ends (h : Is w q m s 800 [] {}) {most : Nat} (hm : 806 ≤ most) :
    Ends w q most (fail m) (OdoDrive.Xhci.fail s) := by
  have g := (giveUp_is h).phase (lit 0) |>.far (lit 0)
  exact ((((g.rest (later_now g)).look (lit 0)).write (lit 800) (lit 0x10000) (lit 0) (by decide) (by decide)).read
    (lit 803) (lit 0x10004) (by decide)).finish (lit 806) (by rw [all_a]; rfl) hm

theorem again_ends (h : Is w q m s 800 [] n) {most : Nat} (hm : 800 ≤ most) (hn : n = {}) :
    Ends w q most (again m) (OdoDrive.Xhci.again s) := by
  subst hn; exact (h.rest (later_now h)).quiet rfl hm

theorem onward_ends (h : Is w q m s e l n) (k : Known w) {place : UInt64} (hp : place.toNat + 3 ≤ 880) (he : place.toNat = e)
    {most : Nat} (hm : e + 3 ≤ most) :
    Ends w q most (onward m place hp) ((OdoDrive.Xhci.onward (configOf w) s l).1, (OdoDrive.Xhci.onward (configOf w) s l).2.1, n.all) := by
  unfold onward OdoDrive.Xhci.onward
  to_nat [h.g_look]
  by_cases c : s.look = 0
  · simp only [ite_eq_left c]
    exact h.finish he rfl (by omega)
  · simp only [ite_eq_right c]
    have e1 : (m.words 48 - 1).toNat = s.look - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.g_look]; simp; omega)), h.g_look]; rfl
    have p := h.portStatus k (m.words 48 - 1)
    rw [e1] at p
    have e3 : (place + 3).toNat = e + 3 := by rw [← he]; exact toNat_add_of_le (z := 880) (by simp; omega)
    exact (h.read he p.1 p.2).finish e3 rfl hm

/-! ## The start -/

/-- An address in the driver's own part. -/
theorem Is.address (h : Is w q m s e l n) (k : Known w) {d : UInt64} {D : Nat} (hd : d.toNat = D) (hD : D < 2 ^ 18) :
    (base m + d).toNat = (configOf w).base + D := by
  have := k.base
  rw [UInt64.toNat_add, h.c_base k, hd]; omega

theorem base_lt (k : Known w) {D : Nat} (hD : D < 2 ^ 18) : (configOf w).base + D < 2 ^ 64 := by
  have := k.base; omega

theorem begin_ends (h : Is w q m s 800 [] {}) (k : Known w) {most : Nat} (hm : 845 ≤ most) :
    Ends w q most (begin m) (OdoDrive.Xhci.begin (configOf w) s) := by
  have b := h.c_base k
  have b1 := h.address k (lit 2048) (by decide)
  have b2 := h.address k (lit 2560) (by decide)
  have b3 := h.address k (lit 2112) (by decide)
  have o1 : (low (base m + 2048) + 1).toNat = OdoDrive.Xhci.low ((configOf w).base + 2048) + 1 := by
    have := low_lt ((configOf w).base + 2048)
    rw [UInt64.toNat_add, low_toNat, b1]; simp only [UInt64.reduceToNat]; omega
  have o2 : OdoDrive.Xhci.low ((configOf w).base + 2048) + 1 < 2 ^ 32 := by
    have := k.aligned; unfold OdoDrive.Xhci.low; omega
  have hi : ∀ {D : Nat}, D < 2 ^ 18 → OdoDrive.Xhci.high ((configOf w).base + D) < 2 ^ 32 := fun hD => high_lt (base_lt k hD)
  have sl := k.slots
  exact ((((((((((((((((((h.phase (lit 4)).cycle (lit 1) (by decide)).turn (lit 0) (by decide)).lap (lit 1) (by decide)).look
      h.c_ports).write (lit 800) (lit 0x10038) h.c_slots (by decide) (by omega)).write (lit 803) (lit 0x10030)
      ((low_toNat _).trans (congrArg _ b)) (by decide) (low_lt _)).write (lit 806) (lit 0x10034)
      ((high_toNat _).trans (congrArg _ b)) (by decide) (hi (D := 0) (by decide))).write (lit 809) (lit 0x10018) o1 (by decide)
      o2).write (lit 812) (lit 0x1001c) ((high_toNat _).trans (congrArg _ b1)) (by decide) (hi (by decide))).write (lit 815)
      (lit 0x20038) ((low_toNat _).trans (congrArg _ b2)) (by decide) (low_lt _)).write (lit 818) (lit 0x2003c)
      ((high_toNat _).trans (congrArg _ b2)) (by decide) (hi (by decide))).write (lit 821) (lit 0x20034)
      ((high_toNat _).trans (congrArg _ b3)) (by decide) (hi (by decide))).write (lit 824) (lit 0x20030)
      ((low_toNat _).trans (congrArg _ b3)) (by decide) (low_lt _)).write (lit 827) (lit 0x20028) (lit 1) (by decide)
      (by decide)).write (lit 830) (lit 0x20030) ((low_toNat _).trans (congrArg _ b3)) (by decide) (low_lt _)).write (lit 833)
      (lit 0x20034) ((high_toNat _).trans (congrArg _ b3)) (by decide) (hi (by decide))).write (lit 836) (lit 0x20020)
      (lit 3) (by decide) (by decide)).write (lit 839) (lit 0x10000) (lit 5) (by decide) (by decide)
    |>.read (lit 842) (lit 0x10004) (by decide) |>.finish (lit 845) rfl hm

/-! ### Filling the memory -/

theorem device_toNat (h : Is w q m s e l n) (k : Known w) {a : UInt64} {A : Nat} (ha : a.toNat = A) (hA : A ≤ 32) :
    (device m a).toNat = (configOf w).device A ∧ (configOf w).device A < 2 ^ 64 - 2 ^ 11 := by
  have := k.base
  have := k.slots
  unfold device OdoDrive.Xhci.Config.device
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, Mem.get_eq, h.c_slots, h.c_base k, ha]
  omega

theorem pad_toNat (h : Is w q m s e l n) (k : Known w) {a : UInt64} {A : Nat} (ha : a.toNat = A)
    (hA : A < (configOf w).scratchpads) :
    (base m - m.get 18 (by decide) * (m.get 19 (by decide) - a)).toNat =
      (configOf w).memory.grant.rings.start + (configOf w).page * A := by
  have e1 : (m.words 19 - a).toNat = (configOf w).scratchpads - A := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.c_pads, ha]; omega)), h.c_pads, ha]
  have p : (configOf w).page = (w 18).toNat := rfl
  have t : (configOf w).scratchpads = (w 19).toNat := rfl
  have le : (configOf w).page * ((configOf w).scratchpads - A) ≤ (configOf w).page * (configOf w).scratchpads :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have bf : (configOf w).page * (configOf w).scratchpads ≤ (configOf w).base := by rw [base_eq k.before, p, t]; exact k.before
  have b := k.base
  have e2 : (m.words 18 * (m.words 19 - a)).toNat = (configOf w).page * ((configOf w).scratchpads - A) := by
    rw [UInt64.toNat_mul, e1, h.c_page]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Mem.get_eq, UInt64.reduceToNat]
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e2, h.c_base k]; omega)), e2, h.c_base k]
  have split : (configOf w).page * (configOf w).scratchpads =
      (configOf w).page * ((configOf w).scratchpads - A) + (configOf w).page * A := by
    rw [← Nat.mul_add]; congr 1; omega
  have bs : (configOf w).base = (configOf w).memory.grant.rings.start + (configOf w).page * (configOf w).scratchpads := rfl
  omega

/-- What is in a cell, as two numbers. -/
theorem cell_toNat (h : Is w q m s e l n) (k : Known w) {a : UInt64} {A : Nat} (ha : a.toNat = A) :
    OdoDrive.Xhci.initial (configOf w) A = [OdoDrive.Xhci.low (firstOf m a).toNat, OdoDrive.Xhci.high (firstOf m a).toNat,
      OdoDrive.Xhci.low (secondOf m a).toNat, OdoDrive.Xhci.high (secondOf m a).toNat] := by
  subst ha
  have sl := k.slots
  have dv : (a / 256).toNat = a.toNat / 256 := by rw [UInt64.toNat_div]; rfl
  have md : (a % 256).toNat = a.toNat % 256 := by rw [UInt64.toNat_mod]; rfl
  have lt := Nat.mod_lt a.toNat (show 0 < 256 by decide)
  have two : (2 * (a % 256)).toNat = 2 * (a.toNat % 256) := by
    rw [UInt64.toNat_mul, md]; simp only [UInt64.reduceToNat]; omega
  have two1 : (2 * (a % 256) + 1).toNat = 2 * (a.toNat % 256) + 1 := by
    rw [UInt64.toNat_add, two]; simp only [UInt64.reduceToNat]; omega
  have d0 := fun c : 2 * (a.toNat % 256) ≤ (configOf w).slots => (device_toNat h k two (by omega)).1
  have d1 := fun c : 2 * (a.toNat % 256) + 1 ≤ (configOf w).slots => (device_toNat h k two1 (by omega)).1
  have b0 := h.address k (lit 3072) (by decide)
  have b1 := h.address k (lit 2560) (by decide)
  unfold OdoDrive.Xhci.initial firstOf secondOf
  to_nat [dv, md, two, two1, h.c_slots, h.c_pads, h.c_context]
  by_cases p0 : a.toNat / 256 = 0
  · simp only [ite_eq_left p0]
    by_cases i1 : a.toNat % 256 < 128
    · simp only [ite_eq_left i1]
      have second : (if 2 * (a.toNat % 256) + 1 ≤ (configOf w).slots then (configOf w).device (2 * (a.toNat % 256) + 1) else 0) =
          (if 2 * (a.toNat % 256) + 1 ≤ (configOf w).slots then device m (2 * (a % 256) + 1) else 0).toNat := by
        split
        · next c => exact (d1 c).symm
        · rfl
      rw [← second]
      by_cases i0 : a.toNat % 256 = 0
      · simp only [ite_eq_left i0]
        by_cases p : (configOf w).scratchpads = 0
        · simp only [ite_eq_left p]; rfl
        · simp only [ite_eq_right p]; rw [b0]; rfl
      · simp only [ite_eq_right i0]
        by_cases c : 2 * (a.toNat % 256) ≤ (configOf w).slots
        · simp only [ite_eq_left c]; rw [d0 c]
        · simp only [ite_eq_right c]; rfl
    · simp only [ite_eq_right i1]
      by_cases i2 : a.toNat % 256 = 132
      · simp only [ite_eq_left i2]; rw [b1]; rfl
      · simp only [ite_eq_right i2]
        by_cases i3 : 192 ≤ a.toNat % 256
        · simp only [ite_eq_left i3]
          have n0 : (2 * (a % 256 - 192)).toNat = 2 * (a.toNat % 256 - 192) := by
            rw [UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [md]; exact i3)), md]
            simp only [UInt64.reduceToNat]; omega
          have n1 : (2 * (a % 256 - 192) + 1).toNat = 2 * (a.toNat % 256 - 192) + 1 := by
            rw [UInt64.toNat_add, n0]; simp only [UInt64.reduceToNat]; omega
          have pad : ∀ {x : UInt64} {X : Nat}, x.toNat = X →
              (if x.toNat < (configOf w).scratchpads then base m - m.words 18 * (m.words 19 - x) else 0).toNat =
                if X < (configOf w).scratchpads then (configOf w).memory.grant.rings.start + (configOf w).page * X else 0 := by
            intro x X hx
            rw [hx]
            split
            · next c => exact pad_toNat h k hx c
            · rfl
          rw [pad n0, pad n1]
        · simp only [ite_eq_right i3]; rfl
  · simp only [ite_eq_right p0]
    by_cases c : a.toNat / 256 ≤ (configOf w).slots ∧ a.toNat % 256 < 132 ∧ a.toNat % 256 % ((configOf w).context / 16) = 0
    · have c' : a.toNat / 256 ≤ (configOf w).slots ∧ a.toNat % 256 < 132 ∧ (a % 256 % (m.words 17 / 16)).toNat = 0 := by
        rw [UInt64.toNat_mod, UInt64.toNat_div, md, h.c_context]; exact c
      have r : (base m + 4096 * (a / 256) + 3073).toNat = (configOf w).ring (a.toNat / 256) 0 + 1 := by
        have := k.base
        unfold OdoDrive.Xhci.Config.ring
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.c_base k, dv]; omega
      have al : OdoDrive.Xhci.low ((configOf w).ring (a.toNat / 256) 0) + 1 = OdoDrive.Xhci.low ((configOf w).ring (a.toNat / 256) 0 + 1) ∧
          OdoDrive.Xhci.high ((configOf w).ring (a.toNat / 256) 0) = OdoDrive.Xhci.high ((configOf w).ring (a.toNat / 256) 0 + 1) := by
        have := k.aligned
        unfold OdoDrive.Xhci.Config.ring OdoDrive.Xhci.low OdoDrive.Xhci.high; omega
      simp only [ite_eq_left c, ite_eq_left c']
      rw [r, al.1, al.2]; rfl
    · have c' : ¬ (a.toNat / 256 ≤ (configOf w).slots ∧ a.toNat % 256 < 132 ∧ (a % 256 % (m.words 17 / 16)).toNat = 0) := by
        rw [UInt64.toNat_mod, UInt64.toNat_div, md, h.c_context]; exact c
      simp only [ite_eq_right c, ite_eq_right c']; rfl

theorem fillCell_is (h : Is w q m s e l n) (k : Known w) {place a : UInt64} {hp : place.toNat + 7 ≤ 880} (he : place.toNat = e)
    {A : Nat} (ha : a.toNat = A) (hA : A < 12672) :
    Is w q (fillCell m place a hp) s (e + 7) (l ++ [.store ((configOf w).base + 16 * A) (OdoDrive.Xhci.initial (configOf w) A) 3]) n := by
  have b := k.base
  have at_ : (base m + 16 * a).toNat = (configOf w).base + 16 * A := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.c_base k, ha]; omega
  rw [cell_toNat h k ha]
  exact h.store (hp := hp) he at_ (low_toNat _) (high_toNat _) (low_toNat _) (high_toNat _)
    ⟨low_lt _, high_lt (UInt64.toNat_lt _), low_lt _, high_lt (UInt64.toNat_lt _)⟩

theorem fill_ends (h : Is w q m s 800 [] {}) (k : Known w) {x : UInt64} (hx : x.toNat = s.step) (hf : s.step < (configOf w).fills)
    {most : Nat} (hm : 831 ≤ most) :
    Ends w q most (fill m x) ({ s with step := s.step + 1 },
      OdoDrive.Xhci.store4 ((configOf w).base + 64 * s.step) (fun i => OdoDrive.Xhci.initial (configOf w) (4 * s.step + i)) ++
        [.read OdoDrive.Xhci.usbStatus], []) := by
  have sl := k.slots
  have f : s.step < 3168 := by unfold OdoDrive.Xhci.Config.fills at hf; omega
  have a1 : (x + 1).toNat = s.step + 1 := by rw [UInt64.toNat_add, hx]; simp only [UInt64.reduceToNat]; omega
  have c0 : (4 * x).toNat = 4 * s.step := by rw [UInt64.toNat_mul, hx]; simp only [UInt64.reduceToNat]; omega
  have c : ∀ {i : UInt64} {I : Nat}, i.toNat = I → I < 4 → (4 * x + i).toNat = 4 * s.step + I := fun hi h4 => by
    rw [UInt64.toNat_add, c0, hi]; omega
  have r := fillCell_is (hp := by decide) (fillCell_is (hp := by decide) (fillCell_is (hp := by decide) (fillCell_is (hp := by decide)
    (h.far a1) k (lit 800) c0 (by omega)) k (lit 807) (c (lit 1) (by decide)) (by simp only [UInt64.reduceToNat]; omega)) k (lit 814)
    (c (lit 2) (by decide)) (by simp only [UInt64.reduceToNat]; omega)) k (lit 821) (c (lit 3) (by decide))
    (by simp only [UInt64.reduceToNat]; omega)
  refine (r.read (lit 828) (lit 0x10004) (by decide)).finish (lit 831) ?_ hm
  simp only [OdoDrive.Xhci.store4, List.nil_append, List.cons_append, UInt64.reduceToNat,
    show (configOf w).base + 64 * s.step = (configOf w).base + 16 * (4 * s.step) by omega,
    show (configOf w).base + 16 * (4 * s.step) + 16 = (configOf w).base + 16 * (4 * s.step + 1) by omega,
    show (configOf w).base + 16 * (4 * s.step) + 32 = (configOf w).base + 16 * (4 * s.step + 2) by omega,
    show (configOf w).base + 16 * (4 * s.step) + 48 = (configOf w).base + 16 * (4 * s.step + 3) by omega]
  rfl

/-! ## Giving back -/

theorem freed_tiding (h : Is w q m s e l n) {key : UInt64} {K : Nat} (hK : key.toNat = K) (hk : K < 132) {p : UInt64}
    {hp : p.toNat ≤ 66} :
    (freed m p key hp = m ∧ OdoDrive.Xhci.freed (s.lanes K) = []) ∨
      ∃ c t : UInt64, freed m p key hp = tell m p c t 0 hp ∧ tiding q c.toNat t.toNat (0 : UInt64).toNat = OdoDrive.Xhci.freed (s.lanes K) := by
  unfold freed OdoDrive.Xhci.freed
  to_nat [h.l_mode hK hk]
  split
  · exact .inr ⟨_, _, rfl, by rw [h.l_ticket hK hk]; rfl⟩
  · split
    · exact .inr ⟨_, _, rfl, by rw [h.l_ticket hK hk]; rfl⟩
    · exact .inl ⟨rfl, rfl⟩

theorem fresh_is (h : Is w q m s e l n) {key : UInt64} {K : Nat} (hK : key.toNat = K) :
    Is w q (fresh m key) (s.set K .fresh) e l n := by
  unfold fresh
  split
  · next c =>
    rw [UInt64.lt_iff_toNat_lt, hK] at c
    have c : K < 132 := c
    have r := ((((h.mode hK c (lit 0)).l_set_cycle hK c (lit 1) (by decide)).l_set_ticket hK c (lit 0)).l_set_length hK c
      (lit 0)).l_set_door hK c (lit 0) (by decide)
    simp only [set_set, set_same] at r
    exact r
  · next c =>
    rw [UInt64.lt_iff_toNat_lt, hK] at c
    have c : ¬ K < 132 := c
    have same : s.set K .fresh = s := by
      have : s.lanes K = .fresh := by rw [← h.state]; show (if K < 132 then _ else _) = _; rw [ite_eq_right c]
      unfold State.set
      have f : (fun k => if k = K then Lane.fresh else s.lanes k) = s.lanes := by
        funext j; split
        · next e => rw [e, this]
        · rfl
      rw [f]
    rw [same]; exact h

theorem release_ends (h : Is w q m s 800 [] {}) (k : Known w) {most : Nat} (hm : 806 ≤ most) :
    Ends w q most (release m)
      (let s' := s.set s.step .fresh
       if s.step < 4 * (configOf w).slots + 3 then
        ({ s' with step := s.step + 1 }, [.read OdoDrive.Xhci.usbStatus], OdoDrive.Xhci.freed (s.lanes s.step))
       else ({ s' with phase := OdoDrive.Xhci.resetting }, [.write OdoDrive.Xhci.usbCommand 2, .read OdoDrive.Xhci.usbCommand],
        OdoDrive.Xhci.freed (s.lanes s.step))) := by
  have sl := k.slots
  have st : (m.get 25 (by decide)).toNat = s.step := h.g_step
  have f : Is w q (if m.get 25 (by decide) < 132 then freed m 57 (m.get 25 (by decide)) (by decide) else m) s 800 []
      { a := OdoDrive.Xhci.freed (s.lanes s.step) } := by
    split
    · next c =>
      rw [UInt64.lt_iff_toNat_lt, st] at c
      rcases freed_tiding h (p := 57) (hp := by decide) st c with ⟨e1, e2⟩ | ⟨c, t, e1, e2⟩
      · rw [e1, e2]; exact h
      · rw [e1]; exact h.tell57 e2
    · next c =>
      rw [UInt64.lt_iff_toNat_lt, st] at c
      have c : ¬ s.step < 132 := c
      have : s.lanes s.step = .fresh := by
        have : (stateOf m.words).lanes s.step = Lane.fresh := by
          show (if s.step < 132 then _ else _) = _; rw [ite_eq_right c]
        rwa [h.state] at this
      rw [this]; exact h
  have g := fresh_is f st
  have lim : (4 * m.words 14 + 3).toNat = 4 * (configOf w).slots + 3 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, h.c_slots]; simp only [UInt64.reduceToNat]; omega
  unfold release
  dsimp only
  generalize fresh (if m.get 25 (by decide) < 132 then freed m 57 (m.get 25 (by decide)) (by decide) else m)
    (m.get 25 (by decide)) = m2 at g ⊢
  have st : (m.words 25).toNat = s.step := h.g_step
  to_nat [lim, st]
  by_cases c : s.step < 4 * (configOf w).slots + 3
  · simp only [ite_eq_left c]
    have a1 : (m.words 25 + 1).toNat = s.step + 1 := by rw [UInt64.toNat_add, st]; simp only [UInt64.reduceToNat]; omega
    exact ((g.far a1).read (lit 800) (lit 0x10004) (by decide)).finish (lit 803) (by rw [all_a]; rfl) (by omega)
  · simp only [ite_eq_right c]
    exact (((g.phase (lit 1)).write (lit 800) (lit 0x10000) (lit 2) (by decide) (by decide)).read (lit 803) (lit 0x10000)
      (by decide)).finish (lit 806) (by rw [all_a]; rfl) hm

/-! ## What the controller says of itself -/

theorem eventAt_toNat (h : Is w q m s e l n) (k : Known w) {t : UInt64} {T : Nat} (ht : t.toNat = T) (hT : T < 32) :
    (eventAt m t).toNat = (configOf w).event T := by
  have := k.base
  unfold eventAt OdoDrive.Xhci.Config.event
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.c_base k, ht]; omega

theorem Is.turn_lt (h : Is w q m s e l n) : s.turn < 32 := by rw [← h.g_turn]; omega

theorem Is.g_turn' (h : Is w q m s e l n) : (m.words 45 % 32).toNat = s.turn := by rw [UInt64.toNat_mod]; exact h.g_turn

theorem status_ends (h : Is w q m s 800 [] {}) (k : Known w) (v : UInt64) {most : Nat} (hm : 845 ≤ most) :
    Ends w q most (status m v) (OdoDrive.Xhci.status (configOf w) s v.toNat) := by
  have sl := k.slots
  have fl : ((m.words 14 + 1) * 96).toNat = (configOf w).fills := by
    unfold OdoDrive.Xhci.Config.fills
    simp only [UInt64.toNat_mul, UInt64.toNat_add, UInt64.reduceToNat, h.c_slots]; omega
  unfold status OdoDrive.Xhci.status
  to_nat [h.g_phase, h.g_step, fl, set_eq (v := v) (p := 1) 0 rfl, set_eq (v := v) (p := 2048) 11 rfl,
    set_eq (v := v) (p := 4) 2 rfl, set_eq (v := v) (p := 4096) 12 rfl]
  by_cases p0 : s.phase = 0
  · simp only [ite_eq_left p0]
    by_cases c : bit v.toNat 0 = true
    · simp only [ite_eq_left c]; exact release_ends h k (by omega)
    · simp only [ite_eq_right c]; exact again_ends h (by omega) rfl
  simp only [ite_eq_right p0]
  by_cases p2 : s.phase = 2
  · simp only [ite_eq_left p2]
    by_cases c : bit v.toNat 11 = true
    · simp only [ite_eq_left c]; exact again_ends h (by omega) rfl
    · simp only [ite_eq_right c]
      exact ((h.phase (lit 3)).far (lit 0)).ask (lit 0x10004) (by decide) rfl (by omega)
  simp only [ite_eq_right p2]
  by_cases p3 : s.phase = 3
  · simp only [ite_eq_left p3]
    by_cases c : s.step < (configOf w).fills
    · simp only [ite_eq_left c]; exact fill_ends h k h.g_step c (by omega)
    · simp only [ite_eq_right c]; exact begin_ends h k hm
  simp only [ite_eq_right p3]
  by_cases p4 : s.phase = 4 ∧ bit v.toNat 0 = true
  · simp only [ite_eq_left p4]; exact again_ends h (by omega) rfl
  simp only [ite_eq_right p4]
  by_cases p5 : s.phase = 4 ∨ s.phase = 5
  · simp only [ite_eq_left p5]
    by_cases c : bit v.toNat 0 = true ∨ bit v.toNat 2 = true ∨ bit v.toNat 12 = true
    · simp only [ite_eq_left c]; exact fail_ends h (by omega)
    · simp only [ite_eq_right c]
      have g := ((h.phase (lit 5)).batch (lit 32)).rest (lit never)
      have ev := eventAt_toNat (((g.write (hp := by decide) (lit 800) (lit 0x10004) (lit 0x18) (by decide) (by decide)).write (hp := by decide)
        (lit 803) (lit 0x20020) (lit 3) (by decide) (by decide))) k h.g_turn' h.turn_lt
      exact (((g.write (lit 800) (lit 0x10004) (lit 0x18) (by decide) (by decide)).write
        (lit 803) (lit 0x20020) (lit 3) (by decide) (by decide)).load (lit 806) ev).finish (lit 809) rfl (by omega)
  · simp only [ite_eq_right p5]; exact h.quiet rfl (by omega)

end OdoDrive.Core.Xhci
