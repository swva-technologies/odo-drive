-- SPDX-License-Identifier: MIT
import OdoDrive.Nvme.Driver.Refinement.Words

/-!
# The NVMe driver's core: failure and the start

Each function of the core ends with the answer of the function of the specification that has the same name.
-/

namespace OdoDrive.Core.Nvme

open OdoDrive.Nvme (Config State Slot Answer Job configOf stateOf closed tickets)

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat}

theorem later_now (h : Is w m s e l n) (x : UInt64) : (later (now m) x).toNat = OdoDrive.Nvme.later s.now x.toNat := by
  rw [later_toNat]; unfold now; rw [Mem.get_eq]; exact congrArg (OdoDrive.Nvme.later · x.toNat) h.g_now

/-- A field of a word. -/
theorem bits_toNat {v a b : UInt64} (low count : Nat) (ha : a.toNat = 2 ^ low) (hb : b.toNat = 2 ^ count) :
    (v / a % b).toNat = bits v.toNat low count := by
  unfold bits; rw [UInt64.toNat_mod, UInt64.toNat_div, ha, hb]

theorem bits0_toNat {v b : UInt64} (count : Nat) (hb : b.toNat = 2 ^ count) : (v % b).toNat = bits v.toNat 0 count := by
  unfold bits; rw [UInt64.toNat_mod, hb, Nat.pow_zero, Nat.div_one]

theorem bits_lt (v low count : Nat) : bits v low count < 2 ^ count := Nat.mod_lt _ (Nat.two_pow_pos _)

/-! ## The end -/

theorem halt_ends (h : Is w m s 96 [] n) {step : UInt64} {S : Nat} (hS : step.toNat = S) (bS : S ≤ 7) :
    Ends w q (halt m step) (OdoDrive.Nvme.halt (configOf w) s S) := by
  have g := h.tell (k := 3) h.g_since (lit 0)
  exact ((((((g.far hS (by omega) (fun _ => bS)).phase (lit 1) (fun x => by cases x)).rest (later_now h 10000)).write (lit 96) (by decide) (lit 0x14)
    (lit 0x460000) (by decide) (by decide)).read (lit 99) (by decide)).finish (lit 102) rfl)

theorem fail_ends (h : Is w m s 96 [] n) : Ends w q (fail m) (OdoDrive.Nvme.fail (configOf w) s) := halt_ends h (lit 1) (by decide)

theorem unfit_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) {found : UInt64} {F : Nat} (hF : found.toNat = F) :
    Ends w q (unfit m found) (OdoDrive.Nvme.refuse s F) := by
  obtain ⟨_, _⟩ := n; cases hn
  exact (((((h.far (lit 0) (by decide) (fun _ => by decide)).phase (lit 7) (fun x => by cases x)).rest (lit never)).found hF).write (lit 96) (by decide)
    (lit 0x14) (lit 0x460000) (by decide) (by decide)).finish (lit 99) rfl

/-! ## Commands -/

/-- The words of an admin command. -/
theorem order_toNat (h : Is w m s e l n) (k : Known w) {x : UInt64} {N : Nat} (hN : x.toNat = N) (bN : N ≤ 4) :
    let start := m.words 8
    let kind : UInt64 := if x < 2 then 6 else if x = 2 then 9 else if x = 3 then 5 else 1
    let number := if x < 4 then x else 4
    let address := if x = 0 then start + 16384 else if x = 1 then start + 20480 else if x = 2 then 0 else if x = 3 then start + 12288
      else start + 8192
    let a := if x = 0 then 1 else if x = 1 then 0 else if x = 2 then 7 else 1 + 65536 * (m.words 16 - 1)
    let b : UInt64 := if x < 3 then 0 else if x = 3 then 3 else 0x10001
    [(kind + 65536 * number).toNat, (if x = 1 then (1 : UInt64) else 0).toNat, (0 : UInt64).toNat, (0 : UInt64).toNat, (0 : UInt64).toNat,
      (0 : UInt64).toNat, (low address).toNat, (high address).toNat, (0 : UInt64).toNat, (0 : UInt64).toNat, a.toNat, b.toNat, (0 : UInt64).toNat,
      (0 : UInt64).toNat, (0 : UInt64).toNat, (0 : UInt64).toNat] = (configOf w).order N := by
  have ks := k.start
  have kd := k.depth
  have cs := h.c_start
  have cd := h.c_depth
  have d : (1 + 65536 * (m.words 16 - 1)).toNat = 1 + 2 ^ 16 * ((configOf w).depth - 1) := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega)), cd]
    simp only [UInt64.reduceToNat]; omega
  have add : ∀ y : UInt64, y.toNat ≤ 2 ^ 20 → (m.words 8 + y).toNat = (configOf w).memory.grant.rings.start + y.toNat := fun y hy => by
    rw [UInt64.toNat_add, cs]; omega
  have c : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 := by omega
  rcases c with rfl | rfl | rfl | rfl | rfl
  · obtain rfl : x = 0 := UInt64.toNat_inj.mp hN
    have a := add 16384 (by decide)
    simp only [UInt64.reduceToNat] at a
    simp only [OdoDrive.Nvme.Config.order, OdoDrive.Nvme.order, OdoDrive.Nvme.Config.about, ← a, ← low_toNat, ← high_toNat, ite_true]
    rfl
  · obtain rfl : x = 1 := UInt64.toNat_inj.mp hN
    have a := add 20480 (by decide)
    simp only [UInt64.reduceToNat] at a
    simp only [OdoDrive.Nvme.Config.order, OdoDrive.Nvme.order, OdoDrive.Nvme.Config.space, ← a, ← low_toNat, ← high_toNat]
    rfl
  · obtain rfl : x = 2 := UInt64.toNat_inj.mp hN
    rfl
  · obtain rfl : x = 3 := UInt64.toNat_inj.mp hN
    have a := add 12288 (by decide)
    simp only [UInt64.reduceToNat] at a
    simp only [OdoDrive.Nvme.Config.order, OdoDrive.Nvme.order, OdoDrive.Nvme.Config.done, ← a, ← low_toNat, ← high_toNat, ← d]
    rfl
  · obtain rfl : x = 4 := UInt64.toNat_inj.mp hN
    have a := add 8192 (by decide)
    simp only [UInt64.reduceToNat] at a
    simp only [OdoDrive.Nvme.Config.order, OdoDrive.Nvme.order, OdoDrive.Nvme.Config.queue, ← a, ← low_toNat, ← high_toNat, ← d]
    rfl

theorem order_lt (k : Known w) (N : Nat) : ∀ x ∈ (configOf w).order N, x < 2 ^ 32 := by
  have ks := k.start
  have kd := k.depth
  have lo := low_lt
  have hi : ∀ y, y ≤ 2 ^ 20 → OdoDrive.Nvme.high ((configOf w).memory.grant.rings.start + y) < 2 ^ 32 := fun y hy => high_lt (by omega)
  unfold OdoDrive.Nvme.Config.order OdoDrive.Nvme.order OdoDrive.Nvme.Config.about OdoDrive.Nvme.Config.space OdoDrive.Nvme.Config.done
    OdoDrive.Nvme.Config.queue
  repeat' split
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | exact lo _ | exact hi _ (by decide) | decide | omega

theorem send_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) {x step : UInt64} {N S : Nat} (hN : x.toNat = N) (bN : N ≤ 4)
    (hS : step.toNat = S) (bS : S ≤ 7) : Ends w q (send m x step) (OdoDrive.Nvme.send (configOf w) s N S) := by
  obtain ⟨_, _⟩ := n; cases hn
  have ks := k.start
  have at_ : (m.words 8 + 64 * x).toNat = (configOf w).adminQueue + 64 * N := by
    unfold OdoDrive.Nvme.Config.adminQueue
    rw [UInt64.toNat_add, UInt64.toNat_mul, h.c_start, hN]; simp only [UInt64.reduceToNat]; omega
  have n1 : (x + 1).toNat = N + 1 := by rw [UInt64.toNat_add, hN]; simp only [UInt64.reduceToNat]; omega
  have b1 := h.bell k (lit 1) (by decide)
  have b0 := h.bell k (lit 0) (by decide)
  have lm := later_now h (m.words 19)
  rw [h.c_limit] at lm
  have h' := (((h.far hS (by omega) (fun _ => bS)).phase (lit 5) (fun _ => bS)).rest (later_now h 1000)).due lm
  have e : x = 0 ↔ N = 0 := by rw [← UInt64.toNat_inj, hN]; rfl
  unfold send OdoDrive.Nvme.send Config.heard
  dsimp only
  by_cases z : N = 0
  · rw [ite_eq_left (e.mpr z), ite_eq_left z]
    exact ((h'.store (lit 96) (by decide) (hp := by decide) at_ (order_toNat h k hN bN) (order_lt k N)).write (lit 115) (by decide)
      (hp := by decide) b0.1 n1 b0.2 (by omega)).finish (lit 118) rfl
  · rw [ite_eq_right (mt e.mp z), ite_eq_right z]
    exact (((h'.write (lit 96) (by decide) (hp := by decide) b1.1 hN b1.2 (by omega)).store (lit 99) (by decide) (hp := by decide) at_
      (order_toNat h k hN bN) (order_lt k N)).write (lit 118) (by decide) (hp := by decide) b0.1 n1 b0.2 (by omega)).finish (lit 121) rfl

theorem enable_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) : Ends w q (enable m) (OdoDrive.Nvme.enable (configOf w) s) := by
  obtain ⟨_, _⟩ := n; cases hn
  have ks := k.start
  have lm := later_now h (m.words 18)
  rw [h.c_patience] at lm
  have d : (m.words 8 + 4096).toNat = (configOf w).adminDone := by
    unfold OdoDrive.Nvme.Config.adminDone; rw [UInt64.toNat_add, h.c_start]; simp only [UInt64.reduceToNat]; omega
  have a : (m.words 8).toNat = (configOf w).adminQueue := h.c_start
  have ld : (low (m.words 8 + 4096)).toNat = OdoDrive.Nvme.low (configOf w).adminDone := by rw [low_toNat, d]
  have hd : (high (m.words 8 + 4096)).toNat = OdoDrive.Nvme.high (configOf w).adminDone := by rw [high_toNat, d]
  have la : (low (m.words 8)).toNat = OdoDrive.Nvme.low (configOf w).adminQueue := by rw [low_toNat, a]
  have ha : (high (m.words 8)).toNat = OdoDrive.Nvme.high (configOf w).adminQueue := by rw [high_toNat, a]
  exact ((((((((((h.far (lit 0) (by decide) (fun _ => by decide)).phase (lit 4) (fun x => by cases x)).rest (later_now h 1000)).due lm).write (lit 96)
    (by decide) (hp := by decide) (lit 0x24) (lit 0xf000f) (by decide) (by decide)).write (lit 99) (by decide) (hp := by decide) (lit 0x28) la (by decide)
    (low_lt _)).write (lit 102) (by decide) (hp := by decide) (lit 0x2c) ha (by decide) (high_lt (a ▸ UInt64.toNat_lt _))).write (lit 105) (by decide)
    (hp := by decide) (lit 0x30) ld (by decide) (low_lt _)).write (lit 108) (by decide) (hp := by decide) (lit 0x34) hd (by decide)
    (high_lt (d ▸ UInt64.toNat_lt _))).write (lit 111) (by decide) (hp := by decide) (lit 0x14) (lit 0x460001) (by decide) (by decide)).finish (lit 114) rfl

/-! ## The talk -/

theorem number_toNat {x : UInt64} {S : Nat} (hS : x.toNat = S) : (number x).toNat = OdoDrive.Nvme.number S := by
  unfold number OdoDrive.Nvme.number
  to_nat [hS]
  split
  · rfl
  · split
    · rfl
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega)), hS]; rfl

theorem first_toNat {x : UInt64} (hS : x.toNat = s.step) (c : Config) : (first x).toNat = (c.look s).2.2 := by
  unfold first OdoDrive.Nvme.Config.look
  to_nat [hS]
  repeat' split
  all_goals first | rfl | contradiction

theorem place_toNat (h : Is w m s e l n) (k : Known w) {x : UInt64} (hS : x.toNat = s.step) : (place m x).toNat = ((configOf w).look s).1 := by
  have ks := k.start
  have b := h.bounded.step
  have nb : (number x).toNat ≤ 2 ^ 20 := by rw [number_toNat hS]; unfold OdoDrive.Nvme.number; repeat' split
                                            all_goals omega
  have ne := number_toNat hS
  have f := h.g_found
  unfold place OdoDrive.Nvme.Config.look OdoDrive.Nvme.Config.about OdoDrive.Nvme.Config.space OdoDrive.Nvme.Config.adminDone
  to_nat [hS]
  repeat' split
  all_goals first
    | contradiction
    | simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, h.c_start, UInt64.reduceToNat, f, ne] at *; omega

theorem looks_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) {x : UInt64} (hS : x.toNat = s.step) :
    Ends w q (looks m x) (s, [(configOf w).looks s], []) := by
  obtain ⟨_, _⟩ := n; cases hn
  have c : (if x = 1 then (1 : UInt64) else if x = 3 then 8 else if x = 4 then 1 else 4).toNat = ((configOf w).look s).2.1 := by
    unfold OdoDrive.Nvme.Config.look
    to_nat [hS]
    repeat' split
    all_goals first | rfl | contradiction
  have b : ((configOf w).look s).2.1 ≤ 16 ∧ ((configOf w).look s).2.2 < ((configOf w).look s).2.1 := by
    unfold OdoDrive.Nvme.Config.look
    repeat' split
    all_goals exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  exact (h.load (lit 96) (by decide) (hp := by decide) (place_toNat h k hS) c (first_toNat hS _) b.1 b.2).finish (lit 99) rfl

theorem answered_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (ph : s.phase = 5) (a b : UInt64) :
    Ends w q (answered m a b) (OdoDrive.Nvme.answered (configOf w) s a.toNat b.toNat) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  have t := h.bounded.talk ph
  have nb : OdoDrive.Nvme.number s.step ≤ 4 := by unfold OdoDrive.Nvme.number; repeat' split
                                                  all_goals omega
  have ne := number_toNat h.g_step
  have s1 : (m.words 31 + 1).toNat = s.step + 1 := by rw [UInt64.toNat_add, h.g_step]; simp only [UInt64.reduceToNat]; omega
  unfold answered OdoDrive.Nvme.answered
  dsimp only
  to_nat [h.g_step, ne, set_eq (v := b) (p := 65536) 16 rfl, bits0_toNat (v := b) (b := 65536) 16 rfl, bits_toNat (v := a) (a := 65536) (b := 65536) 16 16 rfl rfl,
    bits_toNat (v := b) (a := 131072) (b := 2048) 17 11 rfl rfl, Bool.not_eq_true]
  by_cases c1 : bit b.toNat 16 = false
  · rw [ite_eq_left c1, ite_eq_left c1]; exact h.quiet rfl
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c2 : ¬ bits b.toNat 0 16 = OdoDrive.Nvme.number s.step ∨ ¬ bits a.toNat 16 16 = 0 ∨ ¬ bits b.toNat 17 11 = 0
  · rw [ite_eq_left c2, ite_eq_left c2]; exact fail_ends h
  rw [ite_eq_right c2, ite_eq_right c2]
  by_cases c3 : s.step = 0 ∨ s.step = 2
  · rw [ite_eq_left c3, ite_eq_left c3]; exact looks_ends (h.far s1 (by omega) (fun _ => by omega)) rfl k s1
  rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : s.step = 7
  · rw [ite_eq_left c4, ite_eq_left c4]
    have b1 := h.bell k (lit 1) (by decide)
    have kd := k.depth
    exact (((((((((h.far (lit 0) (by decide) (fun _ => by decide)).phase (lit 6) (fun x => by cases x)).rest (later_now h 1000000)).due (lit never)).head (lit 0)
      kd.1).turn (lit 1) (by decide)).owed (lit 0)).tail (lit 0) kd.1).write (lit 96) (by decide) (hp := by decide) b1.1 (lit 5) b1.2 (by decide)).finish
      (lit 99) rfl
  rw [ite_eq_right c4, ite_eq_right c4]
  have n3 : OdoDrive.Nvme.number s.step ≤ 3 := by unfold OdoDrive.Nvme.number; repeat' split
                                                  all_goals omega
  have n1 : (number (m.words 31) + 1).toNat = OdoDrive.Nvme.number s.step + 1 := by rw [UInt64.toNat_add, ne]; simp only [UInt64.reduceToNat]; omega
  exact send_ends h rfl k n1 (by omega) s1 (by omega)

theorem mostOf_toNat (v : UInt64) : (mostOf v).toNat = OdoDrive.Nvme.mostOf v.toNat ∧ OdoDrive.Nvme.mostOf v.toNat ≤ 2 ^ 20 := by
  unfold mostOf OdoDrive.Nvme.mostOf
  have b := bits_toNat (v := v) (a := 256) (b := 256) 8 8 rfl rfl
  dsimp only
  generalize v / 256 % 256 = x at b ⊢
  to_nat [b]
  by_cases c : bits v.toNat 8 8 = 0 ∨ 8 ≤ bits v.toNat 8 8
  · rw [ite_eq_left c, ite_eq_left c]; exact ⟨rfl, Nat.le_refl _⟩
  · rw [ite_eq_right c, ite_eq_right c]
    have p : 2 ^ bits v.toNat 8 8 ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [UInt64.toNat_shiftLeft, b, Nat.mod_eq_of_lt (show bits v.toNat 8 8 < 64 by omega), Nat.shiftLeft_eq]
    simp only [UInt64.reduceToNat]; omega

/-- The words that the caller read. -/
def seen (w : Nat → UInt64) (count : Nat) : List Nat := (List.range count).map fun i => (w (68 + i)).toNat

theorem talked_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (ph : s.phase = 5) {count : UInt64} (bc : count.toNat ≤ 8) :
    Ends w q (talked m count) (OdoDrive.Nvme.talked (configOf w) s (seen w count.toNat)) := by
  have f := fun j hj => h.fixed j hj
  have f68 := f 68 (by unfold Fixed; omega)
  have f69 := f 69 (by unfold Fixed; omega)
  have f70 := f 70 (by unfold Fixed; omega)
  have f71 := f 71 (by unfold Fixed; omega)
  have f74 := f 74 (by unfold Fixed; omega)
  have cs : count.toNat = 0 ∨ count.toNat = 1 ∨ count.toNat = 2 ∨ count.toNat = 3 ∨ count.toNat = 4 ∨ count.toNat = 5 ∨ count.toNat = 6 ∨
    count.toNat = 7 ∨ count.toNat = 8 := by omega
  unfold talked OdoDrive.Nvme.talked
  dsimp only
  to_nat [h.g_step, f68, f69, f70, f71, f74]
  by_cases c1 : s.step = 1
  · rw [ite_eq_left c1, ite_eq_left c1]
    rcases cs with c | c | c | c | c | c | c | c | c <;> rw [c] <;> first | exact fail_ends h | skip
    have mo := mostOf_toNat (w 68)
    exact send_ends (h.most mo.1 mo.2) hn k (lit 1) (by decide) (lit 2) (by decide)
  rw [ite_eq_right c1, ite_eq_right c1]
  by_cases c3 : s.step = 3
  · rw [ite_eq_left c3, ite_eq_left c3]
    rcases cs with c | c | c | c | c | c | c | c | c <;> rw [c] <;> first | exact fail_ends h | skip
    show Ends w q (if ¬ (w 74 / 2097152 % 4).toNat = 0 then _ else _) (if ¬ bits (w 74).toNat 21 2 = 0 then _ else _)
    rw [bits_toNat (v := w 74) (a := 2097152) (b := 4) 21 2 rfl rfl]
    by_cases x : ¬ bits (w 74).toNat 21 2 = 0
    · rw [ite_eq_left x, ite_eq_left x]; exact unfit_ends h hn (lit 0)
    rw [ite_eq_right x, ite_eq_right x]
    have bl : (low (w 68) + 4294967296 * low (w 69)).toNat = OdoDrive.wide (OdoDrive.Nvme.low (w 68).toNat) (OdoDrive.Nvme.low (w 69).toNat) := by
      have h1 := low_lt (w 68).toNat
      have h2 := low_lt (w 69).toNat
      unfold OdoDrive.wide
      rw [UInt64.toNat_add, UInt64.toNat_mul, low_toNat, low_toNat]; simp only [UInt64.reduceToNat]; omega
    exact looks_ends (((h.far (lit 4) (by decide) (fun _ => by decide)).blocks bl).found (bits_toNat (v := w 74) (a := 65536) (b := 16) 16 4 rfl rfl)) hn k (lit 4)
  rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : s.step = 4
  · rw [ite_eq_left c4, ite_eq_left c4]
    rcases cs with c | c | c | c | c | c | c | c | c <;> rw [c] <;> first | exact fail_ends h | skip
    have fo : (w 68 % 16777216).toNat = bits (w 68).toNat 0 24 := bits0_toNat 24 rfl
    have f1 : (w 68 % 16777216 % 65536).toNat = bits (w 68).toNat 0 16 := by
      rw [UInt64.toNat_mod, fo]; unfold bits; simp only [UInt64.reduceToNat]; omega
    have f2 : (w 68 % 16777216 / 65536).toNat = bits (w 68).toNat 16 8 := by
      rw [UInt64.toNat_div, fo]; unfold bits; simp only [UInt64.reduceToNat]; omega
    show Ends w q (if (w 68 % 16777216 % 65536).toNat = 0 ∧ (w 68 % 16777216 / 65536).toNat = (m.words 15).toNat then _ else _)
      (if bits (w 68).toNat 0 16 = 0 ∧ bits (w 68).toNat 16 8 = (configOf w).chip.shift then _ else _)
    rw [f1, f2, h.c_shift]
    by_cases x : bits (w 68).toNat 0 16 = 0 ∧ bits (w 68).toNat 16 8 = (configOf w).chip.shift
    · rw [ite_eq_left x, ite_eq_left x]; exact send_ends (h.found fo) hn k (lit 2) (by decide) (lit 5) (by decide)
    · rw [ite_eq_right x, ite_eq_right x]; exact unfit_ends h hn fo
  rw [ite_eq_right c4, ite_eq_right c4]
  rcases cs with c | c | c | c | c | c | c | c | c <;> rw [c] <;> first | exact fail_ends h | exact answered_ends h hn k ph _ _

end OdoDrive.Core.Nvme
