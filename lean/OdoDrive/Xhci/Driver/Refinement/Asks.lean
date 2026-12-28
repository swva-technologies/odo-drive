-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Refinement.Start

/-!
# The xHCI driver's core: commands and requests
-/

namespace OdoDrive.Core.Xhci

open OdoDrive.Xhci (Config State Lane Shape Answer Work configOf stateOf laneOf closed tickets Allowed)

variable {w : Nat → UInt64} {q : Work} {m : M} {s : State} {e : Nat} {l : List Action} {n : Tidings}

/-! ## Commands -/

theorem Is.cycle_lt (h : Is w q m s e l n) : s.cycle < 2 := by rw [← h.g_cycle]; omega

theorem Is.g_cycle' (h : Is w q m s e l n) : (m.words 44 % 2).toNat = s.cycle := by rw [UInt64.toNat_mod]; exact h.g_cycle

theorem add_place {p d : UInt64} {E D : Nat} (he : p.toNat = E) (hd : d.toNat = D) (h : E + D ≤ 880) : (p + d).toNat = E + D := by
  subst he hd; exact toNat_add_of_le (z := 880) (by simpa using h)

theorem low_add {b d : Nat} (hb : b % 64 = 0) (hd : d < 64) (D : Nat) (hD : D % 64 = 0) :
    OdoDrive.Xhci.low (b + D) + d < 2 ^ 32 := by unfold OdoDrive.Xhci.low; omega

theorem command_ends (h : Is w q m s e (OdoDrive.Xhci.contexts (configOf w) s) n) (k : Known w) {place : UInt64}
    {hp : place.toNat ≤ 860} (he : place.toNat = e) {most : Nat} (hm : e + 17 ≤ most) :
    Ends w q most (command m place hp) ((OdoDrive.Xhci.send (configOf w) s).1, (OdoDrive.Xhci.send (configOf w) s).2, n.all) := by
  have b := k.base
  have al := k.aligned
  have b1 := h.address k (lit 2048) (by decide)
  have b2 := h.address k (lit 2064) (by decide)
  have hc := h.g_cycle'
  have hl := h.cycle_lt
  have hk := h.bounded.kind
  have hs := h.bounded.slot
  have oc : (other (m.words 44 % 2)).toNat = 1 - s.cycle := by rw [other_toNat (by rw [hc]; exact hl), hc]
  have p7 := add_place (d := 7) (D := 7) he rfl (by omega)
  have p14 := add_place (d := 14) (D := 14) he rfl (by omega)
  have p17 := add_place (d := 17) (D := 17) he rfl (by omega)
  have a : (if m.words 30 = 9 ∨ m.words 30 = 10 ∨ m.words 30 = 15 then 0 else base m + 4096 * m.words 31).toNat =
      if s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15 then 0 else (configOf w).input s.slot := by
    to_nat [h.g_kind]
    by_cases c : s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15
    · simp only [ite_eq_left c]; rfl
    · simp only [ite_eq_right c]
      unfold OdoDrive.Xhci.Config.input
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.c_base k, h.g_slot]; omega
  have f1 : (6146 + other (m.words 44 % 2)).toNat = OdoDrive.Xhci.last 6 2 (1 - s.cycle) := by
    rw [UInt64.toNat_add, oc]; unfold OdoDrive.Xhci.last; simp only [UInt64.reduceToNat]; omega
  have tk : (4 * m.words 31 + m.words 33 % 4).toNat = 4 * s.slot + s.cleared % 4 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat, h.g_slot, h.g_cleared]; omega
  have tg : (if m.words 30 = 15 then of m (4 * m.words 31 + m.words 33 % 4) 4 (by decide) % 32 else 0).toNat = s.target := by
    unfold State.target
    to_nat [h.g_kind]
    by_cases c : s.kind = 15
    · simp only [ite_eq_left c]
      have := h.l_door tk (by omega)
      rw [UInt64.toNat_mod]; simp only [UInt64.reduceToNat]; omega
    · simp only [ite_eq_right c]; rfl
  have ts : s.target < 32 := by unfold State.target; split <;> omega
  have f2 : (1024 * m.words 30 + m.words 44 % 2 + 65536 * (if m.words 30 = 15 then of m (4 * m.words 31 + m.words 33 % 4) 4 (by decide) % 32 else 0) +
      16777216 * m.words 31).toNat = OdoDrive.Xhci.last s.kind 0 s.cycle + 2 ^ 16 * s.target + 2 ^ 24 * s.slot := by
    unfold OdoDrive.Xhci.last
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, hc, h.g_kind, h.g_slot, tg]; omega
  have small : ∀ {x : Nat}, x = (if s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15 then 0 else (configOf w).input s.slot) → x < 2 ^ 64 := by
    intro x hx; rw [hx, ← a]; exact UInt64.toNat_lt _
  have r := (((((h.work (lit 1)).cycle oc (by omega)).store (hp := by omega) he b2 ((low_toNat _).trans (congrArg _ b1))
      ((high_toNat _).trans (congrArg _ b1)) (lit 0) f1 ⟨low_lt _, high_lt (by simp only [UInt64.reduceToNat]; omega), by decide,
        by unfold OdoDrive.Xhci.last; omega⟩).store (hp := by omega) p7 b1 ((low_toNat _).trans (congrArg _ a)) ((high_toNat _).trans (congrArg _ a))
      (lit 0) f2 ⟨low_lt _, high_lt (small rfl), by decide, by unfold OdoDrive.Xhci.last; omega⟩).write (hp := by omega) p14 (lit 0x30000)
      (lit 0) (by decide) (by decide)).finish p17 rfl hm
  have same : (OdoDrive.Xhci.send (configOf w) s).2 = OdoDrive.Xhci.contexts (configOf w) s ++ _ := rfl
  rw [same]
  simp only [List.append_assoc] at r
  exact r

theorem ring_toNat (h : Is w q m s e l n) (k : Known w) {N E : Nat} (hN : N ≤ 32) (hE : E < 4) {x y : UInt64} (hx : x.toNat = N)
    (hy : y.toNat = E) : (base m + 4096 * x + 3072 + 64 * y).toNat = (configOf w).ring N E := by
  have := k.base
  unfold OdoDrive.Xhci.Config.ring
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.c_base k, hx, hy]; omega

theorem ring_facts (k : Known w) {N E : Nat} (hN : N ≤ 32) (hE : E < 4) :
    (configOf w).ring N E % 64 = 0 ∧ (configOf w).ring N E < 2 ^ 64 - 64 ∧ OdoDrive.Xhci.low ((configOf w).ring N E) + 1 < 2 ^ 32 := by
  have := k.base
  have := k.aligned
  unfold OdoDrive.Xhci.Config.ring OdoDrive.Xhci.low; omega

theorem Is.l_cycle' (h : Is w q m s e l n) {key : UInt64} {K : Nat} (hK : key.toNat = K) (hk : K < 132) :
    (of m key 1 (by decide) % 2).toNat = (s.lanes K).cycle ∧ (s.lanes K).cycle < 2 := by
  have := h.l_cycle hK hk
  exact ⟨by rw [UInt64.toNat_mod]; exact this, by omega⟩

theorem endpoint_is (h : Is w q m s e l n) (k : Known w) {place address key interval packet type burst : UInt64}
    {hp : place.toNat + 14 ≤ 880} (he : place.toNat = e) {A N E : Nat} {p : OdoDrive.Xhci.Endpoint} (hA : address.toNat = A) (hA' : A < 2 ^ 64 - 16)
    (hN : N ≤ 32) (hE : E < 3)
    (hK : key.toNat = 4 * N + E) (hI : interval.toNat = p.interval) (hP : packet.toNat = p.packet) (hT : type.toNat = p.type)
    (hB : burst.toNat = p.burst) :
    Is w q (endpoint m place address key interval packet type burst hp) s (e + 14)
      (l ++ (configOf w).endpoint A N E p (s.lanes (4 * N + E)).cycle) n := by
  have r := ring_toNat h k hN (show E < 4 by omega) (x := key / 4) (y := key % 4)
    (by rw [UInt64.toNat_div, hK]; simp only [UInt64.reduceToNat]; omega) (by rw [UInt64.toNat_mod, hK]; simp only [UInt64.reduceToNat]; omega)
  obtain ⟨r1, r2, r3⟩ := ring_facts k hN (show E < 4 by omega)
  obtain ⟨c1, c2⟩ := h.l_cycle' hK (by omega)
  have p7 := add_place (d := 7) (D := 7) he rfl (by omega)
  have i1 : (65536 * (interval % 256)).toNat = 65536 * (p.interval % 256) := by
    simp only [UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat, hI]; omega
  have pk : (if type = 2 ∨ type = 6 then 3072 else 65536 * (packet % 65536) + 8).toNat =
      if p.type = 2 ∨ p.type = 6 then 3072 else 65536 * (p.packet % 65536) + 8 := by
    to_nat [hT]
    split
    · rfl
    · simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat, hP]; omega
  have pk2 : (65536 * (packet % 65536) + 256 * (burst % 256) + 8 * (type % 8) + 6).toNat =
      65536 * (p.packet % 65536) + 256 * (p.burst % 256) + 8 * (p.type % 8) + 6 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat, hP, hB, hT]; omega
  have lo : (low (base m + 4096 * (key / 4) + 3072 + 64 * (key % 4)) + of m key 1 (by decide) % 2).toNat =
      OdoDrive.Xhci.low ((configOf w).ring N E) + (s.lanes (4 * N + E)).cycle := by
    rw [UInt64.toNat_add, low_toNat, r, c1]; omega
  have ad : (address + 16).toNat = A + 16 := by rw [UInt64.toNat_add, hA]; simp only [UInt64.reduceToNat]; omega
  have x := (h.store (hp := by omega) he hA i1 pk2 lo ((high_toNat _).trans (congrArg _ r))
      ⟨by omega, by omega, by omega, high_lt (by omega)⟩).store (hp := by omega) p7 ad pk (lit 0) (lit 0) (lit 0)
      ⟨by split <;> omega, by decide, by decide, by decide⟩
  simp only [List.append_assoc] at x
  exact x

theorem shift_toNat {a : UInt64} {A : Nat} (h : a.toNat = A) (hA : A < 32) : ((1 : UInt64) <<< a).toNat = 2 ^ A := by
  rw [UInt64.toNat_shiftLeft, h]
  have : 2 ^ A < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hA
  rw [Nat.mod_eq_of_lt (show A < 64 by omega), Nat.shiftLeft_eq, UInt64.toNat_one, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by omega)

theorem send_ends (h : Is w q m s 800 [] n) (k : Known w) {most : Nat} (hm : 859 ≤ most) :
    Ends w q most (send m) ((OdoDrive.Xhci.send (configOf w) s).1, (OdoDrive.Xhci.send (configOf w) s).2, n.all) := by
  have b := k.base
  have hk := h.bounded.kind
  have hs := h.bounded.slot
  have b1 := h.bounded.first
  have b2 := h.bounded.second
  have in_ : (base m + 4096 * m.words 31).toNat = (configOf w).input s.slot := by
    unfold OdoDrive.Xhci.Config.input
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.c_base k, h.g_slot]; omega
  have hb : (configOf w).input s.slot < 2 ^ 64 - 2 ^ 16 := by unfold OdoDrive.Xhci.Config.input; omega
  have cx : (configOf w).context ≤ 64 := by have := k.context; omega
  have at1 : (base m + 4096 * m.words 31 + m.words 17).toNat = (configOf w).input s.slot + (configOf w).context := by
    rw [UInt64.toNat_add, in_, h.c_context]; omega
  have atn : ∀ {x : UInt64} {X : Nat}, x.toNat = X → X ≤ 32 →
      (base m + 4096 * m.words 31 + x * m.words 17).toNat = (configOf w).input s.slot + X * (configOf w).context ∧
        (configOf w).input s.slot + X * (configOf w).context < 2 ^ 64 - 16 := by
    intro x X hx hX
    have : X * (configOf w).context ≤ 32 * 64 := Nat.mul_le_mul hX cx
    rw [UInt64.toNat_add, UInt64.toNat_mul, in_, hx, h.c_context]; omega
  have k0 : (4 * m.words 31).toNat = 4 * s.slot + 0 := four_toNat h.g_slot hs
  have k1 : ∀ {x : UInt64} {X : Nat}, x.toNat = X → X < 4 → (4 * m.words 31 + x).toNat = 4 * s.slot + X := fun hx hX => by
    rw [UInt64.toNat_add, k0, hx]; omega
  have about_ : Is w q (store m 800 (base m + 4096 * m.words 31 + m.words 17) (low (m.words 34)) (low (m.words 35)) (low (m.words 36)) 0
      (by decide)) s 807 ([] ++ [.store ((configOf w).input s.slot + (configOf w).context)
        [s.shape.slot.1 % 2 ^ 32, s.shape.slot.2.1 % 2 ^ 32, s.shape.slot.2.2 % 2 ^ 32, 0] 3]) n :=
    h.store (lit 800) at1 ((low_toNat _).trans (congrArg _ h.g_slot1)) ((low_toNat _).trans (congrArg _ h.g_slot2))
      ((low_toNat _).trans (congrArg _ h.g_slot3)) (lit 0) ⟨low_lt _, low_lt _, low_lt _, by decide⟩
  unfold send
  dsimp only [Mem.get_eq, UInt64.reduceToNat]
  by_cases c11 : m.words 30 = 11
  · have d11 : s.kind = 11 := by rw [← h.g_kind, c11]; rfl
    rw [ite_eq_left c11]
    have r := ((endpoint_is about_ k (hp := by decide) (lit 807) (atn (lit 2) (by decide)).1 (atn (lit 2) (by decide)).2 hs (E := 0)
      (p := ⟨1, 0, s.shape.packet, 4, 0⟩) (by decide) k0 (lit 0) h.g_packet (lit 4) (lit 0)).store (hp := by decide) (lit 821) in_ (lit 0) (lit 3) (lit 0) (lit 0) (by decide))
    refine command_ends (hp := by decide) (e := 828) ?_ k (lit 828) (by omega)
    unfold OdoDrive.Xhci.contexts
    simp only [ite_eq_left d11]
    exact r
  have d11 : ¬ s.kind = 11 := fun c => c11 (UInt64.toNat_inj.mp (by rw [h.g_kind, c]; rfl))
  rw [ite_eq_right c11]
  by_cases c13 : m.words 30 = 13
  · have d13 : s.kind = 13 := by rw [← h.g_kind, c13]; rfl
    rw [ite_eq_left c13]
    have r := ((endpoint_is h k (hp := by decide) (lit 800) (atn (lit 2) (by decide)).1 (atn (lit 2) (by decide)).2 hs (E := 0)
      (p := ⟨1, 0, s.shape.packet, 4, 0⟩) (by decide) k0 (lit 0) h.g_packet (lit 4) (lit 0)).store (hp := by decide) (lit 814) in_ (lit 0) (lit 2) (lit 0) (lit 0) (by decide))
    refine command_ends (hp := by decide) (e := 821) ?_ k (lit 821) (by omega)
    unfold OdoDrive.Xhci.contexts
    simp only [ite_eq_right d11, ite_eq_left d13]
    exact r
  have d13 : ¬ s.kind = 13 := fun c => c13 (UInt64.toNat_inj.mp (by rw [h.g_kind, c]; rfl))
  rw [ite_eq_right c13]
  by_cases c12 : m.words 30 = 12
  · have d12 : s.kind = 12 := by rw [← h.g_kind, c12]; rfl
    rw [ite_eq_left c12]
    have s1 := shift_toNat h.g_one b1
    have s2 := shift_toNat h.g_two b2
    have l1 : 2 ^ s.shape.first.number < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) b1
    have l2 : 2 ^ s.shape.second.number < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) b2
    have n1 : (m.words 38 + 1).toNat = s.shape.first.number + 1 := by
      rw [UInt64.toNat_add, h.g_one]; simp only [UInt64.reduceToNat]; omega
    have n2 : (m.words 41 + 1).toNat = s.shape.second.number + 1 := by
      rw [UInt64.toNat_add, h.g_two]; simp only [UInt64.reduceToNat]; omega
    have r := endpoint_is about_ k (hp := by decide) (lit 807) (atn n1 (by omega)).1 (atn n1 (by omega)).2 hs (E := 1) (by decide)
      (k1 (lit 1) (by decide)) h.g_one1 h.g_one2 h.g_one3 h.g_one4
    by_cases c0 : m.words 41 = 0
    · have d0 : s.shape.second.number = 0 := by rw [← h.g_two, c0]; rfl
      rw [ite_eq_left c0]
      have fl : (low (1 + (1 : UInt64) <<< m.words 38)).toNat = OdoDrive.Xhci.low (1 + 2 ^ s.shape.first.number) := by
        rw [low_toNat, UInt64.toNat_add, s1, UInt64.toNat_one]; congr 1; omega
      have r := r.store (hp := by decide) (lit 821) in_ (lit 0) fl (lit 0) (lit 0) ⟨by decide, low_lt _, by decide, by decide⟩
      refine command_ends (hp := by decide) (e := 828) ?_ k (lit 828) (by omega)
      unfold OdoDrive.Xhci.contexts
      simp only [ite_eq_right d11, ite_eq_right d13, ite_eq_left d12, ite_eq_left d0]
      exact r
    · have d0 : ¬ s.shape.second.number = 0 := fun c => c0 (UInt64.toNat_inj.mp (by rw [h.g_two, c]; rfl))
      rw [ite_eq_right c0]
      have fl : (low (1 + (1 : UInt64) <<< m.words 38 + (1 : UInt64) <<< m.words 41)).toNat =
          OdoDrive.Xhci.low (1 + 2 ^ s.shape.first.number + 2 ^ s.shape.second.number) := by
        rw [low_toNat, UInt64.toNat_add, UInt64.toNat_add, s1, s2, UInt64.toNat_one]; congr 1; omega
      have r := (endpoint_is r k (hp := by decide) (lit 821) (atn n2 (by omega)).1 (atn n2 (by omega)).2 hs (E := 2) (by decide)
        (k1 (lit 2) (by decide)) h.g_two1 h.g_two2 h.g_two3 h.g_two4).store (hp := by decide) (lit 835) in_ (lit 0) fl (lit 0) (lit 0)
          ⟨by decide, low_lt _, by decide, by decide⟩
      refine command_ends (hp := by decide) (e := 842) ?_ k (lit 842) (by omega)
      unfold OdoDrive.Xhci.contexts
      simp only [ite_eq_right d11, ite_eq_right d13, ite_eq_left d12, ite_eq_right d0]
      exact r
  · have d12 : ¬ s.kind = 12 := fun c => c12 (UInt64.toNat_inj.mp (by rw [h.g_kind, c]; rfl))
    rw [ite_eq_right c12]
    refine command_ends (hp := by decide) (e := 800) ?_ k (lit 800) (by omega)
    unfold OdoDrive.Xhci.contexts
    simp only [ite_eq_right d11, ite_eq_right d13, ite_eq_right d12]
    exact h

theorem unstopped_toNat (h : Is w q m s e l n) {first : UInt64} {F : Nat} (hf : first.toNat = F) :
    (unstopped m first).toNat = ({ s with cleared := F } : State).unstopped := by
  have hs := h.bounded.slot
  have k0 : (4 * m.words 31).toNat = 4 * s.slot + 0 := four_toNat h.g_slot hs
  have k1 : ∀ {x : UInt64} {X : Nat}, x.toNat = X → X < 4 → (4 * m.words 31 + x).toNat = 4 * s.slot + X := fun hx hX => by
    rw [UInt64.toNat_add, k0, hx]; omega
  have m0 := h.l_mode k0 (by omega)
  have m1 := h.l_mode (k1 (x := 1) (X := 1) rfl (by decide)) (by omega)
  have m2 := h.l_mode (k1 (x := 2) (X := 2) rfl (by decide)) (by omega)
  unfold unstopped State.unstopped
  to_nat [hf, m0, m1, m2]
  simp only [Nat.le_zero_eq]
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem unstopped_le (s : State) : s.unstopped ≤ 3 := by unfold State.unstopped; simp only; split <;> (try split) <;> (try split) <;> omega

/-- How far the stopping is, need not be written yet. The core writes it once, when it knows which endpoint is next. -/
theorem closing_ends (h : Is w q m s 800 [] n) (k : Known w) {first : UInt64} {F : Nat} (hf : first.toNat = F) {most : Nat} (hm : 817 ≤ most) :
    Ends w q most (closing m first) ((OdoDrive.Xhci.closing (configOf w) { s with cleared := F }).1,
      (OdoDrive.Xhci.closing (configOf w) { s with cleared := F }).2, n.all) := by
  have u := unstopped_toNat h hf
  unfold closing OdoDrive.Xhci.closing
  dsimp only
  generalize ({ s with cleared := F } : State).unstopped = u' at u ⊢
  have kd : (if unstopped m first = 3 then (10 : UInt64) else 15).toNat = if u' = 3 then 10 else 15 := by
    to_nat [u]
    split <;> rfl
  have g := (h.cleared u).kind kd (by split <;> omega)
  refine command_ends (e := 800) ?_ k (lit 800) (by omega)
  have : OdoDrive.Xhci.contexts (configOf w) { s with cleared := u', kind := if u' = 3 then 10 else 15 } = [] := by
    unfold OdoDrive.Xhci.contexts
    split <;> rfl
  rw [this]
  exact g

/-! ## Requests -/

theorem refuse_ends (h : Is w q m s 800 [] {}) {most : Nat} (hm : 800 ≤ most) :
    Ends w q most (refuse m) (s, [], [.refused q]) :=
  (h.tell57 (k := 2) (t := 0) (v := 0) (x := [.refused q]) rfl).quiet rfl hm

theorem fresh_toNat (h : Is w q m s e l n) (hs : s.serial < tickets) {key : UInt64} {K : Nat} (hK : key.toNat = K)
    (hk : K < 256) : (256 * m.words 49 + key).toNat = s.fresh K := by
  unfold tickets at hs
  unfold State.fresh
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.g_serial, hK]; omega

theorem take_is (h : Is w q m s e l n) (hs : s.serial < tickets) {key : UInt64} {K : Nat} (hK : key.toNat = K) (hk : K < 256) :
    Is w q (take m key) { s with serial := s.serial + 1 } e l { n with a := [.accepted (s.fresh K) q] } := by
  have f := fresh_toNat h hs hK hk
  have a1 : (m.words 49 + 1).toNat = s.serial + 1 := by
    unfold tickets at hs; rw [UInt64.toNat_add, h.g_serial]; simp only [UInt64.reduceToNat]; omega
  exact (h.serial a1 hs).tell57 (by simp only [Mem.get_eq, UInt64.reduceToNat]; rw [f]; rfl)

theorem opened_is (h : Is w q m s e l n) (hs : s.serial < tickets) {v kind x : UInt64} {V K X : Nat} (hv : v.toNat = V)
    (hK : kind.toNat = K) (hX : x.toNat = X) (h13 : K ≤ 15) (h32 : X ≤ 32) :
    Is w q (opened m v kind x) (OdoDrive.Xhci.opened (configOf w) s V K X s.shape) e l { n with a := [.accepted (s.fresh 0) q] } := by
  have t := take_is h hs (lit 0) (by decide)
  have f : (256 * m.words 49).toNat = s.fresh 0 := by
    have := fresh_toNat h hs (key := 0) (K := 0) rfl (by decide)
    simpa using this
  have g := ((((t.work hv).slot hX h32).kind hK h13).ticket f).cleared (lit 0)
  have d := later_toNat (m.words 26) (m.words 20)
  rw [h.g_now, h.c_limit] at d
  exact g.due d

/-- The shape in the words of a call. -/
def shapeIn (w : Nat → UInt64) : Shape :=
  ⟨((w 75).toNat, (w 76).toNat, (w 77).toNat), (w 78).toNat, OdoDrive.Xhci.endpointOf (w 79) (w 80) (w 81),
    OdoDrive.Xhci.endpointOf (w 82) (w 83) (w 84)⟩

/-- Ten words of the state are the shape. -/
theorem shape_is {m' : M} {S : Shape} (h : Is w q m s e l n) (o : ∀ j, ¬ (34 ≤ j ∧ j ≤ 43) → m'.words j = m.words j)
    (r : m'.rounds = m.rounds) (s1 : S.first.number < 32) (s2 : S.second.number < 32) (st : (stateOf m'.words).shape = S) :
    Is w q m' { s with shape := S } e l n := by
  refine h.move ?_ ⟨h.bounded.1, h.bounded.2, s1, s2, h.bounded.5⟩ (fun j hj => o j (by unfold Own at hj; omega)) r
  have a : stateOf m'.words = { stateOf m.words with shape := (stateOf m'.words).shape } := by
    have ln : (stateOf m'.words).lanes = (stateOf m.words).lanes := by
      funext key
      show (if key < 132 then _ else _) = if key < 132 then _ else _
      split
      · exact lane_congr fun j h1 h2 => o j (by omega)
      · rfl
    unfold stateOf at ln ⊢
    simp only at ln
    rw [ln]
    simp only [o 24 (by omega), o 25 (by omega), o 26 (by omega), o 27 (by omega), o 28 (by omega), o 29 (by omega),
      o 30 (by omega), o 31 (by omega), o 32 (by omega), o 33 (by omega), o 44 (by omega), o 45 (by omega), o 46 (by omega),
      o 47 (by omega), o 48 (by omega), o 49 (by omega), o 50 (by omega), o 51 (by omega), o 52 (by omega)]
  rw [a, st, h.state]

theorem shaped_is (h : Is w q m s e l n) (s1 : (w 79).toNat < 32) (s2 : (w 82).toNat < 32) :
    Is w q (shaped m) { s with shape := shapeIn w } e l n := by
  refine shape_is h (fun j hj => ?_) rfl s1 s2 ?_
  · unfold shaped
    simp only [Mem.words_set, UInt64.reduceToNat]
    repeat rw [ite_eq_right (by omega)]
  · have f := fun j hj => h.fixed j hj
    unfold shapeIn
    rw [← f 75 (by unfold Fixed; omega), ← f 76 (by unfold Fixed; omega), ← f 77 (by unfold Fixed; omega),
      ← f 78 (by unfold Fixed; omega), ← f 79 (by unfold Fixed; omega), ← f 80 (by unfold Fixed; omega),
      ← f 81 (by unfold Fixed; omega), ← f 82 (by unfold Fixed; omega), ← f 83 (by unfold Fixed; omega),
      ← f 84 (by unfold Fixed; omega)]
    rfl

theorem shapeless_is (h : Is w q m s e l n) : Is w q (shapeless m) { s with shape := .empty } e l n := by
  refine shape_is h (fun j hj => ?_) rfl (by decide) (by decide) (by simp [stateOf, shapeless, Mem.words_set, OdoDrive.Xhci.endpointOf, Shape.empty])
  unfold shapeless
  simp only [Mem.words_set, UInt64.reduceToNat]
  repeat rw [ite_eq_right (by omega)]

/-- The mode of a lane of a slot that there is. -/
theorem mode_iff (h : Is w q m s e l n) {x i : UInt64} {X I : Nat} (hx : x.toNat = X) (hX : X ≤ 32) (hi : i.toNat = I) (hI : I < 4) :
    (of m (4 * x + i) 0 (by decide)).toNat = (s.lanes (4 * X + I)).mode :=
  h.l_mode (by rw [UInt64.toNat_add, four_toNat hx hX, hi]; omega) (by omega)

theorem mode_iff0 (h : Is w q m s e l n) {x : UInt64} {X : Nat} (hx : x.toNat = X) (hX : X ≤ 32) :
    (of m (4 * x) 0 (by decide)).toNat = (s.lanes (4 * X + 0)).mode :=
  h.l_mode (four_toNat hx hX) (by omega)

theorem allowed_iff (h : Is w q m s e l n) (k : Known w) {kind x : UInt64} :
    allowed m kind x = true ↔ Allowed (configOf w) s kind.toNat x.toNat (shapeIn w) := by
  have sl := k.slots
  have one : (m.words 79).toNat = (shapeIn w).first.number := by rw [h.fixed 79 (by unfold Fixed; omega)]; rfl
  have two : (m.words 82).toNat = (shapeIn w).second.number := by rw [h.fixed 82 (by unfold Fixed; omega)]; rfl
  have t1 : (m.words 81 / 65536 % 256).toNat = (shapeIn w).first.type := by
    rw [h.fixed 81 (by unfold Fixed; omega), UInt64.toNat_mod, UInt64.toNat_div]; rfl
  have t2 : (m.words 84 / 65536 % 256).toNat = (shapeIn w).second.type := by
    rw [h.fixed 84 (by unfold Fixed; omega), UInt64.toNat_mod, UInt64.toNat_div]; rfl
  unfold allowed Allowed good OdoDrive.Xhci.Endpoint.good
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, apply_ite (· = true), eq_iff, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat, ne_eq, h.c_slots, one, two, t1, t2, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases k9 : kind.toNat = 9
  · simp only [ite_eq_left k9]
  simp only [ite_eq_right k9]
  refine and_congr_right fun _ => and_congr_right fun hx => ?_
  have m0 := mode_iff0 h rfl (show x.toNat ≤ 32 by omega)
  have m1 := mode_iff h (i := 1) rfl (show x.toNat ≤ 32 by omega) rfl (by decide)
  have m2 := mode_iff h (i := 2) rfl (show x.toNat ≤ 32 by omega) rfl (by decide)
  have m3 := mode_iff h (i := 3) rfl (show x.toNat ≤ 32 by omega) rfl (by decide)
  rw [m0, m1, m2, m3]
  simp only [UInt64.reduceToNat]
  refine or_congr_right (and_congr_right fun _ => ?_)
  by_cases k11 : kind.toNat = 11
  · simp [k11]
  by_cases k13 : kind.toNat = 13
  · simp [k13]
  simp [k11, k13]

theorem commands_ends (k : Known w) {kind x : UInt64} (h : Is w (.command kind.toNat x.toNat (shapeIn w)) m s 800 [] {})
    (hr : ¬ (s.phase ≠ 5 ∨ tickets ≤ s.serial)) {most : Nat} (hm : 859 ≤ most) :
    Ends w (.command kind.toNat x.toNat (shapeIn w)) most (commands m kind x)
      (OdoDrive.Xhci.submit (configOf w) s (.command kind.toNat x.toNat (shapeIn w))) := by
  have sl := k.slots
  have hs : s.serial < tickets := by omega
  unfold commands OdoDrive.Xhci.submit
  simp only [ite_eq_right hr, allowed_iff h k]
  to_nat [h.g_work]
  by_cases c : s.work = 0 ∧ Allowed (configOf w) s kind.toNat x.toNat (shapeIn w)
  rotate_left
  · simp only [ite_eq_right c]; exact refuse_ends h (by omega)
  simp only [ite_eq_left c]
  have al := c.2
  unfold Allowed at al
  obtain ⟨⟨s1, s2⟩, al⟩ := al
  have bounds : kind.toNat ≤ 15 ∧ x.toNat ≤ 32 := by
    split at al
    · omega
    · omega
  have m3 := mode_iff h (i := 3) rfl bounds.2 rfl (by decide)
  simp only [UInt64.reduceToNat] at m3
  rw [m3]
  by_cases c10 : kind.toNat = 10 ∧ ¬ (s.lanes (4 * x.toNat + 3)).mode = 1
  · simp only [ite_eq_left c10]
    have f : (256 * m.words 49).toNat = s.fresh 0 := by
      have := fresh_toNat h hs (key := 0) (K := 0) rfl (by decide)
      simpa using this
    exact ((take_is h hs (lit 0) (by decide)).tell60 (x := closed (s.fresh 0) (some 0)) (by rw [f]; rfl)).quiet rfl (by omega)
  simp only [ite_eq_right c10]
  by_cases c11 : kind.toNat = 11
  · simp only [ite_eq_left c11]
    exact (shaped_is (opened_is h hs (lit 2) rfl rfl bounds.1 bounds.2) s1 s2).ask (lit 0x10004) (by decide) rfl (by omega)
  simp only [ite_eq_right c11]
  by_cases d10 : kind.toNat = 10
  · simp only [ite_eq_left d10]
    exact closing_ends (shaped_is (opened_is h hs (lit 1) rfl rfl bounds.1 bounds.2) s1 s2) k (lit 0) (by omega)
  · simp only [ite_eq_right d10]
    exact send_ends (shaped_is (opened_is h hs (lit 1) rfl rfl bounds.1 bounds.2) s1 s2) k hm

theorem resets_ends (k : Known w) {place : UInt64} (h : Is w (.reset place.toNat) m s 800 [] {})
    (hr : ¬ (s.phase ≠ 5 ∨ tickets ≤ s.serial)) {most : Nat} (hm : 803 ≤ most) :
    Ends w (.reset place.toNat) most (resets m place) (OdoDrive.Xhci.submit (configOf w) s (.reset place.toNat)) := by
  have pl := k.ports
  have hs : s.serial < tickets := by omega
  unfold resets OdoDrive.Xhci.submit
  simp only [ite_eq_right hr]
  to_nat [h.g_work, h.c_ports]
  by_cases c : s.work = 0 ∧ place.toNat < (configOf w).ports.length
  · simp only [ite_eq_left c]
    have p := h.portStatus k place
    exact ((shapeless_is (opened_is h hs (lit 4) (lit 0) rfl (by decide) (by omega))).write (lit 800) p.1 (lit 0x210) p.2
      (by decide)).finish (lit 803) rfl hm
  · simp only [ite_eq_right c]; exact refuse_ends h (by omega)

/-! ## Transfers -/

theorem lend_is (h : Is w q m s e l n) (hs : s.serial < tickets) {key length : UInt64} {K L : Nat} (hK : key.toNat = K)
    (hk : K < 132) (hL : length.toNat = L) :
    Is w q (lend m key length)
      { s.set K { s.lanes K with mode := 2, cycle := 1 - (s.lanes K).cycle, ticket := s.fresh K, length := L } with
        serial := s.serial + 1 } e l { n with a := [.accepted (s.fresh K) q] } := by
  obtain ⟨c1, c2⟩ := h.l_cycle' hK hk
  have oc : (other (of m key 1 (by decide) % 2)).toNat = 1 - (s.lanes K).cycle := by rw [other_toNat (by omega), c1]
  have g := ((((take_is h hs hK (by omega)).mode hK hk (lit 2)).l_set_cycle hK hk oc (by omega)).l_set_ticket hK hk
    (fresh_toNat h hs hK (by omega))).l_set_length hK hk hL
  simp only [set_set, set_same] at g
  exact g

theorem idle_iff (h : Is w q m s e l n) (k : Known w) {x y : UInt64} :
    idle m x y = true ↔ 1 ≤ x.toNat ∧ x.toNat ≤ (configOf w).slots ∧ y.toNat < 3 ∧ (s.lanes (4 * x.toNat + y.toNat)).mode = 1 ∧
      ¬ (s.work = 1 ∧ s.slot = x.toNat) := by
  have sl := k.slots
  unfold idle
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Mem.get_eq,
    UInt64.reduceToNat, h.c_slots, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, h.g_work, h.g_slot]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hy => ?_
  rw [Decidable.not_and_iff_not_or_not, mode_iff h rfl (show x.toNat ≤ 32 by omega) rfl (by omega)]

theorem share_toNat (h : Is w q m s e l n) (k : Known w) {x : UInt64} {X : Nat} (hx : x.toNat = X) (hX : X ≤ 32) {d : UInt64} {D : Nat}
    (hd : d.toNat = D) (hD : D < 1024) : (m.words 21 + 1024 * x + d).toNat = (configOf w).data + 1024 * X + D := by
  have := k.data
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.c_data, hx, hd]; omega

theorem _root_.OdoDrive.Xhci.Config.Big.large {c : Config} {lane length : Nat} (h : c.Big lane length) : c.large = true := h.1

theorem window_toNat (h : Is w q m s e l n) (k : Known w) {x : UInt64} {X : Nat} (hx : x.toNat = X) (hX : X ≤ (configOf w).slots)
    (hl : (configOf w).large = true) : (m.words 21 + 65536 * x).toNat = ((configOf w).window X).start := by
  have := k.wide hl
  have := k.slots
  unfold OdoDrive.Xhci.Config.window
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.c_data, hx]; omega

/-- Whether a buffer is a large one. -/
theorem big_iff (h : Is w q m s e l n) {length : UInt64} {L E : Nat} (hL : length.toNat = L) (hE : E ≠ 0) :
    big m length = true ↔ (configOf w).Big E L := by
  unfold big OdoDrive.Xhci.Config.Big OdoDrive.Xhci.shareLength
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, hL, ite_eq_right hE]
  exact ⟨fun x => ⟨h.c_large.mp x.1, hE, x.2⟩, fun x => ⟨h.c_large.mpr x.1, x.2.2⟩⟩

theorem flags_toNat {a c : UInt64} {A C : Nat} (ha : a.toNat = A) (hA : A < 2 ^ 31) (hc : c.toNat = C) (hC : C < 2) :
    (a + c).toNat = A + C ∧ A + C < 2 ^ 32 := by rw [UInt64.toNat_add, ha, hc]; omega

theorem bell_toNat {x : UInt64} {X : Nat} (hx : x.toNat = X) (hX : X ≤ 32) :
    (0x30000 + 4 * x).toNat = OdoDrive.Xhci.doorbell X ∧ OdoDrive.Xhci.doorbell X < 2 ^ 32 := by
  unfold OdoDrive.Xhci.doorbell
  rw [UInt64.toNat_add, four_toNat hx hX]; simp only [UInt64.reduceToNat]; omega

theorem ring0_toNat (h : Is w q m s e l n) (k : Known w) {x : UInt64} {X : Nat} (hx : x.toNat = X) (hX : X ≤ 32) {d : UInt64} {D : Nat}
    (hd : d.toNat = D) (hD : D < 1024) :
    (base m + 4096 * x + 3072).toNat = (configOf w).ring X 0 ∧ (base m + 4096 * x + 3072 + d).toNat = (configOf w).ring X 0 + D := by
  have := k.base
  unfold OdoDrive.Xhci.Config.ring
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, h.c_base k, hx, hd]; omega

theorem limit_toNat (h : Is w q m s e l n) :
    (later (now m) (m.get 20 (by decide))).toNat = OdoDrive.Xhci.later s.now (configOf w).limit := by
  have d := later_toNat (m.words 26) (m.words 20)
  rw [h.g_now, h.c_limit] at d
  exact d

/-- The control endpoint has no large buffer. -/
theorem place_zero (c : Config) (n length : Nat) : c.place n 0 length = c.share n 0 := ite_eq_right fun h => h.2.1 rfl

theorem controls_ends (k : Known w) {x y setup start length : UInt64}
    (h : Is w (.transfer x.toNat y.toNat (some setup.toNat) (some ⟨start.toNat, length.toNat⟩)) m s 800 [] {})
    (hr : ¬ (s.phase ≠ 5 ∨ tickets ≤ s.serial)) {most : Nat} (hm : 834 ≤ most) :
    Ends w (.transfer x.toNat y.toNat (some setup.toNat) (some ⟨start.toNat, length.toNat⟩)) most (controls m x y setup start length)
      (OdoDrive.Xhci.submit (configOf w) s (.transfer x.toNat y.toNat (some setup.toNat) (some ⟨start.toNat, length.toNat⟩))) := by
  have sl := k.slots
  have hs : s.serial < tickets := by omega
  unfold controls OdoDrive.Xhci.submit
  simp only [ite_eq_right hr, idle_iff h k, Option.some.injEq, forall_eq']
  to_nat [h.g_work]
  by_cases i : 1 ≤ x.toNat ∧ x.toNat ≤ (configOf w).slots ∧ y.toNat < 3 ∧ (s.lanes (4 * x.toNat + y.toNat)).mode = 1 ∧
      ¬ (s.work = 1 ∧ s.slot = x.toNat)
  rotate_left
  · rw [ite_eq_right (fun c => i c.1), ite_eq_right (fun c => i c.1.1)]; exact refuse_ends h (by omega)
  have hX : x.toNat ≤ 32 := by omega
  by_cases y0 : y.toNat = 0
  rotate_left
  · rw [ite_eq_right (fun c => y0 c.2.1), ite_eq_right (fun c => y0 c.2.1)]; exact refuse_ends h (by omega)
  have sh : (m.words 21 + 1024 * x).toNat = ((configOf w).share x.toNat y.toNat).start := by
    have t := share_toNat h k rfl hX (d := 0) (D := 0) rfl (by decide)
    rw [UInt64.add_zero] at t
    rw [y0]; exact t
  have sn : ((configOf w).share x.toNat y.toNat).length = 512 := by rw [y0]; rfl
  have pz : ∀ n, (configOf w).place x.toNat y.toNat n = (configOf w).share x.toNat y.toNat := fun n => by rw [y0]; exact place_zero _ _ _
  have nb : ∀ n, (configOf w).Big y.toNat n → ¬ s.Shut x.toNat y.toNat := fun n b => absurd y0 b.2.1
  rw [pz, sh, sn]
  by_cases c : (start.toNat = ((configOf w).share x.toNat y.toNat).start ∧ 1 ≤ length.toNat ∧ length.toNat ≤ 512) ∧ s.work = 0
  rotate_left
  · rw [ite_eq_right (fun d => c ⟨⟨d.2.2.1, d.2.2.2.1, d.2.2.2.2.1⟩, d.2.2.2.2.2⟩), ite_eq_right (fun d => c ⟨d.1.2.1, d.2.2.1⟩)]
    exact refuse_ends h (by omega)
  rw [ite_eq_left ⟨i, y0, c.1.1, c.1.2.1, c.1.2.2, c.2⟩, ite_eq_left ⟨⟨i, c.1, nb _⟩, y0, c.2, setup.toNat_lt⟩]
  have K : (4 * x).toNat = 4 * x.toNat + y.toNat := by rw [four_toNat rfl hX, y0, Nat.add_zero]
  have g := (((lend_is h hs K (by omega) (length := length) rfl).work (lit 5)).slot (v := x) rfl hX).due (limit_toNat h)
  obtain ⟨c1, c2⟩ := h.l_cycle' K (by omega)
  have fl := fun (a : UInt64) (hA : a.toNat < 2 ^ 31) => flags_toNat (a := a) rfl hA c1 c2
  have fo := fun (a : UInt64) (hA : a.toNat < 2 ^ 31) =>
    flags_toNat (a := a) rfl hA ((other_toNat (by rw [c1]; exact c2)).trans (congrArg (1 - ·) c1)) (by omega)
  have r0 := (ring0_toNat h k rfl hX (lit 0) (by decide)).1
  have r1 := (ring0_toNat h k rfl hX (d := 16) (D := 16) rfl (by decide)).2
  have r2 := (ring0_toNat h k rfl hX (d := 32) (D := 32) rfl (by decide)).2
  have r3 := (ring0_toNat h k rfl hX (d := 48) (D := 48) rfl (by decide)).2
  obtain ⟨-, hi, -⟩ := ring_facts k hX (show 0 < 4 by decide)
  have b := bell_toNat rfl hX
  exact ((((((g.clean (t := ⟨((configOf w).share x.toNat y.toNat).start, length.toNat⟩) (lit 800) sh rfl).store (lit 803) r3
    ((low_toNat _).trans (congrArg _ r0)) ((high_toNat _).trans (congrArg _ r0)) (lit 0) (fo 6146 (by decide)).1
    ⟨low_lt _, high_lt (by omega), by decide, (fo 6146 (by decide)).2⟩).store (lit 810) r2 (lit 0) (lit 0) (lit 0) (fl 4128 (by decide)).1
    ⟨by decide, by decide, by decide, (fl 4128 (by decide)).2⟩).store (lit 817) r1 (low_toNat _) (high_toNat _) rfl (fl 68644 (by decide)).1
    ⟨low_lt _, high_lt (UInt64.toNat_lt _), by omega, (fl 68644 (by decide)).2⟩).store (lit 824) r0 (low_toNat _) (high_toNat _) (lit 8)
    (fl 198720 (by decide)).1 ⟨low_lt _, high_lt (UInt64.toNat_lt _), by decide, (fl 198720 (by decide)).2⟩).write (lit 831) b.1 (lit 1) b.2
    (by decide)).finish (lit 834) (by rw [y0]; rfl) hm

theorem commands0_ends (k : Known w) {x y setup : UInt64}
    (h : Is w (.transfer x.toNat y.toNat (some setup.toNat) none) m s 800 [] {})
    (hr : ¬ (s.phase ≠ 5 ∨ tickets ≤ s.serial)) {most : Nat} (hm : 834 ≤ most) :
    Ends w (.transfer x.toNat y.toNat (some setup.toNat) none) most (commands0 m x y setup)
      (OdoDrive.Xhci.submit (configOf w) s (.transfer x.toNat y.toNat (some setup.toNat) none)) := by
  have sl := k.slots
  have hs : s.serial < tickets := by omega
  unfold commands0 OdoDrive.Xhci.submit
  simp only [ite_eq_right hr, idle_iff h k]
  to_nat [h.g_work]
  by_cases i : (1 ≤ x.toNat ∧ x.toNat ≤ (configOf w).slots ∧ y.toNat < 3 ∧ (s.lanes (4 * x.toNat + y.toNat)).mode = 1 ∧
      ¬ (s.work = 1 ∧ s.slot = x.toNat)) ∧ y.toNat = 0 ∧ s.work = 0
  rotate_left
  · rw [ite_eq_right i, ite_eq_right (fun c => i ⟨c.1.1, c.2.1, c.2.2.1⟩)]; exact refuse_ends h (by omega)
  rw [ite_eq_left i, ite_eq_left ⟨⟨i.1, by simp, fun b => absurd i.2.1 b.2.1⟩, i.2.1, i.2.2, setup.toNat_lt⟩]
  obtain ⟨i, y0, w0⟩ := i
  have hX : x.toNat ≤ 32 := by omega
  have sh : (m.words 21 + 1024 * x).toNat = ((configOf w).share x.toNat y.toNat).start := by
    have t := share_toNat h k rfl hX (d := 0) (D := 0) rfl (by decide)
    rw [UInt64.add_zero] at t
    rw [y0]; exact t
  have pz : ∀ n, (configOf w).place x.toNat y.toNat n = (configOf w).share x.toNat y.toNat := fun n => by rw [y0]; exact place_zero _ _ _
  rw [pz]
  have K : (4 * x).toNat = 4 * x.toNat + y.toNat := by rw [four_toNat rfl hX, y0, Nat.add_zero]
  have g := (((lend_is h hs K (by omega) (length := 0) rfl).work (lit 5)).slot (v := x) rfl hX).due (limit_toNat h)
  obtain ⟨c1, c2⟩ := h.l_cycle' K (by omega)
  have fl := fun (a : UInt64) (hA : a.toNat < 2 ^ 31) => flags_toNat (a := a) rfl hA c1 c2
  have fo := fun (a : UInt64) (hA : a.toNat < 2 ^ 31) =>
    flags_toNat (a := a) rfl hA ((other_toNat (by rw [c1]; exact c2)).trans (congrArg (1 - ·) c1)) (by omega)
  have r0 := (ring0_toNat h k rfl hX (lit 0) (by decide)).1
  have r1 := (ring0_toNat h k rfl hX (d := 16) (D := 16) rfl (by decide)).2
  have r2 := (ring0_toNat h k rfl hX (d := 32) (D := 32) rfl (by decide)).2
  have r3 := (ring0_toNat h k rfl hX (d := 48) (D := 48) rfl (by decide)).2
  obtain ⟨-, hi, -⟩ := ring_facts k hX (show 0 < 4 by decide)
  have b := bell_toNat rfl hX
  exact ((((((g.clean (t := ⟨((configOf w).share x.toNat y.toNat).start, 0⟩) (b := 0) (lit 800) sh rfl).store (lit 803) r3
    ((low_toNat _).trans (congrArg _ r0)) ((high_toNat _).trans (congrArg _ r0)) (lit 0) (fo 6146 (by decide)).1
    ⟨low_lt _, high_lt (by omega), by decide, (fo 6146 (by decide)).2⟩).store (lit 810) r2 (lit 0) (lit 0) (lit 0) (fl 69664 (by decide)).1
    ⟨by decide, by decide, by decide, (fl 69664 (by decide)).2⟩).store (lit 817) r1 (low_toNat _) (high_toNat _) (lit 8)
    (fl 2112 (by decide)).1 ⟨low_lt _, high_lt (UInt64.toNat_lt _), by decide, (fl 2112 (by decide)).2⟩).store (lit 824) r0
    ((low_toNat _).trans (congrArg _ r1)) ((high_toNat _).trans (congrArg _ r1)) (lit 0) (fl 6144 (by decide)).1
    ⟨low_lt _, high_lt (by omega), by decide, (fl 6144 (by decide)).2⟩).write (lit 831) b.1 (lit 1) b.2
    (by decide)).finish (lit 834) (by rw [y0]; rfl) hm

theorem reports_ends (k : Known w) {x y start length : UInt64}
    (h : Is w (.transfer x.toNat y.toNat none (some ⟨start.toNat, length.toNat⟩)) m s 800 [] {})
    (hr : ¬ (s.phase ≠ 5 ∨ tickets ≤ s.serial)) {most : Nat} (hm : 820 ≤ most) :
    Ends w (.transfer x.toNat y.toNat none (some ⟨start.toNat, length.toNat⟩)) most (reports m x y start length)
      (OdoDrive.Xhci.submit (configOf w) s (.transfer x.toNat y.toNat none (some ⟨start.toNat, length.toNat⟩))) := by
  have sl := k.slots
  have hs : s.serial < tickets := by omega
  unfold reports OdoDrive.Xhci.submit
  simp only [ite_eq_right hr, idle_iff h k, Option.some.injEq, forall_eq']
  to_nat []
  by_cases i : (1 ≤ x.toNat ∧ x.toNat ≤ (configOf w).slots ∧ y.toNat < 3 ∧ (s.lanes (4 * x.toNat + y.toNat)).mode = 1 ∧
      ¬ (s.work = 1 ∧ s.slot = x.toNat)) ∧ ¬ y.toNat = 0
  rotate_left
  · rw [ite_eq_right (fun c => i ⟨c.1, c.2.1⟩), ite_eq_right (fun c => i ⟨c.1.1, c.2⟩)]; exact refuse_ends h (by omega)
  obtain ⟨i, y0⟩ := i
  have hX : x.toNat ≤ 32 := by omega
  have o : (256 + 256 * y).toNat = 256 + 256 * y.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have sh : (m.words 21 + 1024 * x + (256 + 256 * y)).toNat = ((configOf w).share x.toNat y.toNat).start := by
    rw [share_toNat h k rfl hX o (by omega)]
    unfold OdoDrive.Xhci.Config.share OdoDrive.Xhci.shareStart; rw [ite_eq_right y0]
  have bg := big_iff h (L := length.toNat) rfl y0
  have wn := fun b => window_toNat h k (x := x) rfl i.2.1 (OdoDrive.Xhci.Config.Big.large (bg.mp b))
  have st : (if big m length = true then m.words 21 + 65536 * x else m.words 21 + 1024 * x + (256 + 256 * y)).toNat =
      ((configOf w).place x.toNat y.toNat length.toNat).start := by
    unfold OdoDrive.Xhci.Config.place
    by_cases b : big m length = true
    · rw [ite_eq_left b, ite_eq_left (bg.mp b)]; exact wn b
    · rw [ite_eq_right b, ite_eq_right (mt bg.mpr b)]; exact sh
  have ln : (if big m length = true then (65536 : UInt64) else 256).toNat = ((configOf w).place x.toNat y.toNat length.toNat).length := by
    unfold OdoDrive.Xhci.Config.place
    by_cases b : big m length = true
    · rw [ite_eq_left b, ite_eq_left (bg.mp b)]; rfl
    · rw [ite_eq_right b, ite_eq_right (mt bg.mpr b)]; unfold OdoDrive.Xhci.Config.share OdoDrive.Xhci.shareLength; rw [ite_eq_right y0]; rfl
  have lm : ((configOf w).place x.toNat y.toNat length.toNat).length ≤ 65536 := by rw [← ln]; split <;> decide
  have sb : shut m (4 * x + (3 - y)) = true ↔ s.Shut x.toNat y.toNat := by
    have o : (3 - y).toNat = 3 - y.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
    unfold shut State.Shut
    simp only [Bool.or_eq_true, decide_eq_true_eq, eq_iff, mode_iff h rfl hX o (by omega)]
    rfl
  rw [st, ln]
  simp only [sb, bg]
  by_cases c : (start.toNat = ((configOf w).place x.toNat y.toNat length.toNat).start ∧ 1 ≤ length.toNat ∧
      length.toNat ≤ ((configOf w).place x.toNat y.toNat length.toNat).length) ∧
      ((configOf w).Big y.toNat length.toNat → ¬ s.Shut x.toNat y.toNat)
  rotate_left
  · rw [ite_eq_right (fun d => c ⟨⟨d.2.2.1, d.2.2.2.1, d.2.2.2.2.1⟩, fun x y => d.2.2.2.2.2 ⟨x, y⟩⟩), ite_eq_right (fun d => c d.1.2)]
    exact refuse_ends h (by omega)
  rw [ite_eq_left ⟨i, y0, c.1.1, c.1.2.1, c.1.2.2, fun x => c.2 x.1 x.2⟩, ite_eq_left ⟨⟨i, c⟩, y0⟩]
  have K : (4 * x + y).toNat = 4 * x.toNat + y.toNat := by rw [UInt64.toNat_add, four_toNat rfl hX]; omega
  have g := lend_is h hs K (by omega) (length := length) rfl
  obtain ⟨c1, c2⟩ := h.l_cycle' K (by omega)
  have fl := fun (a : UInt64) (hA : a.toNat < 2 ^ 31) => flags_toNat (a := a) rfl hA c1 c2
  have fo := fun (a : UInt64) (hA : a.toNat < 2 ^ 31) =>
    flags_toNat (a := a) rfl hA ((other_toNat (by rw [c1]; exact c2)).trans (congrArg (1 - ·) c1)) (by omega)
  have r0 := ring_toNat h k hX (show y.toNat < 4 by omega) (x := x) rfl rfl
  obtain ⟨-, hi, -⟩ := ring_facts k hX (show y.toNat < 4 by omega)
  have r1 : (base m + 4096 * x + 3072 + 64 * y + 16).toNat = (configOf w).ring x.toNat y.toNat + 16 := by
    rw [UInt64.toNat_add, r0]; simp only [UInt64.reduceToNat]; omega
  have b := bell_toNat rfl hX
  have dr : (of m (4 * x + y) 4 (by decide) % 256).toNat = (s.lanes (4 * x.toNat + y.toNat)).door := by
    rw [UInt64.toNat_mod]; exact h.l_door K (by omega)
  have dl : (s.lanes (4 * x.toNat + y.toNat)).door < 2 ^ 32 := by have := h.l_door K (by omega); omega
  exact ((((g.clean (t := ⟨start.toNat, length.toNat⟩) (lit 800) rfl rfl).store (lit 803) r1
    ((low_toNat _).trans (congrArg _ r0)) ((high_toNat _).trans (congrArg _ r0)) (lit 0) (fo 6146 (by decide)).1
    ⟨low_lt _, high_lt (by omega), by decide, (fo 6146 (by decide)).2⟩).store (lit 810) r0 (low_toNat _) (high_toNat _) rfl (fl 1060 (by decide)).1
    ⟨low_lt _, high_lt (UInt64.toNat_lt _), by omega, (fl 1060 (by decide)).2⟩).write (lit 817) b.1 dr b.2
    dl).finish (lit 820) rfl hm

/-- The request that some words ask for, in a call of this kind. -/
theorem submit_ends (k : Known w) {what a b : UInt64} (hw : 3 ≤ what.toNat ∧ what.toNat ≤ 7)
    {i : OdoDrive.Input Work} (hi : i = match what.toNat with
      | 3 => .submit (.reset a.toNat)
      | 4 => .submit (.command a.toNat b.toNat (shapeIn w))
      | 5 => .submit (.transfer a.toNat b.toNat (some (w 75).toNat) none)
      | 6 => .submit (.transfer a.toNat b.toNat (some (w 75).toNat) (some ⟨(w 76).toNat, (w 77).toNat⟩))
      | _ => .submit (.transfer a.toNat b.toNat none (some ⟨(w 76).toNat, (w 77).toNat⟩)))
    (h : Is w (OdoDrive.Xhci.asked i) m s 800 [] {}) {most : Nat} (hm : 859 ≤ most) :
    Ends w (OdoDrive.Xhci.asked i) most (submit m what a b) (OdoDrive.Xhci.submit (configOf w) s (OdoDrive.Xhci.asked i)) := by
  have f := fun j hj => h.fixed j hj
  have g := h.g_phase
  have t := h.g_serial
  unfold submit
  to_nat [g, t]
  rw [f 75 (by unfold Fixed; omega), f 76 (by unfold Fixed; omega), f 77 (by unfold Fixed; omega)]
  by_cases c : s.phase ≠ 5 ∨ tickets ≤ s.serial
  · have c' : ¬ s.phase = 5 ∨ 36028797018963968 ≤ s.serial := c
    simp only [ite_eq_left c']
    unfold OdoDrive.Xhci.submit
    simp only [ite_eq_left c]
    exact refuse_ends h (by omega)
  · have c' : ¬ (¬ s.phase = 5 ∨ 36028797018963968 ≤ s.serial) := c
    simp only [ite_eq_right c']
    have wh : what.toNat = 3 ∨ what.toNat = 4 ∨ what.toNat = 5 ∨ what.toNat = 6 ∨ what.toNat = 7 := by omega
    rcases wh with e | e | e | e | e <;> rw [e] at hi <;> simp only at hi <;> subst hi <;>
      simp only [e, Nat.reduceEqDiff, ite_true, ite_false]
    · exact resets_ends k h c (by omega)
    · exact commands_ends k h c hm
    · exact commands0_ends k h c (by omega)
    · exact controls_ends k h c (by omega)
    · exact reports_ends k h c (by omega)

end OdoDrive.Core.Xhci
