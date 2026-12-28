-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Devices.Theorems.Steps

/-!
# News cost only the device that they are about, and what is plugged into it
-/

namespace OdoDrive.Usb.Devices

variable {perPort limit i : Nat} {s t u : Words} {B V : Nat → Prop}

/-- The device or a hub above it is at place `top`. -/
abbrev Under (s : Words) (top k : Nat) : Prop := On (Ab s k) top

/-- Only device `i` changes, or it fails. -/
def Only (i : Nat) (s t : Words) : Prop := Mild i s t ∨ ∃ u, Mild i s u ∧ Marked i u t

theorem Only.ite {p : Prop} [Decidable p] {a b : Words} (h : p → Only i s a) (g : ¬ p → Only i s b) : Only i s (if p then a else b) := by
  split
  · next c => exact h c
  · next c => exact g c

theorem Only.mild (m : Mild i s t) : Only i s t := .inl m

theorem Only.fail (r : Rules perPort limit s) (m : Mild i s t) {q : UInt64} (hq : q.toNat % 32 = i) : Only i s (fail t q) := by
  subst hq
  exact .inr ⟨t, m, marked_of q (by rw [m.at_ (j := 1) (by decide)]; exact r.few.1) (fail_words t q)⟩

/-- Goes through the steps of one device. -/
macro "only" : tactic => `(tactic| repeat' first
  | with_reducible refine Only.ite (fun _ => ?_) (fun _ => ?_)
  | (with_reducible refine Only.fail ‹_› ?_ ‹_›)
  | (with_reducible refine Only.mild (Mild.goes ?_ (by assumption) _ _))
  | (with_reducible refine Only.mild (Mild.leave ?_ (by assumption)))
  | (with_reducible refine Only.mild (Mild.ready ?_ (by assumption)))
  | (with_reducible refine Mild.quick ?_ (by assumption) _)
  | (with_reducible refine Mild.give ?_ (by decide) (by assumption))
  | (with_reducible refine Mild.hold ?_ (by omega) (place1_le _))
  | with_reducible refine Mild.ite (fun _ => ?_) (fun _ => ?_)
  | (with_reducible refine Mild.none_set ?_ (by omega))
  | (with_reducible refine Mild.put ?_ (by decide) (by omega))
  | with_reducible exact Mild.rfl)

theorem Only.configured (r : Rules perPort limit s) {q : UInt64} (hq : q.toNat % 32 = i) (moved : UInt64) : Only i s (configured s q moved) := by
  unfold Devices.configured Devices.stored; only

theorem Only.advance (r : Rules perPort limit s) {q : UInt64} (hq : q.toNat % 32 = i) (moved granted : UInt64) :
    Only i s (advance s q moved granted) := by
  unfold Devices.advance
  dsimp only
  repeat' with_reducible refine Only.ite (fun _ => ?_) (fun _ => ?_)
  all_goals first
    | exact Only.configured r hq _
    | only

/-- What happens to a device under the top one stays under it. -/
theorem Good.only {T : Nat} (r : Rules perPort limit s) (o : Only i s t) (hi : i < 32) (hv : Live s i → Under s T i) :
    Good perPort limit (Under s T) (Under s T) s t := by
  rcases o with m | ⟨u, m, x⟩
  · exact (Good.rfl r).mild m hi hv
  · refine ((Good.rfl r).mild m hi hv).mark x fun k hk l _ o => ?_
    rw [m.ab hk] at o
    have := r.up hk l o
    exact this.2.2.1 T (hv this.2.1)

theorem find_cases (s : Words) (p parent port : UInt64) :
    ((find s p parent port).toNat < 32 ∧ (find s p parent port) / get s At.perPort = p ∧ Firm s (find s p parent port).toNat ∧
      ¬ Gone s (find s p parent port).toNat ∧ Pa s (find s p parent port).toNat = parent) ∨ find s p parent port = 32 := by
  unfold find
  have F := search_cases (fun i => i / get s At.perPort = p && (used s i && (!dying s i && (of s i Of.parent = parent && of s i Of.port = port))))
  generalize search _ = c at F ⊢
  rcases F with ⟨h, g⟩ | ⟨h, _⟩
  · left
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_dying, of_parent, Nat.mod_eq_of_lt h] at g
    obtain ⟨g1, g2, g3, g4, _⟩ := g
    refine ⟨h, g1, ⟨?_, fun b _ o g => g3 ⟨b, o, g⟩⟩, g3, g4⟩
    unfold used at g2
    rw [Bool.or_eq_true, decide_eq_true_eq, has_iff, of_id, Nat.mod_eq_of_lt h] at g2
    exact g2
  · exact .inr h

theorem unused_cases (s : Words) (p : UInt64) :
    ((unused s p).toNat < 32 ∧ unused s p / get s At.perPort = p ∧ Id s (unused s p).toNat = 0) ∨
      (unused s p = 32 ∧ ∀ q : UInt64, q.toNat < 32 → q / get s At.perPort = p → used s q = true) := by
  unfold unused
  have F := search_cases (fun i => i / get s At.perPort = p && !used s i)
  generalize search _ = c at F ⊢
  rcases F with ⟨h, g⟩ | ⟨h, g⟩
  · left
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at g
    refine ⟨h, g.1, ?_⟩
    have := g.2
    unfold used at this
    rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, of_id, Nat.mod_eq_of_lt h] at this
    exact Classical.not_not.mp this.1
  · refine .inr ⟨h, fun q hq e => ?_⟩
    simpa [e] using g q hq

theorem place1 {h : UInt64} (hh : h.toNat < 32) : (h % 32 + 1).toNat = h.toNat + 1 := by
  simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat]; omega

theorem div_nat {a b c : UInt64} (h : a / b = c / b) : a.toNat / b.toNat = c.toNat / b.toNat := by
  rw [← UInt64.toNat_div, ← UInt64.toNat_div, h]

/-- What hangs at a hub is under it. -/
theorem Shape.under {T k : Nat} (r : Rules perPort limit s) (h : Shape s k) (hT : (Pa s k).toNat = T + 1) (l : Live s T) (hk : T < 32) : Under s T k := by
  rcases h with ⟨h, _⟩ | ⟨p, _, h1, _, _, _, h2⟩
  · rw [h] at hT; simp only [UInt64.reduceToNat] at hT; omega
  · obtain rfl : p = T := by omega
    exact (h2 p).mpr (.inl (r.shape p hk l.firm).own)

/-- A hub says how a port is. -/
theorem heard_good (r : Rules perPort limit s) {h : UInt64} (hh : h.toNat < 32) (l : Live s h.toNat) (moved : UInt64) :
    Good perPort limit (Under s h.toNat) (Under s h.toNat) s (heard s h moved) := by
  have hq : h.toNat % 32 = h.toNat := Nat.mod_eq_of_lt hh
  have own : Live s h.toNat → Under s h.toNat h.toNat := fun l => (r.shape _ hh l.firm).own
  unfold heard
  dsimp only
  have F := find_cases s (h / get s At.perPort) (h % 32 + 1) (of s h Of.look % 16)
  generalize hc : find s (h / get s At.perPort) (h % 32 + 1) (of s h Of.look % 16) = c at F
  generalize hs' : give (put s At.found c) h Of.rest (later (get (put s At.found c) At.now) 1000) = s'
  have m : Mild h.toNat s s' := by
    subst hs'; exact (Mild.rfl.put (by decide) hh).give (by decide) hq
  have g : Good perPort limit (Under s h.toNat) (Under s h.toNat) s s' := (Good.rfl r).mild m hh own
  have L : c < 32 → Good perPort limit (Under s h.toNat) (Under s h.toNat) s (lose s' c) := fun lt => by
    have hc : c.toNat < 32 := by simpa using UInt64.lt_iff_toNat_lt.mp lt
    rcases F with ⟨_, _, f3, _, f5⟩ | f
    · refine g.mark (lose_marked g.rules c) fun k hk lk _ o => ?_
      rw [m.ab hk, Nat.mod_eq_of_lt hc] at o
      exact (r.up hk lk o).2.2.1 _ ((r.shape _ hc f3).under r (by rw [f5, place1 hh]) l hh)
    · subst f; simp at hc
  have G : ∀ {t}, Good perPort limit (Under s h.toNat) (Under s h.toNat) s t → ∀ {f v : UInt64}, 3 ≤ f.toNat ∧ f.toNat < 24 →
      Good perPort limit (Under s h.toNat) (Under s h.toNat) s (give t h f v) := fun g _ _ hf => g.mild (Mild.rfl.give hf hq) hh own
  have S : ∀ {t}, Good perPort limit (Under s h.toNat) (Under s h.toNat) s t → ∀ port,
      Good perPort limit (Under s h.toNat) (Under s h.toNat) s (seen t h port) := fun g port => g.mild (Mild.rfl.seen hq port) hh own
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · refine g.mark (fail_marked g.rules h) fun k hk _ _ o => ?_
    rwa [m.ab hk, hq] at o
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · exact G (Good.ite (fun c => L c.2) fun _ => g) (by decide)
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · exact S (Good.ite L fun _ => g) _
  refine Good.ite (fun c => ?_) fun _ => ?_
  · exact Good.ite (fun _ => L c) fun _ => S g _
  refine Good.ite (fun _ => g) fun g0 => ?_
  refine Good.ite (fun _ => S g _) fun room => ?_
  have g0 : s' 1 = 0 := Classical.not_not.mp g0
  have U := unused_cases s' (h / get s' At.perPort)
  generalize unused s' (h / get s' At.perPort) = q at U
  have g2 : Good perPort limit (Under s h.toNat) (Under s h.toNat) s (put s' At.found q) := g.put (by decide)
  refine Good.ite (fun lt => ?_) fun _ => G g2 (by decide)
  have hq' : q.toNat < 32 := by simpa using UInt64.lt_iff_toNat_lt.mp lt
  rcases U with ⟨_, u2, u3⟩ | ⟨u, _⟩
  · refine S (g2.create ?_ ?_ ?_ (.inr ⟨h.toNat, hh, place1 hh, ?_, ?_⟩) _ _) _
    · rw [Nat.mod_eq_of_lt hq']; exact (put_other (by show _ ≠ 41; omega)).trans u3
    · exact (put_other (by decide)).trans g0
    · have : s' 8 < most := by
        rw [UInt64.lt_iff_toNat_lt]; have := fun x => room (.inr x)
        rw [UInt64.le_iff_toNat_le] at this; exact Nat.lt_of_not_le this
      rwa [show put s' At.found q 8 = s' 8 from put_other (by decide)]
    · rw [show Id (put s' At.found q) h.toNat = Id s' h.toNat from put_other (by show _ ≠ 41; omega), m.id hh]; exact l.1
    · rw [show put s' At.found q 12 = s' 12 from put_other (by decide), Nat.mod_eq_of_lt hq']
      exact (div_nat u2).symm
  · subst u; simp at hq'

theorem target_eq (s : Words) : target s = (if s 4 = 1 ∧ (of s (s 5) Of.stage = 1 ∨ of s (s 5) Of.stage = 2) ∧ of s (s 5) Of.parent ≠ 0 then
    of s (s 5) Of.parent - 1 else s 5) := rfl

/-- The open work is over. -/
theorem answered_good (r : Rules perPort limit s) (ok : Bool) (moved granted : UInt64) (hT : (target s).toNat < 32) :
    Good perPort limit (Under s (target s).toNat) (Under s (target s).toNat) s (answered s ok moved granted) := by
  generalize hx : target s = x at hT
  rw [target_eq] at hx
  unfold answered
  dsimp only
  rw [show target s = x from (target_eq s).trans hx]
  have m : ∀ i, i < 32 → Mild i s (restart (put s At.busy 0)) := fun i hi => (Mild.rfl.idle hi).restart hi
  have g : Good perPort limit (Under s x.toNat) (Under s x.toNat) s (restart (put s At.busy 0)) := (Good.rfl r).idle.restart
  have e4 : get s At.busy = s 4 := rfl
  have e5 : get s At.who = s 5 := rfl
  simp only [e4, e5]
  refine Good.ite (fun _ => g) fun w0 => ?_
  generalize hs' : restart (put s At.busy 0) = s' at g m
  -- Whether it is the device that has the open work, or the hub that it is plugged into.
  have who : (s 5).toNat < 32 → (Live s (s 5).toNat → Under s x.toNat (s 5).toNat) := fun hw l => by
    split at hx
    · next c =>
      have sh := r.shape _ hw l.firm
      have c3 := c.2.2
      rw [of_parent, Nat.mod_eq_of_lt hw] at c3 hx
      rcases sh with ⟨h, _⟩ | ⟨p, hp, h1, h2, _, _, h3⟩
      · exact absurd h c3
      · have : x.toNat = p := by rw [← hx, less_one h1]
        rw [this]
        have lp : Live s p := ⟨h2, fun ⟨b, o, g⟩ => l.2 ⟨b, (h3 b).mpr (.inl o), g⟩⟩
        exact (h3 p).mpr (.inl (r.shape p hp lp.firm).own)
    · subst hx; exact (r.shape _ hw l.firm).own
  refine Good.ite (fun w4 => ?_) fun w4 => ?_
  · have hx5 : s 5 = x := by rw [ite_eq_right (by rw [w4]; exact fun c => absurd c.1 (by decide))] at hx; exact hx
    have hw : (s 5).toNat < 32 := by rw [hx5]; exact hT
    exact (g.hold _ (by decide)).mild (Mild.rfl.give (by decide) (Nat.mod_eq_of_lt hw)) hw (who hw)
  have split4 : (s 5).toNat < 32 ∨ (s 4 ≠ 1 ∧ s 4 ≠ 2 ∧ s 4 ≠ 3) := by
    by_cases c : s 4 = 1 ∨ s 4 = 2 ∨ s 4 = 3
    · exact .inl (r.work c).1
    · exact .inr (by simpa only [not_or] using c)
  have hw : (s 5).toNat < 32 := by
    rcases split4 with h | h
    · exact h
    · rw [ite_eq_right (fun c => h.1 c.1)] at hx; rw [hx]; exact hT
  have mw := Nat.mod_eq_of_lt hw
  refine Good.ite (fun _ => ?_) fun live => ?_
  · refine Good.ite (fun _ => ?_) fun _ => g
    exact (g.mild (Mild.rfl.give (by decide) mw) hw (who hw)).hold _ (place1_le _)
  refine Good.ite (fun _ => ?_) fun _ => ?_
  · refine g.mark (fail_marked g.rules x) fun k hk _ _ o => ?_
    rwa [(m 0 (by decide)).ab hk, Nat.mod_eq_of_lt hT] at o
  -- From here on the device is there, unless the work was of a kind that the driver never has.
  refine Good.ite (fun w1 => ?_) fun w1 => ?_
  · have r' := g.rules
    have o := Only.advance (i := (s 5).toNat) r' mw moved granted
    have o' : Only (s 5).toNat s (advance s' (s 5) moved granted) := by
      rcases o with a | ⟨u, a, b⟩
      · exact .inl ((m _ hw).trans a hw)
      · exact .inr ⟨u, (m _ hw).trans a hw, b⟩
    exact Good.only r o' hw (who hw)
  refine Good.ite (fun w2 => ?_) fun w2 => ?_
  · have hx5 : s 5 = x := by rw [ite_eq_right (fun c => w1 c.1)] at hx; exact hx
    have l : Live s (s 5).toNat := ⟨(r.work (.inr (.inl w2))).2, by
      rwa [Bool.not_eq_true, not_dying, mw, (m 0 (by decide)).gone hw] at live⟩
    have G := heard_good (h := s 5) g.rules hw (((m 0 (by decide)).live hw).mpr l) moved
    rw [← hx5]
    have w : ∀ j, 128 ≤ j → j < 896 → s' j = s j := fun j h1 h2 => by
      subst hs'; exact (put_other (by show _ ≠ 3; omega)).trans (put_other (by show _ ≠ 4; omega))
    have m0 := m 0 (by decide)
    refine ⟨G.rules, fun k hk l => (G.id k hk ((m0.live hk).mpr l)).trans (m0.id hk), fun k hk l n => ?_, fun k hk l n f hf => ?_⟩
    · obtain ⟨a, b, c⟩ := G.kept k hk ((m0.live hk).mpr l) (by unfold Under; rwa [m0.ab hk])
      exact ⟨a, b.trans (m0.ab hk), c.trans (m0.pa hk)⟩
    · exact (G.view k hk ((m0.live hk).mpr l) (by unfold Under; rwa [m0.ab hk]) f hf).trans (w _ (by omega) (by omega))
  · exact g.mild (Mild.rfl.give (by decide) mw) hw (who hw)

theorem reported_good (r : Rules perPort limit s) {q : UInt64} (hq : q.toNat < 32) (lane : UInt64) (ok : Bool) (moved : UInt64) :
    Good perPort limit (Under s q.toNat) (Under s q.toNat) s (reported s q lane ok moved) := by
  have mq := Nat.mod_eq_of_lt hq
  have own : Live s q.toNat → Under s q.toNat q.toNat := fun l => (r.shape _ hq l.firm).own
  unfold reported
  refine Good.ite (fun _ => Good.rfl r) fun _ => ?_
  refine Good.ite (fun _ => Good.only r (Only.fail r Mild.rfl mq) hq own) fun _ => ?_
  refine Good.ite (fun _ => ?_) fun _ =>
    Good.ite (fun _ => Good.rfl r) fun _ => (Good.rfl r).mild (Mild.rfl.report mq lane moved) hq own
  exact ((Good.rfl r).mild (((Mild.rfl.give (by decide) mq).give (by decide) mq).give (by decide) mq) hq own).restart

theorem praised_good (r : Rules perPort limit s) {q : UInt64} (hq : q.toNat < 32) :
    Good perPort limit (Under s q.toNat) (Under s q.toNat) s (praised s q) := by
  unfold praised
  exact Good.ite (fun _ => Good.rfl r) fun _ => (Good.rfl r).mild (Mild.rfl.give (by decide) (Nat.mod_eq_of_lt hq)) hq fun l => (r.shape _ hq l.firm).own

theorem news_good (r : Rules perPort limit s) (kind ticket moved granted : UInt64) (hT : (speaker s kind ticket).toNat < 32) :
    Good perPort limit (Under s (speaker s kind ticket).toNat) (Under s (speaker s kind ticket).toNat) s (news s kind ticket moved granted) := by
  revert hT
  unfold news speaker
  dsimp only
  generalize (if kind = 2 then get s At.asked else ticket % 256) = key
  by_cases k0 : key % 4 = 0
  · simp only [ite_eq_left k0]
    exact fun hT => Good.ite (fun _ => Good.ite (fun _ => Good.rfl r) fun _ => answered_good r _ _ _ hT) fun _ => Good.rfl r
  · simp only [ite_eq_right k0]
    by_cases h0 : holder s (key / 4) = 0
    · simp only [ite_eq_left h0]; exact fun hT => absurd hT (by decide)
    · simp only [ite_eq_right h0]
      exact fun hT => Good.ite (fun _ => Good.ite (fun _ => praised_good r hT) fun _ => reported_good r hT _ _ _) fun _ => Good.rfl r

end OdoDrive.Usb.Devices
