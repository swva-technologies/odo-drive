-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Devices.Theorems.Round
import OdoDrive.Usb.Report.Theorems

/-!
# Who acts

Only two steps tell acts: a report of the device that is heard, and the end of a device that is gone.
-/

namespace OdoDrive.Usb.Devices

variable {perPort limit : Nat} {s t : Words}

/-- The step tells no act. -/
def Quiet (s t : Words) : Prop := t 32 = s 32

theorem Quiet.rfl : Quiet s s := Eq.refl _

theorem Quiet.put (h : Quiet s t) {a v : UInt64} (ha : 32 ≠ a.toNat) : Quiet s (put t a v) := (put_other ha).trans h

theorem Quiet.give (h : Quiet s t) (q v : UInt64) {f : UInt64} (hf : f.toNat < 24) : Quiet s (give t q f v) :=
  (give_other hf (by omega)).trans h

theorem Quiet.hold (h : Quiet s t) (k v : UInt64) : Quiet s (hold t k v) := by
  refine (put_other ?_).trans h
  simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat]; omega

theorem Quiet.ite {p : Prop} [Decidable p] {a b : Words} (h : p → Quiet s a) (g : ¬ p → Quiet s b) : Quiet s (if p then a else b) := by
  split
  · next c => exact h c
  · next c => exact g c

/-- Goes through the words that a step writes. -/
macro "quiet" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact Quiet.rfl
  | with_reducible refine Quiet.ite (fun _ => ?_) (fun _ => ?_)
  | (with_reducible refine Quiet.put ?_ (by decide))
  | (with_reducible refine Quiet.give ?_ _ _ (by first | decide | (split <;> decide)))
  | (with_reducible refine Quiet.hold ?_ _ _))

theorem Quiet.restart (h : Quiet s t) : Quiet s (restart t) := h.put (by decide)
theorem Quiet.stay (h : Quiet s t) : Quiet s (stay t) := h.put (by decide)
theorem Quiet.next (h : Quiet s t) : Quiet s (Devices.next t) := by unfold Devices.next; dsimp only; quiet
theorem Quiet.soon (h : Quiet s t) (x : UInt64) : Quiet s (soon t x) := by unfold Devices.soon; quiet
theorem Quiet.lose (h : Quiet s t) (q : UInt64) : Quiet s (lose t q) := by unfold Devices.lose Devices.restart; quiet
theorem Quiet.fail (h : Quiet s t) (q : UInt64) : Quiet s (fail t q) := by unfold Devices.fail Devices.restart; quiet
theorem Quiet.order (h : Quiet s t) (k w a b c d e : UInt64) : Quiet s (order t k w a b c d e) := by unfold Devices.order; quiet
theorem Quiet.control (h : Quiet s t) (k q : UInt64) : Quiet s (control t k q) := h.order ..
theorem Quiet.fetch (h : Quiet s t) (k q n : UInt64) : Quiet s (fetch t k q n) := h.order ..
theorem Quiet.command (h : Quiet s t) (k i : UInt64) (all : Bool) : Quiet s (command t k i all) := by
  unfold Devices.command
  exact ((((((((h.order ..).put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide)).put (by decide))
theorem Quiet.busied (h : Quiet s t) (w i : UInt64) : Quiet s (busied t w i) := by unfold Devices.busied; quiet
theorem Quiet.listen (h : Quiet s t) (i lane : UInt64) : Quiet s (listen t i lane) :=
  (h.order ..).give _ _ (by split <;> decide)
theorem Quiet.goes (h : Quiet s t) (i a w : UInt64) : Quiet s (goes t i a w) := by unfold Devices.goes; quiet
theorem Quiet.leave (h : Quiet s t) (i : UInt64) : Quiet s (leave t i) := by unfold Devices.leave; exact (h.put (by decide)).goes ..
theorem Quiet.ready (h : Quiet s t) (i : UInt64) : Quiet s (ready t i) := by
  unfold Devices.ready; refine Quiet.goes ?_ ..; quiet
theorem Quiet.quick (h : Quiet s t) (i v : UInt64) : Quiet s (quick t i v) :=
  ((h.give _ _ (by decide)).give _ _ (by decide)).give _ _ (by decide)
theorem Quiet.seen (h : Quiet s t) (i p : UInt64) : Quiet s (seen t i p) := h.give _ _ (by decide)
theorem Quiet.create (h : Quiet s t) (i a b c : UInt64) : Quiet s (create t i a b c) :=
  ((create_made ..).same 32 (by decide) (by omega)).trans h
theorem Quiet.perform (h : Quiet s t) (i : UInt64) : Quiet s (perform t i) := by
  unfold Devices.perform
  refine Quiet.busied ?_ ..
  repeat' first
    | with_reducible refine Quiet.ite (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact h.command ..
    | with_reducible exact h.order ..
    | with_reducible exact h.control ..
    | with_reducible exact h.fetch ..
    | with_reducible exact (h.command ..).order ..

theorem Quiet.announce (h : Quiet s t) (i w : UInt64) : Quiet s (announce t i w) := by
  unfold Devices.announce Devices.stay; quiet

/-- Goes through steps that are known to be quiet, too. -/
macro "quieter" : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | with_reducible exact Quiet.rfl
  | with_reducible refine Quiet.ite (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine Quiet.stay ?_
  | with_reducible refine Quiet.announce ?_ _ _
  | with_reducible refine Quiet.next ?_
  | with_reducible refine Quiet.soon ?_ _
  | with_reducible refine Quiet.lose ?_ _
  | with_reducible refine Quiet.fail ?_ _
  | with_reducible refine Quiet.leave ?_ _
  | with_reducible refine Quiet.ready ?_ _
  | with_reducible refine Quiet.goes ?_ _ _ _
  | with_reducible refine Quiet.quick ?_ _ _
  | with_reducible refine Quiet.seen ?_ _ _
  | with_reducible refine Quiet.create ?_ _ _ _ _
  | with_reducible refine Quiet.listen ?_ _ _
  | with_reducible refine Quiet.perform ?_ _
  | with_reducible refine Quiet.busied ?_ _ _
  | with_reducible refine Quiet.command ?_ _ _ _
  | with_reducible refine Quiet.control ?_ _ _
  | with_reducible refine Quiet.fetch ?_ _ _ _
  | with_reducible refine Quiet.order ?_ _ _ _ _ _ _ _
  | with_reducible refine Quiet.restart ?_
  | (with_reducible refine Quiet.put ?_ (by decide))
  | (with_reducible refine Quiet.give ?_ _ _ (by first | decide | (split <;> decide)))
  | (with_reducible refine Quiet.hold ?_ _ _))

theorem advance_quiet (s : Words) (i a b : UInt64) : Quiet s (advance s i a b) := by
  unfold advance configured stored; dsimp only; quieter

theorem heard_quiet (s : Words) (i a : UInt64) : Quiet s (heard s i a) := by
  unfold heard; dsimp only; quieter

theorem Quiet.after {u : Words} (h : Quiet s t) (g : Quiet t u) : Quiet s u := Eq.trans g h

theorem answered_quiet (s : Words) (ok : Bool) (a b : UInt64) : Quiet s (answered s ok a b) := by
  unfold answered; dsimp only
  generalize get s At.who = i
  generalize target s = blame
  have h : Quiet s (restart (put s At.busy 0)) := (Quiet.rfl.put (by decide)).restart
  generalize restart (put s At.busy 0) = t at h
  refine Quiet.ite (fun _ => h) fun _ => ?_
  refine Quiet.ite (fun _ => (h.hold _ _).give _ _ (by decide)) fun _ => ?_
  refine Quiet.ite (fun _ => Quiet.ite (fun _ => (h.give _ _ (by decide)).hold _ _) fun _ => h) fun _ => ?_
  refine Quiet.ite (fun _ => h.fail _) fun _ => ?_
  refine Quiet.ite (fun _ => h.after (advance_quiet ..)) fun _ => ?_
  exact Quiet.ite (fun _ => h.after (heard_quiet ..)) fun _ => h.give _ _ (by decide)

theorem report_id (s : Words) (i lane moved : UInt64) : report s i lane moved 33 = of s i Of.id := by
  unfold report
  dsimp only
  generalize hp : (if lane = 1 then Of.held else Of.held2) = at_
  have ha : at_.toNat < 24 := by subst hp; split <;> decide
  refine (put_other (by decide)).trans ((put_other (by decide)).trans ?_)
  refine (give_other ?_ (by omega)).trans ?_
  · split <;> decide
  refine (give_other (by decide) (by omega)).trans ?_
  generalize (if lane = 1 then of s i Of.first else of s i Of.second) = f
  split
  · exact (give_other ha (by omega)).trans (Eq.refl _)
  · exact (give_other ha (by omega)).trans (Eq.refl _)

/-- News tell only acts of the device that they come from. -/
theorem news_told (s : Words) (kind ticket moved granted : UInt64) :
    Quiet s (news s kind ticket moved granted) ∨
      (news s kind ticket moved granted) 33 = of s (speaker s kind ticket) Of.id := by
  unfold news speaker
  dsimp only
  generalize (if kind = 2 then get s At.asked else ticket % 256) = key
  split
  · split
    · exact .inl (Quiet.ite (fun _ => Quiet.rfl) fun _ => answered_quiet ..)
    · split
      · exact .inl Quiet.rfl
      split
      · exact .inl (by unfold praised; quieter)
      · unfold reported
        split
        · exact .inl Quiet.rfl
        · split
          · exact .inl (Quiet.rfl.fail _)
          · split
            · dsimp only; exact .inl (by quieter)
            split
            · exact .inl Quiet.rfl
            · exact .inr (report_id ..)
  · exact .inl Quiet.rfl

theorem port_quiet (s : Words) (p status : UInt64) : Quiet s (port s p status) := by
  unfold port
  refine Quiet.ite (fun _ => Quiet.rfl) fun _ => ?_
  dsimp only
  have h : Quiet s (restart (put s (96 + p % 32) status)) :=
    (Quiet.rfl.put (by simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat]; omega)).restart
  generalize restart (put s (96 + p % 32) status) = t at h
  quieter

theorem visit_quiet (s : Words) (i : UInt64) : Quiet s (visit s i) := by
  unfold visit nurse; dsimp only
  repeat' first
    | quieter

theorem welcome_quiet (s : Words) (i : UInt64) : Quiet s (welcome s i) := by
  unfold welcome; dsimp only
  refine Quiet.ite (fun _ => by quieter) fun _ => Quiet.ite (fun _ => by quieter) fun _ => ?_
  exact (visit_quiet ..).trans (by quieter : Quiet s _)

/-- What a step tells when a device that is gone lets go of what it held. -/
def Release (i : UInt64) (s t : Words) : Prop :=
  dying s i = true ∧ t 33 = of s i Of.id ∧ ∃ l : List UInt8, l.length ≤ 28 ∧ t 32 = l.length.toUInt64 ∧
    ∀ j (h : j < l.length), t (1024 + j) = (Act.up l[j]).word

theorem bury_told (s : Words) {i : UInt64} (d : dying s i = true) : Quiet s (bury s i) ∨ Release i s (bury s i) := by
  unfold bury
  split
  · exact .inl (by quieter)
  split
  · right
    dsimp only
    generalize (if of s i Of.held = 0 then of s i Of.second else of s i Of.first) = f
    generalize hp : (if of s i Of.held = 0 then Of.held2 else Of.held) = at_
    have ha : at_.toNat < 24 := by subst hp; split <;> decide
    have ups : ∀ (typed : Bool) (old : UInt64), ∃ l : List UInt8, l.length ≤ 28 ∧
        (if f / 256 % 2 = 1 then keyChanges old 0 else buttonChanges old 0) = l.map .up := fun _ old => by
      split
      · refine ⟨(lowBits (old % 256).toNat ((0 : UInt64) % 256).toNat 8).map (fun i => 224 + i.toUInt8) ++ others (old / 65536) (0 / 65536) 6, ?_, ?_⟩
        · rw [List.length_append, List.length_map]
          have a : (lowBits (old % 256).toNat ((0 : UInt64) % 256).toNat 8).length ≤ 8 := by
            unfold lowBits; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
          have b : (others (old / 65536) (0 / 65536) 6).length ≤ 6 := by
            unfold others; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
          omega
        · have a : lowBits ((0 : UInt64) % 256).toNat (old % 256).toNat 8 = [] := by
            unfold lowBits; rw [List.filter_eq_nil_iff]; intro x _; simp [bit]
          have b : others (0 / 65536) (old / 65536) 6 = [] := by
            unfold others; rw [List.filter_eq_nil_iff]; intro x hx
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp
          unfold keyChanges
          rw [a, b]; simp
      · refine ⟨(lowBits old.toNat (0 : UInt64).toNat 3).map (fun i => 1 + i.toUInt8), ?_, ?_⟩
        · rw [List.length_map]
          have a : (lowBits old.toNat (0 : UInt64).toNat 3).length ≤ 3 := by
            unfold lowBits; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
          omega
        · have a : lowBits (0 : UInt64).toNat old.toNat 3 = [] := by
            unfold lowBits; rw [List.filter_eq_nil_iff]; intro x _; simp [bit]
          unfold buttonChanges
          rw [a]; simp
    obtain ⟨l, hl, e⟩ := ups true (of s i at_)
    rw [e]
    have o : ∀ j, j < 128 ∨ 1024 ≤ j → j ≠ 30 → stay (give (tell s i (decide (f / 256 % 2 = 1)) (l.map .up)) i at_ 0) j =
        tell s i (decide (f / 256 % 2 = 1)) (l.map .up) j := fun j hj h => (put_other h).trans (give_other ha (by omega))
    refine ⟨d, o 33 (.inl (by decide)) (by decide), l, hl, ?_, fun j hj => ?_⟩
    · rw [o 32 (.inl (by decide)) (by decide)]; unfold tell; simp
    · rw [o _ (.inr (by omega)) (by omega)]
      unfold tell
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp [hj]
  · left; dsimp only; quieter

/-- Time tells an act only as the end of a device that is gone. -/
theorem time_told (s : Words) (now : UInt64) :
    Quiet s (time s now) ∨ ∃ i u, (∀ j, ¬ Loose j → j ≠ 3 → u j = s j) ∧ Release i u (time s now) := by
  unfold time
  dsimp only
  generalize (if now < get s At.now then get s At.now else now) = now
  have e1 : Quiet s (put s At.now now) ∧ ∀ j, ¬ Loose j → j ≠ 3 → put s At.now now j = s j :=
    ⟨by quieter, fun j hj _ => put_other (by rintro rfl; exact hj (by decide))⟩
  generalize put s At.now now = s1 at e1
  split
  · left; exact Eq.trans (Quiet.rfl.fail _).stay e1.1
  have e2 : Quiet s (if get s1 At.wake ≤ now then restart (put s1 At.wake never) else s1) ∧
      ∀ j, ¬ Loose j → j ≠ 3 → (if get s1 At.wake ≤ now then restart (put s1 At.wake never) else s1) j = s j := by
    split
    · exact ⟨Eq.trans (Quiet.rfl.put (by decide)).restart e1.1, fun j hj h =>
        (put_other h).trans ((put_other (by rintro rfl; exact hj (by decide))).trans (e1.2 j hj h))⟩
    · exact e1
  generalize (if get s1 At.wake ≤ now then restart (put s1 At.wake never) else s1) = s2 at e2
  split
  · unfold tend
    split
    · next d =>
      rcases bury_told s2 d with h | h
      · exact .inl (h.trans e2.1)
      · exact .inr ⟨_, s2, e2.2, h⟩
    · split
      · exact .inl ((welcome_quiet ..).trans e2.1)
      · exact .inl ((visit_quiet ..).trans e2.1)
  · left; split
    · refine Eq.trans ?_ e2.1; exact (by quieter : Quiet s2 _)
    · refine Eq.trans ?_ e2.1; exact (by quieter : Quiet s2 _)

end OdoDrive.Usb.Devices
