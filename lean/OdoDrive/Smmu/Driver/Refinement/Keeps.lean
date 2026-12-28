-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Refinement.Asks

/-!
# The core of an SMMU's driver: a call

`stepper_keeps`: on any content of its memory, the core that runs answers what the specification says. `viewer_keeps`: so does the one that says whether a device
has its memory.
-/

namespace OdoDrive.Core.Smmu

open OdoDrive.Core.Actions (Listed)
open OdoDrive.Smmu (Config State Slot Answer Job configOf stateOf slotOf)

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat}

/-! ## A call -/

theorem fits_iff : fits m = true ↔ (configOf m.words).Shaped := by
  unfold fits Config.Shaped
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat, UInt64.toNat_mod, and_assoc]
  exact .rfl

theorem stands_iff : stands m = true ↔ (stateOf m.words).Shaped := by
  unfold stands State.Shaped
  by_cases b : (m.words 36).toNat ≤ 16
  · have o : ∀ {k : UInt64} {hk : k.toNat < 8}, of m (m.words 36) k hk = m.words (128 + 8 * (m.words 36).toNat + k.toNat) := of_toNat (by omega)
    have sl : (stateOf m.words).slots (stateOf m.words).key = slotOf m.words (m.words 36).toNat := by
      show (if (m.words 36).toNat < 17 then _ else _) = _; exact ite_eq_left (by omega)
    rw [sl]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, eq_iff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat,
      and_assoc, ne_eq, o, slotOf, stateOf, Decidable.imp_iff_not_or]
    simp only [show 129 + 8 * (m.words 36).toNat = 128 + 8 * (m.words 36).toNat + 1 by omega, show 131 + 8 * (m.words 36).toNat = 128 + 8 * (m.words 36).toNat + 3 by omega,
      show 132 + 8 * (m.words 36).toNat = 128 + 8 * (m.words 36).toNat + 4 by omega, show 133 + 8 * (m.words 36).toNat = 128 + 8 * (m.words 36).toNat + 5 by omega,
      show 134 + 8 * (m.words 36).toNat = 128 + 8 * (m.words 36).toNat + 6 by omega]
  · refine iff_of_false (fun x => b ?_) (fun x => b x.2.2.1)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at x
    exact UInt64.le_iff_toNat_le.mp x.2.2.1

/-- What the core asks before it does anything is that the words are a driver's and say a call. -/
theorem guard_iff : (m.get 64 (by decide) ≤ 3 ∧ m.get 16 (by decide) ≤ 16 ∧ fits m = true ∧ stands m = true) ↔
    ((OdoDrive.Smmu.callOf m.words).isSome ∧ OdoDrive.Smmu.Shaped m.words) := by
  rw [fits_iff, stands_iff]
  have d : (configOf m.words).Shaped → (m.words 16).toNat ≤ 16 := fun x => x.2.2.2.1.2
  have c : (OdoDrive.Smmu.callOf m.words).isSome ↔ (m.words 64).toNat ≤ 3 := by
    unfold OdoDrive.Smmu.callOf
    dsimp only
    split
    · next e => simp [e]
    · next e => simp [e]
    · next e => simp [e]
    · next e => simp [e]
    · next h0 h1 h2 h3 =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro x
      have : (m.words 64).toNat = 0 ∨ (m.words 64).toNat = 1 ∨ (m.words 64).toNat = 2 ∨ (m.words 64).toNat = 3 := by omega
      exact this.elim h0 (·.elim h1 (·.elim h2 h3))
  rw [c]
  to_nat []
  exact ⟨fun ⟨a, _, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨a, d e.1, e⟩⟩

/-- **A call that has an answer:** it is the one of the specification. -/
theorem step_ends (hr : m.rounds = 0) {i : OdoDrive.Input Job} (hi : OdoDrive.Smmu.callOf m.words = some i)
    (hs : OdoDrive.Smmu.Shaped m.words) :
    Ends m.words (OdoDrive.Smmu.asked i) (step m) (OdoDrive.Smmu.step (configOf m.words) (stateOf m.words) i) := by
  obtain ⟨k, b⟩ := id hs
  have gd := guard_iff.mpr ⟨by rw [hi]; rfl, hs⟩
  have start : Is m.words ((m.set 56 1 (by decide)).set 57 0 (by decide)) (stateOf m.words) 96 [] (0, (m.words 58).toNat, (m.words 59).toNat) := by
    have o : ∀ j, j ≠ 56 → j ≠ 57 → ((m.set 56 1 (by decide)).set 57 0 (by decide)).words j = m.words j := fun j h1 h2 => by
      simp only [Mem.words_set, UInt64.reduceToNat]
      rw [ite_eq_right h2, ite_eq_right h1]
    exact {
      fixed := fun j hj => by unfold Fixed at hj; exact o j (by omega) (by omega)
      answer := rfl
      state := state_congr fun j hj => by unfold Own at hj; exact o j (by omega) (by omega)
      draft := draft_nil _
      news := rfl
      rounds := by show m.rounds ≤ 16; omega }
  have r0 : ((m.set 56 1 (by decide)).set 57 0 (by decide)).rounds = 0 := hr
  unfold step
  dsimp only
  rw [dite_eq_left gd]
  have w3 : (m.words 64).toNat ≤ 3 := UInt64.le_iff_toNat_le.mp gd.1
  unfold OdoDrive.Smmu.callOf at hi
  simp only at hi
  simp only [eq_iff, Mem.get_eq, UInt64.reduceToNat]
  have cs : (m.words 64).toNat = 0 ∨ (m.words 64).toNat = 1 ∨ (m.words 64).toNat = 2 ∨ (m.words 64).toNat = 3 := by omega
  rcases cs with e | e | e | e
  · rw [e] at hi
    cases hi
    simp only [e, ite_true]
    exact tick_ends start rfl b k _
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_true, ite_false]
    exact heard_ends start rfl b k _ _
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_true, ite_false]
    exact lend_ends start b k r0 (UInt64.le_iff_toNat_le.mp gd.2.1) (m.words 65) (m.words 66) (m.words 67) (m.words 68) (m.words 69)
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_false]
    exact cut_ends start b k r0 (UInt64.le_iff_toNat_le.mp gd.2.1) (m.words 65)

/-- A call that has none leaves a 0. -/
theorem step_refuses (hr : m.rounds = 0) (h : OdoDrive.Smmu.stepped m.words = none) : (step m).words 56 = 0 ∧ (step m).rounds = 0 := by
  unfold step
  dsimp only
  split
  · next c =>
    exfalso
    obtain ⟨c1, c2⟩ := guard_iff.mp c
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp c1
    unfold OdoDrive.Smmu.stepped at h
    rw [hi] at h
    simp only [ite_eq_left c2] at h
    cases h
  · exact ⟨by simp, hr⟩

/-- What the memory says after a call. -/
def said (m : M) (q : Job) : Option (Config × Answer) :=
  if m.words 56 = 1 then
    (OdoDrive.Actions.listIn 264 m.words).map fun l => (configOf m.words, stateOf m.words, l, OdoDrive.Smmu.newsOf m.words q)
  else none

/-- One call, as a core. Its input is the whole memory, with anything in it. -/
def stepper : Core Unit (Nat → UInt64) (Option (Config × Answer)) where
  specification _ words := OdoDrive.Smmu.stepped words
  running _ words := said (step ⟨words, 0⟩) (((OdoDrive.Smmu.callOf words).map OdoDrive.Smmu.asked).getD (.cut 0))
  rounds _ words := (step ⟨words, 0⟩).rounds
  budget _ := 16

theorem Is.config (h : Is w m s e l n) : configOf m.words = configOf w := by
  have f := fun j hj => h.fixed j hj
  unfold configOf
  rw [f 8 (by unfold Fixed; omega), f 9 (by unfold Fixed; omega), f 10 (by unfold Fixed; omega), f 11 (by unfold Fixed; omega),
    f 12 (by unfold Fixed; omega), f 13 (by unfold Fixed; omega), f 14 (by unfold Fixed; omega), f 15 (by unfold Fixed; omega),
    f 16 (by unfold Fixed; omega), f 17 (by unfold Fixed; omega), f 18 (by unfold Fixed; omega), f 20 (by unfold Fixed; omega), f 21 (by unfold Fixed; omega)]

/-- **A call keeps the promises of a core:** on any content of the memory. -/
theorem stepper_keeps : stepper.Promise := by
  have both : ∀ words : Nat → UInt64, stepper.running () words = OdoDrive.Smmu.stepped words ∧ stepper.rounds () words ≤ 16 := by
    intro words
    cases hs : OdoDrive.Smmu.stepped words with
    | none =>
      obtain ⟨r1, r2⟩ := step_refuses (m := ⟨words, 0⟩) rfl hs
      refine ⟨?_, by show (step _).rounds ≤ 16; omega⟩
      show said _ _ = _
      unfold said; rw [r1]; rfl
    | some y =>
      unfold OdoDrive.Smmu.stepped at hs
      split at hs
      · next i hi =>
        split at hs
        · next sh =>
          cases hs
          have r := step_ends (m := ⟨words, 0⟩) rfl hi sh
          obtain ⟨n, hn, x⟩ := r.is_
          refine ⟨?_, x.rounds⟩
          show said _ _ = _
          rw [hi]
          have li : Listed (step ⟨words, 0⟩) (OdoDrive.Smmu.step (configOf words) (stateOf words) i).2.1 :=
            ⟨by rw [r.first]; have := x.draft.place; exact ⟨by decide, this.1, Nat.le_trans this.2 (by decide)⟩, by rw [r.first]; exact x.draft.holds, x.draft.fits⟩
          have l := li.read
          simp only [UInt64.reduceToNat] at l
          have nw : OdoDrive.Smmu.newsOf (step ⟨words, 0⟩).words (OdoDrive.Smmu.asked i) = (OdoDrive.Smmu.step (configOf words) (stateOf words) i).2.2 := by
            rw [← hn]
            unfold OdoDrive.Smmu.newsOf tiding
            rw [x.config, x.state, ← x.news]
            rfl
          unfold said
          rw [ite_eq_left x.answer, l, x.config, x.state]
          simp only [Option.map_some, Option.getD_some]
          rw [nw]
        · cases hs
      · cases hs
  exact ⟨fun _ i => (both i).1, fun _ i => (both i).2⟩

/-- **After a call the memory is still a driver's,** so the next call has an answer too. -/
theorem step_shaped {words : Nat → UInt64} {i : Input Job} (hi : OdoDrive.Smmu.callOf words = some i)
    (sh : OdoDrive.Smmu.Shaped words) : OdoDrive.Smmu.Shaped (step ⟨words, 0⟩).words := by
  have r := step_ends (m := ⟨words, 0⟩) rfl hi sh
  obtain ⟨n, -, x⟩ := r.is_
  exact ⟨by rw [x.config]; exact sh.1, by rw [x.state]; exact r.shaped⟩

/-! ## Whether a device has its memory -/

/-- The question, as a core. -/
def viewer : Core Unit (Nat → UInt64) Bool where
  specification _ words := OdoDrive.Smmu.openedIn words
  running _ words := (opened ⟨words, 0⟩).words 60 = 1
  rounds _ words := (opened ⟨words, 0⟩).rounds
  budget _ := 16

/-- **The answer to the question is the specification's,** on any content of the memory. -/
theorem viewer_keeps : viewer.Promise := by
  have both : ∀ words : Nat → UInt64, decide ((opened ⟨words, 0⟩).words 60 = 1) = OdoDrive.Smmu.openedIn words ∧ (opened ⟨words, 0⟩).rounds ≤ 16 := by
    intro words
    unfold opened OdoDrive.Smmu.openedIn OdoDrive.Smmu.opened
    dsimp only
    have ce : Mem.get (size := 264) ⟨words, 0⟩ 16 (by decide) ≤ 16 ↔ (configOf words).devices ≤ 16 := UInt64.le_iff_toNat_le
    by_cases c : (configOf words).devices ≤ 16
    rotate_left
    · rw [dite_eq_right (mt ce.mp c)]
      exact ⟨by simp [c], Nat.zero_le _⟩
    rw [dite_eq_left (ce.mpr c)]
    have start : Is words (Mem.set (size := 264) ⟨words, 0⟩ 56 1 (by decide)) (stateOf words) 96 [] ((words 57).toNat, (words 58).toNat, (words 59).toNat) := {
      fixed := fun j hj => by rw [Mem.words_set]; exact ite_eq_right (by unfold Fixed at hj; simp only [UInt64.reduceToNat]; omega)
      answer := rfl
      state := state_congr fun j hj => by rw [Mem.words_set]; exact ite_eq_right (by unfold Own at hj; simp only [UInt64.reduceToNat]; omega)
      draft := draft_nil _
      news := rfl
      rounds := Nat.zero_le _ }
    refine find_rule start rfl c (words 65)
      (fun r => decide (r.words 60 = 1) = _ ∧ r.rounds ≤ 16) _ fun found m' g _ fo => ⟨?_, g.rounds⟩
    have fo : found.toNat = (stateOf words).find (words 65).toNat (configOf words).devices (configOf words).devices := fo
    generalize (stateOf words).find (words 65).toNat (configOf words).devices (configOf words).devices = F at fo ⊢
    have p : m'.get 30 (by decide) < 9 ↔ (stateOf words).phase < 9 := by to_nat [g.g_phase]
    have d : found < m'.get 16 (by decide) ↔ F < (configOf words).devices := by to_nat [g.c_devices, fo]
    have t : (decide (m'.get 30 (by decide) < 9) && (decide (found < m'.get 16 (by decide)) && decide (of m' found 2 (by decide) = 2))) = true ↔
        (stateOf words).phase < 9 ∧ F < (configOf words).devices ∧ ((stateOf words).slots F).link = 2 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, p, d]
      refine and_congr_right fun _ => and_congr_right fun x => ?_
      to_nat [g.s_link fo (by omega)]
    rw [Mem.words_set, ite_eq_left (by decide)]
    by_cases y : (stateOf words).phase < 9 ∧ F < (configOf words).devices ∧ ((stateOf words).slots F).link = 2
    · rw [ite_eq_left (t.mpr y)]; simp [c, y]
    · rw [ite_eq_right (mt t.mp y)]; simp [c, y]
  exact ⟨fun _ i => (both i).1, fun _ i => (both i).2⟩

end OdoDrive.Core.Smmu
