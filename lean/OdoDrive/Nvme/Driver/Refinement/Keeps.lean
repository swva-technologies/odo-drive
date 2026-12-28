-- SPDX-License-Identifier: MIT
import OdoDrive.Nvme.Driver.Refinement.Asks

/-!
# The NVMe driver's core: a call

`stepper_keeps`: on any content of its memory, the core that runs answers what the specification says.
-/

namespace OdoDrive.Core.Nvme

open OdoDrive.Core.Actions (Listed)
open OdoDrive.Nvme (Config State Slot Answer Job configOf stateOf)

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat}

/-! ## A call -/

theorem shapes_iff : shapes m = true ↔ OdoDrive.Nvme.Shaped m.words := by
  unfold shapes OdoDrive.Nvme.Shaped
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, eq_iff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Mem.get_eq,
    UInt64.reduceToNat, Nat.reducePow, Nat.reduceSub, and_assoc, ne_eq, Decidable.imp_iff_not_or]

/-- What the core asks before it does anything is that the words are a driver's and say a call. -/
theorem guard_iff : (m.get 64 (by decide) ≤ 5 ∧ (m.get 64 (by decide) = 2 → m.get 67 (by decide) ≤ 8) ∧ m.get 16 (by decide) ≤ 64 ∧ shapes m = true) ↔
    ((OdoDrive.Nvme.callOf m.words).isSome ∧ OdoDrive.Nvme.Shaped m.words) := by
  rw [shapes_iff]
  have d : OdoDrive.Nvme.Shaped m.words → (m.words 16).toNat ≤ 64 := fun x => x.1.2.2.2.2.1.2
  have c : (OdoDrive.Nvme.callOf m.words).isSome ↔ (m.words 64).toNat ≤ 5 ∧ ((m.words 64).toNat = 2 → (m.words 67).toNat ≤ 8) := by
    unfold OdoDrive.Nvme.callOf
    dsimp only
    split
    · next e => simp [e]
    · next e => simp [e]
    · next e => split <;> simp_all
    · next e => simp [e]
    · next e => simp [e]
    · next e => simp [e]
    · next h0 h1 h2 h3 h4 h5 =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      rintro ⟨x, -⟩
      have : (m.words 64).toNat = 0 ∨ (m.words 64).toNat = 1 ∨ (m.words 64).toNat = 2 ∨ (m.words 64).toNat = 3 ∨ (m.words 64).toNat = 4 ∨
        (m.words 64).toNat = 5 := by omega
      exact this.elim h0 (·.elim h1 (·.elim h2 (·.elim h3 (·.elim h4 h5))))
  rw [c]
  to_nat [and_assoc]
  exact ⟨fun ⟨a, b, _, e⟩ => ⟨a, b, e⟩, fun ⟨a, b, e⟩ => ⟨a, b, d e, e⟩⟩

/-- **A call that has an answer:** it is the one of the specification. -/
theorem step_ends (hr : m.rounds = 0) {i : OdoDrive.Input Job} (hi : OdoDrive.Nvme.callOf m.words = some i)
    (hs : OdoDrive.Nvme.Shaped m.words) :
    Ends m.words (OdoDrive.Nvme.asked i) (step m) (OdoDrive.Nvme.step (configOf m.words) (stateOf m.words) i) := by
  obtain ⟨k, b⟩ := known hs
  have gd := guard_iff.mpr ⟨by rw [hi]; rfl, hs⟩
  have start : Is m.words ((m.set 56 1 (by decide)).set 57 0 (by decide)) (stateOf m.words) 96 [] (0, (m.words 58).toNat, (m.words 59).toNat) := by
    have o : ∀ j, j ≠ 56 → j ≠ 57 → ((m.set 56 1 (by decide)).set 57 0 (by decide)).words j = m.words j := fun j h1 h2 => by
      simp only [Mem.words_set, UInt64.reduceToNat]
      rw [ite_eq_right h2, ite_eq_right h1]
    exact {
      fixed := fun j hj => by unfold Fixed at hj; exact o j (by omega) (by omega)
      answer := rfl
      state := state_congr fun j hj => by unfold Own at hj; exact o j (by omega) (by omega)
      bounded := b
      draft := draft_nil _
      news := rfl
      rounds := by show m.rounds ≤ 64; omega }
  have r0 : ((m.set 56 1 (by decide)).set 57 0 (by decide)).rounds = 0 := hr
  unfold step
  dsimp only
  rw [dite_eq_left gd]
  have w5 : (m.words 64).toNat ≤ 5 := UInt64.le_iff_toNat_le.mp gd.1
  unfold OdoDrive.Nvme.callOf at hi
  simp only at hi
  simp only [eq_iff, Mem.get_eq, UInt64.reduceToNat]
  have cs : (m.words 64).toNat = 0 ∨ (m.words 64).toNat = 1 ∨ (m.words 64).toNat = 2 ∨ (m.words 64).toNat = 3 ∨ (m.words 64).toNat = 4 ∨
    (m.words 64).toNat = 5 := by omega
  rcases cs with e | e | e | e | e | e
  · rw [e] at hi
    cases hi
    simp only [e, ite_true]
    exact tick_ends start rfl k r0 _ _
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_true, ite_false]
    exact heard_ends start rfl k _ _
  · rw [e] at hi
    have bc : (m.words 67).toNat ≤ 8 := UInt64.le_iff_toNat_le.mp (gd.2.1 (eq_iff.mpr e))
    simp only [ite_eq_left bc] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_true, ite_false]
    exact loaded_ends start rfl k _ _ bc
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_false]
    have r := submit_ends start k r0 (UInt64.le_iff_toNat_le.mp gd.2.2.1) (m.words 64) (m.words 65) (m.words 66) (m.words 67) (m.words 68)
    rw [show jobOf (m.words 64) (m.words 65) (m.words 66) (m.words 67) (m.words 68) =
        .read (m.words 65).toNat (m.words 66).toNat ⟨(m.words 67).toNat, (m.words 68).toNat⟩ by
      unfold jobOf; rw [ite_eq_right (fun x => by rw [eq_iff, e] at x; cases x), ite_eq_left (eq_iff.mpr e)]] at r
    exact r
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_false]
    have r := submit_ends start k r0 (UInt64.le_iff_toNat_le.mp gd.2.2.1) (m.words 64) (m.words 65) (m.words 66) (m.words 67) (m.words 68)
    rw [show jobOf (m.words 64) (m.words 65) (m.words 66) (m.words 67) (m.words 68) =
        .write (m.words 65).toNat (m.words 66).toNat ⟨(m.words 67).toNat, (m.words 68).toNat⟩ by
      unfold jobOf; rw [ite_eq_right (fun x => by rw [eq_iff, e] at x; cases x), ite_eq_right (fun x => by rw [eq_iff, e] at x; cases x)]] at r
    exact r
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_false]
    have r := submit_ends start k r0 (UInt64.le_iff_toNat_le.mp gd.2.2.1) (m.words 64) (m.words 65) (m.words 66) (m.words 67) (m.words 68)
    rw [show jobOf (m.words 64) (m.words 65) (m.words 66) (m.words 67) (m.words 68) = .flush by
      unfold jobOf; rw [ite_eq_left (eq_iff.mpr e)]] at r
    exact r

/-- A call that has none leaves a 0. -/
theorem step_refuses (hr : m.rounds = 0) (h : OdoDrive.Nvme.stepped m.words = none) : (step m).words 56 = 0 ∧ (step m).rounds = 0 := by
  unfold step
  dsimp only
  split
  · next c =>
    exfalso
    obtain ⟨c1, c2⟩ := guard_iff.mp c
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp c1
    unfold OdoDrive.Nvme.stepped at h
    rw [hi] at h
    simp only [ite_eq_left c2] at h
    cases h
  · exact ⟨by simp, hr⟩

/-- What the memory says after a call. -/
def said (m : M) (q : Job) : Option (Config × Answer) :=
  if m.words 56 = 1 then
    (OdoDrive.Actions.listIn 640 m.words).map fun l => (configOf m.words, stateOf m.words, l, OdoDrive.Nvme.newsOf m.words q)
  else none

/-- One call, as a core. Its input is the whole memory, with anything in it. -/
def stepper : Core Unit (Nat → UInt64) (Option (Config × Answer)) where
  specification _ words := OdoDrive.Nvme.stepped words
  running _ words := said (step ⟨words, 0⟩) (((OdoDrive.Nvme.callOf words).map OdoDrive.Nvme.asked).getD .flush)
  rounds _ words := (step ⟨words, 0⟩).rounds
  budget _ := 64

theorem Is.config (h : Is w m s e l n) : configOf m.words = configOf w := by
  have f := fun j hj => h.fixed j hj
  unfold configOf
  rw [f 8 (by unfold Fixed; omega), f 9 (by unfold Fixed; omega), f 10 (by unfold Fixed; omega), f 11 (by unfold Fixed; omega),
    f 12 (by unfold Fixed; omega), f 13 (by unfold Fixed; omega), f 14 (by unfold Fixed; omega), f 15 (by unfold Fixed; omega),
    f 16 (by unfold Fixed; omega), f 17 (by unfold Fixed; omega), f 18 (by unfold Fixed; omega), f 19 (by unfold Fixed; omega),
    f 20 (by unfold Fixed; omega), f 21 (by unfold Fixed; omega)]

/-- **A call keeps the promises of a core:** on any content of the memory. -/
theorem stepper_keeps : stepper.Promise := by
  have both : ∀ words : Nat → UInt64, stepper.running () words = OdoDrive.Nvme.stepped words ∧ stepper.rounds () words ≤ 64 := by
    intro words
    cases hs : OdoDrive.Nvme.stepped words with
    | none =>
      obtain ⟨r1, r2⟩ := step_refuses (m := ⟨words, 0⟩) rfl hs
      refine ⟨?_, by show (step _).rounds ≤ 64; omega⟩
      show said _ _ = _
      unfold said; rw [r1]; rfl
    | some y =>
      unfold OdoDrive.Nvme.stepped at hs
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
          have li : Listed (step ⟨words, 0⟩) (OdoDrive.Nvme.step (configOf words) (stateOf words) i).2.1 :=
            ⟨by rw [r.first]; have := x.draft.place; exact ⟨by decide, this.1, Nat.le_trans this.2 (by decide)⟩, by rw [r.first]; exact x.draft.holds, x.draft.fits⟩
          have l := li.read
          simp only [UInt64.reduceToNat] at l
          have nw : OdoDrive.Nvme.newsOf (step ⟨words, 0⟩).words (OdoDrive.Nvme.asked i) = (OdoDrive.Nvme.step (configOf words) (stateOf words) i).2.2 := by
            rw [← hn]
            unfold OdoDrive.Nvme.newsOf tiding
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
theorem step_shaped {words : Nat → UInt64} {i : Input Job} (hi : OdoDrive.Nvme.callOf words = some i)
    (sh : OdoDrive.Nvme.Shaped words) : OdoDrive.Nvme.Shaped (step ⟨words, 0⟩).words := by
  obtain ⟨n, -, x⟩ := (step_ends (m := ⟨words, 0⟩) rfl hi sh).is_
  have b := x.bounded
  rw [← x.state] at b
  have f := fun j hj => x.fixed j hj
  unfold OdoDrive.Nvme.Shaped at sh ⊢
  dsimp only at sh ⊢
  rw [f 8 (by unfold Fixed; omega), f 14 (by unfold Fixed; omega), f 15 (by unfold Fixed; omega), f 16 (by unfold Fixed; omega),
    f 17 (by unfold Fixed; omega), f 20 (by unfold Fixed; omega)]
  exact ⟨sh.1, b.step, b.talk, b.head, b.turn, b.tail, b.most, b.serial⟩

end OdoDrive.Core.Nvme
