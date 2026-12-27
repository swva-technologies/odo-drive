-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Refinement.Asks

/-!
# The GEM driver's core: a call

`stepper_keeps`: on any content of its memory, the core that runs answers what the specification says.
-/

namespace OdoDrive.Core.Gem

open OdoDrive.Core.Actions (Listed)
open OdoDrive.Gem (Config State Slot Answer Job configOf stateOf closed most)

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat}

/-- What the caller asks is what the call says. -/
def jobOf (what start length : UInt64) : Job := if what = 3 then .receive ⟨start.toNat, length.toNat⟩ else .send ⟨start.toNat, length.toNat⟩

theorem submit_ends (h : Is w m s 96 [] n) (k : Known w) (what start length : UInt64) :
    Ends w (jobOf what start length) (submit m what start length) (OdoDrive.Gem.submit (configOf w) s (jobOf what start length)) := by
  unfold submit
  have c : (m.get 30 (by decide) ≠ 4 ∨ 36028797018963968 ≤ m.get 41 (by decide)) ↔ (s.phase ≠ OdoDrive.Gem.running ∨ most ≤ s.serial) := by
    to_nat [h.g_phase, h.g_serial]
  by_cases ph : s.phase ≠ OdoDrive.Gem.running ∨ most ≤ s.serial
  · rw [ite_eq_left (c.mpr ph)]
    have r := refuse_ends (q := jobOf what start length) h
    unfold OdoDrive.Gem.submit
    dsimp only
    rw [ite_eq_left ph]; exact r
  · rw [ite_eq_right (mt c.mp ph)]
    unfold jobOf
    by_cases t : what = 3
    · simp only [ite_eq_left t]; exact receives_ends h k ph start length
    · simp only [ite_eq_right t]; exact sends_ends h k ph start length

/-! ## Registers -/

theorem interrupted_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (v : UInt64) :
    Ends w q (interrupted m v) (OdoDrive.Gem.interrupted (configOf w) s v.toNat) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  have no : ∀ s : State, tiding (configOf w) s q (0, n2) = [] := fun _ => rfl
  have hq := k.queues
  have q1 : (m.words 14 + 1).toNat = (configOf w).queues + 1 := by
    rw [UInt64.toNat_add, h.c_queues]; simp only [UInt64.reduceToNat]; omega
  have b : (v / 16 % 8).toNat = bits v.toNat 4 3 := by
    unfold bits; simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat]
  unfold interrupted OdoDrive.Gem.interrupted
  to_nat [h.g_phase, h.g_step, q1, b, set_eq (v := v) (p := 2048) 11 rfl, h.c_clears]
  by_cases c : s.phase = 3 ∧ s.step = (configOf w).queues + 1
  · simp only [ite_eq_left c]
    have t := later_now h 1000000
    exact ((((((h.phase (lit 4)).asks (lit 0)).look t).rest t).write (lit 96) (by decide) (hp := by decide) (lit 0x28) (lit 0x8f2) (by decide)
      (by decide)).write (lit 99) (by decide) (hp := by decide) (lit 0) (lit 0x1c) (by decide) (by decide)).finish (lit 102) rfl
  simp only [ite_eq_right c]
  by_cases p : s.phase = 4
  rotate_left
  · simp only [ite_eq_right p]; exact h.quiet rfl
  simp only [ite_eq_left p]
  by_cases f : ¬ bits v.toNat 4 3 = 0 ∨ bit v.toNat 11 = true
  · simp only [ite_eq_left f]; exact fail_ends h
  simp only [ite_eq_right f]
  by_cases cl : (configOf w).clears = true
  · simp only [ite_eq_left cl]; exact nextSend_ends h k no (by decide) (lit 96)
  · simp only [ite_eq_right cl]
    exact nextSend_ends (h.write (lit 96) (by decide) (hp := by decide) (lit 0x24) (low_toNat v) (by decide) (low_lt _)) k no (by decide) (lit 99)

theorem heard_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (register v : UInt64) :
    Ends w q (heard m register v) (OdoDrive.Gem.heard (configOf w) s register.toNat v.toNat) := by
  unfold heard OdoDrive.Gem.heard
  to_nat [h.g_phase]
  by_cases r : register.toNat = 0x8
  · rw [ite_eq_left r, ite_eq_left (show _ = OdoDrive.Gem.status from r)]; exact ready_ends h hn k v
  rw [ite_eq_right r, ite_eq_right (show ¬ _ = OdoDrive.Gem.status from r)]
  by_cases r : register.toNat = 0x24
  · rw [ite_eq_left r, ite_eq_left (show _ = OdoDrive.Gem.interrupts from r)]; exact interrupted_ends h hn k v
  rw [ite_eq_right r, ite_eq_right (show ¬ _ = OdoDrive.Gem.interrupts from r)]
  by_cases r : register.toNat = 0x34
  · rw [ite_eq_left r, ite_eq_left (show _ = OdoDrive.Gem.management from r)]; exact told_ends h hn k rfl
  rw [ite_eq_right r, ite_eq_right (show ¬ _ = OdoDrive.Gem.management from r)]
  by_cases r : register.toNat = 0
  · rw [ite_eq_left r, ite_eq_left (show _ = OdoDrive.Gem.control from r)]
    obtain ⟨_, n2⟩ := n; cases hn
    by_cases p : s.phase = 0
    · simp only [ite_eq_left p]
      by_cases t : v.toNat = 16
      · simp only [ite_eq_left t]; exact (h.far (lit 1)).ask (lit 0x14) (by decide) rfl
      · simp only [ite_eq_right t]; exact again_ends h rfl
    · simp only [ite_eq_right p]; exact h.quiet rfl
  rw [ite_eq_right r, ite_eq_right (show ¬ _ = OdoDrive.Gem.control from r)]
  by_cases r : register.toNat = 0x14
  · rw [ite_eq_left r, ite_eq_left (show _ = OdoDrive.Gem.transmitStatus from r)]; exact halted_ends h hn k v
  · rw [ite_eq_right r, ite_eq_right (show ¬ _ = OdoDrive.Gem.transmitStatus from r)]
    obtain ⟨_, n2⟩ := n; cases hn
    exact h.quiet rfl

/-! ## Time -/

theorem tick_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (late : UInt64) :
    Ends w q (tick m late) (OdoDrive.Gem.tick (configOf w) s late.toNat) := by
  obtain ⟨_, n2⟩ := n; cases hn
  have mx : (if now m < late then late else now m).toNat = max late.toNat s.now := by
    have g := h.g_now
    unfold now
    simp only [UInt64.lt_iff_toNat_lt, Mem.get_eq, UInt64.reduceToNat, g]
    rw [pick_toNat (p := s.now < late.toNat) (lit late) g]
    split <;> omega
  have g := h.clock mx
  have bs := g.bounded.send
  have cn := k.counts
  unfold tick OdoDrive.Gem.tick
  dsimp only at bs ⊢
  generalize (if now m < late then late else now m) = time at mx g ⊢
  generalize m.set 32 time (by decide) = m1 at g ⊢
  have nw : time.toNat = max late.toNat s.now := mx
  have lt : (later time 1000).toNat = OdoDrive.Gem.later (max late.toNat s.now) 1000 := by rw [later_toNat, nw]; rfl
  have ky : (256 + m1.words 45).toNat = 256 + s.send := by rw [UInt64.toNat_add, g.g_send]; simp only [UInt64.reduceToNat]; omega
  have du := g.s_due ky (by omega)
  dsimp only at du
  to_nat [g.g_phase, g.g_sending, nw, du]
  by_cases p5 : s.phase = 5
  · simp only [ite_eq_left p5]; exact fail_ends g
  simp only [ite_eq_right p5]
  by_cases p4 : s.phase = 4
  · simp only [ite_eq_left p4]
    by_cases c : ¬ s.sending = 0 ∧ (s.slots (256 + s.send)).due ≤ max late.toNat s.now
    · simp only [ite_eq_left c]; exact fail_ends g
    · simp only [ite_eq_right c]; exact (g.rest lt).ask (lit 0x24) (by decide) rfl
  · simp only [ite_eq_right p4]
    exact (g.rest lt).ask (pick_toNat (lit 0) (lit 8)) (by split <;> decide) rfl

/-! ## A call -/

theorem shapes_iff : shapes m = true ↔ OdoDrive.Gem.Shaped m.words := by
  unfold shapes OdoDrive.Gem.Shaped
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, UInt64.lt_iff_toNat_lt,
    UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat, Nat.reducePow, Nat.reduceSub, UInt64.toNat_mod, Nat.reduceMul, and_assoc]

/-- **A call that has an answer:** it is the one of the specification. -/
theorem step_ends (hr : m.rounds = 0) {i : OdoDrive.Input Job} (hi : OdoDrive.Gem.callOf m.words = some i)
    (hs : OdoDrive.Gem.Shaped m.words) :
    Ends m.words (OdoDrive.Gem.asked i) (step m) (OdoDrive.Gem.step (configOf m.words) (stateOf m.words) i) := by
  obtain ⟨k, b⟩ := known hs
  have w4 : (m.words 64).toNat ≤ 4 := by
    refine Decidable.byContradiction fun c => ?_
    unfold OdoDrive.Gem.callOf at hi
    simp only at hi
    split at hi <;> first | omega | cases hi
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
      rounds := hr }
  unfold step
  rw [ite_eq_left ⟨UInt64.le_iff_toNat_le.mpr w4, shapes_iff.mpr hs⟩]
  have f := fun j hj => start.fixed j hj
  dsimp only
  generalize ((m.set 56 1 (by decide)).set 57 0 (by decide)) = m1 at start f ⊢
  unfold OdoDrive.Gem.callOf at hi
  simp only at hi
  simp only [eq_iff, Mem.get_eq, UInt64.reduceToNat]
  rw [f 67 (by unfold Fixed; omega), f 68 (by unfold Fixed; omega)]
  have cases5 : (m.words 64).toNat = 0 ∨ (m.words 64).toNat = 1 ∨ (m.words 64).toNat = 2 ∨ (m.words 64).toNat = 3 ∨ (m.words 64).toNat = 4 := by omega
  rcases cases5 with e | e | e | e | e
  · rw [e] at hi
    cases hi
    simp only [e, ite_true]
    exact tick_ends start rfl k _
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_true, ite_false]
    exact heard_ends start rfl k _ _
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_true, ite_false]
    exact loaded_ends start rfl k _ _ _ _
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_false]
    have r := submit_ends start k (m.words 64) (m.words 65) (m.words 66)
    rw [show jobOf (m.words 64) (m.words 65) (m.words 66) = .receive ⟨(m.words 65).toNat, (m.words 66).toNat⟩ from ite_eq_left (eq_iff.mpr e)] at r
    exact r
  · rw [e] at hi
    cases hi
    simp only [e, Nat.reduceEqDiff, ite_false]
    have r := submit_ends start k (m.words 64) (m.words 65) (m.words 66)
    rw [show jobOf (m.words 64) (m.words 65) (m.words 66) = .send ⟨(m.words 65).toNat, (m.words 66).toNat⟩ from
      ite_eq_right (fun x => by rw [eq_iff, e] at x; cases x)] at r
    exact r

/-- A call that has none leaves a 0. -/
theorem step_refuses (hr : m.rounds = 0) (h : OdoDrive.Gem.stepped m.words = none) : (step m).words 56 = 0 ∧ (step m).rounds = 0 := by
  unfold step
  dsimp only
  split
  · next c =>
    exfalso
    have sh := shapes_iff.mp c.2
    have w4 : (m.words 64).toNat ≤ 4 := UInt64.le_iff_toNat_le.mp c.1
    have ex : ∃ i, OdoDrive.Gem.callOf m.words = some i := by
      unfold OdoDrive.Gem.callOf; simp only
      have : (m.words 64).toNat = 0 ∨ (m.words 64).toNat = 1 ∨ (m.words 64).toNat = 2 ∨ (m.words 64).toNat = 3 ∨ (m.words 64).toNat = 4 := by omega
      rcases this with e | e | e | e | e <;> rw [e] <;> exact ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := ex
    unfold OdoDrive.Gem.stepped at h
    rw [hi] at h
    simp only [ite_eq_left sh] at h
    cases h
  · exact ⟨by simp, hr⟩

/-- What the memory says after a call. -/
def said (m : M) (q : Job) : Option (Config × Answer) :=
  if m.words 56 = 1 then
    (OdoDrive.Actions.listIn 3232 m.words).map fun l => (configOf m.words, stateOf m.words, l, OdoDrive.Gem.newsOf m.words q)
  else none

/-- One call, as a core. Its input is the whole memory, with anything in it. -/
def stepper : Core Unit (Nat → UInt64) (Option (Config × Answer)) where
  specification _ words := OdoDrive.Gem.stepped words
  running _ words := said (step ⟨words, 0⟩) (((OdoDrive.Gem.callOf words).map OdoDrive.Gem.asked).getD (.receive ⟨0, 0⟩))
  rounds _ words := (step ⟨words, 0⟩).rounds
  budget _ := 0

theorem Is.config (h : Is w m s e l n) (k : Known w) : configOf m.words = configOf w := by
  have f := fun j hj => h.fixed j hj
  have wp := k.fixes
  unfold configOf
  rw [f 8 (by unfold Fixed; omega), f 9 (by unfold Fixed; omega), f 10 (by unfold Fixed; omega), f 11 (by unfold Fixed; omega),
    f 12 (by unfold Fixed; omega), f 13 (by unfold Fixed; omega), f 14 (by unfold Fixed; omega), f 15 (by unfold Fixed; omega),
    f 16 (by unfold Fixed; omega), f 17 (by unfold Fixed; omega), f 18 (by unfold Fixed; omega), f 19 (by unfold Fixed; omega),
    f 20 (by unfold Fixed; omega), f 21 (by unfold Fixed; omega), f 22 (by unfold Fixed; omega), f 23 (by unfold Fixed; omega),
    f 24 (by unfold Fixed; omega), f 25 (by unfold Fixed; omega), f 26 (by unfold Fixed; omega), f 27 (by unfold Fixed; omega),
    f 28 (by unfold Fixed; omega), f 29 (by unfold Fixed; omega)]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [f (72 + 4 * i) (by unfold Fixed; omega), f (73 + 4 * i) (by unfold Fixed; omega), f (74 + 4 * i) (by unfold Fixed; omega),
    f (75 + 4 * i) (by unfold Fixed; omega)]

/-- **A call keeps the promises of a core:** on any content of the memory. -/
theorem stepper_keeps : stepper.Promise := by
  have both : ∀ words : Nat → UInt64, stepper.running () words = OdoDrive.Gem.stepped words ∧ stepper.rounds () words ≤ 0 := by
    intro words
    cases hs : OdoDrive.Gem.stepped words with
    | none =>
      obtain ⟨r1, r2⟩ := step_refuses (m := ⟨words, 0⟩) rfl hs
      refine ⟨?_, Nat.le_of_eq r2⟩
      show said _ _ = _
      unfold said; rw [r1]; rfl
    | some y =>
      unfold OdoDrive.Gem.stepped at hs
      split at hs
      · next i hi =>
        split at hs
        · next sh =>
          cases hs
          have r := step_ends (m := ⟨words, 0⟩) rfl hi sh
          obtain ⟨n, hn, x⟩ := r.is_
          refine ⟨?_, Nat.le_of_eq x.rounds⟩
          show said _ _ = _
          rw [hi]
          have li : Listed (step ⟨words, 0⟩) (OdoDrive.Gem.step (configOf words) (stateOf words) i).2.1 :=
            ⟨by rw [r.first]; have := x.draft.place; exact ⟨by decide, this.1, Nat.le_trans this.2 (by decide)⟩, by rw [r.first]; exact x.draft.holds, x.draft.fits⟩
          have l := li.read
          simp only [UInt64.reduceToNat] at l
          have nw : OdoDrive.Gem.newsOf (step ⟨words, 0⟩).words (OdoDrive.Gem.asked i) = (OdoDrive.Gem.step (configOf words) (stateOf words) i).2.2 := by
            rw [← hn]
            unfold OdoDrive.Gem.newsOf tiding
            rw [x.config (known sh).1, x.state, ← x.news]
            rfl
          unfold said
          rw [ite_eq_left x.answer, l, x.config (known sh).1, x.state]
          simp only [Option.map_some, Option.getD_some]
          rw [nw]
        · cases hs
      · cases hs
  exact ⟨fun _ i => (both i).1, fun _ i => (both i).2⟩

/-- **After a call the memory is still a driver's,** so the next call has an answer too. -/
theorem step_shaped {words : Nat → UInt64} {i : Input Job} (hi : OdoDrive.Gem.callOf words = some i)
    (sh : OdoDrive.Gem.Shaped words) : OdoDrive.Gem.Shaped (step ⟨words, 0⟩).words := by
  obtain ⟨n, -, x⟩ := (step_ends (m := ⟨words, 0⟩) rfl hi sh).is_
  have b := x.bounded
  rw [← x.state] at b
  have f := fun j hj => x.fixed j hj
  unfold OdoDrive.Gem.Shaped at sh ⊢
  dsimp only at sh ⊢
  rw [f 8 (by unfold Fixed; omega), f 14 (by unfold Fixed; omega), f 17 (by unfold Fixed; omega), f 19 (by unfold Fixed; omega),
    f 20 (by unfold Fixed; omega), f 21 (by unfold Fixed; omega), f 22 (by unfold Fixed; omega), f 23 (by unfold Fixed; omega),
    f 24 (by unfold Fixed; omega), f 25 (by unfold Fixed; omega), f 26 (by unfold Fixed; omega), f 28 (by unfold Fixed; omega)]
  exact ⟨sh.1, b.talk, b.serial, b.receive.1, b.receive.2, b.send.1, b.send.2⟩

end OdoDrive.Core.Gem
