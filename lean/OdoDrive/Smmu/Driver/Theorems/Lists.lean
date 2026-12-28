-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Spec

/-!
# What the lists of the driver of an SMMU look like

A list asks at most once, and at its end, and no answer leads to another question (`answers_ask_nothing_more`). Only a request is answered. After the time was
told, no device is being cut off whose time is over. None of this needs the invariant.
-/

namespace OdoDrive.Smmu

variable {c : Config} {s : State}

/-- These ask for one thing at most, at the end. -/
def Asking (l : List Action) : Prop := ∀ a ∈ l.dropLast, a.asks = false

/-- An answer whose list asks at its end, and whose news answers no request. -/
def Tidy (a : Answer) : Prop := Asking a.2.1 ∧ a.2.2.filterMap News.answer = []

/-- Shows that a list asks at its end, if at all. -/
macro "at_end" : tactic => `(tactic| (unfold Asking; simp [Action.asks]))

theorem silent_map {l : List Nat} {f : Nat → News Job} (h : ∀ k, News.answer (f k) = none) : (l.map f).filterMap News.answer = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.filterMap_cons, h]; exact ih

theorem tidy_ite {p : Prop} [Decidable p] {a b : Answer} (h : Tidy a) (h' : Tidy b) : Tidy (if p then a else b) := by
  split
  · exact h
  · exact h'

theorem tidy_quiet : Tidy (quiet s) := ⟨nofun, rfl⟩
theorem tidy_fail : Tidy (fail c s) := ⟨by unfold fail stop; at_end, silent_map fun _ => rfl⟩
theorem tidy_stop {phase : Nat} : Tidy (stop s phase []) := ⟨by unfold stop; at_end, rfl⟩
theorem tidy_resume : Tidy (resume c s) := ⟨by unfold resume; at_end, rfl⟩
theorem tidy_one {s : State} {a : Action} : Tidy (s, [a], []) := ⟨by at_end, rfl⟩
theorem tidy_none {s : State} : Tidy (s, [], []) := ⟨nofun, rfl⟩
theorem tidy_flushed {s : State} {phase : Nat} : Tidy (flushed c s phase [] []) := ⟨by unfold flushed; at_end, rfl⟩
theorem tidy_flushed_store {s : State} {phase a l : Nat} {ws : List Nat} : Tidy (flushed c s phase [.store a ws l] []) := ⟨by unfold flushed; at_end, rfl⟩
theorem tidy_begin : Tidy (begin_ c s) := ⟨by unfold begin_; at_end, rfl⟩

theorem tidy_forgot : Tidy (forgot c s) := by
  unfold forgot
  exact tidy_ite tidy_one (tidy_ite tidy_flushed_store (tidy_ite tidy_none (tidy_ite ⟨nofun, rfl⟩ (tidy_ite ⟨by at_end, silent_map fun _ => rfl⟩ tidy_quiet))))

theorem tidy_heard (r v : Nat) : Tidy (heard c s r v) := by
  unfold heard
  exact tidy_ite (tidy_ite tidy_forgot tidy_quiet) (tidy_ite (tidy_ite (tidy_ite tidy_flushed tidy_quiet) (tidy_ite (tidy_ite tidy_none tidy_quiet)
    (tidy_ite (tidy_ite tidy_resume tidy_quiet) (tidy_ite (tidy_ite tidy_flushed tidy_quiet) (tidy_ite (tidy_ite tidy_none tidy_quiet) tidy_quiet))))) tidy_quiet)

theorem tidy_tick (now : Nat) : Tidy (tick c s now) := by
  unfold tick passed
  exact tidy_ite tidy_quiet (tidy_ite (tidy_ite tidy_one (tidy_ite tidy_one tidy_begin)) (tidy_ite (tidy_ite tidy_one tidy_flushed_store)
    (tidy_ite (tidy_ite tidy_one tidy_one) (tidy_ite (tidy_ite tidy_fail tidy_stop) tidy_one))))

/-- **A request is answered once, and at once.** -/
theorem tidy_submit (q : Job) : Asking (submit c s q).2.1 ∧ (submit c s q).2.2.filterMap News.answer = [q] := by
  have m0 : Asking [] := nofun
  cases q with
  | lend stream rings data =>
    show Asking (lend c s stream rings data).2.1 ∧ (lend c s stream rings data).2.2.filterMap News.answer = _
    unfold lend; dsimp only; split <;> exact ⟨m0, rfl⟩
  | cut stream =>
    show Asking (cut c s stream).2.1 ∧ (cut c s stream).2.2.filterMap News.answer = _
    unfold cut; dsimp only; split
    · exact ⟨by unfold flushed; at_end, rfl⟩
    · exact ⟨m0, rfl⟩

/-! ## Questions -/

/-- This answer asks nothing. -/
def Mute (a : Answer) : Prop := ∀ q ∈ a.2.1, q.asks = false

theorem mute_ite {p : Prop} [Decidable p] {a b : Answer} (h : Mute a) (h' : Mute b) : Mute (if p then a else b) := by
  split
  · exact h
  · exact h'

/-- **What the SMMU says leads to no other question.** So a call ends after one. -/
theorem answers_ask_nothing_more (r v : Nat) : Mute (heard c s r v) := by
  have q : ∀ {s : State} {n : List (News Job)}, Mute (s, [], n) := nofun
  have f : ∀ {s : State} {phase : Nat} {a l : Nat} {ws : List Nat}, Mute (flushed c s phase [.store a ws l] []) := by unfold flushed Mute; simp [Action.asks]
  have f0 : ∀ {s : State} {phase : Nat}, Mute (flushed c s phase [] []) := by unfold flushed Mute; simp [Action.asks]
  have w : ∀ {s : State} {r v : Nat}, Mute (s, [.write r v], []) := by unfold Mute; simp [Action.asks]
  have w' : ∀ {s : State} {r v : Nat} {n : List (News Job)}, Mute (s, [.write r v], n) := by unfold Mute; simp [Action.asks]
  have r : Mute (resume c s) := by unfold resume Mute; simp [Action.asks]
  unfold heard forgot
  exact mute_ite (mute_ite (mute_ite w (mute_ite f (mute_ite q (mute_ite q (mute_ite w' q))))) q) (mute_ite (mute_ite (mute_ite f0 q) (mute_ite (mute_ite q q)
    (mute_ite (mute_ite r q) (mute_ite (mute_ite f0 q) (mute_ite (mute_ite q q) q))))) q)

/-! ## News of success -/

/-- Nothing succeeds in this news. -/
def Barren (a : Answer) : Prop := ∀ k m, .finished k (some m) ∉ a.2.2

theorem barren_ite {p : Prop} [Decidable p] {a b : Answer} (h : p → Barren a) (h' : ¬ p → Barren b) : Barren (if p then a else b) := by
  split
  · exact h ‹_›
  · exact h' ‹_›

/-- **A request succeeds only when the SMMU has forgotten a device** that is cut off. -/
theorem succeeds {i : Input Job} {k m : Nat} (h : .finished k (some m) ∈ (step c s i).2.2) : i = .register ordersDone s.bell ∧ s.phase = cutting := by
  have e : ∀ {s : State} {l : List Action}, Barren (s, l, []) := nofun
  have fe : ∀ {s : State} {phase : Nat} {l : List Action}, Barren (flushed c s phase l []) := nofun
  cases i with
  | submit q =>
    exfalso
    cases q with
    | lend stream rings data =>
      revert h; show ¬ _ ∈ (lend c s stream rings data).2.2
      unfold lend; dsimp only; split <;> simp
    | cut stream =>
      revert h; show ¬ _ ∈ (cut c s stream).2.2
      unfold cut; dsimp only; split <;> simp [flushed]
  | words => exact absurd h List.not_mem_nil
  | time now =>
    refine absurd h ?_
    have bf : ∀ {s : State}, Barren (fail c s) := fun k m h => by simp [fail, stop] at h
    have bs : ∀ {s : State} {phase : Nat}, Barren (stop s phase []) := nofun
    have : Barren (tick c s now) := by
      unfold tick passed
      exact barren_ite (fun _ => e) fun _ => barren_ite (fun _ => barren_ite (fun _ => e) fun _ => barren_ite (fun _ => e) fun _ => e) fun _ =>
        barren_ite (fun _ => barren_ite (fun _ => e) fun _ => fe) fun _ => barren_ite (fun _ => barren_ite (fun _ => e) fun _ => e) fun _ =>
          barren_ite (fun _ => barren_ite (fun _ => bf) fun _ => bs) fun _ => e
    exact this k m
  | register r v =>
    refine Classical.byContradiction fun n => ?_
    revert h
    show ¬ _ ∈ (heard c s r v).2.2
    have : Barren (heard c s r v) := by
      unfold heard forgot
      have re : Barren (resume c s) := nofun
      refine barren_ite (fun h1 => barren_ite (fun h2 => barren_ite (fun _ => e) fun _ => barren_ite (fun _ => fe) fun _ => barren_ite (fun _ => e) fun _ =>
        barren_ite (fun h3 => ?_) fun _ => barren_ite (fun _ => ?_) fun _ => e) fun _ => e) fun _ => barren_ite (fun _ => barren_ite (fun _ =>
          barren_ite (fun _ => fe) fun _ => e) fun _ => barren_ite (fun _ => barren_ite (fun _ => e) fun _ => e) fun _ => barren_ite (fun _ =>
            barren_ite (fun _ => re) fun _ => e) fun _ => barren_ite (fun _ => barren_ite (fun _ => fe) fun _ => e) fun _ => barren_ite (fun _ =>
              barren_ite (fun _ => e) fun _ => e) fun _ => e) fun _ => e
      · exact absurd ⟨by rw [h1, h2], h3⟩ n
      · intro k m h; simp at h
    exact this k m

/-! ## After the time was told -/

/-- If a device is being cut off, there is still time for that. -/
def Early (a : Answer) : Prop := a.1.phase = cutting → a.1.now < a.1.due

theorem early_ite {p : Prop} [Decidable p] {a b : Answer} (h : p → Early a) (h' : ¬ p → Early b) : Early (if p then a else b) := by
  split
  · exact h ‹_›
  · exact h' ‹_›

/-- **After the time was told, no device is being cut off whose time is over.** -/
theorem early_tick (now : Nat) : Early (tick c s now) := by
  have not : ∀ {a : Answer}, a.1.phase ≠ cutting → Early a := fun h x => absurd x h
  have off : ∀ {s : State}, Changing s.phase → s.phase ≠ cutting := fun h e => absurd h (by rw [e]; decide)
  unfold tick
  generalize ({ s with now := max now s.now } : State) = s
  unfold passed
  refine early_ite (fun h => not (by show s.phase ≠ _; rw [h]; decide)) fun _ => early_ite (fun h => ?_) fun _ => early_ite (fun h => ?_) fun _ =>
    early_ite (fun h => early_ite (fun _ => not (off h)) fun _ => not (off h)) fun _ => early_ite (fun _ => early_ite (fun _ => not (show halting ≠ cutting by decide))
      fun _ => not (show halting ≠ cutting by decide)) fun h _ => Nat.lt_of_not_le h
  · exact early_ite (fun _ => not (by show s.phase ≠ _; rw [h]; decide)) fun _ => early_ite (fun _ => not (by show s.phase ≠ _; rw [h]; decide)) fun _ =>
      not (show starting ≠ cutting by decide)
  · exact early_ite (fun _ => not (by show s.phase ≠ _; rw [h]; decide)) fun _ => not (show settling ≠ cutting by decide)

end OdoDrive.Smmu
