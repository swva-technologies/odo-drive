-- SPDX-License-Identifier: MIT
import OdoDrive.Nvme.Driver.Spec

/-!
# What the NVMe driver's lists look like

A list asks at most once, and at its end. Only a request is answered. And after the time was told, no request is open whose time
is over. None of this needs the invariant.
-/

namespace OdoDrive.Nvme

variable {c : Config} {s : State}

/-- These ask for one thing at most, at the end. -/
def Asking (l : List Action) : Prop := ∀ a ∈ l.dropLast, a.asks = false

/-- No request is answered in this news. -/
def Silent (news : List (News Job)) : Prop := news.filterMap News.answer = []

/-- An answer whose list asks at its end, and whose news answers no request. -/
def Tidy (a : Answer) : Prop := Asking a.2.1 ∧ Silent a.2.2

/-- Shows that a list asks at its end, if at all. -/
macro "at_end" : tactic => `(tactic| (unfold Asking; simp [Action.asks]))

/-- Every request in this list has news of one kind, which answers none. -/
theorem silent_map {l : List Nat} {f : Nat → News Job} (h : ∀ k, News.answer (f k) = none) : Silent (l.map f) := by
  unfold Silent
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.filterMap_cons, h]; exact ih

theorem tidy_quiet : Tidy (quiet s) := ⟨by unfold quiet; at_end, rfl⟩
theorem tidy_halt (step : Nat) : Tidy (halt c s step) := ⟨by unfold halt; at_end, silent_map fun _ => rfl⟩
theorem tidy_fail : Tidy (fail c s) := tidy_halt 1
theorem tidy_send (n step : Nat) : Tidy (send c s n step) := ⟨by unfold send Config.heard; split <;> at_end, rfl⟩
theorem tidy_refuse (found : Nat) : Tidy (refuse s found) := ⟨by unfold refuse; at_end, rfl⟩
theorem tidy_enable : Tidy (enable c s) := ⟨by unfold enable; at_end, rfl⟩

theorem tidy_ite {p : Prop} [Decidable p] {a b : Answer} (h : Tidy a) (h' : Tidy b) : Tidy (if p then a else b) := by
  split
  · exact h
  · exact h'

theorem tidy_one {s : State} {a : Action} : Tidy (s, [a], []) := ⟨by at_end, rfl⟩

theorem tidy_answered (a b : Nat) : Tidy (answered c s a b) := by
  unfold answered
  exact tidy_ite tidy_quiet (tidy_ite tidy_fail (tidy_ite tidy_one (tidy_ite tidy_one (tidy_send _ _))))

theorem tidy_talked (ws : List Nat) : Tidy (talked c s ws) := by
  unfold talked
  refine tidy_ite ?_ (tidy_ite ?_ (tidy_ite ?_ ?_))
  · split
    · exact tidy_send _ _
    · exact tidy_fail
  · split
    · exact tidy_ite (tidy_refuse _) tidy_one
    · exact tidy_fail
  · split
    · exact tidy_ite (tidy_send _ _) (tidy_refuse _)
    · exact tidy_fail
  · split
    · exact tidy_answered _ _
    · exact tidy_fail

theorem tidy_completed (a b : Nat) : Tidy (completed c s a b) := by
  unfold completed
  refine tidy_ite (tidy_ite tidy_one tidy_quiet) (tidy_ite ⟨?_, rfl⟩ tidy_fail)
  dsimp only
  split <;> at_end

theorem tidy_loaded (x f : Nat) (ws : List Nat) : Tidy (loaded c s x ws f) := by
  unfold loaded
  refine tidy_ite (tidy_ite ?_ tidy_fail) (tidy_ite (tidy_ite (tidy_talked _) tidy_fail) (tidy_ite tidy_fail tidy_quiet))
  split
  · exact tidy_completed _ _
  · exact tidy_fail

theorem tidy_heard (r v : Nat) : Tidy (heard c s r v) := by
  unfold heard
  exact tidy_ite tidy_quiet (tidy_ite (tidy_ite tidy_quiet ⟨nofun, silent_map fun _ => rfl⟩)
    (tidy_ite (tidy_ite tidy_fail (tidy_ite (tidy_send _ _) tidy_quiet)) (tidy_ite (tidy_ite tidy_fail tidy_one) tidy_quiet)))

theorem tidy_watch : Tidy (watch c s) := by unfold watch; exact tidy_ite tidy_one tidy_one

theorem tidy_tick (now : Nat) : Tidy (tick c s now) := by
  unfold tick passed
  exact tidy_ite (tidy_ite (tidy_ite tidy_fail tidy_watch) tidy_watch) (tidy_ite (tidy_ite tidy_fail tidy_one)
    (tidy_ite (tidy_ite tidy_fail tidy_one) (tidy_ite tidy_one (tidy_ite (tidy_ite tidy_one (tidy_halt _))
      (tidy_ite (tidy_ite tidy_quiet tidy_quiet) (tidy_ite (tidy_ite tidy_one tidy_enable) tidy_quiet))))))

/-- **A request is answered once, and at once.** -/
theorem tidy_submit (q : Job) : Asking (submit c s q).2.1 ∧ (submit c s q).2.2.filterMap News.answer = [q] := by
  have m0 : Asking [] := nofun
  unfold submit take
  simp only
  repeat' split
  all_goals first | exact ⟨m0, rfl⟩ | exact ⟨by at_end, rfl⟩

/-! ## After the time was told -/

/-- If requests can be made, the driver looks before one of them has to be over. -/
def Early (a : Answer) : Prop := a.1.phase = running → a.1.now < a.1.due

theorem early_ite {p : Prop} [Decidable p] {a b : Answer} (h : p → Early a) (h' : ¬ p → Early b) : Early (if p then a else b) := by
  split
  · exact h ‹_›
  · exact h' ‹_›

theorem early_not {a : Answer} (h : a.1.phase ≠ running) : Early a := fun x => absurd x h

/-- The next look at the controller is at some time. That it is named here keeps Lean from working out which. -/
theorem watch_at (c : Config) (s : State) :
    ∃ rest, watch c s = if s.rest ≤ s.now then ({ s with rest }, [.read status], []) else (s, [c.next s], []) := ⟨_, rfl⟩

theorem early_watch (h : s.now < s.due) : Early (watch c s) := by
  obtain ⟨rest, e⟩ := watch_at c s
  rw [e]
  exact early_ite (fun _ _ => h) fun _ _ => h

theorem now_watch : (watch c s).1.now = s.now := by
  obtain ⟨rest, e⟩ := watch_at c s
  rw [e]
  split <;> rfl

/-- **After the time was told, no request is open whose time is over.** -/
theorem early_tick (now : Nat) : Early (tick c s now) ∧ (tick c s now).1.now = max now s.now := by
  have go : ∀ s : State, Early (passed c s) ∧ (passed c s).1.now = s.now := fun s => by
    have ni : ∀ {p : Prop} [Decidable p] {a b : Answer} {n : Nat}, a.1.now = n → b.1.now = n → (if p then a else b).1.now = n := by
      intro p _ a b n h h'; split <;> assumption
    unfold passed
    constructor
    · have stop : ∀ step, Early (halt c s step) := fun step => early_not (show halting ≠ running by decide)
      refine early_ite (fun _ => ?_) fun hr => ?_
      · refine early_ite (fun _ => ?_) fun h => early_watch (Nat.lt_of_not_le h)
        dsimp only
        exact early_ite (fun _ => stop 1) fun h => early_watch (Nat.lt_of_not_le h)
      refine early_ite (fun _ => early_ite (fun _ => stop 1) fun _ => ?_) fun _ => ?_
      · exact early_not hr
      refine early_ite (fun _ => early_ite (fun _ => stop 1) fun _ => ?_) fun _ => ?_
      · exact early_not hr
      refine early_ite (fun _ => ?_) fun _ => ?_
      · exact early_not hr
      refine early_ite (fun _ => early_ite (fun _ => ?_) fun _ => stop 0) fun _ => ?_
      · exact early_not hr
      refine early_ite (fun _ => early_ite (fun _ => ?_) fun _ => ?_) fun _ => ?_
      · exact early_not (show clearing ≠ running by decide)
      · exact early_not hr
      refine early_ite (fun _ => early_ite (fun _ => ?_) fun _ => ?_) fun _ => ?_
      · exact early_not hr
      · exact early_not (show enabling ≠ running by decide)
      · exact early_not hr
    · generalize later s.now 1000 = r1; generalize later s.now 10000 = r2
      exact ni (ni (ni rfl now_watch) now_watch) (ni (ni rfl rfl) (ni (ni rfl rfl) (ni rfl (ni (ni rfl rfl) (ni (ni rfl rfl) (ni (ni rfl rfl) rfl))))))
  exact go { s with now := max now s.now }

end OdoDrive.Nvme
