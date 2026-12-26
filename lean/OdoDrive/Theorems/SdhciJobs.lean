-- SPDX-License-Identifier: MIT
import OdoDrive.Theorems.SdhciTrace

/-!
# What each step of the SD card driver does to its request

There are few ways in which a request can go on (`Fate`), and `hear_fate` and `tick_fate` prove that each
step is one of them. So the promises about tickets, buffers and limits need no look at the phases.
-/

namespace OdoDrive.Sdhci

/-- What a request that was taken has: whole blocks. -/
def Job.Whole : Job → Prop
  | .read _ count buffers | .write _ count buffers => (buffers.map (·.length)).sum = 512 * count
  | .flush => True

/-- What holds of the driver's memory between two calls. -/
structure Sane (s : State) : Prop where
  /-- Blocks on their way are those of a request that moves blocks. -/
  moving : s.phase = .moving ∨ s.phase = .busy ∨ s.phase = .checking →
    ∃ job, s.loan = some job ∧ job ≠ .flush
  /-- A question about the card's state is a flush. -/
  asking : s.phase = .sent .status ∨ s.phase = .judged ∨ s.phase = .programming → s.loan = some .flush
  /-- Buffers are lent while a request is open, and until the controller has reset itself. -/
  idle : s.phase.working = false → s.phase ≠ .reset → s.loan = none
  /-- The request has whole blocks. -/
  whole : ∀ job, s.loan = some job → job.Whole

/-- While a request is open, its buffers are lent. -/
theorem Sane.lent {s : State} (h : Sane s) (hw : s.phase.working = true) : ∃ job, s.loan = some job := by
  have two : ∀ p : Phase, p.working = true → (p = .moving ∨ p = .busy ∨ p = .checking) ∨
      (p = .sent .status ∨ p = .judged ∨ p = .programming) := by
    intro p hp
    cases p with
    | sent stage => cases stage <;> first | (cases hp; done) | simp
    | _ => first | (cases hp; done) | simp
  rcases two _ hw with hp | hp
  · obtain ⟨job, hj, -⟩ := h.moving hp; exact ⟨job, hj⟩
  · exact ⟨_, h.asking hp⟩

/-- The ways in which a step that starts no request can go on. -/
inductive Fate (s : State) : Answer → Prop where
  /-- Nothing is over. -/
  | quiet (s' : State) (actions : List Action) : s'.loan = s.loan → s'.next = s.next → s'.now = s.now →
      s'.phase.working = s.phase.working → (s.phase.working = true → s'.due = s.due) → Sane s' →
      Fate s (s', actions, [])
  /-- The request failed. Its buffers stay lent. -/
  | failed (s' : State) (actions : List Action) : s.phase.working = true → s'.loan = s.loan →
      s'.next = s.next → s'.now = s.now → s'.phase = .reset → Sane s' →
      Fate s (s', actions, [.finished (s.next - 1) none])
  /-- The request is over. If it moved blocks, its data were checked. -/
  | over (s' : State) (actions : List Action) (moved : Option Nat) (job : Job) : s.phase.working = true →
      s.loan = some job → s'.loan = none → s'.next = s.next → s'.now = s.now → s'.phase = .ready →
      (∀ n, moved = some n → n ≤ (job.buffers.map (·.length)).sum) →
      (job.buffers = [] ∨ s.phase = .checking) → Sane s' →
      Fate s (s', actions, [.finished (s.next - 1) moved, .returned (s.next - 1)])
  /-- The controller has reset itself, and the buffers of a request that failed come back. -/
  | released (s' : State) (actions : List Action) (job : Job) : s.phase = .reset → s.loan = some job →
      s'.loan = none → s'.next = s.next → s'.now = s.now → s'.phase = .slowClock → Sane s' →
      Fate s (s', actions, [.returned (s.next - 1)])

/-- A phase in which no request is open. -/
theorem sane_idle {s : State} (hp : s.phase.working = false) (hl : s.loan = none) : Sane s where
  moving h := by rcases h with h | h | h <;> rw [h] at hp <;> cases hp
  asking h := by rcases h with h | h | h <;> rw [h] at hp <;> cases hp
  idle _ _ := hl
  whole := by simp [hl]

/-- One of a flush. -/
theorem sane_flush {s : State} (hp : s.phase = .sent .status ∨ s.phase = .judged ∨ s.phase = .programming)
    (hl : s.loan = some .flush) : Sane s where
  moving h := by rcases h with h | h | h <;> rw [h] at hp <;> simp at hp
  asking _ := hl
  idle h := by rcases hp with e | e | e <;> rw [e] at h <;> cases h
  whole job h := by rw [hl] at h; cases h; trivial

/-- One of a request that moves blocks. -/
theorem sane_moving {s : State} {job : Job}
    (hp : s.phase = .moving ∨ s.phase = .busy ∨ s.phase = .checking) (hl : s.loan = some job)
    (hj : job ≠ .flush) (hw : job.Whole) : Sane s where
  moving _ := ⟨job, hl, hj⟩
  asking h := by rcases h with h | h | h <;> rw [h] at hp <;> simp at hp
  idle h := by rcases hp with e | e | e <;> rw [e] at h <;> cases h
  whole j h := by rw [hl] at h; cases h; exact hw

theorem fate_still {s s' : State} {actions : List Action} (h : Sane s) (hp : s'.phase = s.phase)
    (hl : s'.loan = s.loan) (hn : s'.next = s.next) (ht : s'.now = s.now) (hd : s'.due = s.due) :
    Fate s (s', actions, []) :=
  .quiet s' actions hl hn ht (by rw [hp]) (fun _ => hd)
    ⟨by rw [hp, hl]; exact h.moving, by rw [hp, hl]; exact h.asking, by rw [hp, hl]; exact h.idle,
      by rw [hl]; exact h.whole⟩

/-- A step of the start. -/
theorem fate_start {s s' : State} {actions : List Action} (h : Sane s) (hw : s.phase.working = false)
    (hr : s.phase ≠ .reset) (hw' : s'.phase.working = false) (hl : s'.loan = s.loan) (hn : s'.next = s.next)
    (ht : s'.now = s.now) : Fate s (s', actions, []) :=
  .quiet s' actions hl hn ht (by rw [hw, hw']) (fun e => by rw [hw] at e; cases e)
    (sane_idle hw' (hl.trans (h.idle hw hr)))

theorem sane_reset {s : State} (hl : s.loan = none) : Sane { s with phase := .reset, wake := later s.now moment } :=
  sane_idle rfl hl

theorem fate_fail {s : State} (h : Sane s) : Fate s (fail s) := by
  have sane : ∀ s' : State, s'.phase = .reset → s'.loan = s.loan → Sane s' := fun s' hp hl =>
    ⟨by simp [hp], by simp [hp], by simp [hp], by rw [hl]; exact h.whole⟩
  unfold fail begin
  dsimp only
  cases hw : s.phase.working with
  | true => exact .failed _ _ hw rfl rfl rfl rfl (sane _ rfl rfl)
  | false =>
    exact .quiet _ _ rfl rfl rfl (by rw [hw]; rfl) (by simp [hw]) (sane _ rfl rfl)

theorem fate_succeed {c : Config} {s : State} (h : Sane s) (hp : s.phase = .checking) :
    Fate s (succeed c s) := by
  have hw : s.phase.working = true := by rw [hp]; rfl
  unfold succeed
  dsimp only
  split
  · next first count buffers hl =>
    refine .over _ _ _ _ hw hl rfl rfl rfl rfl ?_ (.inr hp) (sane_idle rfl rfl)
    intro n hn; cases hn; exact Nat.le_of_eq (h.whole _ hl).symm
  · next first count buffers hl =>
    refine .over _ _ _ _ hw hl rfl rfl rfl rfl ?_ (.inr hp) (sane_idle rfl rfl)
    intro n hn; cases hn; exact Nat.le_of_eq (h.whole _ hl).symm
  · exact fate_fail h

/-- A request that moves blocks goes on. -/
theorem fate_moving {s s' : State} {actions : List Action} (h : Sane s)
    (hp : s.phase = .moving ∨ s.phase = .busy) (hp' : s'.phase = .busy ∨ s'.phase = .checking)
    (hl : s'.loan = s.loan) (hn : s'.next = s.next) (ht : s'.now = s.now) (hd : s'.due = s.due) :
    Fate s (s', actions, []) := by
  obtain ⟨job, hj, hf⟩ := h.moving (by rcases hp with e | e <;> simp [e])
  refine .quiet s' actions hl hn ht ?_ (fun _ => hd)
    (sane_moving (.inr hp') (hl.trans hj) hf (h.whole _ hj))
  rcases hp with e | e <;> rcases hp' with e' | e' <;> rw [e, e'] <;> rfl

/-- So does a flush. -/
theorem fate_flush {s s' : State} {actions : List Action} (h : Sane s)
    (hp : s.phase = .sent .status ∨ s.phase = .judged ∨ s.phase = .programming)
    (hp' : s'.phase = .sent .status ∨ s'.phase = .judged ∨ s'.phase = .programming)
    (hl : s'.loan = s.loan) (hn : s'.next = s.next) (ht : s'.now = s.now) (hd : s'.due = s.due) :
    Fate s (s', actions, []) := by
  refine .quiet s' actions hl hn ht ?_ (fun _ => hd) (sane_flush hp' (hl.trans (h.asking hp)))
  rcases hp with e | e | e <;> rcases hp' with e' | e' | e' <;> rw [e, e'] <;> rfl

theorem fate_flushed {s : State} (h : Sane s) (hp : s.phase = .judged) : Fate s (flushed s) := by
  refine .over _ _ _ .flush (by rw [hp]; rfl) (h.asking (by simp [hp])) rfl rfl rfl rfl ?_ (.inl rfl)
    (sane_idle rfl rfl)
  intro n hn
  split at hn <;> cases hn
  exact Nat.le_refl _

theorem fate_setUp {c : Config} {s : State} (hp : s.phase = .reset) : Fate s (setUp c s) := by
  unfold setUp
  cases hl : s.loan with
  | none =>
    exact .quiet _ _ hl.symm rfl rfl (by rw [hp]; rfl) (by rw [hp]; intro e; cases e) (sane_idle rfl rfl)
  | some job => exact .released _ _ job hp hl rfl rfl rfl rfl (sane_idle rfl rfl)

theorem fate_arrived {c : Config} {s : State} {stage : Stage} (h : Sane s) (hp : s.phase = .sent stage) :
    Fate s (arrived c s stage) := by
  by_cases hs : stage = .status
  · subst hs
    exact fate_flush h (.inl hp) (.inr (.inl rfl)) rfl rfl rfl rfl
  · have hw : s.phase.working = false := by rw [hp]; cases stage <;> first | rfl | exact absurd rfl hs
    have hr : s.phase ≠ .reset := by simp [hp]
    cases stage with
    | status => exact absurd rfl hs
    | wires =>
      unfold arrived
      dsimp only
      split
      · exact fate_start h hw hr rfl rfl rfl rfl
      · exact fate_start h hw hr rfl rfl rfl rfl
    | _ => exact fate_start h hw hr rfl rfl rfl rfl

/-- Whatever the driver hears, its request goes on in one of these ways. -/
theorem hear_fate {c : Config} {s : State} (h : Sane s) (r v : Nat) : Fate s (hear c s r v) := by
  have same : Fate s (still s) := fate_still h rfl rfl rfl rfl rfl
  unfold hear
  repeat' first
    | exact same
    | exact fate_fail h
    | exact fate_still h rfl rfl rfl rfl rfl
    | exact fate_setUp (by assumption)
    | exact fate_arrived h (by assumption)
    | exact fate_succeed h (by assumption)
    | exact fate_flushed h (by assumption)
    | exact fate_moving h (.inl (by assumption)) (.inl rfl) rfl rfl rfl rfl
    | exact fate_moving h (.inl (by assumption)) (.inr rfl) rfl rfl rfl rfl
    | exact fate_moving h (.inr (by assumption)) (.inr rfl) rfl rfl rfl rfl
    | exact fate_flush h (.inr (.inl (by assumption))) (.inr (.inr rfl)) rfl rfl rfl rfl
    | exact fate_start h (Eq.trans (congrArg Phase.working (by assumption)) rfl)
        (fun e => by simp_all) rfl rfl rfl rfl
    | split
    | dsimp only
  · next hp _ =>
    simp only [fail, begin, hp]
    exact fate_start h (by rw [hp]; rfl) (by simp [hp]) rfl rfl rfl rfl

/-- Whenever the driver is called, too. If the time of an open request is over, it fails. -/
theorem tick_fate {s : State} (h : Sane s) :
    Fate s (tick s) ∧ (s.phase.working = true → s.due ≤ s.now →
      (tick s).2.2 = [.finished (s.next - 1) none]) := by
  have same : Fate s (still s) := fate_still h rfl rfl rfl rfl rfl
  have asked : ∀ r, Fate s (ask s r) := fun r => fate_still h rfl rfl rfl rfl rfl
  constructor
  · unfold tick
    split
    · next hp =>
      exact .quiet _ _ rfl rfl rfl (by rw [hp]; rfl) (by rw [hp]; intro e; cases e)
        (sane_reset (h.idle (by rw [hp]; rfl) (by simp [hp])))
    split
    · exact same
    split
    · exact asked _
    split
    · exact fate_fail h
    split
    · next hp =>
      split
      · exact fate_start h (by rw [hp]; rfl) (by simp [hp]) rfl rfl rfl rfl
      · exact same
    · next hp =>
      split
      · exact fate_start h (by rw [hp]; rfl) (by simp [hp]) rfl rfl rfl rfl
      · exact same
    · next hp =>
      split
      · exact fate_flush h (.inr (.inr hp)) (.inl rfl) rfl rfl rfl rfl
      · exact same
    · exact asked _
  · intro hw hd
    have h1 : s.phase ≠ .off := by intro e; rw [e] at hw; cases hw
    have h2 : s.phase ≠ .ready := by intro e; rw [e] at hw; cases hw
    have h3 : s.phase ≠ .reset := by intro e; rw [e] at hw; cases hw
    unfold tick
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hd]
    simp [fail, begin, hw]

end OdoDrive.Sdhci
