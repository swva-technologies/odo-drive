-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Theorems.Submit

/-!
# The SD card driver writes without a pause only while the card's clock is fast

Some controllers lose a write that comes too soon after another while that clock is slow or off. `Phase.fast` says in which
phases it is fast, and `paced_step` proves that every step fits: its writes have a pause (`Steady`), or the clock is
fast before them and they do not touch it (`Even`), or they begin with the one that makes it fast.
-/

namespace OdoDrive.Sdhci

variable {c : Config} {s : State} {t : Trace}

/-! ## Lists of actions -/

/-- An action that needs no fast clock. -/
def Steady : Action → Prop
  | .write _ _ => False
  | .paced _ _ long => long = pause
  | _ => True

/-- An action that leaves the clock alone. -/
def Even : Action → Prop
  | .write r _ => r ≠ clockControl
  | .paced r _ long => r ≠ clockControl ∧ long = pause
  | _ => True

/-- Each write without a pause comes while the clock is fast, and each pause is long enough. -/
def Timely (c : Config) (t : Trace) (l : List Action) : Prop :=
  ∀ before a after, l = before ++ a :: after → match a with
    | .write _ _ => Fast c (added before ++ t)
    | .paced _ _ long => long = pause
    | _ => True

theorem timely_nil : Timely c t [] := fun before a after h => by simp at h

theorem timely_cons {a : Action} {l : List Action} (h : Steady a ∨ Even a ∧ Fast c t)
    (h' : Timely c (added [a] ++ t) l) : Timely c t (a :: l) := by
  intro before b after e
  cases before with
  | nil =>
    cases e
    cases a with
    | write r v => rcases h with h | h
                   · exact h.elim
                   · exact h.2
    | paced r v long => rcases h with h | h
                        · exact h
                        · exact h.1.2
    | _ => trivial
  | cons x before =>
    cases e
    have := h' before b after rfl
    cases b with
    | write r v => rw [added_cons]; exact this
    | _ => exact this

theorem fast_read {r v : Nat} (h : Fast c t) : Fast c (.read r v :: t) := fun x hx => h x (register_read.mp hx)

theorem fast_load {a f : Nat} {ws : List Nat} (h : Fast c t) : Fast c (.load a ws f :: t) :=
  fun x hx => h x (register_load.mp hx)

/-- A write to another register leaves the clock as it is. -/
theorem fast_even {a : Action} (h : Even a) (f : Fast c t) : Fast c (added [a] ++ t) := by
  cases a with
  | write r v => exact fun x hx => f x ((register_other ⟨h, h, by decide⟩).mp hx)
  | paced r v long => exact fun x hx => f x ((register_other ⟨h.1, h.1, by decide⟩).mp hx)
  | store => exact fun x hx => f x (register_store.mp hx)
  | board => exact fun x hx => f x (register_board.mp hx)
  | _ => exact f

theorem timely_even {l : List Action} (h : ∀ a ∈ l, Even a) (f : Fast c t) :
    Timely c t l ∧ Fast c (added l ++ t) := by
  induction l generalizing t with
  | nil => exact ⟨timely_nil, f⟩
  | cons a l ih =>
    have i := ih (fun a ha => h a (.tail _ ha)) (fast_even (h a (.head _)) f)
    exact ⟨timely_cons (.inr ⟨h a (.head _), f⟩) i.1, by rw [added_cons]; exact i.2⟩

theorem timely_steady {l : List Action} (h : ∀ a ∈ l, Steady a) : Timely c t l := by
  induction l generalizing t with
  | nil => exact timely_nil
  | cons a l ih => exact timely_cons (.inl (h a (.head _))) (ih fun a ha => h a (.tail _ ha))

/-- **The full clock is a fast one,** at every speed. -/
theorem fast_full (h : 1 ≤ c.clock) (speed : Nat) : Fast c (.write clockControl (ticking (full c speed) 5) :: t) := by
  intro v hv
  have q := fun e : clockControl = clockControl => ticking_quiet (full c speed) 5 (by decide)
  rw [register_set q, ite_eq_left rfl] at hv
  subst hv
  have k : 4 * full c speed < 5 * c.clock := by
    unfold full; split
    · omega
    · omega
    · split <;> omega
    · split <;> omega
  generalize full c speed = n at k
  have d : divisor (ticking n 5) ≤ n := by
    have m : n % 256 + 256 * (n / 256 % 4) ≤ n := by omega
    have a : n % 256 < 256 := by omega
    have b : n / 256 % 4 < 4 := by omega
    unfold divisor bits ticking divided
    generalize n % 256 = x at *
    generalize n / 256 % 4 = y at *
    simp only [Nat.reducePow]
    omega
  refine ⟨?_, by omega⟩
  show Nat.testBit _ 2 = true
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold ticking divided; simp; omega

/-! ## Answers -/

/-- What a step has to do: its writes are timely, and the clock is fast afterwards if the new phase says so. -/
def Paced (c : Config) (t : Trace) (answer : Answer) : Prop :=
  Timely c t answer.2.1 ∧ (answer.1.phase.fast = true → Fast c (added answer.2.1 ++ t))

theorem paced_steady {answer : Answer} (h : ∀ a ∈ answer.2.1, Steady a) (hp : answer.1.phase.fast = false) :
    Paced c t answer := ⟨timely_steady h, fun e => by rw [hp] at e; cases e⟩

theorem paced_even {answer : Answer} (f : Fast c t) (h : ∀ a ∈ answer.2.1, Even a) : Paced c t answer :=
  have k := timely_even h f
  ⟨k.1, fun _ => k.2⟩

theorem steady_put (r v : Nat) : Steady (put true r v) := rfl

theorem even_put {slow : Bool} {r v : Nat} (h : r ≠ clockControl) : Even (put slow r v) := by
  cases slow
  · exact h
  · exact ⟨h, rfl⟩

/-- Shows that each of some actions is steady, or even, by looking at it. -/
macro "simple" : tactic =>
  `(tactic| repeat' first
    | exact trivial
    | exact steady_put _ _
    | exact even_put (by decide)
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩)

theorem paced_fail (s : State) : Paced c t (fail s) := paced_steady (by simp only [fail, begin]; simple) rfl

/-- A command of the start, while the clock is slow. -/
theorem paced_issue (s : State) {stage : Stage} {before : List Action} (hs : stage.slow = true)
    (h : ∀ a ∈ before, Steady a) : Paced c t (issue s stage before) := by
  refine paced_steady (fun a ha => ?_) (by simp [issue, Phase.fast, hs])
  simp only [issue, List.append_assoc, List.mem_append] at ha
  rcases ha with ha | ha | ha
  · exact h a ha
  · revert a; cases stage <;> first | cases hs; done | (simp only [Stage.setup]; simple)
  · rw [hs] at ha; exact (by simple : ∀ a ∈ _, Steady a) a ha

/-- One of the two that come when it is fast. -/
theorem paced_ask (s : State) {stage : Stage} (hs : stage.slow = false) (f : Fast c t) : Paced c t (issue s stage []) := by
  refine paced_even f fun a ha => ?_
  simp only [issue, List.nil_append, List.mem_append] at ha
  rcases ha with ha | ha
  · revert a; cases stage <;> first | cases hs; done | (simp only [Stage.setup]; simple)
  · exact (by simple : ∀ a ∈ _, Even a) a ha

theorem paced_speedUp (s : State) {before : List Action} (h : ∀ a ∈ before, Steady a) :
    Paced c t (speedUp c s before) := by
  refine paced_steady (fun a ha => ?_) rfl
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · exact (by simple : ∀ a ∈ _, Steady a) a ha

theorem paced_setUp (s : State) : Paced c t (setUp c s) := by
  refine paced_steady (fun a ha => ?_) rfl
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; trivial
  · exact (by simple : ∀ a ∈ _, Steady a) a ha

theorem paced_arrived {stage : Stage} (hp : s.phase = .sent stage) (f : s.phase.fast = true → Fast c t) :
    Paced c t (arrived c s stage) := by
  have one : ∀ a ∈ [clear true], Steady a := by unfold clear; simple
  rw [hp] at f
  cases stage with
  | go | app | select | appWires => exact paced_issue _ rfl one
  | wires =>
    unfold arrived; dsimp only; split
    · exact paced_speedUp _ one
    · exact paced_issue _ rfl (by unfold clear; simple)
  | tune | status => exact paced_even (f rfl) (by simp only [arrived, hearing, clear]; simple)
  | _ => exact paced_steady (by simp only [arrived, hearing, clear]; simple) rfl

theorem paced_succeed (s : State) (f : Fast c t) : Paced c t (succeed c s) := by
  unfold succeed
  split
  · refine paced_even f fun a ha => ?_
    rcases List.mem_cons.mp ha with rfl | ha
    · exact even_put (by decide)
    · obtain ⟨b, rfl⟩ := mem_care ha; trivial
  · exact paced_even f (by unfold clear; simple)
  · exact paced_fail s

/-- After the first write of a list the clock is fast, and the others leave it so. -/
theorem paced_first {s' : State} {news : List (News Job)} {speed : Nat} {l : List Action} (hc : 1 ≤ c.clock)
    (h : ∀ a ∈ l, Even a) : Paced c t (s', put true clockControl (ticking (full c speed) 5) :: l, news) := by
  have k := timely_even h (fast_full (t := t) hc speed)
  exact ⟨timely_cons (.inl rfl) k.1, fun _ => by rw [added_cons]; exact k.2⟩

/-- Whatever the driver hears. -/
theorem paced_hear (hc : 1 ≤ c.clock) (f : s.phase.fast = true → Fast c t) (r v : Nat) : Paced c t (hear c s r v) := by
  have same : ∀ s' : State, s'.phase = s.phase → Paced c t (still s') := fun s' e =>
    ⟨timely_nil, fun h => f (by rw [← e]; exact h)⟩
  have lines : Paced c t (hearLines s v) := by
    unfold hearLines
    split
    · next hp =>
      split
      · exact paced_even (f (by rw [hp]; rfl)) (by simple)
      · exact same _ rfl
    · split
      · exact paced_steady (by simple) rfl
      · exact paced_fail s
    · split
      · exact paced_issue _ rfl (List.forall_mem_nil _)
      · exact paced_fail s
    · exact same _ rfl
  have level : Paced c t (hearLevel c s v) := by
    unfold hearLevel
    split
    · split
      · exact paced_steady (by simple) rfl
      · exact paced_fail s
    · next hp =>
      have f := f (by rw [hp]; rfl)
      split
      · split
        · exact paced_ask _ rfl f
        · exact paced_fail s
      · split
        · exact paced_even f (by simp only [finish]; simple)
        · exact paced_fail s
    · exact same _ rfl
  have tuning : Paced c t (issue { s with fetched := 0 } .tune
      [put true clockControl (ticking (full c s.speed) 5), put false hostControl2 (0x400000 + control2 s)]) :=
    paced_first hc (by simple)
  have done : Paced c t (finish s [put true clockControl (ticking (full c s.speed) 5)]) := paced_first hc (by simple)
  have over : s.phase.fast = true → Paced c t (flushed s) := fun e => paced_even (f e) (by simp only [flushed]; simple)
  have settles : Paced c t (settled c s) := paced_steady (by simp only [settled]; simple) rfl
  have cleared : ∀ a ∈ [clear true], Steady a := by unfold clear; simple
  -- The controller is asked for the next word.
  have asked : ∀ (s' : State) r', (s'.phase.fast = true → s.phase.fast = true) → Paced c t (s', [.read r'], []) :=
    fun s' r' e => ⟨timely_steady (by simple), fun h => f (e h)⟩
  have rests : ∀ s' : State, (s'.phase.fast = true → s.phase.fast = true) → Paced c t (still s') :=
    fun s' e => ⟨timely_nil, fun h => f (e h)⟩
  unfold hear
  repeat' first
    | with_reducible exact lines
    | with_reducible exact level
    | with_reducible exact tuning
    | with_reducible exact done
    | with_reducible exact settles
    | with_reducible exact same _ rfl
    | with_reducible exact paced_fail _
    | with_reducible exact paced_setUp _
    | with_reducible exact paced_speedUp _ cleared
    | with_reducible exact paced_issue _ rfl cleared
    | with_reducible exact paced_issue _ rfl (List.forall_mem_nil _)
    | with_reducible exact paced_arrived (by assumption) f
    | split
    | dsimp only
  all_goals first
    | with_reducible exact over ((congrArg Phase.fast (by assumption : s.phase = .judged)).trans rfl)
    | with_reducible exact paced_issue _ (by split <;> rfl) (List.forall_mem_nil _)
    | with_reducible exact paced_succeed s (f ((congrArg Phase.fast (by assumption : s.phase = .checking)).trans rfl))
    | with_reducible exact asked _ _ (by simp [*, Phase.fast])
    | with_reducible exact rests _ (by simp [*, Phase.fast])
    | exact same _ rfl

/-- Whenever it is called. -/
theorem paced_tick (f : s.phase.fast = true → Fast c t) : Paced c t (tick c s) := by
  have same : Paced c t (still s) := ⟨timely_nil, f⟩
  have asked : ∀ r, Paced c t (ask s r) := fun r => ⟨timely_steady (by simp only [ask]; simple), f⟩
  unfold tick
  repeat' first
    | with_reducible exact same
    | with_reducible exact asked _
    | with_reducible exact paced_fail _
    | split
  · exact paced_steady (by simp only [begin]; simple) rfl
  · exact paced_steady (by simple) rfl
  · exact paced_issue _ rfl (List.forall_mem_nil _)
  · exact paced_issue _ rfl (List.forall_mem_nil _)
  · exact paced_ask _ rfl (f (by simp only [*]; rfl))

theorem paced_submit (f : s.phase.fast = true → Fast c t) (job : Job) : Paced c t (submit c s job) := by
  unfold submit
  split
  · next ht =>
    have f := f (by rw [taken_ready ht]; rfl)
    have moved : ∀ first count code buffers, ∀ a ∈ move c first count code buffers, Even a := by
      intro first count code buffers a ha
      unfold move at ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · trivial
        · obtain ⟨b, rfl⟩ := mem_care ha; trivial
      · exact (by simple : ∀ a ∈ _, Even a) a ha
    cases job with
    | flush => exact paced_ask _ rfl f
    | _ => exact paced_even f (moved _ _ _ _)
  · exact ⟨timely_nil, f⟩

/-- **Every step keeps the pauses.** -/
theorem paced_step (hc : 1 ≤ c.clock) (f : s.phase.fast = true → Fast c t) (i : Input Job) :
    Paced c (i.events ++ t) (step c s i) := by
  cases i with
  | submit job => exact paced_submit f job
  | register r v => exact paced_hear hc (fun e => fast_read (f e)) r v
  | words a ws first => exact ⟨timely_nil, fun e => fast_load (f e)⟩
  | time now => exact paced_tick (s := { s with now := max now s.now }) f

/-- The clock is fast whenever the phase says so. -/
theorem always_fast (hc : 1 ≤ c.clock) {h : History card.driver} (happens : card.driver.Happens c h) :
    (State.phase h.state).fast = true → Fast c h.trace := by
  induction happens with
  | start => intro e; cases e
  | next i _ ih => exact (paced_step hc ih i).2

end OdoDrive.Sdhci
