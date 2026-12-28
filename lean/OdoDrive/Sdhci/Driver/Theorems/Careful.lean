-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Theorems.Submit

/-!
# The SD card driver writes nothing under its controller's eyes

The controller walks the table only while a request's blocks move. The driver writes the table when it can take a request,
and every way there leads past an answer by which the controller shows that it has left: a complete transfer, or a reset.
-/

namespace OdoDrive.Sdhci

variable {c : Config} {s : State} {t : Trace}

/-! ## Where the controller begins -/

/-- It begins only with a command that has data, with DMA on. -/
theorem begins_with {e : Event} {p : Place} (h : (hardware c.reach).Begins (e :: t) p) :
    ∃ v mode, e = .write command v ∧ bit v 5 ∧ Register t transferMode mode ∧ bit mode 0 := by
  obtain ⟨v, mode, _, _, _, _, _, h, h1, h2, h3, -⟩ := h
  cases h; exact ⟨v, mode, rfl, h1, h2, h3⟩

/-- An action that writes at most a known register, and no command with data. -/
def Mild : Action → Prop
  | .write r v => r ∈ registers ∧ (r = command → bit v 5 = false)
  | .store .. => False
  | _ => True

/-- Shows that each of some actions is mild, by looking at it. -/
macro "mild" : tactic =>
  `(tactic| repeat' first
    | exact trivial
    | exact ⟨by decide, by decide⟩
    | exact ⟨by decide, fun h => absurd h (by decide)⟩
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩)

/-- What an answer does to the controller: its events are careful, and one that is nowhere stays nowhere. -/
def Calm (c : Config) (t : Trace) (l : List Action) : Prop :=
  (t.Kept (hardware c.reach).Careful → (added l ++ t).Kept (hardware c.reach).Careful) ∧ ((hardware c.reach).Away t → (hardware c.reach).Away (added l ++ t))

theorem calm_mild {l : List Action} (h : ∀ a ∈ l, Mild a) (t : Trace) : Calm c t l := by
  induction l generalizing t with
  | nil => exact ⟨id, id⟩
  | cons a l ih =>
    unfold Calm
    rw [added_cons]
    have i := ih (fun a ha => h a (.tail _ ha)) (added [a] ++ t)
    have ha := h a (.head _)
    refine ⟨fun k => i.1 ?_, fun w => i.2 ?_⟩
    · cases a with
      | write => exact ⟨ha.1, k⟩
      | store => exact ha.elim
      | board => exact ⟨trivial, k⟩
      | _ => exact k
    · cases a with
      | write r v =>
        refine Hardware.away_next (fun p b => ?_) fun p f => absurd f (w p)
        obtain ⟨_, _, e, h1, -⟩ := begins_with b
        cases e; rw [ha.2 rfl] at h1; cases h1
      | store => exact ha.elim
      | board =>
        refine Hardware.away_next (fun p b => ?_) fun p f => absurd f (w p)
        obtain ⟨_, _, e, -⟩ := begins_with b; cases e
      | _ => exact w

theorem calm_append {l l' : List Action} (h : Calm c t l) (h' : Calm c (added l ++ t) l') : Calm c t (l ++ l') := by
  unfold Calm; rw [added_append]; exact ⟨h'.1 ∘ h.1, h'.2 ∘ h.2⟩

/-- A command of the start. Those with data use no DMA. -/
theorem calm_issue (s : State) (stage : Stage) {before : List Action} (h : ∀ a ∈ before, Mild a) (t : Trace) :
    Calm c t (issue s stage before).2.1 := by
  by_cases hs : stage = .speed ∨ stage = .tune
  · have e : (issue s stage before).2.1 = (before ++ [.write blockSize 64, .write blockCount 1, .write transferMode 0x10,
        .write signals (2 ^ stage.awaits), .write argument (argumentOf s stage)]) ++ [.write command stage.command] := by
      rcases hs with rfl | rfl <;> simp [issue, Stage.setup]
    rw [e]
    refine calm_append (calm_mild (fun a ha => ?_) t) ?_
    · rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · exact (by mild : ∀ a ∈ _, Mild a) a ha
    · refine ⟨fun k => ⟨(by decide : command ∈ registers), k⟩, fun w => ?_⟩
      refine Hardware.away_next (fun p b => ?_) fun p f => absurd f (w p)
      obtain ⟨_, m, _, _, hm, h1⟩ := begins_with b
      rw [added_append] at hm
      have := (register_same (by decide)).mp ((register_other (by decide)).mp ((register_other (by decide)).mp hm))
      subst this; cases h1
  · refine calm_mild (fun a ha => ?_) t
    have hset : stage.setup = [] := by
      cases stage <;> first | rfl | exact absurd (.inl rfl) hs | exact absurd (.inr rfl) hs
    simp only [issue, hset, List.append_nil] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h a ha
    · refine (?_ : ∀ a ∈ _, Mild a) a ha
      refine List.forall_mem_cons.mpr ⟨⟨by decide, fun h => absurd h (by decide)⟩, List.forall_mem_cons.mpr ⟨⟨by decide, fun h => absurd h (by decide)⟩,
        List.forall_mem_cons.mpr ⟨⟨by decide, fun _ => ?_⟩, List.forall_mem_nil _⟩⟩⟩
      cases stage <;> first | rfl | exact absurd (.inl rfl) hs | exact absurd (.inr rfl) hs

theorem mild_care (c : Config) {l : List Span} : ∀ a ∈ care c .refresh l, Mild a := by
  intro a ha; obtain ⟨b, rfl⟩ := mem_care ha; trivial

theorem mild_setUp (c : Config) (s : State) : ∀ a ∈ (setUp c s).2.1, Mild a := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; trivial
  · exact (by mild : ∀ a ∈ _, Mild a) a ha

/-- Shows that an answer of the driver is calm. -/
macro "calm" : tactic =>
  `(tactic| first
    | exact calm_issue _ _ (by first | exact List.forall_mem_nil _ | (unfold clear; mild) | (mild; done)) _
    | exact calm_mild (mild_setUp _ _) _
    | exact calm_mild (by
        first
        | exact List.forall_mem_nil _
        | (try simp only [still, again, fail, begin, hearing, speedUp, finish, settled, flushed, clear, List.cons_append, List.nil_append]
           mild)) _)

theorem calm_arrived (s : State) (stage : Stage) (t : Trace) : Calm c t (arrived c s stage).2.1 := by
  cases stage with
  | wires => unfold arrived; dsimp only; split <;> calm
  | _ => unfold arrived; calm

theorem calm_succeed (s : State) (t : Trace) : Calm c t (succeed c s).2.1 := by
  unfold succeed
  split
  · have h : Mild clear := ⟨by decide, by decide⟩
    exact calm_mild (List.forall_mem_cons.mpr ⟨h, mild_care c⟩) t
  · calm
  · calm

theorem calm_hear (s : State) (r v : Nat) (t : Trace) : Calm c t (hear c s r v).2.1 := by
  have lines : Calm c t (hearLines s v).2.1 := by
    unfold hearLines
    repeat' split
    all_goals calm
  have level : Calm c t (hearLevel c s v).2.1 := by
    unfold hearLevel
    repeat' split
    all_goals calm
  unfold hear
  repeat' first
    | with_reducible exact lines
    | with_reducible exact level
    | with_reducible exact calm_arrived _ _ _
    | with_reducible exact calm_succeed _ _
    | split
    | dsimp only
  all_goals calm

theorem calm_tick (s : State) (t : Trace) : Calm c t (tick s).2.1 := by
  unfold tick
  repeat' split
  all_goals calm

/-! ## When it has left -/

/-- What holds between two calls. -/
structure Kempt (c : Config) (s : State) (t : Trace) : Prop where
  /-- Every event was careful. -/
  careful : t.Kept (hardware c.reach).Careful
  /-- The controller is somewhere only while blocks move, or until it has reset itself after that. -/
  away : s.phase ≠ .moving → s.phase ≠ .reset → (hardware c.reach).Away t

theorem away_read {r v : Nat} (h : (hardware c.reach).Away t) : (hardware c.reach).Away (.read r v :: t) :=
  Hardware.away_next (fun p b => by obtain ⟨_, _, e, -⟩ := begins_with b; cases e) fun p f => absurd f (h p)

theorem away_over {r v : Nat} (h : Over (.read r v) t) : (hardware c.reach).Away (.read r v :: t) :=
  Hardware.away_next (fun p b => by obtain ⟨_, _, e, -⟩ := begins_with b; cases e) fun _ _ => h

/-- **Whatever the driver hears:** blocks move on, or it resets the controller, or that has left. -/
theorem leaves_hear {t0 : Trace} (tr : Traced c s.phase t0 t) (r v : Nat) (h : s.phase = .moving ∨ s.phase = .reset) :
    ((hear c s r v).1.phase = .moving ∨ (hear c s r v).1.phase = .reset) ∨ (hardware c.reach).Away (.read r v :: t) := by
  rcases h with h | h
  · by_cases hr : r = status ∧ bit v 1
    · obtain ⟨rfl, hv⟩ := hr
      obtain ⟨since, x, before, rfl, h1, h2, ⟨between, v', older, rfl, h3, h4⟩, h5⟩ := tr.sent h
      exact .inr (away_over (.inl ⟨v, rfl, hv, _, x, since, rfl, h1, h2, older, v', between, rfl, h3, h4⟩))
    · left
      simp only [hear, hearLines, hearLevel, h]
      repeat' split
      all_goals first
        | exact .inl h
        | exact .inr rfl
        | exact absurd ⟨by assumption, by assumption⟩ hr
  · by_cases hr : r = softwareReset ∧ ¬ bit v 0
    · obtain ⟨rfl, hv⟩ := hr
      obtain ⟨since, before, rfl, h1, h2⟩ := tr.reset h
      exact .inr (away_over (.inr ⟨v, 1, since, before, 0, .inl rfl, rfl, hv, rfl, by decide, h1.noCommand⟩))
    · left
      simp only [hear, hearLines, hearLevel, h]
      repeat' split
      all_goals first
        | exact .inr h
        | exact absurd ⟨by assumption, by assumption⟩ hr

/-- The driver hears something. -/
theorem Kempt.hears {t0 : Trace} (k : Kempt c s t) (tr : Traced c s.phase t0 t) (r v : Nat) :
    Kempt c (hear c s r v).1 (added (hear c s r v).2.1 ++ .read r v :: t) := by
  have calm := calm_hear (c := c) s r v (.read r v :: t)
  refine ⟨calm.1 ⟨trivial, k.careful⟩, fun h1 h2 => calm.2 ?_⟩
  by_cases h : s.phase = .moving ∨ s.phase = .reset
  · rcases leaves_hear (c := c) tr r v h with h | h
    · rcases h with h | h
      · exact absurd h h1
      · exact absurd h h2
    · exact h
  · exact away_read (k.away (fun e => h (.inl e)) fun e => h (.inr e))

/-- It hears what time it is. -/
theorem Kempt.ticks (k : Kempt c s t) : Kempt c (tick s).1 (added (tick s).2.1 ++ t) := by
  have calm := calm_tick (c := c) s t
  refine ⟨calm.1 k.careful, fun h1 h2 => calm.2 ?_⟩
  by_cases h : s.phase = .moving ∨ s.phase = .reset
  · have : (tick s).1.phase = .moving ∨ (tick s).1.phase = .reset := by
      unfold tick
      rcases h with h | h <;>
        · simp only [h]
          repeat' split
          all_goals first
            | exact .inl h
            | exact .inr h
            | exact .inr rfl
            | contradiction
    exact absurd this (by rintro (h | h) <;> contradiction)
  · exact k.away (fun e => h (.inl e)) fun e => h (.inr e)

/-- The caller wants something. The table is written before the command that has the controller read it. -/
theorem Kempt.submits (k : Kempt c s t) (job : Job) :
    Kempt c (submit c s job).1 (added (submit c s job).2.1 ++ t) := by
  unfold submit
  split
  · next ht =>
    have hp := taken_ready ht
    have a := k.away (by rw [hp]; decide) (by rw [hp]; decide)
    have moved : ∀ first count mode code buffers,
        (added (move c first count mode code buffers) ++ t).Kept (hardware c.reach).Careful := by
      intro first count mode code buffers
      rw [move_trace]
      exact ⟨(by decide : command ∈ registers), (by decide : transferMode ∈ registers), (by decide : argument ∈ registers),
        (by decide : blockCount ∈ registers), (by decide : tableHigh ∈ registers), (by decide : tableLow ∈ registers),
        a.careful, k.careful⟩
    cases job with
    | read => exact ⟨moved .., fun h => absurd rfl h⟩
    | write => exact ⟨moved .., fun h => absurd rfl h⟩
    | flush =>
      have calm := calm_issue (c := c)
        (State.mk s.phase s.now (later s.now c.limit) (later s.now c.limit) s.rest (s.next + 1) (some .flush) s.seen s.identity
          s.number s.address s.csdLow s.csdHigh s.written s.fetched s.quick s.speed s.level s.strikes)
        .status (before := []) (List.forall_mem_nil _) t
      exact ⟨calm.1 k.careful, fun _ _ => calm.2 a⟩
  · exact k

end OdoDrive.Sdhci
