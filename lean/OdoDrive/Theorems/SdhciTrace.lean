-- SPDX-License-Identifier: MIT
import OdoDrive.Theorems.SdhciRules

/-!
# What each step of the SD card driver does to the trace

`Traced` says what the trace holds in each phase: that the controller was set up, that a reset or a command is
under way, or that the controller has shown that it is done. `step_did` proves that every step keeps
that, keeps the rules of `OdoDrive.Theorems.SdhciRules`, and sends only commands that may be sent. It is
about any input, so about anything that the card and the controller say.
-/

namespace OdoDrive.Sdhci

/-! ## Words for traces -/

/-- The driver told the device nothing in these events. -/
def NoWrites (l : Trace) : Prop := ∀ x ∈ l, ∀ r v a ws last, x ≠ .write r v ∧ x ≠ .store a ws last

/-- It sent no command. -/
def NoCommand (l : Trace) : Prop := ∀ x ∈ l, ∀ v, x ≠ .write command v

/-- Transfer Complete was cleared, and no command was sent since. -/
def Cleared (t : Trace) : Prop :=
  ∃ since v older, t = since ++ .write status v :: older ∧ bit v 1 ∧ NoCommand since

/-- After `t0` the driver told the controller to reset itself, and nothing since. -/
def ResetSent (t0 t : Trace) : Prop :=
  ∃ since before, t = since ++ .write softwareReset 1 :: before ∧ NoWrites since ∧ t0 <:+ before

/-- After `t0` the driver sent a command with data, with Transfer Complete cleared before, and no command
since. -/
def Sent (t0 t : Trace) : Prop :=
  ∃ since v before, t = since ++ .write command v :: before ∧ bit v 5 ∧ NoCommand since ∧
    Cleared before ∧ t0 <:+ before

/-- After `t0` the controller showed that it is done with every buffer, and the driver told it nothing
since. -/
def Shown (t0 t : Trace) : Prop := ∀ s, hardware.Released t0 t s

/-- The controller was told which kind of descriptors to use, and none of the ways of version 4. -/
def Wired (c : Config) (t : Trace) : Prop :=
  (∀ v, Register t hostControl v → bits v 3 2 = if c.wide then 3 else 2) ∧
    ∀ v, Register t hostControl2 v → v = 0

/-- What the trace holds in a phase. `t0` is any moment before what is under way. -/
structure Traced (c : Config) (p : Phase) (t0 t : Trace) : Prop where
  /-- It is a moment before. -/
  suffix : t0 <:+ t
  /-- The controller was set up. -/
  wired : p ≠ .off → p ≠ .reset → Wired c t
  /-- It is resetting itself. -/
  reset : p = .reset → ResetSent t0 t
  /-- Before a command with data can come, Transfer Complete is cleared. -/
  cleared : p = .fastClock ∨ p = .ready ∨ p = .judged ∨ p = .programming → Cleared t
  /-- Blocks are on their way. -/
  sent : p = .moving → Sent t0 t
  /-- They have arrived. -/
  shown : p = .busy ∨ p = .checking → Shown t0 t

/-! ## Events that change little -/

theorem noWrites_nil : NoWrites [] := fun _ h => nomatch h

theorem noCommand_nil : NoCommand [] := fun _ h => nomatch h

theorem NoWrites.noCommand {l : Trace} (h : NoWrites l) : NoCommand l :=
  fun x hx v => (h x hx command v 0 [] 0).1

theorem noWrites_cons {e : Event} {l : Trace} (he : ∀ r v a ws last, e ≠ .write r v ∧ e ≠ .store a ws last)
    (h : NoWrites l) : NoWrites (e :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact h x hx

theorem noCommand_cons {e : Event} {l : Trace} (he : ∀ v, e ≠ .write command v) (h : NoCommand l) :
    NoCommand (e :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact h x hx

theorem Cleared.cons {e : Event} {t : Trace} (he : ∀ v, e ≠ .write command v) (h : Cleared t) :
    Cleared (e :: t) := by
  obtain ⟨since, v, older, rfl, h1, h2⟩ := h
  exact ⟨e :: since, v, older, rfl, h1, noCommand_cons he h2⟩

/-- An answer changes nothing of what the trace holds. -/
theorem Traced.heard {c : Config} {p : Phase} {t0 t : Trace} (r v : Nat) (h : Traced c p t0 t) :
    Traced c p t0 (.read r v :: t) where
  suffix := h.suffix.trans (List.suffix_cons _ _)
  wired h1 h2 := by simpa [Wired] using h.wired h1 h2
  reset hp := by
    obtain ⟨since, before, rfl, h1, h2⟩ := h.reset hp
    exact ⟨_ :: since, before, rfl, noWrites_cons (by simp) h1, h2⟩
  cleared hp := (h.cleared hp).cons (by simp)
  sent hp := by
    obtain ⟨since, x, before, rfl, h1, h2, h3⟩ := h.sent hp
    exact ⟨_ :: since, x, before, rfl, h1, noCommand_cons (by simp) h2, h3⟩
  shown hp s := by
    obtain ⟨later, e, t1, rfl, h1, h2, h3⟩ := h.shown hp s
    exact ⟨_ :: later, e, t1, rfl, h1, h2, noWrites_cons (by simp) h3⟩

/-- Nor does a descriptor that was read. -/
theorem Traced.loaded {c : Config} {p : Phase} {t0 t : Trace} (a : Nat) (ws : List Nat) (first : Nat) (h : Traced c p t0 t) :
    Traced c p t0 (.load a ws first :: t) where
  suffix := h.suffix.trans (List.suffix_cons _ _)
  wired h1 h2 := by simpa [Wired] using h.wired h1 h2
  reset hp := by
    obtain ⟨since, before, rfl, h1, h2⟩ := h.reset hp
    exact ⟨_ :: since, before, rfl, noWrites_cons (by simp) h1, h2⟩
  cleared hp := (h.cleared hp).cons (by simp)
  sent hp := by
    obtain ⟨since, x, before, rfl, h1, h2, h3⟩ := h.sent hp
    exact ⟨_ :: since, x, before, rfl, h1, noCommand_cons (by simp) h2, h3⟩
  shown hp s := by
    obtain ⟨later, e, t1, rfl, h1, h2, h3⟩ := h.shown hp s
    exact ⟨_ :: later, e, t1, rfl, h1, h2, noWrites_cons (by simp) h3⟩

/-! ## Actions -/

/-- What some actions add to the trace. -/
def added (actions : List Action) : Trace := (actions.filterMap Action.event).reverse

@[simp] theorem added_nil : added [] = [] := rfl

theorem added_cons (a : Action) (l : List Action) (t : Trace) :
    added (a :: l) ++ t = added l ++ (added [a] ++ t) := by
  unfold added
  cases h : a.event <;> simp [h]

theorem added_append (a b : List Action) (t : Trace) : added (a ++ b) ++ t = added b ++ (added a ++ t) := by
  simp [added]

/-- The commands that move blocks. -/
def moves : List Nat := [17, 18, 24, 25]

/-- An action that says nothing of memory, and leaves the controller wired as it is. -/
def Tame (c : Config) : Action → Prop
  | .write r v => r ≠ softwareReset ∧ r ≠ hostControl2 ∧
      (r = hostControl → bits v 3 2 = if c.wide then 3 else 2) ∧
      (r = command → bits v 8 6 ∈ allowed ∧ bits v 8 6 ∉ moves ∧ bit v 5 = false)
  | .store _ _ _ => False
  | _ => True

/-- What a step that starts no request does to the trace. -/
structure Did (c : Config) (t0 t : Trace) (answer : Answer) : Prop where
  /-- The trace holds what it has to in the new phase. -/
  traced : Traced c answer.1.phase t0 (added answer.2.1 ++ t)
  /-- The rules are kept. -/
  kept : t.Kept (allows c) → (added answer.2.1 ++ t).Kept (allows c)
  /-- Only the last action asks. -/
  asks : ∀ a ∈ answer.2.1.dropLast, a.asks = false
  /-- New commands are ones that may be sent, and move no blocks. -/
  commands : ∀ v t1, .write command v :: t1 <:+ added answer.2.1 ++ t →
    .write command v :: t1 <:+ t ∨ bits v 8 6 ∈ allowed ∧ bits v 8 6 ∉ moves

/-- Every new command among some actions is one that may be sent and moves no blocks. -/
def Modest (t : Trace) (actions : List Action) : Prop :=
  ∀ v t1, .write command v :: t1 <:+ added actions ++ t →
    .write command v :: t1 <:+ t ∨ bits v 8 6 ∈ allowed ∧ bits v 8 6 ∉ moves

theorem modest_cons {t : Trace} {a : Action} {l : List Action}
    (ha : ∀ v, a = .write command v → bits v 8 6 ∈ allowed ∧ bits v 8 6 ∉ moves)
    (h : Modest (added [a] ++ t) l) : Modest t (a :: l) := by
  intro v t1 hs
  rw [added_cons] at hs
  rcases h v t1 hs with h | h
  · cases a with
    | write r x =>
      rcases List.suffix_cons_iff.mp h with e | h
      · cases e; exact .inr (ha _ rfl)
      · exact .inl h
    | store a ws l =>
      rcases List.suffix_cons_iff.mp h with e | h
      · cases e
      · exact .inl h
    | board r x =>
      rcases List.suffix_cons_iff.mp h with e | h
      · cases e
      · exact .inl h
    | _ => exact .inl h
  · exact .inr h

theorem register_other {t : Trace} {r' v' r v : Nat} (h : r' ≠ softwareReset ∧ r' ≠ r ∧ r ∉ moving) :
    Register (.write r' v' :: t) r v ↔ Register t r v := by
  rw [register_write h.1, ite_eq_right h.2.1, ite_eq_right fun e => h.2.2 e.2.2]

theorem register_same {t : Trace} {r v' v : Nat} (h : r ≠ softwareReset) :
    Register (.write r v' :: t) r v ↔ v = v' := by
  rw [register_write h, ite_eq_left rfl]

theorem tame_write (c : Config) {r : Nat} (v : Nat)
    (h : r ≠ softwareReset ∧ r ≠ hostControl2 ∧ r ≠ hostControl ∧ r ≠ command) : Tame c (.write r v) :=
  ⟨h.1, h.2.1, fun e => absurd e h.2.2.1, fun e => absurd e h.2.2.2⟩

/-- Shows that each of some actions is tame, by looking at it. -/
macro "tame" : tactic =>
  `(tactic| repeat' first
    | exact tame_write _ _ (by decide)
    | exact trivial
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩)

/-- What tame actions do. -/
theorem tame_does {c : Config} {l : List Action} (h : ∀ a ∈ l, Tame c a) (t : Trace) :
    (Wired c t → Wired c (added l ++ t)) ∧ (t.Kept (allows c) → (added l ++ t).Kept (allows c)) ∧
      Modest t l ∧ (∀ t0, t0 <:+ t → t0 <:+ added l ++ t) := by
  induction l generalizing t with
  | nil => exact ⟨id, id, fun _ _ h => .inl h, fun _ => id⟩
  | cons a l ih =>
    have ha := h a (.head _)
    obtain ⟨i1, i2, i3, i4⟩ := ih (fun a ha => h a (.tail _ ha)) (added [a] ++ t)
    rw [added_cons]
    refine ⟨fun w => i1 ?_, fun k => i2 ?_, modest_cons (fun v e => ?_) i3, fun t0 ht => i4 t0 ?_⟩
    · cases a with
      | write r v =>
        obtain ⟨h1, h2, h3, -⟩ := ha
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · by_cases hr : r = hostControl
          · subst hr
            exact (register_same h1).mp hx ▸ h3 rfl
          · exact w.1 x ((register_other ⟨h1, hr, by decide⟩).mp hx)
        · exact w.2 x ((register_other ⟨h1, h2, by decide⟩).mp hx)
      | store => exact ha.elim
      | board r v =>
        exact ⟨fun x hx => w.1 x (register_board.mp hx), fun x hx => w.2 x (register_board.mp hx)⟩
      | _ => exact w
    · cases a with
      | write r v =>
        exact ⟨fun hr hb => absurd hb (by rw [(ha.2.2.2 hr).2.2]; decide), k⟩
      | store => exact ha.elim
      | board r v => exact ⟨trivial, k⟩
      | _ => exact k
    · subst e; exact ⟨(ha.2.2.2 rfl).1, (ha.2.2.2 rfl).2.1⟩
    · cases a <;> first | exact ht | exact ht.trans (List.suffix_cons _ _)

/-- Phases in which nothing is under way that later steps rely on. -/
def Phase.plain : Phase → Bool
  | .off | .reset | .fastClock | .ready | .judged | .programming | .moving | .busy | .checking => false
  | _ => true

theorem traced_plain {c : Config} {p : Phase} {t0 t : Trace} (hp : p.plain = true) (h : t0 <:+ t)
    (w : Wired c t) : Traced c p t0 t where
  suffix := h
  wired _ _ := w
  reset e := by subst e; cases hp
  cleared e := by rcases e with rfl | rfl | rfl | rfl <;> cases hp
  sent e := by subst e; cases hp
  shown e := by rcases e with rfl | rfl <;> cases hp

/-- Tame actions that lead to a phase of the start. -/
theorem did_plain {c : Config} {t0 t : Trace} {answer : Answer} (h : ∀ a ∈ answer.2.1, Tame c a)
    (hp : answer.1.phase.plain = true) (ht : t0 <:+ t) (w : Wired c t)
    (asks : ∀ a ∈ answer.2.1.dropLast, a.asks = false) : Did c t0 t answer :=
  have d := tame_does h t
  ⟨traced_plain hp (d.2.2.2 _ ht) (d.1 w), d.2.1, asks, d.2.2.1⟩

/-- Nothing is done, or something is asked, and the phase stays. -/
theorem did_nothing {c : Config} {t0 t : Trace} {answer : Answer}
    (ha : answer.2.1 = [] ∨ ∃ r, answer.2.1 = [.read r]) (h : Traced c answer.1.phase t0 t) :
    Did c t0 t answer := by
  have e : added answer.2.1 = [] := by rcases ha with h | ⟨r, h⟩ <;> rw [h] <;> rfl
  refine ⟨by rw [e]; exact h, by rw [e]; exact id, ?_, by rw [e]; exact fun _ _ h => .inl h⟩
  rcases ha with h | ⟨r, h⟩ <;> rw [h] <;> simp

theorem control_bits (c : Config) (n : Nat) (h : n = 0 ∨ n = 2 ∨ n = 6) :
    bits (control c + n) 3 2 = if c.wide then 3 else 2 := by
  unfold control
  cases c.wide <;> rcases h with rfl | rfl | rfl <;> decide

/-- The controller is told to reset itself. -/
theorem did_reset {c : Config} {t0 t : Trace} {answer : Answer} (hp : answer.1.phase = .reset)
    (ha : answer.2.1 = [.write softwareReset 1, .read softwareReset]) (ht : t0 <:+ t) :
    Did c t0 t answer := by
  have e : added answer.2.1 = [.write softwareReset 1] := by rw [ha]; rfl
  refine ⟨?_, ?_, by rw [ha]; simp [Action.asks], ?_⟩
  · rw [e, hp]
    exact ⟨ht.trans (List.suffix_cons _ _), fun _ h => absurd rfl h,
      fun _ => ⟨[], t, rfl, noWrites_nil, ht⟩, by simp, by simp, by simp⟩
  · rw [e]; exact fun k => ⟨fun h => absurd h (by decide), k⟩
  · rw [e]; intro v t1 h
    rcases List.suffix_cons_iff.mp h with h | h
    · cases h
    · exact .inl h

theorem did_fail {c : Config} {t0 t : Trace} (s : State) (ht : t0 <:+ t) : Did c t0 t (fail s) :=
  did_reset rfl rfl ht

/-- A command of the start is sent. -/
theorem did_issue {c : Config} {t0 t : Trace} (s : State) (stage : Stage) (before : List Action)
    (h : ∀ a ∈ before, Tame c a) (hb : ∀ a ∈ before, a.asks = false) (ht : t0 <:+ t) (w : Wired c t) :
    Did c t0 t (issue s stage before) := by
  by_cases hs : stage = .speed
  · subst hs
    -- The one with data. DMA is off.
    have d := tame_does (l := before ++ [.write blockSize 64, .write blockCount 1, .write transferMode 0x10,
      .write signals (2 ^ Stage.speed.awaits), .write argument (argumentOf s .speed)]) (c := c) (by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact h a ha
        · refine (?_ : ∀ a ∈ _, Tame c a) a ha; tame) t
    have e : (issue s .speed before).2.1 = (before ++ [.write blockSize 64, .write blockCount 1,
      .write transferMode 0x10, .write signals (2 ^ Stage.speed.awaits),
      .write argument (argumentOf s .speed)]) ++ [.write command Stage.speed.command] := by
      simp [issue, Stage.setup]
    have hw := d.1 w
    refine ⟨?_, fun k => ?_, ?_, ?_⟩
    · rw [e, added_append]
      refine traced_plain rfl ((d.2.2.2 _ ht).trans (List.suffix_cons _ _)) ?_
      refine ⟨fun x hx => hw.1 x ?_, fun x hx => hw.2 x ?_⟩ <;>
        exact (register_other (by decide)).mp hx
    · rw [e, added_append]
      refine ⟨fun _ _ => .inl fun m hm => ?_, d.2.1 k⟩
      rw [added_append] at hm
      have hm := (register_other (by decide)).mp ((register_other (by decide)).mp hm)
      have : m = 0x10 := (register_same (by decide)).mp hm
      rw [this]; rfl
    · rw [e, List.dropLast_concat]
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hb a ha
      · simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [e]
      intro v t1 hv
      rw [added_append] at hv
      rcases List.suffix_cons_iff.mp hv with hv | hv
      · cases hv; exact .inr (by decide)
      · exact d.2.2.1 v t1 hv
  · have hset : stage.setup = [] := by cases stage <;> first | rfl | exact absurd rfl hs
    refine did_plain ?_ rfl ht w ?_
    · intro a ha
      simp only [issue, hset, List.append_nil] at ha
      rcases List.mem_append.mp ha with ha | ha
      · exact h a ha
      · simp at ha
        rcases ha with rfl | rfl | rfl
        · tame
        · tame
        · refine ⟨by decide, by decide, fun h => absurd h (by decide), fun _ => ?_⟩
          cases stage <;> first | exact absurd rfl hs | decide
    · simp only [issue, hset, List.append_nil]
      rw [show before ++ [Action.write signals (2 ^ stage.awaits), .write argument (argumentOf s stage),
        .write command stage.command] = before ++ [.write signals (2 ^ stage.awaits),
        .write argument (argumentOf s stage)] ++ [.write command stage.command] by simp, List.dropLast_concat]
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hb a ha
      · simp at ha; rcases ha with rfl | rfl <;> rfl

theorem clear_tame (c : Config) : ∀ a ∈ [clear], Tame c a := by unfold clear; tame

theorem clear_silent : ∀ a ∈ [clear], a.asks = false := by simp [clear, Action.asks]

/-- `clear`, and after it no command. -/
theorem did_cleared {c : Config} {t0 t : Trace} {answer : Answer} (after : List Action)
    (ha : answer.2.1 = clear :: after)
    (hp : answer.1.phase = .fastClock ∨ answer.1.phase = .ready ∨ answer.1.phase = .judged ∨
      answer.1.phase.plain = true)
    (h : ∀ a ∈ after, Tame c a ∧ ∀ v, a ≠ .write command v) (ht : t0 <:+ t) (w : Wired c t)
    (asks : ∀ a ∈ answer.2.1.dropLast, a.asks = false) : Did c t0 t answer := by
  have d := tame_does (c := c) (l := answer.2.1) (by
    rw [ha]; intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact clear_tame c _ (.head _)
    · exact (h a ha).1) t
  refine ⟨⟨d.2.2.2 _ ht, fun _ _ => d.1 w, ?_, fun _ => ?_, ?_, ?_⟩, d.2.1, asks, d.2.2.1⟩
  · intro e; rw [e] at hp; simp [Phase.plain] at hp
  · rw [ha, added_cons]
    refine ⟨added after, 0x33, t, rfl, by decide, ?_⟩
    intro x hx v e
    subst e
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp (List.mem_reverse.mp hx)
    cases a <;> simp [Action.event] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (h _ ha).2 _ rfl
  · intro e; rw [e] at hp; simp [Phase.plain] at hp
  · intro e; rcases e with e | e <;> rw [e] at hp <;> simp [Phase.plain] at hp

theorem did_speedUp {c : Config} {t0 t : Trace} (s : State) (ht : t0 <:+ t) (w : Wired c t) :
    Did c t0 t (speedUp c s [clear]) := by
  refine did_cleared _ rfl (.inl rfl) ?_ ht w (by simp [speedUp, clear, Action.asks])
  have h := control_bits c 6 (by simp)
  have h' := control_bits c 2 (by simp)
  cases s.quick <;>
    simp [Tame, softwareReset, hostControl2, hostControl, command, clockControl, h, h', Nat.add_assoc]

theorem did_hearing {c : Config} {t0 t : Trace} (s : State) (p : Phase) (r : Nat) (ht : t0 <:+ t)
    (w : Wired c t) (hp : p = .judged ∨ p.plain = true) : Did c t0 t (hearing s p r) :=
  did_cleared [.read r] rfl (by rcases hp with h | h <;> simp [hearing, h]) (by simp [Tame]) ht w
    (by simp [hearing, clear, Action.asks])

theorem did_arrived {c : Config} {t0 t : Trace} (s : State) (stage : Stage) (ht : t0 <:+ t) (w : Wired c t) :
    Did c t0 t (arrived c s stage) := by
  have issued := fun stage => did_issue (t0 := t0) s stage [clear] (clear_tame c) clear_silent ht w
  cases stage with
  | wires =>
    unfold arrived
    simp only
    split
    · refine did_issue s .speed _ ?_ (by simp [clear, Action.asks]) ht w
      have h' := control_bits c 2 (by simp)
      simp [Tame, clear, softwareReset, hostControl2, hostControl, command, status, h']
    · exact did_speedUp s ht w
  | speed =>
    refine did_cleared [.read dataPort] rfl (.inr (.inr (.inr rfl))) (by simp [Tame]) ht w ?_
    simp [arrived, clear, Action.asks]
  | status => exact did_hearing s _ _ ht w (.inl rfl)
  | go | app | select | appWires => exact issued _
  | _ => exact did_hearing s _ _ ht w (.inr rfl)

theorem care_events (c : Config) (l : List Span) :
    added (care c .refresh l) = [] ∧ added (care c .clean l) = [] := by
  unfold care added
  split
  · constructor <;> (induction l with
      | nil => rfl
      | cons b l ih => simp [Action.event])
  · exact ⟨rfl, rfl⟩

theorem mem_care {c : Config} {act : Span → Action} {l : List Span} {a : Action} (h : a ∈ care c act l) :
    ∃ b, a = act b := by
  unfold care at h
  split at h
  · obtain ⟨b, -, rfl⟩ := List.mem_map.mp h; exact ⟨b, rfl⟩
  · cases h

theorem did_succeed {c : Config} {t0 t : Trace} (s : State) (ht : t0 <:+ t) (w : Wired c t) :
    Did c t0 t (succeed c s) := by
  unfold succeed
  split
  · refine did_cleared _ rfl (by simp) ?_ ht w ?_
    · intro a ha; obtain ⟨b, rfl⟩ := mem_care ha; simp [Tame]
    · intro a ha
      rcases List.mem_cons.mp (List.dropLast_subset _ ha) with rfl | ha
      · rfl
      · obtain ⟨b, rfl⟩ := mem_care ha; rfl
  · exact did_cleared [] rfl (by simp) (by simp) ht w (by simp)
  · exact did_fail s ht

/-! ## The controller is done -/

/-- It says that the transfer is complete. -/
theorem shown_complete {t0 t : Trace} {v : Nat} (hv : bit v 1) (h : Sent t0 t) :
    Shown t0 (.read status v :: t) := by
  obtain ⟨since, x, before, rfl, h1, h2, ⟨between, v', older, rfl, h3, h4⟩, h5⟩ := h
  refine fun s => ⟨[], _, _, rfl, ?_, .inl ⟨v, rfl, hv, _, x, since, rfl, h1, h2, older, v', between, rfl, h3, h4⟩,
    fun _ h => nomatch h⟩
  exact h5.trans ((List.suffix_cons _ _).trans (List.suffix_append _ _))

/-- It has reset itself. -/
theorem shown_reset {t0 t : Trace} {v : Nat} (hv : ¬ bit v 0) (h : ResetSent t0 t) :
    Shown t0 (.read softwareReset v :: t) := by
  obtain ⟨since, before, rfl, h1, h2⟩ := h
  refine fun s => ⟨[], _, _, rfl, ?_, .inr ⟨v, 1, since, before, 0, .inl rfl, rfl, hv, rfl, by decide,
    h1.noCommand⟩, fun _ h => nomatch h⟩
  exact h2.trans ((List.suffix_cons _ _).trans (List.suffix_append _ _))

/-- After a reset every register holds zero. -/
theorem zero_after {t0 t : Trace} (h : ResetSent t0 t) (r v : Nat) (hr : Register t r v) : v = 0 := by
  obtain ⟨since, before, rfl, h1, -⟩ := h
  induction since with
  | nil => simpa [Register, resets, bit, softwareReset] using hr
  | cons e since ih =>
    have he := h1 e (.head _)
    refine ih ?_ fun x hx => h1 x (.tail _ hx)
    cases e with
    | write r v => exact absurd rfl (he r v 0 [] 0).1
    | store a ws l => exact absurd rfl (he 0 0 a ws l).2
    | read => exact register_read.mp hr
    | load => exact register_load.mp hr
    | board => exact register_board.mp hr

theorem register_boards (l : List (Nat × Nat)) {t : Trace} {r v : Nat} :
    Register (added (l.map fun (r, v) => Action.board r v) ++ t) r v ↔ Register t r v := by
  induction l generalizing t with
  | nil => exact Iff.rfl
  | cons x l ih => rw [List.map_cons, added_cons]; exact ih.trans register_board

/-- The setup after a reset. -/
theorem did_setUp {c : Config} {t0 t : Trace} (s : State) (ht : t0 <:+ t)
    (h : ∀ r v, Register t r v → v = 0) : Did c t0 t (setUp c s) := by
  -- The board's registers, and two of the controller's.
  let first := c.board.map (fun (r, v) => Action.board r v) ++ [.write timeout 0x0e, .write power 0x0f]
  let rest : List Action := [.write statusEnable 0x23, .write errorEnable 0x3ff, .write errorSignals 0x3ff,
    .write clockControl (divided (slow c) + 1), .read clockControl]
  have e : (setUp c s).2.1 = first ++ .write hostControl (control c) :: rest := by
    simp [setUp, first, rest]
  have boards : ∀ r v, r = hostControl2 → Register (added first ++ t) r v → v = 0 := by
    intro r v hr hv
    subst hr
    simp only [first, added_append] at hv
    exact h _ v ((register_boards _).mp ((register_other (by decide)).mp ((register_other (by decide)).mp hv)))
  have tameFirst : ∀ a ∈ first, Tame c a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; trivial
    · refine (?_ : ∀ a ∈ _, Tame c a) a ha; tame
  have tameRest : ∀ a ∈ rest, Tame c a := by simp only [rest]; tame
  have h0 := control_bits c 0 (by simp)
  have tameAll : ∀ a ∈ (setUp c s).2.1, Tame c a := by
    rw [e]; intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact tameFirst a ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · simpa [Tame, softwareReset, hostControl2, hostControl, command] using h0
      · exact tameRest a ha
  have d := tame_does tameAll t
  have w : Wired c (added (setUp c s).2.1 ++ t) := by
    rw [e, added_append, added_cons]
    refine (tame_does tameRest _).1 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [(register_same (by decide)).mp hv]; exact h0
    · exact boards _ v rfl ((register_other (by decide)).mp hv)
  refine ⟨traced_plain rfl (d.2.2.2 _ ht) w, d.2.1, ?_, d.2.2.1⟩
  rw [e, show first ++ Action.write hostControl (control c) :: rest = (first ++ [.write hostControl (control c),
    .write statusEnable 0x23, .write errorEnable 0x3ff, .write errorSignals 0x3ff,
    .write clockControl (divided (slow c) + 1)]) ++ [.read clockControl] by simp [rest], List.dropLast_concat]
  intro a ha
  simp only [first, List.mem_append, List.mem_map] at ha
  rcases ha with (⟨x, -, rfl⟩ | ha) | ha
  · rfl
  · simp at ha; rcases ha with rfl | rfl <;> rfl
  · simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Every step -/

/-- **Whatever the driver hears,** the trace holds what it has to, and the rules are kept. -/
theorem hear_did {c : Config} {s : State} {t0 t : Trace} (r v : Nat) (h : Traced c s.phase t0 t) :
    Did c t0 (.read r v :: t) (hear c s r v) := by
  have k := h.heard r v
  have ht := k.suffix
  have same : Did c t0 (.read r v :: t) (still s) := did_nothing (.inl rfl) k
  have pause : ∀ s', s'.phase = s.phase → Did c t0 (.read r v :: t) (still s') := fun s' e =>
    did_nothing (.inl rfl) (by rw [show (still s').1.phase = s.phase from e]; exact k)
  have issued : ∀ s' stage, Wired c (.read r v :: t) → Did c t0 (.read r v :: t) (issue s' stage []) :=
    fun s' stage w => did_issue s' stage [] (List.forall_mem_nil _) (List.forall_mem_nil _) ht w
  -- The controller is asked for the next word, and what was in the trace stays.
  have more : ∀ (s' : State) r', s'.phase.plain = true → Wired c (.read r v :: t) →
      Did c t0 (.read r v :: t) (s', [.read r'], []) := fun s' r' hp w =>
    did_plain (by simp [Tame]) hp ht w (by simp)
  unfold hear
  split
  · next hr =>
    subst hr
    split
    · next hp =>
      rw [hp] at k h
      split
      · exact pause _ rfl
      · exact did_setUp s ht (zero_after (k.reset rfl))
    · exact same
  split
  · split
    · next hp =>
      rw [hp] at k
      split
      · refine did_plain ?_ rfl ht (k.wired (by simp) (by simp)) (by simp)
        tame
      · exact pause _ rfl
    · next hp =>
      rw [hp] at k
      split
      · have w := k.wired (by simp) (by simp)
        have d := tame_does (c := c) (l := [.write clockControl (divided (full c s.quick) + 5),
          .write blockSize 512, .write signals 2]) (by tame) (.read r v :: t)
        refine ⟨⟨d.2.2.2 _ ht, fun _ _ => d.1 w, by simp, fun _ => ?_, by simp, by simp⟩, d.2.1,
          by simp [Action.asks], d.2.2.1⟩
        exact (((k.cleared (.inl rfl)).cons (by simp [command, clockControl])).cons
          (by simp [command, blockSize])).cons (by simp [command, signals])
      · exact pause _ rfl
    · exact same
  split
  · next hr =>
    subst hr
    split
    · next hp =>
      rw [hp] at k
      split
      · exact did_fail s ht
      · split
        · exact did_arrived s _ ht (k.wired (by simp) (by simp))
        · exact same
    · next hp =>
      rw [hp] at k
      split
      · exact did_fail s ht
      · split
        · exact did_speedUp s ht (k.wired (by simp) (by simp))
        · exact same
    · next hp =>
      rw [hp] at k h
      have w := k.wired (by simp) (by simp)
      split
      · exact did_fail s ht
      · split
        · next hv =>
          have shown := shown_complete hv (h.sent rfl)
          split
          · exact did_nothing (.inr ⟨_, rfl⟩) ⟨ht, fun _ _ => w, by simp, by simp, by simp, fun _ => shown⟩
          · exact did_nothing (.inr ⟨_, rfl⟩) ⟨ht, fun _ _ => w, by simp, by simp, by simp, fun _ => shown⟩
        · exact same
    · exact same
  split
  · split
    · next hp =>
      rw [hp] at k
      split
      · exact issued _ _ (k.wired (by simp) (by simp))
      · exact did_fail s ht
    · next hp =>
      rw [hp] at k
      split
      · split
        · exact issued _ _ (k.wired (by simp) (by simp))
        · exact did_fail s ht
      · exact did_nothing (.inl rfl) (traced_plain rfl ht (k.wired (by simp) (by simp)))
    · next hp => rw [hp] at k; exact more _ _ rfl (k.wired (by simp) (by simp))
    · next hp => rw [hp] at k; exact issued _ _ (k.wired (by simp) (by simp))
    · next hp =>
      rw [hp] at k
      have w := k.wired (by simp) (by simp)
      split
      · exact did_fail s ht
      · split
        · have d := tame_does (c := c) (l := [.write signals 2]) (by tame) (.read r v :: t)
          exact ⟨⟨d.2.2.2 _ ht, fun _ _ => d.1 w, by simp [flushed],
            fun _ => (k.cleared (by simp)).cons (by simp [command, signals]), by simp [flushed],
            by simp [flushed]⟩, d.2.1, by simp [flushed], d.2.2.1⟩
        · exact did_nothing (.inl rfl) ⟨ht, fun _ _ => w, by simp [still], fun _ => k.cleared (by simp),
            by simp [still], by simp [still]⟩
    · exact same
  split
  · split
    · next hp => rw [hp] at k; exact issued _ _ (k.wired (by simp) (by simp))
    · next hp => rw [hp] at k; exact more _ _ rfl (k.wired (by simp) (by simp))
    · exact same
  split
  · split
    · next hp =>
      rw [hp] at k
      dsimp only
      split
      · exact issued _ _ (k.wired (by simp) (by simp))
      · exact did_fail _ ht
    · next hp =>
      rw [hp] at k
      split
      · exact did_fail s ht
      · exact did_succeed s ht (k.wired (by simp) (by simp))
    · exact same
  split
  · split
    · next hp =>
      dsimp only
      rw [hp] at k
      split
      · exact more _ _ rfl (k.wired (by simp) (by simp))
      · exact more _ _ (by simp [hp, Phase.plain]) (k.wired (by simp) (by simp))
    · exact same
  split
  · split
    · next hp =>
      rw [hp] at k
      split
      · exact did_nothing (.inr ⟨_, rfl⟩) ⟨ht, fun _ _ => k.wired (by simp) (by simp), by simp, by simp,
          by simp, fun _ => k.shown (.inl rfl)⟩
      · exact pause _ rfl
    · exact same
  · exact same

/-- **Whenever the driver is called,** the same holds. -/
theorem tick_did {c : Config} {s : State} {t0 t : Trace} (h : Traced c s.phase t0 t) :
    Did c t0 t (tick s) := by
  have ht := h.suffix
  have asked : ∀ r, Did c t0 t (ask s r) := fun r => did_nothing (.inr ⟨r, rfl⟩) h
  have same : Did c t0 t (still s) := did_nothing (.inl rfl) h
  unfold tick
  split
  · exact did_reset rfl rfl ht
  split
  · exact same
  split
  · exact asked _
  split
  · exact did_fail s ht
  next h1 _ h2 _ =>
  have w := h.wired h1 h2
  split
  · split
    · exact did_issue s _ [] (List.forall_mem_nil _) (List.forall_mem_nil _) ht w
    · exact same
  · split
    · exact did_issue s _ [] (List.forall_mem_nil _) (List.forall_mem_nil _) ht w
    · exact same
  · split
    · exact did_issue s _ [] (List.forall_mem_nil _) (List.forall_mem_nil _) ht w
    · exact same
  · exact asked _

end OdoDrive.Sdhci
