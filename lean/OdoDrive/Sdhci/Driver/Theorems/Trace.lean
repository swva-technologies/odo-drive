-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Theorems.Rules

/-!
# What each step of the SD card driver does to the trace

`Traced` says what the trace holds in each phase: that the controller was set up, that a reset or a command is
under way, or that the controller has shown that it is done. `step_did` proves that every step keeps
that, keeps the rules of `OdoDrive.Sdhci.Driver.Theorems.Rules`, and sends only commands that may be sent. It is
about any input, so about anything that the card and the controller say.
-/

namespace OdoDrive.Sdhci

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

@[simp] theorem added_nil : added [] = [] := rfl

theorem added_cons (a : Action) (l : List Action) (t : Trace) :
    added (a :: l) ++ t = added l ++ (added [a] ++ t) := by
  unfold added
  cases h : a.event <;> simp [h]

theorem added_append (a b : List Action) (t : Trace) : added (a ++ b) ++ t = added b ++ (added a ++ t) := by
  simp [added]

theorem modest_cons {t : Trace} {a : Action} {l : List Action}
    (ha : ∀ v, a.event = some (.write command v) → bits v 24 6 ∈ allowed ∧ bits v 24 6 ∉ moves)
    (h : Modest (added [a] ++ t) l) : Modest t (a :: l) := by
  intro v t1 hs
  rw [added_cons] at hs
  rcases h v t1 hs with h | h
  · cases a with
    | write r x | paced r x long =>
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

theorem register_other {t : Trace} {r' v' r v : Nat} (h : r' ≠ clockControl ∧ r' ≠ r ∧ r ∉ moving) :
    Register (.write r' v' :: t) r v ↔ Register t r v := by
  rw [register_write h.1, ite_eq_right h.2.1, ite_eq_right fun e => h.2.2 e.2.2]

theorem register_same {t : Trace} {r v' v : Nat} (h : r ≠ clockControl) :
    Register (.write r v' :: t) r v ↔ v = v' := by
  rw [register_write h, ite_eq_left rfl]

theorem tame_write (c : Config) {r : Nat} (v : Nat)
    (h : r ≠ clockControl ∧ r ≠ hostControl2 ∧ r ≠ hostControl ∧ r ≠ command) : Tame c (.write r v) :=
  ⟨fun e => absurd e h.1, fun e => absurd e h.2.1, fun e => absurd e h.2.2.1, fun e => absurd e h.2.2.2⟩

/-- A pause changes nothing of what a write says. -/
theorem tame_put {c : Config} {slow : Bool} {r v : Nat} (h : Tame c (.write r v)) : Tame c (put slow r v) := by
  cases slow <;> exact h

@[simp] theorem put_event (slow : Bool) (r v : Nat) : (put slow r v).event = some (.write r v) := by cases slow <;> rfl

@[simp] theorem put_asks (slow : Bool) (r v : Nat) : (put slow r v).asks = false := by cases slow <;> rfl

theorem added_put (slow : Bool) (r v : Nat) (t : Trace) : added [put slow r v] ++ t = .write r v :: t := by
  cases slow <;> rfl

/-- To set the clock resets nothing. -/
theorem ticking_quiet (n on : Nat) (h : on < 8) : bit (ticking n on) 24 = false := by
  refine Nat.testBit_lt_two_pow ?_
  unfold ticking divided; omega

theorem tame_ticking (c : Config) (n on : Nat) (h : on < 8) : Tame c (.write clockControl (ticking n on)) :=
  ⟨fun _ => ticking_quiet n on h, fun e => absurd e (by decide), fun e => absurd e (by decide),
    fun e => absurd e (by decide)⟩

/-- Shows that each of some actions is tame, by looking at it. -/
macro "tame" : tactic =>
  `(tactic| repeat' first
    | exact tame_write _ _ (by decide)
    | exact tame_ticking _ _ _ (by decide)
    | exact trivial
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    | with_reducible refine tame_put ?_)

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
      | write r v | paced r v long =>
        obtain ⟨h1, h2, h3, -⟩ := ha
        have past : ∀ {r' x}, r ≠ r' → r' ∉ moving → Register (.write r v :: t) r' x → Register t r' x :=
          fun a b hx => by rwa [register_set h1, ite_eq_right a, ite_eq_right fun e => b e.2.2] at hx
        have last : ∀ {x}, Register (.write r v :: t) r x → x = v := fun hx => by
          rwa [register_set h1, ite_eq_left rfl] at hx
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · by_cases hr : r = hostControl
          · subst hr; exact last hx ▸ h3 rfl
          · exact w.1 x (past hr (by decide) hx)
        · by_cases hr : r = hostControl2
          · subst hr; exact last hx ▸ h2 rfl
          · exact w.2 x (past hr (by decide) hx)
      | store => exact ha.elim
      | board r v =>
        exact ⟨fun x hx => w.1 x (register_board.mp hx), fun x hx => w.2 x (register_board.mp hx)⟩
      | _ => exact w
    · cases a with
      | write r v | paced r v long =>
        exact ⟨fun hr hb => absurd hb (by rw [(ha.2.2.2 hr).2.2]; decide), k⟩
      | store => exact ha.elim
      | board r v => exact ⟨trivial, k⟩
      | _ => exact k
    · cases a <;> cases e <;> exact ⟨(ha.2.2.2 rfl).1, (ha.2.2.2 rfl).2.1⟩
    · cases a <;> first | exact ht | exact ht.trans (List.suffix_cons _ _)

theorem traced_plain {c : Config} {p : Phase} {t0 t : Trace} (hp : p.plain = true) (h : t0 <:+ t)
    (w : Wired c t) : Traced c p t0 t where
  suffix := h
  wired _ _ := w
  reset e := by subst e; cases hp
  cleared e := by rcases e with rfl | rfl | rfl | rfl | rfl <;> cases hp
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
    (ha : answer.2.1 = [put true clockControl 0x1000000, .read clockControl]) (ht : t0 <:+ t) :
    Did c t0 t answer := by
  have e : added answer.2.1 = [.write clockControl 0x1000000] := by rw [ha]; rfl
  refine ⟨?_, ?_, by rw [ha]; simp , ?_⟩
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
  have set : ∀ a ∈ stage.setup, Tame c a := by cases stage <;> simp only [Stage.setup] <;> tame
  have quiet : ∀ a ∈ stage.setup, a.asks = false := by cases stage <;> simp [Stage.setup]
  -- None uses DMA.
  have code : bits stage.command 24 6 ∈ allowed ∧ bits stage.command 24 6 ∉ moves ∧ bit stage.command 0 = false := by
    cases stage <;> decide
  have d := tame_does (l := before ++ stage.setup ++ [put stage.slow signals (0x3ff0000 + 2 ^ stage.awaits),
    put stage.slow argument (argumentOf s stage)]) (c := c) (by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact h a ha
        · exact set a ha
      · refine (?_ : ∀ a ∈ _, Tame c a) a ha; tame) t
  have e : (issue s stage before).2.1 = (before ++ stage.setup ++ [put stage.slow signals (0x3ff0000 + 2 ^ stage.awaits),
      put stage.slow argument (argumentOf s stage)]) ++ [put stage.slow command stage.command] := by
    simp [issue]
  have hw := d.1 w
  refine ⟨?_, fun k => ?_, ?_, ?_⟩
  · rw [e, added_append, added_put]
    refine traced_plain rfl ((d.2.2.2 _ ht).trans (List.suffix_cons _ _)) ?_
    refine ⟨fun x hx => hw.1 x ?_, fun x hx => hw.2 x ?_⟩ <;>
      exact (register_other (by decide)).mp hx
  · rw [e, added_append, added_put]
    exact ⟨fun _ _ => .inl code.2.2, d.2.1 k⟩
  · rw [e, List.dropLast_concat]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact hb a ha
      · exact quiet a ha
    · simp at ha; rcases ha with rfl | rfl <;> simp
  · rw [e]
    intro v t1 hv
    rw [added_append, added_put] at hv
    rcases List.suffix_cons_iff.mp hv with hv | hv
    · cases hv; exact .inr ⟨code.1, code.2.1⟩
    · exact d.2.2.1 v t1 hv

theorem clear_tame (c : Config) (slow : Bool) : ∀ a ∈ [clear slow], Tame c a := by unfold clear; tame

theorem clear_silent (slow : Bool) : ∀ a ∈ [clear slow], a.asks = false := by simp [clear]

/-- The driver never writes one of the bits of version 4. -/
theorem control2_bits (s : State) : (bit (control2 s) 28 = false ∧ bit (control2 s) 26 = false) ∧
    bit (0x400000 + control2 s) 28 = false ∧ bit (0x400000 + control2 s) 26 = false := by
  unfold control2
  split
  · have h : s.speed % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize s.speed % 4 = n at h
    match n, h with
    | 0, _ | 1, _ | 2, _ | 3, _ => decide
  · decide

/-- `clear`, and after it no command. -/
theorem did_cleared {c : Config} {t0 t : Trace} {answer : Answer} {slow : Bool} (after : List Action)
    (ha : answer.2.1 = clear slow :: after)
    (hp : answer.1.phase = .fastClock ∨ answer.1.phase = .tuned ∨ answer.1.phase = .ready ∨ answer.1.phase = .judged ∨
      answer.1.phase.plain = true)
    (h : ∀ a ∈ after, Tame c a ∧ ∀ v, a.event ≠ some (.write command v)) (ht : t0 <:+ t) (w : Wired c t)
    (asks : ∀ a ∈ answer.2.1.dropLast, a.asks = false) : Did c t0 t answer := by
  have d := tame_does (c := c) (l := answer.2.1) (by
    rw [ha]; intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact clear_tame c slow _ (.head _)
    · exact (h a ha).1) t
  refine ⟨⟨d.2.2.2 _ ht, fun _ _ => d.1 w, ?_, fun _ => ?_, ?_, ?_⟩, d.2.1, asks, d.2.2.1⟩
  · intro e; rw [e] at hp; simp [Phase.plain] at hp
  · rw [ha, added_cons]
    refine ⟨added after, 0x33, t, by unfold clear; rw [added_put], by decide, ?_⟩
    intro x hx v e
    subst e
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp (List.mem_reverse.mp hx)
    exact (h _ ha).2 _ he
  · intro e; rw [e] at hp; simp [Phase.plain] at hp
  · intro e; rcases e with e | e <;> rw [e] at hp <;> simp [Phase.plain] at hp

theorem did_speedUp {c : Config} {t0 t : Trace} (s : State) (ht : t0 <:+ t) (w : Wired c t) :
    Did c t0 t (speedUp c s [clear true]) := by
  refine did_cleared _ rfl (.inl rfl) ?_ ht w (by simp [speedUp, clear])
  have h := control_bits c 6 (by simp)
  have h' := control_bits c 2 (by simp)
  have h'' := (control2_bits s).1
  have q := fun n => ticking_quiet n 0 (by decide)
  have q' := fun n => ticking_quiet n 1 (by decide)
  by_cases hs : s.speed = 0 <;>
    simp [put, Tame, Action.event, hostControl2, hostControl, command, clockControl, h, h', h'', hs, q, q', Nat.add_assoc]

theorem did_hearing {c : Config} {t0 t : Trace} (s : State) (p : Phase) (r : Nat) (slow : Bool) (ht : t0 <:+ t)
    (w : Wired c t) (hp : p = .tuned ∨ p = .judged ∨ p.plain = true) : Did c t0 t (hearing s p r slow) :=
  did_cleared [.read r] rfl (by rcases hp with h | h | h <;> simp [hearing, h]) (by simp [Tame, Action.event]) ht w
    (by simp [hearing, clear])

theorem did_arrived {c : Config} {t0 t : Trace} (s : State) (stage : Stage) (ht : t0 <:+ t) (w : Wired c t) :
    Did c t0 t (arrived c s stage) := by
  have issued := fun stage => did_issue (t0 := t0) s stage [clear true] (clear_tame c true) (clear_silent true) ht w
  cases stage with
  | wires =>
    unfold arrived
    simp only
    split
    · exact did_speedUp _ ht w
    · refine did_issue _ .speed _ ?_ (by simp [clear]) ht w
      have h' := control_bits c 2 (by simp)
      simp [Tame, put, clear, clockControl, hostControl2, hostControl, command, status, h']
  | lower =>
    refine did_cleared [put true clockControl (ticking (slow c) 1)] rfl (.inr (.inr (.inr (.inr rfl)))) ?_ ht w
      (by simp [arrived, clear])
    simp [Tame, put, Action.event, hostControl2, hostControl, command, clockControl, ticking_quiet _ 1 (by decide)]
  | speed =>
    refine did_cleared [.read dataPort] rfl (.inr (.inr (.inr (.inr rfl)))) (by simp [Tame, Action.event]) ht w ?_
    simp [arrived, clear]
  | status => exact did_hearing s _ _ _ ht w (.inr (.inl rfl))
  | tune => exact did_hearing s _ _ _ ht w (.inl rfl)
  | go | app | select | appWires => exact issued _
  | _ => exact did_hearing s _ _ _ ht w (.inr (.inr rfl))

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
    · intro a ha; obtain ⟨b, rfl⟩ := mem_care ha; exact ⟨trivial, fun _ h => by cases h⟩
    · intro a ha
      rcases List.mem_cons.mp (List.dropLast_subset _ ha) with rfl | ha
      · rfl
      · obtain ⟨b, rfl⟩ := mem_care ha; rfl
  · exact did_cleared [] rfl (by simp) (by simp) ht w (by simp)
  · exact did_fail s ht

/-! ## The controller is done -/

/-- It says that the transfer is complete. -/
theorem shown_complete {c : Config} {t0 t : Trace} {v : Nat} (hv : bit v 1) (h : Sent t0 t) :
    Shown c t0 (.read status v :: t) := by
  obtain ⟨since, x, before, rfl, h1, h2, ⟨between, v', older, rfl, h3, h4⟩, h5⟩ := h
  refine fun s => ⟨[], _, _, rfl, ?_, .inl ⟨v, rfl, hv, _, x, since, rfl, h1, h2, older, v', between, rfl, h3, h4⟩,
    fun _ h => nomatch h⟩
  exact h5.trans ((List.suffix_cons _ _).trans (List.suffix_append _ _))

/-- It has reset itself. -/
theorem shown_reset {c : Config} {t0 t : Trace} {v : Nat} (hv : ¬ bit v 24) (h : ResetSent t0 t) :
    Shown c t0 (.read clockControl v :: t) := by
  obtain ⟨since, before, rfl, h1, h2⟩ := h
  refine fun s => ⟨[], _, _, rfl, ?_, .inr ⟨v, _, since, before, 24, .inl rfl, rfl, hv, rfl, by decide,
    fun e he c' => ⟨(h1 e he command c' 0 [] 0).1, (h1 e he clockControl c' 0 [] 0).1⟩⟩, fun _ h => nomatch h⟩
  exact h2.trans ((List.suffix_cons _ _).trans (List.suffix_append _ _))

/-- After a reset every register holds zero. -/
theorem zero_after {t0 t : Trace} (h : ResetSent t0 t) (r v : Nat) (hr : Register t r v) : v = 0 := by
  obtain ⟨since, before, rfl, h1, -⟩ := h
  induction since with
  | nil => simpa [Register, show resets (.write clockControl 0x1000000) = true by decide] using hr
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
  let first := c.board.map (fun (r, v) => Action.board r v)
  let rest : List Action := [put true statusEnable 0x3ff0023, put true clockControl (ticking (slow c) 1),
    .read clockControl]
  obtain ⟨m, hm⟩ : ∃ m, m = if c.low then control c % 256 else control c := ⟨_, rfl⟩
  have e : (setUp c s).2.1 = first ++ put true hostControl m :: rest := by simp [setUp, first, rest, hm]
  have h0 : bits m 3 2 = if c.wide then 3 else 2 := by
    rw [hm]; unfold control; cases c.wide <;> cases c.low <;> decide
  have boards : ∀ r v, Register (added first ++ t) r v → v = 0 := fun r v hv => h r v ((register_boards _).mp hv)
  have tameFirst : ∀ a ∈ first, Tame c a := by
    intro a ha; obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha; trivial
  have tameRest : ∀ a ∈ rest, Tame c a := by simp only [rest]; tame
  have tameAll : ∀ a ∈ (setUp c s).2.1, Tame c a := by
    rw [e]; intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact tameFirst a ha
    · rcases List.mem_cons.mp ha with rfl | ha
      · simpa [put, Tame, clockControl, hostControl2, hostControl, command] using h0
      · exact tameRest a ha
  have d := tame_does tameAll t
  have w : Wired c (added (setUp c s).2.1 ++ t) := by
    rw [e, added_append, added_cons, added_put]
    refine (tame_does tameRest _).1 ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [(register_same (by decide)).mp hv]; exact h0
    · rw [boards _ v ((register_other (by decide)).mp hv)]; decide
  refine ⟨traced_plain rfl (d.2.2.2 _ ht) w, d.2.1, ?_, d.2.2.1⟩
  rw [e, show first ++ put true hostControl m :: rest = (first ++ [put true hostControl m,
    put true statusEnable 0x3ff0023, put true clockControl (ticking (slow c) 1)]) ++ [.read clockControl] by simp [rest],
    List.dropLast_concat]
  intro a ha
  simp only [first, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨x, -, rfl⟩ | ha
  · rfl
  · simp at ha; rcases ha with rfl | rfl | rfl <;> rfl

/-! ## Every step -/

/-- A step that writes one register, which says nothing of memory. -/
theorem did_write {c : Config} {t0 t : Trace} (s : State) (slow : Bool) (r v : Nat) (hp : s.phase.plain = true)
    (a : Tame c (.write r v)) (ht : t0 <:+ t) (w : Wired c t) : Did c t0 t (s, [put slow r v], []) :=
  did_plain (by simpa using tame_put a) hp ht w (by simp)

theorem hearLines_did {c : Config} {s : State} {t0 t : Trace} (v : Nat) (h : Traced c s.phase t0 t) :
    Did c t0 (.read present v :: t) (hearLines s v) := by
  have k := h.heard present v
  have ht := k.suffix
  have same : Did c t0 (.read present v :: t) (still s) := did_nothing (.inl rfl) k
  have wired (h1 : s.phase ≠ .off) (h2 : s.phase ≠ .reset) := k.wired h1 h2
  unfold hearLines
  split
  · next hp =>
    have k' := k; rw [hp] at k'
    split
    · exact did_nothing (.inr ⟨_, rfl⟩) ⟨ht, fun _ _ => k'.wired (by simp) (by simp), by simp, by simp,
        by simp, fun _ => k'.shown (.inl rfl)⟩
    · exact did_nothing (.inl rfl) (by simpa [still, hp] using k)
  · next hp =>
    split
    · exact did_write _ _ _ _ rfl
        ⟨fun h => absurd h (by decide), fun _ => by decide, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ ht (wired (by simp [hp]) (by simp [hp]))
    · exact did_fail s ht
  · next hp =>
    split
    · exact did_issue _ _ [] (List.forall_mem_nil _) (List.forall_mem_nil _) ht (wired (by simp [hp]) (by simp [hp]))
    · exact did_fail s ht
  · exact same

theorem hearLevel_did {c : Config} {s : State} {t0 t : Trace} (v : Nat) (h : Traced c s.phase t0 t) :
    Did c t0 (.read hostControl2 v :: t) (hearLevel c s v) := by
  have k := h.heard hostControl2 v
  have ht := k.suffix
  have same : Did c t0 (.read hostControl2 v :: t) (still s) := did_nothing (.inl rfl) k
  have wired (h1 : s.phase ≠ .off) (h2 : s.phase ≠ .reset) := k.wired h1 h2
  unfold hearLevel
  split
  · next hp =>
    split
    · exact did_write _ _ _ _ rfl (tame_ticking c _ _ (by decide)) ht (wired (by simp [hp]) (by simp [hp]))
    · exact did_fail s ht
  · next hp =>
    rw [hp] at k
    have w := k.wired (by simp) (by simp)
    split
    · split
      · exact did_issue _ _ [] (List.forall_mem_nil _) (List.forall_mem_nil _) ht w
      · exact did_fail s ht
    · split
      · have d := tame_does (c := c) (l := [put false signals 0x3ff0002]) (by tame)
          (.read hostControl2 v :: t)
        refine ⟨⟨d.2.2.2 _ ht, fun _ _ => d.1 w, by simp [finish], fun _ => ?_, by simp [finish],
          by simp [finish]⟩, d.2.1, by simp [finish], d.2.2.1⟩
        exact (k.cleared (.inr (.inl rfl))).cons (by simp [command, signals])
      · exact did_fail s ht
  · exact same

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
    · next hp =>
      rw [hp] at k
      split
      · split
        · exact did_plain (by simp [still]) rfl ht (k.wired (by simp) (by simp)) (by simp [still])
        · exact did_write _ _ _ _ rfl (tame_ticking c _ _ (by decide)) ht (k.wired (by simp) (by simp))
      · exact pause _ rfl
    · next hp =>
      rw [hp] at k
      split
      · exact did_write _ _ _ _ rfl (tame_ticking c _ _ (by decide)) ht (k.wired (by simp) (by simp))
      · exact pause _ rfl
    · next hp =>
      rw [hp] at k
      split
      · have w := k.wired (by simp) (by simp)
        split
        · refine did_issue _ _ _ ?_ (by simp) ht w
          refine List.forall_mem_cons.mpr ⟨tame_put (tame_ticking c _ _ (by decide)), ?_⟩
          simpa [put, Tame, clockControl, hostControl2, hostControl, command] using (control2_bits s).2
        · have d := tame_does (c := c) (l := [put true clockControl (ticking (full c s.speed) 5),
            put false signals 0x3ff0002]) (by tame) (.read clockControl v :: t)
          refine ⟨⟨d.2.2.2 _ ht, fun _ _ => d.1 w, by simp [finish], fun _ => ?_, by simp [finish],
            by simp [finish]⟩, d.2.1, by simp [finish], d.2.2.1⟩
          exact ((k.cleared (.inl rfl)).cons (by simp [command, clockControl])).cons (by simp [command, signals])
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
        · have w := k.wired (by simp) (by simp)
          split
          · exact did_speedUp s ht w
          · split
            · exact did_speedUp _ ht w
            · exact did_issue _ _ [clear true] (clear_tame c true) (clear_silent true) ht w
        · exact same
    · next hp =>
      rw [hp] at k h
      have w := k.wired (by simp) (by simp)
      split
      · exact did_fail s ht
      · split
        · next hv =>
          have shown := shown_complete (c := c) hv (h.sent rfl)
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
        · have d := tame_does (c := c) (l := [put false signals 0x3ff0002]) (by tame) (.read r v :: t)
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
  · next hr => subst hr; exact hearLines_did v h
  split
  · next hr => subst hr; exact hearLevel_did v h
  · exact same

/-- **Whenever the driver is called,** the same holds. -/
theorem tick_did {c : Config} {s : State} {t0 t : Trace} (h : Traced c s.phase t0 t) :
    Did c t0 t (tick c s) := by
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
  have waited : ∀ stage, Did c t0 t (if s.wake ≤ s.now then issue s stage [] else still s) := fun stage => by
    split
    · exact did_issue s _ [] (List.forall_mem_nil _) (List.forall_mem_nil _) ht w
    · exact same
  split
  · split
    · exact did_plain (by simpa [put, Tame, clockControl, hostControl2, hostControl, command] using control_bits c 0 (by simp)) rfl ht w (by simp)
    · exact same
  iterate 4
    · split
      · exact asked _
      · exact same
  · exact waited _
  · exact waited _
  · exact waited _
  · exact asked _

end OdoDrive.Sdhci
