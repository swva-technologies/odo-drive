-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Theorems.Asks

/-!
# The GEM driver writes nothing under its controller's eyes

The rings are filled while the controller stands still. When it runs, the driver writes only to descriptors that hold no
request (`Kempt.given`), and each of these says that it is the driver's: from the start, or since the controller gave it back.
-/

namespace OdoDrive.Gem

variable {c : Config} {s s' : State} {t : Trace} {time : Nat} {loans : Loans Job}

/-! ## Whose a descriptor is -/

/-- Descriptor `i` said that it is the driver's when it was last written, or when it was read since. -/
def Given (c : Config) (t : Trace) (i : Nat) : Prop :=
  t.Said (bit · (if i < c.receives then 0 else 31)) (if i < c.receives then c.place i else c.place i + 4)

theorem Given.more {i : Nat} {e : Event} (h : Given c t i) (he : ∀ a ws l, e ≠ .store a ws l) : Given c (e :: t) i := by
  cases e with
  | store a ws l => exact absurd rfl (he a ws l)
  | load => exact .inr h
  | _ => exact h

theorem given_load {i a b f : Nat} (h : if i < c.receives then bit a 0 else bit b 31) :
    Given c (.load (c.place i) [a, b] f :: t) i := by
  refine .inl ?_
  split at h
  · next hi => simp only [ite_eq_left hi]; exact ⟨by omega, by simp, by omega, a, by simp, h⟩
  · next hi => simp only [ite_eq_right hi]; exact ⟨by omega, by simp, by omega, b, by simp, h⟩

theorem given_store {i a b h l : Nat} (hb : if i < c.receives then bit a 0 else bit b 31) :
    Given c (.store (c.place i) (c.words a b h) l :: t) i := by
  have w := words_first (c := c) a b h
  have n := words_length (c := c) a b h
  have e := entry_ge (c := c)
  have ge : 8 ≤ c.entry := by rw [e]; split <;> decide
  unfold Given Trace.Said
  split at hb
  · next hi => simp only [ite_eq_left hi]; rw [ite_eq_left (by omega)]; exact ⟨a, by simpa using w.1, hb⟩
  · next hi =>
    simp only [ite_eq_right hi]; rw [ite_eq_left (by omega)]
    exact ⟨b, by rw [show (c.place i + 4 - c.place i) / 4 = 1 by omega]; exact w.2, hb⟩

theorem Given.store_other {i j a b h l : Nat} (g : Given c t i) (ne : i ≠ j) :
    Given c (.store (c.place j) (c.words a b h) l :: t) i := by
  have ap := place_apart (c := c) ne
  have n := words_length (c := c) a b h
  have e := entry_ge (c := c)
  have ge : 8 ≤ c.entry := by rw [e]; split <;> decide
  unfold Given at g ⊢
  unfold Trace.Said
  rwa [ite_eq_right (by split <;> omega)]

/-- **A descriptor that is the driver's is not in use.** -/
theorem Given.careful (z : c.Sizes) (k : t.Kept (Allows c)) {i a b h l : Nat} (g : Given c t i) (hi : i < c.receives + c.sends) :
    hardware.Careful (.store (c.place i) (c.words a b h) l) t := by
  rintro p s f ⟨⟨size, hs, rfl⟩, u⟩
  obtain ⟨⟨-, -, j, own, he⟩, -, -, aim⟩ := (rules z).follows f.follows k
  obtain rfl := aim.size z hs
  by_cases ne : i = j
  · subst ne
    refine absurd ?_ u
    have hr : p.receives = decide (i < c.receives) := by
      unfold Config.Own at own
      cases hp : p.receives <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at own <;> split at own <;>
        first
        | (exfalso; omega)
        | exact (decide_eq_false (by omega)).symm
        | exact (decide_eq_true (by omega)).symm
    unfold Given at g
    rw [hr, he]
    simpa using g
  · have := place_apart (c := c) ne
    have n := words_length (c := c) a b h
    unfold Span.Apart; simp only [n, he]; omega

/-! ## What the actions do -/

/-- An action that writes only a known register, and no descriptor. This driver has no use for a pause. -/
def Light : Action → Prop
  | .write r _ => Known r
  | .store .. | .paced .. => False
  | _ => True

theorem known_other {r : Nat} (h : r ∈ [control, dma, transmitStatus, receiveHigh, transmitHigh, configuration, userPins,
    receiveStatus, interrupts, enable, management]) : Known r := .inl h

theorem light_does {l : List Action} (h : ∀ a ∈ l, Light a) :
    (t.Kept hardware.Careful → (added l ++ t).Kept hardware.Careful) ∧ ∀ i, Given c t i → Given c (added l ++ t) i := by
  induction l generalizing t with
  | nil => exact ⟨id, fun _ => id⟩
  | cons a l ih =>
    rw [added_cons, List.append_assoc]
    obtain ⟨i1, i2⟩ := ih (t := a.event.toList ++ t) fun a ha => h a (.tail _ ha)
    have ha := h a (.head _)
    cases a with
    | write r v => exact ⟨fun k => i1 ⟨ha, k⟩, fun i g => i2 i (Given.more (e := .write r v) g nofun)⟩
    | store | paced => exact ha.elim
    | board r v => exact ⟨fun k => i1 ⟨trivial, k⟩, fun i g => i2 i (Given.more (e := .board r v) g nofun)⟩
    | _ => exact ⟨i1, i2⟩

/-- The controller is nowhere, and may not begin. -/
structure Resting (t : Trace) : Prop where
  /-- It is nowhere. -/
  away : hardware.Away t
  /-- It does not receive or send. -/
  off : ∀ v, Register t control v → bit v 2 = false ∧ bit v 3 = false

theorem Resting.next {e : Event} (h : Resting t) (off : ∀ v, Register (e :: t) control v → bit v 2 = false ∧ bit v 3 = false) :
    Resting (e :: t) := by
  refine ⟨Hardware.away_next (fun p b => ?_) fun p f => absurd f (h.away p), off⟩
  obtain ⟨v, _, _, _, h1, h2, -⟩ := b
  have := off v h1
  split at h2 <;> simp_all

/-- An action that does not let the controller receive or send. -/
def Quiet : Action → Prop
  | .write r _ => r ≠ control
  | .paced .. => False
  | _ => True

theorem quiet_other {r v : Nat} (h : r ≠ control) : Quiet (.write r v) := h

theorem Resting.acts (h : Resting t) {l : List Action} (hl : ∀ a ∈ l, Quiet a) : Resting (added l ++ t) := by
  induction l generalizing t with
  | nil => exact h
  | cons a l ih =>
    rw [added_cons, List.append_assoc]
    refine ih ?_ fun a ha => hl a (.tail _ ha)
    cases a with
    | paced => exact (hl _ (.head _)).elim
    | write r v =>
      have hr : r ≠ control := hl _ (.head _)
      exact h.next fun w hw => by rw [register_write, ite_eq_right hr] at hw; exact h.off w hw
    | store => exact h.next fun w hw => h.off w (register_store.mp hw)
    | board => exact h.next fun w hw => h.off w (register_board.mp hw)
    | _ => exact h

/-! ## Which descriptors hold requests -/

/-- Descriptor `i` holds a request. -/
def Busy (c : Config) (s : State) (i : Nat) : Prop :=
  i < c.receives ∧ Waits s.receive s.receiving c.receives i ∨
    c.receives ≤ i ∧ Waits s.send s.sending c.sends (i - c.receives)

/-- What holds between two calls. -/
structure Kempt (c : Config) (s : State) (t : Trace) : Prop where
  /-- Every event was careful. -/
  careful : t.Kept hardware.Careful
  /-- The controller is somewhere only while it runs, or until it has stopped after that. -/
  rests : s.phase ≠ running → s.phase ≠ halting → Resting t
  /-- What was filled is the driver's. -/
  partly : s.phase = filling → ∀ i, i < s.step → i < c.receives + c.sends → Given c t i
  /-- And so is all before it runs. -/
  all : s.phase = pointing → ∀ i, i < c.receives + c.sends → Given c t i
  /-- Then it is what holds no request. -/
  given : s.phase = running → ∀ i, i < c.receives + c.sends → ¬ Busy c s i → Given c t i

/-- The controller has to stop. -/
theorem Kempt.halts (k : t.Kept hardware.Careful) (hp : s.phase = halting) : Kempt c s t :=
  ⟨k, fun _ h => absurd hp h, fun h => absurd (hp.symm.trans h) (by decide), fun h => absurd (hp.symm.trans h) (by decide),
    fun h => absurd (hp.symm.trans h) (by decide)⟩

/-- Nothing changes but what no fact is about. -/
theorem Kempt.acts (k : Kempt c s t) (e : s'.receive = s.receive ∧ s'.receiving = s.receiving ∧ s'.send = s.send ∧ s'.sending = s.sending)
    (hs : s'.phase = s.phase ∧ s'.step = s.step) {l : List Action} (h : ∀ a ∈ l, Light a)
    (hc : s.phase ≠ running → ∀ a ∈ l, Quiet a) : Kempt c s' (added l ++ t) := by
  have d := light_does (c := c) (t := t) h
  have busy : ∀ i, Busy c s' i ↔ Busy c s i := fun i => by unfold Busy; rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  refine ⟨d.1 k.careful, fun h1 h2 => ?_, fun h1 i hi => ?_, fun h1 i hi => ?_, fun h1 i hi hb => ?_⟩ <;> rw [hs.1] at h1
  · rw [hs.1] at h2; exact (k.rests h1 h2).acts (hc h1)
  · rw [hs.2] at hi; exact fun h => d.2 i (k.partly h1 i hi h)
  · exact d.2 i (k.all h1 i hi)
  · exact d.2 i (k.given h1 i hi fun h => hb ((busy i).mpr h))

theorem Kempt.reads (k : Kempt c s t) (r v : Nat) : Kempt c s (.read r v :: t) :=
  ⟨⟨trivial, k.careful⟩, fun h1 h2 => (k.rests h1 h2).next fun w hw => (k.rests h1 h2).off w (register_read.mp hw),
    fun h i hi h' => (k.partly h i hi h').more nofun, fun h i hi => (k.all h i hi).more nofun,
    fun h i hi hb => (k.given h i hi hb).more nofun⟩

theorem Kempt.loads (k : Kempt c s t) (a f : Nat) (ws : List Nat) : Kempt c s (.load a ws f :: t) :=
  ⟨⟨trivial, k.careful⟩, fun h1 h2 => (k.rests h1 h2).next fun w hw => (k.rests h1 h2).off w (register_load.mp hw),
    fun h i hi h' => (k.partly h i hi h').more nofun, fun h i hi => (k.all h i hi).more nofun,
    fun h i hi hb => (k.given h i hi hb).more nofun⟩

/-! ## Every step -/

theorem Kempt.quiets (k : Kempt c s t) : Kempt c (quiet s).1 (added (quiet s).2.1 ++ t) := k

theorem light_other {r v : Nat} (h : r ∈ [control, dma, transmitStatus, receiveHigh, transmitHigh, configuration, userPins,
    receiveStatus, interrupts, enable, management]) : Light (.write r v) := known_other h

/-- Shows that each of some actions is light, by looking at it. -/
macro "light" : tactic =>
  `(tactic| repeat' first
    | exact light_other (by decide)
    | exact trivial
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩)

/-- Shows that none of some actions writes to Network Control. -/
macro "silent" : tactic =>
  `(tactic| repeat' first
    | exact trivial
    | exact quiet_other (by decide)
    | exact List.forall_mem_nil _
    | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩)

theorem Kempt.fails (k : Kempt c s t) : Kempt c (fail c s).1 (added (fail c s).2.1 ++ t) := by
  unfold fail
  dsimp only
  refine .halts ((light_does (c := c) ?_).1 k.careful) rfl
  have : Light (.write (disable 0) 0xffff_ffff) := .inr ⟨0, by decide, .inr (.inr (.inl rfl))⟩
  exact List.forall_mem_cons.mpr ⟨light_other (by decide), List.forall_mem_cons.mpr ⟨this, by light⟩⟩

theorem Kempt.says (k : Kempt c s t) (talk : Nat) : Kempt c (say c s talk).1 (added (say c s talk).2.1 ++ t) := by
  unfold say
  dsimp only
  exact k.acts (by exact ⟨rfl, rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl⟩) (by light) fun _ => by silent

theorem Kempt.asks (k : Kempt c s t) (e : s'.receive = s.receive ∧ s'.receiving = s.receiving ∧ s'.send = s.send ∧ s'.sending = s.sending)
    (hs : s'.phase = s.phase ∧ s'.step = s.step) : Kempt c s' t := k.acts (l := []) e hs (by light) fun _ => by silent

/-- Closes a goal in which only the timers and the talk with the link chip changed. -/
macro "same" k:term : tactic =>
  `(tactic| ((try dsimp only [down, quiet, again]) <;> refine Kempt.asks $k ?_ ?_ <;> and_intros <;> rfl))

/-- From a phase in which the controller stands still to another, without a store. -/
theorem Kempt.phases (k : Kempt c s t) (hp : s.phase ≠ running ∧ s.phase ≠ halting) (hr : s'.phase ≠ running) {l : List Action}
    (h : ∀ a ∈ l, Light a) (hc : ∀ a ∈ l, Quiet a) (partly : s'.phase = filling → s'.step = 0)
    (all : s'.phase = pointing → ∀ i, i < c.receives + c.sends → Given c t i) : Kempt c s' (added l ++ t) := by
  have d := light_does (c := c) (t := t) h
  exact ⟨d.1 k.careful, fun _ _ => (k.rests hp.1 hp.2).acts hc, fun h' i hi => by rw [partly h'] at hi; exact absurd hi (Nat.not_lt_zero i),
    fun h' i hi => d.2 i (all h' i hi), fun h' => absurd h' hr⟩

theorem Kempt.decides (k : Kempt c s t) (hp : s.phase = still) : Kempt c (decided c s).1 (added (decided c s).2.1 ++ t) := by
  unfold decided
  split
  · same k
  · dsimp only
    exact k.phases (by rw [hp]; decide) (show filling ≠ running by decide) (by light) (by silent) (fun _ => rfl)
      fun h => absurd (show filling = pointing from h) (by decide)

theorem Kempt.tolds (k : Kempt c s t) (v : Nat) : Kempt c (Gem.told c s v).1 (added (Gem.told c s v).2.1 ++ t) := by
  have same : ∀ asked talk value link offer mode look rest, Kempt c { s with asked, talk, value, link, offer, mode, look, rest } t :=
    fun _ _ _ _ _ _ _ _ => k.asks (by exact ⟨rfl, rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl⟩)
  rw [told_eq]
  generalize v % 2 ^ 16 = v
  split
  · exact k
  split
  · split
    · exact Kempt.fails (same 0 s.talk s.value s.link s.offer s.mode s.look s.rest)
    · same k
  split
  · next hp =>
    have sy : ∀ value link offer mode talk, Kempt c (say c { s with asked := 0, value, link, offer, mode } talk).1
        (added (say c { s with asked := 0, value, link, offer, mode } talk).2.1 ++ t) :=
      fun value link offer mode talk => Kempt.says (same 0 s.talk value link offer mode s.look s.rest) talk
    have dc : ∀ value offer mode, Kempt c (decided c { s with asked := 0, value, offer, mode }).1
        (added (decided c { s with asked := 0, value, offer, mode }).2.1 ++ t) :=
      fun value offer mode => Kempt.decides (same 0 s.talk value s.link offer mode s.look s.rest) hp
    split
    · exact sy _ s.link s.offer s.mode _
    split
    · exact sy _ s.link s.offer s.mode _
    split
    · split
      · same k
      · exact sy _ _ s.offer s.mode _
    split
    · exact sy _ s.link _ s.mode _
    split
    · split
      · exact sy _ s.link s.offer _ _
      · exact dc _ s.offer _
    split
    · exact sy _ s.link _ s.mode _
    · exact dc _ s.offer _
  · exact k

/-- What a descriptor gets at the start says that it is the driver's. -/
theorem initial_given (c : Config) {i : Nat} (hi : i < c.receives + c.sends) :
    ∃ a b, initial c i = c.words a b 0 ∧ if i < c.receives then bit a 0 = true else bit b 31 = true := by
  unfold initial
  split
  · exact ⟨_, _, rfl, by split <;> decide⟩
  · exact ⟨_, _, rfl, by split <;> decide⟩

theorem Kempt.readies (z : c.Sizes) (k : Kempt c s t) (v : Nat) : Kempt c (ready c s v).1 (added (ready c s v).2.1 ++ t) := by
  unfold ready
  split
  · split
    · same k
    split
    · exact k
    · exact k.says _
  split
  · next hp =>
    have ph : s.phase ≠ running ∧ s.phase ≠ halting := by rw [hp]; decide
    split
    · next hs =>
      obtain ⟨x, y, hw, -⟩ := initial_okay c s.step
      have rest := k.rests ph.1 ph.2
      refine ⟨⟨rest.away.careful, k.careful⟩, fun _ _ => rest.acts (l := [.store _ _ _, .read status]) (by silent), fun _ i hi hr => ?_,
        fun h => absurd (hp.symm.trans h) (by decide), fun h => absurd (hp.symm.trans h) (by decide)⟩
      have hi : i < s.step + 1 := hi
      by_cases e : i = s.step
      · subst e
        obtain ⟨a, b, hw, hb⟩ := initial_given c hr
        show Given c (.store _ (initial c s.step) _ :: t) s.step
        rw [hw]; exact given_store hb
      · show Given c (.store _ (initial c s.step) _ :: t) i
        rw [hw]; exact (k.partly hp i (by omega) hr).store_other e
    · next hs =>
      exact k.phases (s' := { s with phase := pointing, step := 0 }) (l := [.read status]) ph (show pointing ≠ running by decide) (by light) (by silent)
        (fun h => absurd (show pointing = filling from h) (by decide)) fun _ i hi => k.partly hp i (by unfold Config.entries at hs; omega) hi
  split
  · next hp =>
    have ph : s.phase ≠ running ∧ s.phase ≠ halting := by rw [hp]; decide
    split
    · next hs =>
      have hq := z.queues.2
      have far : ∀ q, q < 8 → receiveRing q ≠ control ∧ transmitRing q ≠ control ∧ disable q ≠ control := by decide
      obtain ⟨f1, f2, f3⟩ := far s.step (by omega)
      refine k.phases ph (by exact ph.1) ?_ ?_ (by exact fun h => absurd (hp.symm.trans h) (by decide)) fun _ => k.all hp
      · simp only [List.forall_mem_cons]
        exact ⟨.inr ⟨s.step, by omega, .inl rfl⟩, .inr ⟨s.step, by omega, .inr (.inl rfl)⟩,
          .inr ⟨s.step, by omega, .inr (.inr (.inl rfl))⟩, trivial, List.forall_mem_nil _⟩
      · simp only [List.forall_mem_cons]
        exact ⟨f1, f2, f3, trivial, List.forall_mem_nil _⟩
    · refine k.phases ph (by exact ph.1) ?_ ?_ (by exact fun h => absurd (hp.symm.trans h) (by decide)) fun _ => k.all hp
      · unfold Config.lasts
        rw [List.forall_mem_append]
        refine ⟨?_, by light⟩
        split <;> light
      · unfold Config.lasts
        rw [List.forall_mem_append]
        refine ⟨?_, by silent⟩
        split <;> silent
  split
  · next hp =>
    dsimp only
    split
    · same k
    split
    · same k
    · dsimp only
      exact k.acts (by exact ⟨rfl, rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl⟩) (by light) fun _ => by silent
  · exact k

/-- **When the controller has stopped, it is nowhere.** -/
theorem Kempt.halteds (g : Good c s t time loans) (k : Kempt c s t) (v : Nat) :
    Kempt c (halted c s v).1 (added (halted c s v).2.1 ++ .read transmitStatus v :: t) := by
  unfold halted
  split
  · next h =>
    split
    · same (k.reads _ _)
    · next hb =>
      have st := g.stands h.1 h.2 hb
      have off : ∀ w, Register (.read transmitStatus v :: t) control w → bit w 2 = false ∧ bit w 3 = false := fun w hw => by
        rw [(g.stops h.1).told w (register_read.mp hw)]; decide
      have rest : Resting (.read transmitStatus v :: t) := by
        refine ⟨Hardware.away_next (fun p b => ?_) fun _ _ => st, off⟩
        obtain ⟨w, _, _, _, h1, h2, -⟩ := b
        have := off w h1
        split at h2 <;> simp_all
      have l : (∀ a ∈ Action.write configuration (c.setup 0) :: (if c.hasPins then [Action.write userPins c.pins] else []) ++ [.read status],
          Light a) ∧ ∀ a ∈ Action.write configuration (c.setup 0) :: (if c.hasPins then [Action.write userPins c.pins] else []) ++
            [.read status], Quiet a := by
        simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append]
        refine ⟨⟨light_other (by decide), ?_, trivial, List.forall_mem_nil _⟩, (by decide : configuration ≠ control), ?_,
          trivial, List.forall_mem_nil _⟩
        · split <;> light
        · split <;> silent
      exact ⟨(light_does (c := c) l.1).1 ⟨trivial, k.careful⟩, fun _ _ => rest.acts l.2, fun h => absurd (show still = filling from h) (by decide),
        fun h => absurd (show still = pointing from h) (by decide), fun h => absurd (show still = running from h) (by decide)⟩
  · exact k.reads _ _

/-! ## Requests -/

/-- An answer that asks for no more than the next descriptor, or tells the controller to look for frames. -/
structure Mild (s : State) (a : Answer) : Prop where
  /-- The requests stay. -/
  same : a.1.receive = s.receive ∧ a.1.receiving = s.receiving ∧ a.1.send = s.send ∧ a.1.sending = s.sending
  /-- So does the phase. -/
  phase : a.1.phase = s.phase ∧ a.1.step = s.step
  /-- No descriptor is written. -/
  light : ∀ x ∈ a.2.1, Light x

theorem mild_rests : Mild s (rests s) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  unfold rests
  rw [List.forall_mem_append]
  constructor <;> split <;> light

theorem mild_receive : Mild s (nextReceive c s) := by
  unfold nextReceive
  split
  · exact mild_rests
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, by light⟩

theorem mild_send : Mild s (nextSend c s) := by
  unfold nextSend
  split
  · exact mild_receive
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, by light⟩

theorem Kempt.milds (k : Kempt c s t) (hp : s.phase = running) {a : Answer} (m : Mild s a) : Kempt c a.1 (added a.2.1 ++ t) :=
  k.acts m.same m.phase m.light fun h => absurd hp h

theorem Kempt.interrupts (k : Kempt c s t) (v : Nat) : Kempt c (interrupted c s v).1 (added (interrupted c s v).2.1 ++ t) := by
  unfold interrupted
  split
  · next h =>
    have d := light_does (c := c) (t := t) (l := [.write enable 0x8f2, .write control goes]) (by light)
    exact ⟨d.1 k.careful, fun h => absurd rfl h, fun h => absurd (show running = filling from h) (by decide),
      fun h => absurd (show running = pointing from h) (by decide),
      fun _ i hi _ => d.2 i (k.all h.1 i hi)⟩
  split
  · next hp =>
    split
    · exact k.fails
    · refine k.milds hp ⟨mild_send.same, mild_send.phase, ?_⟩
      unfold Answer.after
      rw [List.forall_mem_append]
      exact ⟨by split <;> light, mild_send.light⟩
  · exact k

/-- The oldest request leaves a ring. -/
theorem waits_drop {first count size i : Nat} (hf : first < size) (h : Waits first count size i) (ne : i ≠ first) :
    Waits (round (first + 1) size) (count - 1) size i := by
  unfold Waits round at *; split <;> omega

theorem waits_more {first count size i : Nat} (h : Waits first count size i) : Waits first (count + 1) size i := by
  unfold Waits at *; omega

/-- A new one comes in at a place that was free. -/
theorem waits_new {first count size : Nat} (hf : first < size) (hc : count < size) :
    Waits first (count + 1) size (round (first + count) size) ∧ ¬ Waits first count size (round (first + count) size) ∧
      ∀ i, i ≠ round (first + count) size → Waits first (count + 1) size i → Waits first count size i := by
  unfold Waits round; split <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **A descriptor that the controller gave back.** -/
theorem Kempt.loadeds (g : Good c s t time loans) (k : Kempt c s t) (at_ : Nat) (ws : List Nat) (first : Nat) :
    Kempt c (loaded c s at_ ws first).1 (added (loaded c s at_ ws first).2.1 ++ .load at_ ws first :: t) := by
  have k' := k.loads at_ first ws
  have sm := g.small
  unfold loaded
  split
  · next a b =>
    split
    · exact k'
    next hr =>
    have hr : s.phase = running := by simpa using hr
    split
    · next h =>
      obtain ⟨-, h1, rfl⟩ := h
      dsimp only
      split
      · exact k'.milds hr mild_receive
      next hb =>
      have hb : bit b 31 = true := by simpa using hb
      split
      · exact k'.fails
      · have k2 : Kempt c { s.mark (s.slots (256 + s.send)).share 0 with send := round (s.send + 1) c.sends, sending := s.sending - 1 }
            (.load (c.place (c.receives + s.send)) [a, b] first :: t) := by
          refine ⟨k'.careful, fun h => absurd hr h, fun h => absurd (hr.symm.trans h) (by decide), fun h => absurd (hr.symm.trans h) (by decide),
            fun _ i hi hn => ?_⟩
          by_cases e : i = c.receives + s.send
          · subst e; exact given_load (by rw [ite_eq_right (by omega)]; exact hb)
          · refine k'.given hr i hi fun h => hn ?_
            rcases h with h | ⟨h, w⟩
            · exact .inl h
            · exact .inr ⟨h, waits_drop sm.2.1 w (by omega)⟩
        exact k2.milds hr ⟨mild_send.same, mild_send.phase, mild_send.light⟩
    split
    · next h =>
      obtain ⟨-, h1, rfl⟩ := h
      dsimp only
      split
      · exact k'.milds hr mild_rests
      next hb =>
      have hb : bit a 0 = true := by simpa using hb
      have k2 : Kempt c { s.mark (s.slots s.receive).share 0 with receive := round (s.receive + 1) c.receives, receiving := s.receiving - 1 }
          (.load (c.place s.receive) [a, b] first :: t) := by
        refine ⟨k'.careful, fun h => absurd hr h, fun h => absurd (hr.symm.trans h) (by decide), fun h => absurd (hr.symm.trans h) (by decide),
          fun _ i hi hn => ?_⟩
        by_cases e : i = s.receive
        · subst e; exact given_load (by rw [ite_eq_left sm.1.1]; exact hb)
        · refine k'.given hr i hi fun h => hn ?_
          rcases h with ⟨h, w⟩ | h
          · exact .inl ⟨h, waits_drop sm.1.1 w e⟩
          · exact .inr h
      refine k2.milds hr ⟨mild_receive.same, mild_receive.phase, ?_⟩
      exact List.forall_mem_cons.mpr ⟨trivial, mild_receive.light⟩
    · exact k'
  · exact k'

/-- **A request is written into a descriptor that is the driver's.** -/
theorem Kempt.submits (z : c.Sizes) (g : Good c s t time loans) (k : Kempt c s t) (q : Job) :
    Kempt c (submit c s q).1 (added (submit c s q).2.1 ++ t) := by
  have sm := g.small
  -- One store, and then the controller hears of it.
  have put : ∀ {s' : State} {i a b h l v : Nat} {x : Span}, s.phase = running → s'.phase = running → i < c.receives + c.sends → ¬ Busy c s i →
      (∀ j, j ≠ i → Busy c s j → Busy c s' j) → Busy c s' i →
      Kempt c s' (added [.clean x, .store (c.place i) (c.words a b h) l, .write control v] ++ t) := by
    intro s' i a b h l v x hr hr' hi hn other new
    refine ⟨⟨known_other (by decide), (k.given hr i hi hn).careful z g.kept hi, k.careful⟩, fun h => absurd hr' h,
      fun h => absurd (hr'.symm.trans h) (by decide), fun h => absurd (hr'.symm.trans h) (by decide), fun _ j hj hb => ?_⟩
    have ne : j ≠ i := fun e => hb (e ▸ new)
    exact Given.more (e := .write control v) ((k.given hr j hj fun h => hb (other j ne h)).store_other ne) nofun
  unfold submit
  dsimp only
  split
  · exact k
  next hr =>
  have hr : s.phase = running := by omega
  split
  · split
    · next h =>
      have hc := h.2.2.2.2.2
      obtain ⟨w0, w1, w2⟩ := waits_new sm.1.1 hc
      have lt := round_lt sm.1.1 (Nat.le_of_lt hc)
      refine put hr hr (by omega) ?_ ?_ ?_
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact w1 h
        · omega
      · rintro j ne (⟨h, w⟩ | h)
        · exact .inl ⟨h, waits_more w⟩
        · exact .inr h
      · exact .inl ⟨lt, w0⟩
    · exact k
  · split
    · next h =>
      have hc := h.2.2.2.2.2.2
      obtain ⟨w0, w1, w2⟩ := waits_new sm.2.1 hc
      have lt := round_lt sm.2.1 (Nat.le_of_lt hc)
      refine put hr hr (by omega) ?_ ?_ ?_
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · omega
        · rw [Nat.add_sub_cancel_left] at h; exact w1 h
      · rintro j ne (h | ⟨h, w⟩)
        · exact .inl h
        · exact .inr ⟨h, waits_more w⟩
      · refine .inr ⟨Nat.le_add_right _ _, ?_⟩
        rw [Nat.add_sub_cancel_left]
        exact w0
    · exact k

/-! ## All together -/

theorem Kempt.hears (z : c.Sizes) (g : Good c s t time loans) (k : Kempt c s t) (r v : Nat) :
    Kempt c (heard c s r v).1 (added (heard c s r v).2.1 ++ .read r v :: t) := by
  have k' := k.reads r v
  unfold heard
  split
  · exact k'.readies z v
  split
  · exact k'.interrupts v
  split
  · exact k'.tolds v
  split
  · split
    · next hp =>
      split
      · exact .halts k'.careful hp
      · same k'
    · exact k'
  split
  · next h => subst h; exact Kempt.halteds g k v
  · exact k'

theorem Kempt.ticks (k : Kempt c s t) (now : Nat) : Kempt c (tick c s now).1 (added (tick c s now).2.1 ++ t) := by
  have k' : Kempt c { s with now := max now s.now } t := k.asks (by exact ⟨rfl, rfl, rfl, rfl⟩) (by exact ⟨rfl, rfl⟩)
  unfold tick
  dsimp only
  split
  · exact k'.fails
  split
  · split
    · exact k'.fails
    · same k
  · same k

/-- The driver begins in order. -/
theorem begins_kempt (c : Config) (registers : Nat → Nat) : Kempt c (start c) (capabilities.map fun r => .read r (registers r)) := by
  have r : Resting [] := by
    refine ⟨fun p f => ?_, fun v h => by rw [h rfl]; decide⟩
    generalize ht : ([] : Trace) = t at f
    induction f with
    | begins b => subst ht; obtain ⟨v, _, _, _, h1, h2, -⟩ := b; rw [h1 rfl] at h2; split at h2 <;> cases h2
    | moves _ _ ih => exact ih ht
    | stays => cases ht
  have k : Kempt c (start c) [] := ⟨trivial, fun _ _ => r, nofun, nofun, nofun⟩
  have all : ∀ l : List Nat, Kempt c (start c) (l.map fun r => .read r (registers r)) := fun l => by
    induction l with
    | nil => exact k
    | cons r l ih => exact ih.reads _ _
  exact all _

end OdoDrive.Gem
