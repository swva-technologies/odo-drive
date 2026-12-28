-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Theorems.Good

/-!
# The GEM driver's steps keep its facts: stopping, the link and starting
-/

namespace OdoDrive.Gem

variable {c : Config} {s s' : State} {t t' : Trace} {time n : Nat} {loans : Loans Job}

/-- A register that leads to no address may hold anything. -/
theorem aim_other (z : c.Sizes) {r v : Nat} (h : r ∈ [control, configuration, status, userPins, transmitStatus, receiveStatus,
    interrupts, enable, management] ∨ ∃ q, q < 8 ∧ r = disable q) : Aim c r v := by
  have hq := z.queues.2
  have far : r ≠ dma ∧ r ≠ receiveHigh ∧ r ≠ transmitHigh ∧ ∀ q, q < 8 → r ≠ receiveRing q ∧ r ≠ transmitRing q := by
    rcases h with h | ⟨q, hq, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h <;> subst h <;> decide
    · revert q; decide
  exact ⟨fun e => absurd e far.1, fun q hq' e => absurd e (far.2.2.2 q (by omega)).1, fun q hq' e => absurd e (far.2.2.2 q (by omega)).2,
    fun _ e => e.elim (fun e => absurd e far.2.1) (fun e => absurd e far.2.2.1)⟩

/-- Such a write is fine. -/
theorem fine_other (z : c.Sizes) {P : Nat → Prop} {r v : Nat} (h : r ∈ [configuration, status, userPins, transmitStatus, receiveStatus,
    interrupts, enable, management] ∨ ∃ q, q < 8 ∧ r = disable q) : Fine c t P (.write r v) := by
  refine ⟨aim_other z (h.imp (fun h => .tail _ h) id), fun e => ?_⟩
  exfalso; subst e
  rcases h with h | ⟨q, hq, h⟩
  · exact absurd h (by decide)
  · exact absurd h (by revert q; decide)

/-- Letting the controller run is, if it has all it needs. -/
theorem fine_goes (z : c.Sizes) {P : Nat → Prop} {v : Nat} (h : Set c t) : Fine c t P (.write control v) :=
  ⟨aim_other z (.inl (.head _)), fun _ _ => h⟩

theorem fine_stops (z : c.Sizes) {P : Nat → Prop} : Fine c t P (.write control talks) :=
  ⟨aim_other z (.inl (.head _)), fun _ e => absurd e (by decide)⟩

/-- No descriptor is named. -/
abbrev Nowhere (_ : Nat) : Prop := False

/-- Only what no fact is about has changed. -/
theorem Good.calm (g : Good c s t time loans) (e : Same s s') (hn : s'.now = s.now)
    (hs : s'.phase = s.phase ∧ s'.step = s.step) : Good c s' t time loans :=
  g.stays (P := Nowhere) .rfl (fun _ _ => id) e (hn.trans g.now) (Nat.le_refl _) hs fun _ => id

theorem Good.clock (g : Good c s t time loans) (now : Nat) : Good c { s with now := max now s.now } t (max now time) loans :=
  g.stays (s' := { s with now := max now s.now }) (P := Nowhere) .rfl (fun _ _ => id) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp only [g.now]) (Nat.le_max_right _ _) ⟨rfl, rfl⟩ fun _ => id

/-- No news, and nothing told to the controller. -/
theorem goes_same (l : List Action) (h : added l = []) (g : Good c s' t time loans) : Goes c t time n loans (s', l, []) :=
  ⟨n, loans, .nil, id, by simp only [h]; exact g⟩

theorem Good.quiets (g : Good c s t time loans) : Goes c t time n loans (quiet s) := goes_same [] rfl g

/-- Fine actions in the same phase, which is not the one in which the controller is to stop. -/
theorem Good.acts (g : Good c s t time loans) (e : Same s s') (hn : s'.now = s.now) (hs : s'.phase = s.phase ∧ s'.step = s.step)
    (hp : s.phase ≠ halting) {l : List Action} (h : ∀ a ∈ l, Fine c t Nowhere a) : Good c s' (added l ++ t) time loans :=
  g.stays (keeps_actions h) (fun _ _ => id) e (hn.trans g.now) (Nat.le_refl _) hs fun x => absurd x hp

theorem goes_acts {l : List Action} (g : Good c s' (added l ++ t) time loans) : Goes c t time n loans (s', l, []) :=
  ⟨n, loans, .nil, id, g⟩

/-! ## Stopping -/

/-- **Everything ends, and the controller has to stop.** -/
theorem Good.fails (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase ≠ halting) : Goes c t time n loans (fail c s) := by
  have hf : decide (s.phase = halting) = false := by simpa using hp
  have over := says_over (d := driver) (c := c) (t := t) (time := time) (n := n) (fun k => (s.slots k).ticket) (keys c s s.receiving s.sending) loans
    (g.nodup z) fun k hk => by
      obtain ⟨y, h1, h2, h3⟩ := g.open_ k ((g.mem_keys z k).mp hk)
      exact ⟨y, h1, h2.trans hf, h3.ticket⟩
  refine ⟨n, Loans.ended (keys c s s.receiving s.sending) loans, ?_, id, ?_⟩
  · show Says c t time n loans ((tickets c s s.receiving s.sending).map _) _ _
    rw [tickets_keys, List.map_map]; exact over
  · have k : Keeps c Nowhere t (added [.write control talks, .write (disable 0) 0xffff_ffff, .read control] ++ t) := by
      refine keeps_actions ?_
      simp only [List.forall_mem_cons]
      exact ⟨fine_stops z, fine_other z (.inr ⟨0, by decide, rfl⟩), trivial, nofun⟩
    have e : Same s (fail c s).1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact {
      now := g.now, kept := k.kept g.kept, told := k.told g.told, small := g.small, young := g.young
      idle := fun h => absurd rfl h
      stops := fun _ => ⟨fun v hv => by
        have hv : Register (.write (disable 0) 0xffff_ffff :: .write control talks :: t) control v := hv
        rw [register_write, ite_eq_right (by decide), register_write, ite_eq_left rfl] at hv; exact hv, nofun⟩
      partly := nofun, pointed := nofun, runs := nofun
      open_ := fun key h => by
        have h := (e.open_ key).mp h
        obtain ⟨y, h1, h2, h3⟩ := g.open_ key h
        refine ⟨{ y with over := true }, ?_, rfl, ?_⟩
        · simp only [Loans.ended, (g.mem_keys z key).mpr h, ite_true, h1, Option.map_some]
        · have h4 := h3.keeps e k id
          exact ⟨h4.ticket, h4.before, h4.share, h4.young, h4.asked⟩
      shut := fun key h => by
        have h : ¬ Open c s key := fun x => h ((e.open_ key).mpr x)
        simp only [Loans.ended, mt (g.mem_keys z key).mp h, ite_false]; exact g.shut key h
      differ := g.differ
      dues := g.dues }

/-- A controller that was told to stop holds that. -/
theorem register_told {t : Trace} (h : ∀ v, Register t control v → v = talks) : Register t control talks := by
  induction t with
  | nil => exact absurd (h 0 fun _ => rfl) (by decide)
  | cons e t ih =>
    cases e with
    | write r x =>
      rw [register_write] at *
      split
      · next e => exact (h x (register_write.mpr (by rw [ite_eq_left e]))).symm
      · next e => exact ih fun v hv => h v (register_write.mpr (by rw [ite_eq_right e]; exact hv))
    | store => exact register_store.mpr (ih fun v hv => h v (register_store.mpr hv))
    | read => exact register_read.mpr (ih fun v hv => h v (register_read.mpr hv))
    | load => exact register_load.mpr (ih fun v hv => h v (register_load.mpr hv))
    | board => exact register_board.mpr (ih fun v hv => h v (register_board.mpr hv))

/-- It shows that it stands still. -/
theorem Good.stands (g : Good c s t time loans) (hp : s.phase = halting) (h1 : s.step = 1) {v : Nat} (hv : ¬ bit v 3) :
    Stands (.read transmitStatus v) t :=
  ⟨v, talks, rfl, hv, register_told (g.stops hp).told, by decide, by decide, (g.stops hp).knows h1⟩

/-- **When the controller has stopped, the buffers come back.** -/
theorem Good.halts (z : c.Sizes) (g : Good c s t time loans) (v : Nat) :
    Goes c (.read transmitStatus v :: t) time n loans (halted c s v) := by
  have g' := g.reads transmitStatus v
  unfold halted
  split
  · next h =>
    obtain ⟨hp, h1⟩ := h
    split
    · exact (g'.calm (s' := { s with rest := later s.now 1000 }) (by constructor <;> rfl) (by rfl) (by constructor <;> rfl)).quiets
    · next hb =>
      have back := says_back (d := driver) (c := c) (t := .read transmitStatus v :: t) (time := time) (n := n) (fun k => (s.slots k).ticket)
        (keys c s s.receiving s.sending) loans (g.nodup z) fun k hk => by
          obtain ⟨y, h1', h2, h3⟩ := g.open_ k ((g.mem_keys z k).mp hk)
          refine ⟨y, h1', by rw [h2]; simpa using hp, h3.ticket, free_now h3.before fun b _ => .inr (g.stands hp h1 hb)⟩
      refine ⟨n, Loans.cleared (keys c s s.receiving s.sending) loans, ?_, id, ?_⟩
      · show Says c _ time n loans ((tickets c s s.receiving s.sending).map _) _ _
        rw [tickets_keys, List.map_map]; exact back
      · have fine : ∀ a ∈ Action.write configuration (c.setup 0) :: (if c.hasPins then [Action.write userPins c.pins] else []) ++ [.read status],
            Fine c (.read transmitStatus v :: t) Nowhere a := by
          simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append]
          refine ⟨fine_other z (.inl (by decide)), ?_, trivial, nofun⟩
          split
          · simp only [List.forall_mem_cons]; exact ⟨fine_other z (.inl (by decide)), nofun⟩
          · exact nofun
        have k := keeps_actions fine
        have sm := g.small
        have shut : ∀ key, ¬ Open c { s with receiving := 0, sending := 0 } key := open_empty ⟨rfl, rfl⟩ sm.1.1 sm.2.1
        exact {
          now := g.now, kept := k.kept g'.kept, told := k.told g'.told
          small := ⟨⟨sm.1.1, Nat.zero_le _⟩, sm.2.1, Nat.zero_le _⟩, young := Nat.le_refl _
          idle := fun _ _ => ⟨rfl, rfl⟩, stops := nofun, partly := nofun, pointed := nofun, runs := nofun
          open_ := fun key h => absurd h (shut key)
          shut := fun key _ => by
            by_cases hk : Open c s key
            · simp only [Loans.cleared, (g.mem_keys z key).mpr hk, ite_true]
            · simp only [Loans.cleared, mt (g.mem_keys z key).mp hk, ite_false]; exact g.shut key hk
          differ := fun k _ h => absurd h (shut k)
          dues := fun _ j _ h => absurd h (Nat.not_lt_zero j) }
  · exact g'.quiets

/-! ## The link chip -/

theorem Good.says (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = still) (talk : Nat) : Goes c t time n loans (say c s talk) := by
  unfold say
  refine goes_acts (g.acts (by constructor <;> rfl) (by rfl) (by constructor <;> rfl) (by rw [hp]; decide) ?_)
  simp only [List.forall_mem_cons]
  exact ⟨fine_other z (.inl (by decide)), nofun⟩

theorem Good.downs (g : Good c s t time loans) : Goes c t time n loans (down s) := by
  unfold down
  generalize later s.now 100000 = rest
  exact (g.calm (by constructor <;> rfl) (by rfl) (by constructor <;> rfl)).quiets

/-- No request is open, so it does not matter where the rings begin. -/
theorem Good.restarts (g : Good c s t time loans) (z : c.Sizes) (hp : s.phase = still) :
    Good c { s with receive := 0, send := 0 } t time loans := by
  obtain ⟨r0, s0⟩ := g.idle (by rw [hp]; decide) (by rw [hp]; decide)
  have cs := z.counts
  have o1 := open_empty (c := c) (s' := s) ⟨r0, s0⟩ g.small.1.1 g.small.2.1
  have o2 := open_empty (c := c) (s' := { s with receive := 0, send := 0 }) ⟨r0, s0⟩ (show 0 < _ by omega) (show 0 < _ by omega)
  exact {
    now := g.now, kept := g.kept, told := g.told
    small := ⟨⟨by show 0 < _; omega, g.small.1.2⟩, by show 0 < _; omega, g.small.2.2⟩
    young := g.young, idle := g.idle, stops := fun h => ⟨(g.stops h).told, (g.stops h).knows⟩
    partly := g.partly, pointed := g.pointed, runs := g.runs
    open_ := fun key h => absurd h (o2 key)
    shut := fun key _ => g.shut key (o1 key)
    differ := fun k _ h => absurd h (o2 k)
    dues := fun i j _ h => by have h : j < s.sending := h; omega }

/-- A new phase of the start, in which nothing is open. -/
theorem Good.phases (g : Good c s t time loans) (hp : s.phase ≠ halting ∧ s.phase ≠ running) (hp' : s'.phase ≠ halting)
    (e : Same s s') (hn : s'.now = s.now) {l : List Action} (h : ∀ a ∈ l, Fine c t Nowhere a)
    (partly : s'.phase = filling → s'.step ≤ c.entries ∧ FilledTo c (added l ++ t) s'.step)
    (pointed : s'.phase = pointing → (s'.step ≤ c.queues + 1 ∧ Filled c (added l ++ t)) ∧
      (s'.step ≤ c.queues → ∀ q, q < s'.step → Aims c (added l ++ t) (receiveRing q) ∧ Aims c (added l ++ t) (transmitRing q)) ∧
        (s'.step = c.queues + 1 → Aimed c (added l ++ t)))
    (runs : s'.phase = running → Set c (added l ++ t)) : Goes c t time n loans (s', l, []) :=
  goes_acts (g.moves (keeps_actions h) (fun _ _ => id) e (hn.trans g.now) (Nat.le_refl _)
    ⟨fun x => absurd x hp', fun x => absurd x hp.1⟩ (fun _ _ => g.idle hp.1 hp.2) (fun x => absurd x hp') partly pointed runs)

theorem Good.decides (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = still) : Goes c t time n loans (decided c s) := by
  unfold decided
  split
  · exact g.downs
  · refine (g.restarts z hp).phases (s' := { s with phase := filling, step := 0, talk := 16, receive := 0, send := 0 })
      ⟨fun x => absurd (hp.symm.trans x) (by decide), fun x => absurd (hp.symm.trans x) (by decide)⟩ (show filling ≠ halting by decide) (by constructor <;> rfl) (by rfl) ?_
      (fun _ => ⟨Nat.zero_le _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩) (fun x => absurd (show filling = pointing from x) (by decide))
      (fun x => absurd (show filling = running from x) (by decide))
    simp only [List.forall_mem_cons]
    exact ⟨fine_other z (.inl (by decide)), trivial, nofun⟩

/-- What the link chip's answer does, without local names. -/
theorem told_eq (c : Config) (s : State) (v : Nat) : Gem.told c s v =
    if s.asked ≠ 1 then quiet s
    else if s.phase = running then
      if Down (v % 2 ^ 16) then fail c { s with asked := 0 }
      else quiet { s with asked := 0, look := later s.now 1000000 }.settled
    else if s.phase = still then
      if s.talk < 16 then say c { s with asked := 0, value := v % 2 ^ 16 } (if s.talk % 4 < 2 then s.talk + 1 else 4 * (s.talk / 4 + 1))
      else if s.talk = 16 then say c { s with asked := 0, value := v % 2 ^ 16 } 17
      else if s.talk = 17 then
        if Down (v % 2 ^ 16) ∨ ¬ bit (v % 2 ^ 16) 5 then down { s with asked := 0, value := v % 2 ^ 16 }
        else say c { s with asked := 0, value := v % 2 ^ 16, link := v % 2 ^ 16 } 18
      else if s.talk = 18 then say c { s with asked := 0, value := v % 2 ^ 16, offer := v % 2 ^ 16 } 19
      else if s.talk = 19 then
        if bit s.link 8 then say c { s with asked := 0, value := v % 2 ^ 16, mode := common s.offer (v % 2 ^ 16) } 20
        else decided c { s with asked := 0, value := v % 2 ^ 16, mode := common s.offer (v % 2 ^ 16) }
      else if s.talk = 20 then say c { s with asked := 0, value := v % 2 ^ 16, offer := v % 2 ^ 16 } 21
      else decided c { s with asked := 0, value := v % 2 ^ 16, mode := if bit s.offer 9 ∧ bit (v % 2 ^ 16) 11 then 5 else s.mode }
    else quiet s := rfl

theorem Good.tolds (z : c.Sizes) (g : Good c s t time loans) (v : Nat) : Goes c t time n loans (Gem.told c s v) := by
  have calm : ∀ {s' : State}, Same s s' → s'.now = s.now → s'.phase = s.phase ∧ s'.step = s.step → Good c s' t time loans := g.calm
  have same : ∀ asked talk value link offer mode look rest, Same s { s with asked, talk, value, link, offer, mode, look, rest } :=
    fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [told_eq]
  generalize v % 2 ^ 16 = v
  split
  · exact g.quiets
  split
  · next hr =>
    split
    · exact (calm (same 0 s.talk s.value s.link s.offer s.mode s.look s.rest) rfl ⟨rfl, rfl⟩).fails z (by simp only [hr]; decide)
    · exact (calm (by constructor <;> rfl) (by rfl) (by constructor <;> rfl)).quiets
  split
  · next hp =>
    have sy : ∀ value link offer mode talk, Goes c t time n loans (say c { s with asked := 0, value, link, offer, mode } talk) :=
      fun value link offer mode talk =>
        (calm (same 0 s.talk value link offer mode s.look s.rest) rfl ⟨rfl, rfl⟩).says z hp talk
    have dc : ∀ value offer mode, Goes c t time n loans (decided c { s with asked := 0, value, offer, mode }) :=
      fun value offer mode => (calm (same 0 s.talk value s.link offer mode s.look s.rest) rfl ⟨rfl, rfl⟩).decides z hp
    split
    · exact sy _ s.link s.offer s.mode _
    split
    · exact sy _ s.link s.offer s.mode _
    split
    · split
      · exact (calm (same 0 s.talk _ s.link s.offer s.mode s.look s.rest) rfl ⟨rfl, rfl⟩).downs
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
  · exact g.quiets

/-! ## The start -/

/-- What a descriptor gets at the start is what it may hold. -/
theorem initial_okay (c : Config) (i : Nat) : ∃ a b, initial c i = c.words a b 0 ∧ Okay c i a b 0 := by
  unfold initial Okay
  split
  · refine ⟨_, _, rfl, fun e => ?_, fun h => absurd ?_ h⟩
    · rw [ite_eq_left e]; decide
    · split <;> decide
  split
  · refine ⟨_, _, rfl, fun e => ?_, fun h => absurd ?_ h⟩
    · rw [ite_eq_left e]; decide
    · split <;> decide
  split
  · exact ⟨_, _, rfl, by decide, by decide⟩
  · exact ⟨_, _, rfl, by decide, by decide⟩

theorem ring_aim (z : c.Sizes) {q : Nat} (hq : q < c.queues) :
    Aim c (receiveRing q) (low (c.ring true q)) ∧ Aim c (transmitRing q) (low (c.ring false q)) := by
  have := z.queues.2
  have rr : ∀ {q q' : Nat}, q < 8 → q' < 8 → receiveRing q = receiveRing q' → q = q' := by
    intro q q' _ _ e; unfold receiveRing at e; split at e <;> split at e <;> omega
  have tt : ∀ {q q' : Nat}, q < 8 → q' < 8 → transmitRing q = transmitRing q' → q = q' := by
    intro q q' _ _ e; unfold transmitRing at e; split at e <;> split at e <;> omega
  have rt : ∀ {q q' : Nat}, q < 8 → q' < 8 → receiveRing q ≠ transmitRing q' := by
    intro q q' _ _ e; unfold transmitRing receiveRing at e; split at e <;> split at e <;> omega
  have far : ∀ {q : Nat}, q < 8 → (receiveRing q ≠ dma ∧ receiveRing q ≠ receiveHigh ∧ receiveRing q ≠ transmitHigh) ∧
      transmitRing q ≠ dma ∧ transmitRing q ≠ receiveHigh ∧ transmitRing q ≠ transmitHigh := by
    intro q; revert q; decide
  obtain ⟨⟨f1, f2, f3⟩, f4, f5, f6⟩ := far (q := q) (by omega)
  constructor
  · refine ⟨fun e => absurd e f1, fun q' h e => ?_, fun q' h e => absurd e (rt (by omega) (by omega)), fun _ e => ?_⟩
    · rw [rr (by omega) (by omega) e]
    · exact e.elim (fun e => absurd e f2) (fun e => absurd e f3)
  · refine ⟨fun e => absurd e f4, fun q' h e => absurd e.symm (rt (by omega) (by omega)), fun q' h e => ?_, fun _ e => ?_⟩
    · rw [tt (by omega) (by omega) e]
    · exact e.elim (fun e => absurd e f5) (fun e => absurd e f6)

theorem dma_aim (z : c.Sizes) : Aim c dma c.transfers := by
  have := z.queues.2
  have far : ∀ q, q < 8 → dma ≠ receiveRing q ∧ dma ≠ transmitRing q := by decide
  exact ⟨fun _ => rfl, fun q h e => absurd e (far q (by omega)).1, fun q h e => absurd e (far q (by omega)).2,
    fun _ e => absurd e (by decide)⟩

theorem high_aim (z : c.Sizes) {r : Nat} (h : r = receiveHigh ∨ r = transmitHigh) : Aim c r (high c.memory.grant.rings.start) := by
  have := z.queues.2
  have far : ∀ q, q < 8 → (receiveHigh ≠ receiveRing q ∧ receiveHigh ≠ transmitRing q) ∧
    transmitHigh ≠ receiveRing q ∧ transmitHigh ≠ transmitRing q := by decide
  rcases h with rfl | rfl
  · exact ⟨fun e => absurd e (by decide), fun q h e => absurd e (far q (by omega)).1.1, fun q h e => absurd e (far q (by omega)).1.2,
      fun _ _ => rfl⟩
  · exact ⟨fun e => absurd e (by decide), fun q h e => absurd e (far q (by omega)).2.1, fun q h e => absurd e (far q (by omega)).2.2,
      fun _ _ => rfl⟩

/-- **After the last registers every register holds what it may.** -/
theorem lasts_aimed (z : c.Sizes) (h : ∀ q, q < c.queues → Aims c t (receiveRing q) ∧ Aims c t (transmitRing q)) :
    Aimed c (added c.lasts ++ t) := by
  -- A register that no one names may hold anything.
  have any : ∀ r, r = dma ∨ (∃ q, q < c.queues ∧ (r = receiveRing q ∨ r = transmitRing q)) ∨
      c.wide = true ∧ (r = receiveHigh ∨ r = transmitHigh) ∨ ∀ v, Aim c r v := by
    intro r
    by_cases h1 : r = dma
    · exact .inl h1
    by_cases h2 : ∃ q, q < c.queues ∧ (r = receiveRing q ∨ r = transmitRing q)
    · exact .inr (.inl h2)
    by_cases h3 : c.wide = true ∧ (r = receiveHigh ∨ r = transmitHigh)
    · exact .inr (.inr (.inl h3))
    · exact .inr (.inr (.inr fun v => ⟨fun e => absurd e h1, fun q hq e => absurd ⟨q, hq, .inl e⟩ h2,
        fun q hq e => absurd ⟨q, hq, .inr e⟩ h2, fun w e => absurd ⟨w, e⟩ h3⟩))
  have o1 := aim_other z (c := c) (v := 0xffff_ffff) (r := transmitStatus) (.inl (by decide))
  have o2 := aim_other z (c := c) (v := 0xffff_ffff) (r := receiveStatus) (.inl (by decide))
  have o3 := aim_other z (c := c) (v := 0xffff_ffff) (r := interrupts) (.inl (by decide))
  intro r
  have go : ∀ t : Trace, (r = dma ∨ Aims c t r) →
      Aims c (.write interrupts 0xffff_ffff :: .write receiveStatus 0xffff_ffff :: .write transmitStatus 0xffff_ffff :: .write dma c.transfers :: t) r :=
    fun t h => aims_write o3 (.inr (aims_write o2 (.inr (aims_write o1 (.inr (aims_write (dma_aim z) (h.imp Eq.symm id)))))))
  unfold Config.lasts
  split
  · next w =>
    refine go (.write transmitHigh (high c.memory.grant.rings.start) :: .write receiveHigh (high c.memory.grant.rings.start) :: t) ?_
    have a1 := high_aim z (c := c) (.inl rfl)
    have a2 := high_aim z (c := c) (.inr rfl)
    rcases any r with e | ⟨q, hq, e⟩ | ⟨-, e⟩ | e
    · exact .inl e
    · refine .inr (aims_write a2 (.inr (aims_write a1 (.inr ?_))))
      rcases e with rfl | rfl
      · exact (h q hq).1
      · exact (h q hq).2
    · rcases e with rfl | rfl
      · exact .inr (aims_write a2 (.inr (aims_write a1 (.inl rfl))))
      · exact .inr (aims_write a2 (.inl rfl))
    · exact .inr fun v _ => e v
  · next w =>
    refine go t ?_
    rcases any r with e | ⟨q, hq, e⟩ | ⟨w', -⟩ | e
    · exact .inl e
    · rcases e with rfl | rfl
      · exact .inr (h q hq).1
      · exact .inr (h q hq).2
    · exact absurd w' w
    · exact .inr fun v _ => e v

theorem Good.readies (z : c.Sizes) (g : Good c s t time loans) (v : Nat) : Goes c t time n loans (ready c s v) := by
  have calm : ∀ {s' : State}, Same s s' → s'.now = s.now → s'.phase = s.phase ∧ s'.step = s.step → Good c s' t time loans := g.calm
  unfold ready
  split
  · next hp =>
    split
    · exact (calm (by constructor <;> rfl) (by rfl) (by constructor <;> rfl)).quiets
    split
    · exact goes_same _ rfl g
    · exact g.says z hp _
  split
  · next hp =>
    obtain ⟨h1, h2⟩ := g.partly hp
    have ph : s.phase ≠ halting ∧ s.phase ≠ running := by rw [hp]; decide
    split
    · next hs =>
      -- One descriptor more.
      obtain ⟨a, b, hw, ok⟩ := initial_okay c s.step
      have k : Keeps c (fun _ => True) t (added [.store (c.place s.step) (initial c s.step)
          (if s.step < c.receives ∨ s.step = c.receives + c.sends then 0 else 1), .read status] ++ t) := by
        refine keeps_actions ?_
        simp only [List.forall_mem_cons]
        exact ⟨⟨s.step, a, b, 0, hs, rfl, hw, rfl, by split <;> exact ok, trivial⟩, trivial, nofun⟩
      have idle := g.idle ph.1 ph.2
      have shut : ∀ key, ¬ Open c s key := open_empty idle g.small.1.1 g.small.2.1
      refine goes_acts (g.moves (s' := { s with step := s.step + 1 }) k (fun key h => absurd h (shut key))
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ g.now (Nat.le_refl _)
        .rfl (fun _ _ => idle) (fun x => absurd x ph.1) (fun _ => ⟨Nat.succ_le_of_lt hs, fun i hi => ?_⟩) (fun x => ?_) (fun x => absurd x ph.2))
      · have hi : i < s.step + 1 := hi
        by_cases e : i = s.step
        · subst e
          show Cell c (.store _ (initial c s.step) _ :: t) s.step
          rw [hw]; exact cell_same (by split <;> exact ok)
        · exact k.filled _ h2 i (by omega)
      · exfalso; have x : s.phase = pointing := x; rw [hp] at x; exact absurd x (by decide)
    · next hs =>
      refine g.phases (s' := { s with phase := pointing, step := 0 }) ph (show pointing ≠ halting by decide) (by constructor <;> rfl) (by rfl) (l := [.read status]) ?_
        (fun x => absurd (show pointing = filling from x) (by decide))
        (fun _ => ⟨⟨Nat.zero_le _, fun i hi => h2 i (by omega)⟩, fun _ q hq => absurd hq (Nat.not_lt_zero q),
          fun x => absurd (show 0 = c.queues + 1 from x) (by omega)⟩)
        (fun x => absurd (show pointing = running from x) (by decide))
      simp only [List.forall_mem_cons]; exact ⟨trivial, nofun⟩
  split
  · next hp =>
    obtain ⟨h1, h2, h3⟩ := g.pointed hp
    have ph : s.phase ≠ halting ∧ s.phase ≠ running := by rw [hp]; decide
    have np : ∀ {x : Nat}, s.phase = x → x ≠ pointing → False := fun e h => h (e.symm.trans hp)
    split
    · next hs =>
      obtain ⟨a1, a2⟩ := ring_aim z hs
      have hq := z.queues.2
      have fine : ∀ a ∈ [Action.write (receiveRing s.step) (low (c.ring true s.step)), .write (transmitRing s.step) (low (c.ring false s.step)),
          .write (disable s.step) 0xffff_ffff, .read status], Fine c t Nowhere a := by
        have rc : ∀ q, q < 8 → receiveRing q ≠ control ∧ transmitRing q ≠ control := by decide
        simp only [List.forall_mem_cons]
        exact ⟨⟨a1, fun e => absurd e (rc _ (by omega)).1⟩, ⟨a2, fun e => absurd e (rc _ (by omega)).2⟩,
          fine_other z (.inr ⟨s.step, by omega, rfl⟩), trivial, nofun⟩
      have k := keeps_actions fine
      refine g.phases (s' := { s with step := s.step + 1 }) ph ph.1 (by constructor <;> rfl) (by rfl) fine (fun x => (np x (by decide)).elim)
        (fun _ => ⟨⟨by show s.step + 1 ≤ _; omega, k.filled _ h1.2⟩, fun _ q hq' => ?_, fun x => ?_⟩) (fun x => (np x (by decide)).elim)
      · have hq' : q < s.step + 1 := hq'
        have a3 := aim_other z (c := c) (v := 0xffff_ffff) (.inr ⟨s.step, by omega, rfl⟩)
        by_cases e : q = s.step
        · subst e
          exact ⟨aims_write a3 (.inr (aims_write a2 (.inr (aims_write a1 (.inl rfl))))), aims_write a3 (.inr (aims_write a2 (.inl rfl)))⟩
        · obtain ⟨b1, b2⟩ := h2 (by omega) q (by omega)
          exact ⟨k.aims _ b1, k.aims _ b2⟩
      · exfalso; have x : s.step + 1 = c.queues + 1 := x; omega
    · next hs =>
      have fine : ∀ a ∈ c.lasts, Fine c t Nowhere a := by
        unfold Config.lasts
        simp only [List.forall_mem_append, List.forall_mem_cons]
        refine ⟨?_, ⟨dma_aim z, fun e => absurd e (by decide)⟩, fine_other z (.inl (by decide)), fine_other z (.inl (by decide)),
          fine_other z (.inl (by decide)), trivial, nofun⟩
        split
        · simp only [List.forall_mem_cons]
          exact ⟨⟨high_aim z (.inl rfl), fun e => absurd e (by decide)⟩, ⟨high_aim z (.inr rfl), fun e => absurd e (by decide)⟩, nofun⟩
        · exact nofun
      have k := keeps_actions fine
      refine g.phases (s' := { s with step := c.queues + 1 }) ph ph.1 (by constructor <;> rfl) (by rfl) fine (fun x => (np x (by decide)).elim)
        (fun _ => ⟨⟨Nat.le_refl _, k.filled _ h1.2⟩, fun x => ?_, fun _ => ?_⟩) (fun x => (np x (by decide)).elim)
      · exfalso; have x : c.queues + 1 ≤ c.queues := x; omega
      · by_cases e : s.step ≤ c.queues
        · exact lasts_aimed z fun q hq => h2 e q (by omega)
        · exact fun r => k.aims r (h3 (by omega) r)
  split
  · next hr =>
    have ph : s.phase ≠ halting := by rw [hr]; decide
    dsimp only
    split
    · exact (calm (by constructor <;> rfl) (by rfl) (by constructor <;> rfl)).quiets
    split
    · exact goes_same _ rfl (calm (by constructor <;> rfl) (by rfl) (by constructor <;> rfl))
    · refine goes_acts (g.acts (by constructor <;> rfl) (by rfl) (by constructor <;> rfl) ph ?_)
      simp only [List.forall_mem_cons]
      exact ⟨fine_other z (.inl (by decide)), nofun⟩
  · exact g.quiets

end OdoDrive.Gem
