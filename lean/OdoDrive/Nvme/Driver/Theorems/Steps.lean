-- SPDX-License-Identifier: MIT
import OdoDrive.Nvme.Driver.Theorems.Good

/-!
# The NVMe driver's steps keep its facts: stopping and starting
-/

namespace OdoDrive.Nvme

variable {c : Config} {s s' : State} {t t' : Trace} {time : Nat} {loans : Loans Job}

/-- No place is named. -/
abbrev Nowhere (_ : Nat) : Prop := False

/-! ## Registers -/

/-- A register that leads to no address may hold anything. -/
theorem aim_other {r v : Nat} (h : r ≠ adminSizes ∧ r ≠ adminQueueLow ∧ r ≠ adminQueueHigh ∧ r ≠ adminDoneLow ∧ r ≠ adminDoneHigh) :
    Aim c r v :=
  ⟨fun e => absurd e h.1, fun e => absurd e h.2.1, fun e => absurd e h.2.2.1, fun e => absurd e h.2.2.2.1, fun e => absurd e h.2.2.2.2⟩

/-- The doorbells are none of the registers before them. -/
theorem doorbells (c : Config) : (∀ n, 0x1000 ≤ c.chip.tail n ∧ 0x1000 ≤ c.chip.head n) ∧ c.chip.tail 0 ≠ c.chip.tail 1 ∧
    (c.chip.head 0 ≠ c.chip.tail 0 ∧ c.chip.head 0 ≠ c.chip.tail 1) ∧ c.chip.head 1 ≠ c.chip.tail 0 ∧ c.chip.head 1 ≠ c.chip.tail 1 := by
  obtain ⟨d, h4, h1, h2, h3, h5, -⟩ := tails c
  refine ⟨fun n => ?_, by omega, ⟨by omega, by omega⟩, by omega, by omega⟩
  unfold Chip.tail Chip.head; omega

/-- No queue of answers has the doorbell of a queue of commands. -/
theorem head_tail (q k : Nat) : c.chip.head q ≠ c.chip.tail k := by
  unfold Chip.head Chip.tail
  have := Nat.one_le_two_pow (n := c.chip.stride)
  have hd : 0 < 4 * 2 ^ c.chip.stride := by omega
  intro x
  have := Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel x)
  omega

/-- Ringing that answers were read is always allowed. -/
theorem head_allowed {n v : Nat} (hn : n = 0 ∨ n = 1) : Allows c (.write (c.chip.head n) v) t := by
  have ⟨h1, h2, h3, h4⟩ := doorbells c
  have g := (h1 n).2
  refine ⟨aim_other ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · unfold adminSizes adminQueueLow adminQueueHigh adminDoneLow adminDoneHigh; omega
  · unfold control at e; omega
  · rcases hn with rfl | rfl <;> omega
  · rcases hn with rfl | rfl <;> omega

theorem still_allowed : Allows c (.write control still) t := by
  have h1 := (doorbells c).1
  refine ⟨aim_other (by decide), fun _ e => absurd e (by decide), fun e => ?_, fun e => ?_⟩
  · have := (h1 0).1; unfold control at e; omega
  · have := (h1 1).1; unfold control at e; omega

/-- A write that hands over no command. -/
theorem where_write (z : c.Sizes) (g : Most c s t time loans) {r v : Nat} (ha : Allows c (.write r v) t) (hk : Known c.chip r)
    (hr : ∀ n, r ≠ c.chip.tail n) : (Trace.Kept (hardware c.chip).Careful (.write r v :: t)) ∧
      ∀ n a, (hardware c.chip).At (.write r v :: t) (.command n a) → (hardware c.chip).At t (.command n a) :=
  ⟨⟨hk, g.places.careful⟩, fun _ _ h => (at_before z ⟨ha, g.kept⟩ (fun n v' e => by cases e; exact hr n rfl) h).1⟩

theorem control_tail (n : Nat) : control ≠ c.chip.tail n := by have := ((doorbells c).1 n).1; unfold control; omega

/-- A controller that was told to stop stands still, and has none of the doorbells. -/
theorem told_still (t : Trace) : Halted (.write control still :: t) ∧ ∀ r v, Bell (.write control still :: t) r v → v = 0 :=
  ⟨⟨still, register_write.mpr (by rw [ite_eq_left rfl]), by decide⟩, fun r v h => by
    rw [bell_write, ite_eq_left (by decide)] at h; exact h⟩

/-! ## Stopping -/

/-- **Everything ends, and the controller has to stop.** -/
theorem Most.halts (z : c.Sizes) (g : Most c s t time loans) (hp : s.phase ≠ halting) (ht : Tabled c t) (step : Nat) :
    Goes c s t time loans (halt c s step) := by
  intro n hn
  have hf : decide (s.phase = halting) = false := by simpa using hp
  have over := says_over (d := driver) (c := c) (t := t) (time := time) (n := n) (fun k => (s.slots k).mark - 1) (c.keys s s.since) loans
    (nodup_keys c s _) fun k hk => by
      obtain ⟨y, h1, h2, h3⟩ := g.open_ k ((mem_keys c s k).mp hk)
      exact ⟨y, h1, h2.trans hf, by rw [h3.ticket]; rfl⟩
  have o : Over c Nowhere t (.write control still :: t) := over_event z still_allowed nofun
  obtain ⟨h1, h2⟩ := told_still t
  obtain ⟨w1, w2⟩ := where_write z g still_allowed (.inl (.head _)) control_tail
  have sm := g.small
  refine ⟨n, Loans.ended (c.keys s s.since) loans, ?_, hn, ⟨?_, ?_⟩, ?_⟩
  · show Says c t time n loans ((tickets c s s.since).map _) _ _
    unfold tickets; rw [List.map_map]; exact over
  · exact {
      now := g.now, kept := o.kept g.kept
      small := ⟨sm.head, sm.turn, sm.tail, sm.young, sm.marks, sm.most, fun h => absurd rfl h, nofun⟩
      regs := ⟨fun _ _ _ => h1, fun _ v hv => h2 _ v hv, fun v hv => h2 _ v hv⟩
      places := ⟨w1, fun a h => g.places.one a (w2 _ _ h), fun a h => by
        obtain ⟨i, h1, h2, -⟩ := g.places.zero a (w2 _ _ h); exact ⟨i, h1, h2, nofun, nofun⟩, by
        intro h; rcases h with h | h | h <;> exact absurd (show halting = _ from h) (by decide)⟩
      talk := ⟨by
        show if halting = filling then _ else _
        rw [ite_eq_right (by decide)]; exact o.tabled _ ht, nofun, by
        intro h; rcases h with h | h <;> exact absurd (show halting = _ from h) (by decide), nofun, by
        intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show halting = _ from h) (by decide), nofun, nofun, by
        intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show halting = _ from h) (by decide)⟩
      open_ := fun key h => by
        have h : Open c s key := h
        obtain ⟨y, h1, h2, h3⟩ := g.open_ key h
        refine ⟨{ y with over := true }, ?_, rfl, ?_⟩
        · simp only [Loans.ended, (mem_keys c s key).mpr h, ite_true, h1, Option.map_some]
        · have h4 := h3.over (s' := (halt c s step).1) o h.1 id rfl
          exact ⟨h4.ticket, h4.before, h4.fit, h4.due, h4.buffer, h4.sent⟩
      shut := fun key h => by
        have h : ¬ Open c s key := h
        simp only [Loans.ended, mt (mem_keys c s key).mp h, ite_false]; exact g.shut key h }
  · exact seens_none (show halting ≠ _ by decide) (show halting ≠ _ by decide) (show halting ≠ _ by decide) (show halting ≠ _ by decide)
  · intro k q h; simp [halt] at h

theorem Most.fails (z : c.Sizes) (g : Most c s t time loans) (hp : s.phase ≠ halting ∧ s.phase ≠ filling) :
    Goes c s t time loans (fail c s) := by
  have := g.talk.tables
  rw [ite_eq_right hp.2] at this
  exact g.halts z hp.1 this 1

/-- Nothing is open where the marks are old. -/
theorem none_open (hs : ∀ key, (s.slots key).mark ≤ s.since) (key : Nat) : ¬ Open c s key := fun h => by
  have := hs key; have := h.2; unfold State.Taken at this; omega

/-- **When the controller has stopped, the buffers come back.** -/
theorem Good.ceases (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = halting) {v : Nat} (hv : ¬ bit v 0) (rest : Nat) :
    Goes c s (.read status v :: t) time loans
      ({ s with phase := resting, step := 0, since := s.serial, rest }, [], (tickets c s s.since).map .returned) := by
  intro n hn
  have m := (g.reads z status v).most
  have sm := g.most.small
  have ph : ∀ x, x ≠ halting → s.phase ≠ x := fun x hx e => hx (e.symm.trans hp)
  have hh := g.most.regs.halted (ph _ (by decide)) (ph _ (by decide)) (ph _ (by decide))
  have st : Stands (.read status v) t := by obtain ⟨w, h1, h2⟩ := hh; exact ⟨v, w, rfl, hv, h1, h2⟩
  have hh' := m.regs.halted (ph _ (by decide)) (ph _ (by decide)) (ph _ (by decide))
  have aw : (hardware c.chip).Away (.read status v :: t) :=
    Hardware.away_next (h := hardware c.chip) (fun p => hh'.begins p) fun p _ => .inl st
  have back := says_back (d := driver) (c := c) (t := .read status v :: t) (time := time) (n := n) (fun k => (s.slots k).mark - 1)
    (c.keys s s.since) loans (nodup_keys c s _) fun k hk => by
      obtain ⟨y, h1, h2, h3⟩ := g.most.open_ k ((mem_keys c s k).mp hk)
      exact ⟨y, h1, by rw [h2]; simpa using hp, by rw [h3.ticket]; rfl, free_now h3.before fun _ _ => .inl st⟩
  have none : ∀ key, ¬ Open c { s with phase := resting, step := 0, since := s.serial, rest } key := none_open sm.marks
  refine ⟨n, Loans.cleared (c.keys s s.since) loans, ?_, hn, ⟨?_, ?_⟩, ?_⟩
  · show Says c _ time n loans ((tickets c s s.since).map _) _ _
    unfold tickets; rw [List.map_map]; exact back
  · exact {
      now := g.most.now, kept := m.kept
      small := ⟨sm.head, sm.turn, sm.tail, ⟨Nat.le_refl _, sm.young.2⟩, sm.marks, sm.most, fun _ _ => none, nofun⟩
      regs := ⟨fun _ _ _ => hh', fun _ v hv => by
          have := m.regs.bell0 (ph _ (by decide)) v hv; rw [ite_eq_right (ph _ (by decide))] at this; exact this, fun v hv => by
          have := m.regs.bell1 v hv; rw [ite_eq_right (ph _ (by decide))] at this; exact this⟩
      places := ⟨m.places.careful, fun a h => absurd h (aw _), fun a h => absurd h (aw _), fun _ => aw⟩
      talk := ⟨by
        have := m.talk.tables
        rw [ite_eq_right (ph _ (by decide))] at this
        show if resting = filling then _ else _
        rw [ite_eq_right (by decide)]; exact this, nofun, by
        intro h; rcases h with h | h <;> exact absurd (show resting = _ from h) (by decide), nofun, by
        intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show resting = _ from h) (by decide), nofun, nofun, by
        intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show resting = _ from h) (by decide)⟩
      open_ := fun key h => absurd h (none key)
      shut := fun key _ => by
        by_cases hk : Open c s key
        · simp only [Loans.cleared, (mem_keys c s key).mpr hk, ite_true]
        · simp only [Loans.cleared, mt (mem_keys c s key).mp hk, ite_false]; exact g.most.shut key hk }
  · exact seens_none (show resting ≠ _ by decide) (show resting ≠ _ by decide) (show resting ≠ _ by decide) (show resting ≠ _ by decide)
  · intro k q h; simp at h

/-! ## Phases in which nothing is open -/

/-- A new phase, or step of one, while no request is open. -/
theorem Most.starts (g : Most c s t time loans) (hp : s.phase ≠ halting ∧ s.phase ≠ running) (hp' : s'.phase ≠ halting)
    (o : Over c (fun _ => True) t t') (e : Same s s') (hn : s'.now = s.now) (small : s'.head < c.depth ∧ s'.turn ≤ 1 ∧ s'.tail < c.depth)
    (hm : s'.most ≤ 2 ^ 20) (regs : Regs c s' t') (careful : t'.Kept (hardware c.chip).Careful)
    (one : ∀ a, ¬ (hardware c.chip).At t' (.command 1 a))
    (zero : ∀ a, (hardware c.chip).At t' (.command 0 a) → ∃ i, i < 5 ∧ a = c.adminQueue + 64 * i ∧ s'.phase ≠ enabling ∧
      (s'.phase = asking → i ≤ number s'.step))
    (away : s'.phase = filling ∨ s'.phase = resting ∨ s'.phase = clearing → (hardware c.chip).Away t')
    (talk : Talk c s' t') : Most c s' t' time loans := by
  have none := g.small.idle hp.1 hp.2
  have none' : ∀ key, ¬ Open c s' key := fun key h => none key ((e.open_ key).mp h)
  have sm := g.small
  exact g.moves o (fun key h => absurd h (none key)) e (hn.trans g.now) ⟨fun x => absurd x hp', fun x => absurd x hp.1⟩
    { head := small.1, turn := small.2.1, tail := small.2.2, young := by rw [e.since, e.serial]; exact sm.young
      marks := by rw [e.slots, e.serial]; exact sm.marks
      most := hm, idle := fun _ _ => none', dues := fun _ key h => absurd h (none' key) } regs
    ⟨careful, fun a h => absurd h (one a), zero, away⟩ talk

/-- Where the controller has no command of a request. -/
theorem Most.no_one (g : Most c s t time loans) (hp : s.phase ≠ halting ∧ s.phase ≠ running) (a : Nat) :
    ¬ (hardware c.chip).At t (.command 1 a) := fun h => by
  obtain ⟨key, h, -⟩ := g.places.one a h
  exact g.small.idle hp.1 hp.2 key h

/-- **A store while the controller is nowhere.** It fills the lists, or clears answers. -/
theorem Most.stores (z : c.Sizes) (g : Most c s t time loans) (hp : s.phase = filling ∨ s.phase = clearing) {a : Nat} {ws : List Nat}
    (ha : Stores c a ws) (rest : Nat)
    (h1 : s.phase = filling → s.step + 1 ≤ 64 * c.tables ∧ TabledTo c (.store a ws 0 :: t) (s.step + 1))
    (h2 : s.phase = clearing → s.step + 1 ≤ 4 + c.depth / 4) :
    Most c { s with step := s.step + 1, rest } (.store a ws 0 :: t) time loans := by
  have o : Over c (fun _ => True) t (.store a ws 0 :: t) := over_event z ha fun _ _ _ _ _ => trivial
  have ph : s.phase ≠ halting ∧ s.phase ≠ running ∧ s.phase ≠ enabling ∧ s.phase ≠ asking := by
    rcases hp with h | h <;> rw [h] <;> decide
  have aw := g.places.away (hp.imp id .inr)
  have hh := (g.regs.halted ph.2.2.1 ph.2.2.2 ph.2.1).more (e := .store a ws 0) nofun
  have aw' := away_more aw hh
  have sm := g.small
  refine g.starts ⟨ph.1, ph.2.1⟩ ph.1 o ⟨rfl, rfl, rfl⟩ rfl ⟨sm.head, sm.turn, sm.tail⟩ sm.most ?_ ⟨aw.careful, g.places.careful⟩
    (fun a h => aw' _ h) (fun a h => absurd h (aw' _)) (fun _ => aw') ?_
  · refine ⟨fun _ _ _ => hh, fun h v hv => ?_, fun v hv => g.regs.bell1 v (bell_store.mp hv)⟩
    have := g.regs.bell0 h v (bell_store.mp hv)
    rw [ite_eq_right ph.2.2.2] at this ⊢; exact this
  · refine ⟨?_, h2, fun h => (h.elim ph.2.2.1 ph.2.2.2).elim, fun h => absurd h ph.2.2.2, fun h => (h.elim (fun h => ph.2.2.2 h.1) ph.2.1).elim,
      fun h => absurd h ph.2.2.2, fun h => absurd h ph.2.2.2, fun h => (h.elim (fun h => ph.2.2.2 h.1) ph.2.1).elim⟩
    have t1 := g.talk.tables
    split
    · next h => exact h1 h
    · next h => rw [ite_eq_right h] at t1; exact o.tabled _ t1

/-- The lists are filled further. -/
theorem Good.fills (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = filling) (hs : s.step < 64 * c.tables) (rest : Nat) :
    Goes c s t time loans ({ s with step := s.step + 1, rest }, [.store (c.table + 64 * s.step) (c.chunk s.step) 0], []) := by
  have t1 := g.most.talk.tables
  rw [ite_eq_left hp] at t1
  refine goes_acts ⟨g.most.stores z (.inl hp) (.inr (.inl ⟨s.step, hs, rfl, rfl⟩)) rest (fun _ => ⟨hs, tabled_more z hs t1.2⟩)
    fun h => absurd (hp.symm.trans h) (by decide), ?_⟩ rfl
  exact seens_none (by show s.phase ≠ _; rw [hp]; decide) (by show s.phase ≠ _; rw [hp]; decide) (by show s.phase ≠ _; rw [hp]; decide)
    (by show s.phase ≠ _; rw [hp]; decide)

/-- Four more answers are cleared. -/
theorem Good.clears (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = clearing) (hs : s.step < 4 + c.depth / 4) (rest : Nat) :
    Goes c s t time loans ({ s with step := s.step + 1, rest }, [.store (c.cleared s.step) zeros 0], []) := by
  have d := z.depth
  have p := places c
  refine goes_acts ⟨g.most.stores z (.inr hp) (.inr (.inr (.inl ⟨s.step, hs, rfl, rfl⟩))) rest (fun h => absurd (hp.symm.trans h) (by decide))
    fun _ => hs, ?_⟩ rfl
  intro i hi
  refine ⟨fun _ h => ?_, fun h => ?_, fun h => ?_⟩
  · show Seen (.store (c.cleared s.step) zeros 0 :: t) (c.sign i) 0
    have h : 16 * i + 256 < 64 * (s.step + 1) := h
    have zl : zeros.length = 16 := rfl
    have old := fun h' => (g.seens i hi).1 hp h'
    unfold Config.sign at old
    unfold Seen Config.cleared Config.sign
    rw [zl]
    by_cases e4 : s.step < 4
    · omega
    rw [ite_eq_right e4]
    by_cases e : 64 * s.step ≤ 16 * i + 256
    · rw [ite_eq_left (by omega)]
      have : (c.done + 16 * i + 12 - (c.done + 64 * (s.step - 4))) / 4 < 16 := by omega
      generalize (c.done + 16 * i + 12 - (c.done + 64 * (s.step - 4))) / 4 = k at this
      revert k; decide
    · rw [ite_eq_right (by omega)]
      exact old (by omega)
  · exact absurd (show s.phase = _ ∨ s.phase = _ from h) (by rw [hp]; decide)
  · exact absurd (show s.phase = _ from h) (by rw [hp]; decide)

/-- It is left alone for long enough. -/
theorem Good.rests (g : Good c s t time loans) (hp : s.phase = resting) (rest : Nat) :
    Goes c s t time loans (quiet { s with phase := clearing, step := 0, rest }) := by
  have ph : ∀ x, x ≠ resting → s.phase ≠ x := fun x hx e => hx (e.symm.trans hp)
  have r := g.most.regs
  have sm := g.most.small
  have aw := g.most.places.away (.inr (.inl hp))
  have t1 := g.most.talk.tables
  rw [ite_eq_right (ph _ (by decide))] at t1
  refine goes_same ⟨g.most.starts ⟨ph _ (by decide), ph _ (by decide)⟩ (show clearing ≠ _ by decide) .rfl ⟨rfl, rfl, rfl⟩ rfl
    ⟨sm.head, sm.turn, sm.tail⟩ sm.most ?_ g.most.places.careful (fun a h => aw _ h) (fun a h => absurd h (aw _)) (fun _ => aw) ?_, ?_⟩ rfl rfl
  · refine ⟨fun _ _ _ => r.halted (ph _ (by decide)) (ph _ (by decide)) (ph _ (by decide)), fun _ v hv => ?_, fun v hv => ?_⟩
    · have := r.bell0 (ph _ (by decide)) v hv; rw [ite_eq_right (ph _ (by decide))] at this; exact this
    · have := r.bell1 v hv; rw [ite_eq_right (ph _ (by decide))] at this; exact this
  · refine ⟨?_, fun _ => Nat.zero_le _, ?_, nofun, ?_, nofun, nofun, ?_⟩
    · show if clearing = filling then _ else _
      rw [ite_eq_right (by decide)]; exact t1
    · intro h; rcases h with h | h <;> exact absurd (show clearing = _ from h) (by decide)
    · intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show clearing = _ from h) (by decide)
    · intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show clearing = _ from h) (by decide)
  · intro i hi
    refine ⟨fun _ h => absurd (show 16 * i + 256 < 64 * 0 from h) (by omega), fun h => ?_, fun h => absurd (show clearing = _ from h) (by decide)⟩
    rcases h with h | h <;> exact absurd (show clearing = _ from h) (by decide)

/-! ## The controller runs -/

/-- The registers before it runs, the newest first. -/
def aimed (c : Config) : Trace := [.write adminDoneHigh (high c.adminDone), .write adminDoneLow (low c.adminDone),
  .write adminQueueHigh (high c.adminQueue), .write adminQueueLow (low c.adminQueue), .write adminSizes 0xf_000f]

theorem aimed_all (c : Config) (t : Trace) : Aimed c (aimed c ++ t) := by
  intro r
  have a1 : Aim c adminSizes 0xf_000f := ⟨fun _ => rfl, by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide),
    by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide)⟩
  have a2 : Aim c adminQueueLow (low c.adminQueue) := ⟨by intro h; exact absurd h (by decide), fun _ => rfl, by intro h; exact absurd h (by decide),
    by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide)⟩
  have a3 : Aim c adminQueueHigh (high c.adminQueue) := ⟨by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide), fun _ => rfl,
    by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide)⟩
  have a4 : Aim c adminDoneLow (low c.adminDone) := ⟨by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide),
    by intro h; exact absurd h (by decide), fun _ => rfl, by intro h; exact absurd h (by decide)⟩
  have a5 : Aim c adminDoneHigh (high c.adminDone) := ⟨by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide),
    by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide), fun _ => rfl⟩
  show Aims c (.write _ _ :: .write _ _ :: .write _ _ :: .write _ _ :: .write _ _ :: t) r
  by_cases e5 : adminDoneHigh = r
  · exact aims_write a5 (.inl e5)
  refine aims_write a5 (.inr ?_)
  by_cases e4 : adminDoneLow = r
  · exact aims_write a4 (.inl e4)
  refine aims_write a4 (.inr ?_)
  by_cases e3 : adminQueueHigh = r
  · exact aims_write a3 (.inl e3)
  refine aims_write a3 (.inr ?_)
  by_cases e2 : adminQueueLow = r
  · exact aims_write a2 (.inl e2)
  refine aims_write a2 (.inr ?_)
  by_cases e1 : adminSizes = r
  · exact aims_write a1 (.inl e1)
  exact fun v _ => aim_other ⟨Ne.symm e1, Ne.symm e2, Ne.symm e3, Ne.symm e4, Ne.symm e5⟩

/-- **The controller is let run.** -/
theorem Good.enables (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = clearing) (hs : ¬ s.step < 4 + c.depth / 4) :
    Goes c s t time loans (enable c s) := by
  have ph : ∀ x, x ≠ clearing → s.phase ≠ x := fun x hx e => hx (e.symm.trans hp)
  have m := g.most
  have sm := m.small
  have ge := (doorbells c).1
  have tl : ∀ {r}, r < 0x1000 → ∀ n, r ≠ c.chip.tail n := fun h n => by have := (ge n).1; omega
  have small : ∀ r, r = adminSizes ∨ r = adminQueueLow ∨ r = adminQueueHigh ∨ r = adminDoneLow ∨ r = adminDoneHigh → r ≠ control ∧ r < 0x1000 := by
    intro r h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  have aim := aimed_all c t
  -- Each of the five registers.
  have five : ∀ e ∈ aimed c, ∀ t' : Trace, Allows c e t' ∧ ∃ r v, e = .write r v ∧
      (r = adminSizes ∨ r = adminQueueLow ∨ r = adminQueueHigh ∨ r = adminDoneLow ∨ r = adminDoneHigh) := by
    intro e he t'
    have go : ∀ {r v : Nat}, (r = adminSizes ∨ r = adminQueueLow ∨ r = adminQueueHigh ∨ r = adminDoneLow ∨ r = adminDoneHigh) → Aim c r v →
        Allows c (.write r v) t' := fun h h' => by
      obtain ⟨n1, n2⟩ := small _ h
      exact ⟨h', fun e => absurd e n1, fun e => absurd e (tl n2 0), fun e => absurd e (tl n2 1)⟩
    simp only [aimed, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨go (by simp) ⟨by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide),
        by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide), fun _ => rfl⟩, _, _, rfl, by simp⟩
    · exact ⟨go (by simp) ⟨by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide),
        by intro h; exact absurd h (by decide), fun _ => rfl, by intro h; exact absurd h (by decide)⟩, _, _, rfl, by simp⟩
    · exact ⟨go (by simp) ⟨by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide), fun _ => rfl,
        by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide)⟩, _, _, rfl, by simp⟩
    · exact ⟨go (by simp) ⟨by intro h; exact absurd h (by decide), fun _ => rfl, by intro h; exact absurd h (by decide),
        by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide)⟩, _, _, rfl, by simp⟩
    · exact ⟨go (by simp) ⟨fun _ => rfl, by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide),
        by intro h; exact absurd h (by decide), by intro h; exact absurd h (by decide)⟩, _, _, rfl, by simp⟩
  -- What is so after them.
  have after : ∀ l : Trace, (∀ e ∈ l, e ∈ aimed c) → Over c (fun _ => True) t (l ++ t) ∧ Halted (l ++ t) ∧
      Trace.Kept (hardware c.chip).Careful (l ++ t) ∧ (hardware c.chip).Away (l ++ t) ∧
      ∀ n v, Bell (l ++ t) (c.chip.tail n) v → Bell t (c.chip.tail n) v := by
    intro l
    induction l with
    | nil =>
      exact fun _ => ⟨.rfl, m.regs.halted (ph _ (by decide)) (ph _ (by decide)) (ph _ (by decide)), m.places.careful,
        m.places.away (.inr (.inr hp)), fun _ _ => id⟩
    | cons e l ih =>
      intro hl
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih fun e he => hl e (.tail _ he)
      obtain ⟨ha, r, v, rfl, hr⟩ := five e (hl e (.head _)) (l ++ t)
      obtain ⟨n1, n2⟩ := small _ hr
      have hh := h2.more (e := .write r v) fun v e => n1 (by cases e; rfl)
      refine ⟨h1.trans (over_event z ha fun _ _ _ _ _ => trivial), hh, ⟨.inl ?_, h3⟩, away_more h4 hh, fun n x hx => h5 n x ?_⟩
      · rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
      · rw [List.cons_append, bell_write, ite_eq_right (by simp [stops, n1]), ite_eq_right (tl n2 n)] at hx; exact hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := after (aimed c) fun _ => id
  have ha : Allows c (.write control goes) (aimed c ++ t) :=
    ⟨aim_other (by decide), fun _ _ => ⟨rfl, aim⟩, fun e => absurd e (control_tail 0), fun e => absurd e (control_tail 1)⟩
  have o : Over c (fun _ => True) t (.write control goes :: (aimed c ++ t)) := h1.trans (over_event z ha fun _ _ _ _ _ => trivial)
  have kp := o.kept m.kept
  have no : ∀ n a, ¬ (hardware c.chip).At (.write control goes :: (aimed c ++ t)) (.command n a) := fun n a h =>
    h4 _ (at_before z kp (fun n v e => control_tail n (by simp only [Event.write.injEq] at e; exact e.1)) h).1
  have hb : ∀ n v, Bell (.write control goes :: (aimed c ++ t)) (c.chip.tail n) v → Bell t (c.chip.tail n) v := fun n v h => by
    rw [bell_write, ite_eq_right (by decide), ite_eq_right (control_tail n)] at h; exact h5 n v h
  have t1 := m.talk.tables
  rw [ite_eq_right (ph _ (by decide))] at t1
  unfold enable
  generalize later s.now 1000 = rest
  generalize later s.now c.patience = due
  refine goes_acts ⟨?_, ?_⟩ rfl
  · show Most c _ (.write control goes :: (aimed c ++ t)) time loans
    refine m.starts ⟨ph _ (by decide), ph _ (by decide)⟩ (show enabling ≠ _ by decide) o ⟨rfl, rfl, rfl⟩ rfl
      ⟨sm.head, sm.turn, sm.tail⟩ sm.most ?_ ⟨.inl (.head _), h3⟩ (fun a => no 1 a) (fun a h => absurd h (no 0 a)) ?_ ?_
    · refine ⟨fun h => absurd rfl h, fun _ v hv => ?_, fun v hv => ?_⟩
      · have := m.regs.bell0 (ph _ (by decide)) v (hb 0 v hv); rw [ite_eq_right (ph _ (by decide))] at this; exact this
      · have := m.regs.bell1 v (hb 1 v hv); rw [ite_eq_right (ph _ (by decide))] at this; exact this
    · intro h; rcases h with h | h | h <;> exact absurd (show enabling = _ from h) (by decide)
    · refine ⟨?_, nofun, fun _ => ?_, nofun, ?_, nofun, nofun, ?_⟩
      · show if enabling = filling then _ else _
        rw [ite_eq_right (by decide)]; exact o.tabled _ t1
      · have b := z.base
        have r1 : ∀ v, Register (.write control goes :: (aimed c ++ t)) control v ↔ v = goes := fun v => by
          rw [register_write, ite_eq_left rfl]
        refine .begins ⟨goes, 0xf_000f, low c.adminQueue, high c.adminQueue, low c.adminDone, high c.adminDone, (r1 _).mpr rfl, by decide, ?_, ?_, ?_, ?_, ?_,
          .inr (.inl ?_)⟩
        · simp only [aimed, List.cons_append, register_write, List.nil_append]; simp [control, adminSizes, adminQueueLow, adminQueueHigh, adminDoneLow, adminDoneHigh]
        · simp only [aimed, List.cons_append, register_write, List.nil_append]; simp [control, adminQueueLow, adminQueueHigh, adminDoneLow, adminDoneHigh]
        · simp only [aimed, List.cons_append, register_write, List.nil_append]; simp [control, adminQueueHigh, adminDoneLow, adminDoneHigh]
        · simp only [aimed, List.cons_append, register_write, List.nil_append]; simp [control, adminDoneLow, adminDoneHigh]
        · simp only [aimed, List.cons_append, register_write, List.nil_append]; simp [control, adminDoneHigh]
        · have : OdoDrive.wide (low c.adminQueue / 4096 * 4096) (high c.adminQueue) = c.adminQueue := by unfold wide low high; omega
          rw [this]; rfl
      · intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show enabling = _ from h) (by decide)
      · intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show enabling = _ from h) (by decide)
  · intro i hi
    refine ⟨nofun, fun _ => ?_, nofun⟩
    exact (g.seens i hi).1 hp (by have := z.depth; omega)

/-! ## Admin commands -/

theorem number_is (x : Nat) : x < 2 ∧ number x = 0 ∨ (2 ≤ x ∧ x < 5) ∧ number x = 1 ∨ 5 ≤ x ∧ number x = x - 3 := by
  unfold number
  split
  · omega
  · split <;> omega

/-- What two of the admin commands say. -/
theorem order_kinds (z : c.Sizes) : kind (at_ (c.order 1)) = 6 ∧ one (at_ (c.order 1)) = c.space ∧
    kind (at_ (c.order 3)) = 5 ∧ one (at_ (c.order 3)) = c.done ∧ bits (at_ (c.order 3) 10) 16 16 + 1 = c.depth := by
  have d := z.depth
  simp only [Config.order, order, at_, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, Nat.reduceEqDiff, kind, one, wide_low_high,
    bits, show ¬ (1 = 0) by decide]
  refine ⟨by decide, trivial, by decide, trivial, ?_⟩
  omega

/-- **The next admin command.** -/
theorem Good.sends (z : c.Sizes) (g : Good c s t time loans) {n step : Nat} (hn : n < 5)
    (hp : s.phase = enabling ∧ n = 0 ∨ s.phase = asking ∧ n = number s.step + 1) (hs : number step = n ∧ step ≠ 4 ∧ step < 8)
    (hf : 5 ≤ step → Formatted c t) (found : Nat) : Goes c s t time loans (send c { s with found } n step) := by
  have m := g.most
  have sm := m.small
  have ph : s.phase ≠ halting ∧ s.phase ≠ running ∧ s.phase ≠ clearing ∧ s.phase ≠ filling := by
    rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  have db := doorbells c
  have ge := (db.1 0).2
  have ge0 := (db.1 0).1
  have t1 := m.talk.tables
  rw [ite_eq_right ph.2.2.2] at t1
  have fq := m.talk.admin (hp.imp (·.1) (·.1))
  -- What the controller hears of the answers.
  obtain ⟨u, added_u, o1, w1, w2, b0, b1, fu, seen⟩ : ∃ u,
      added (c.heard n ++ [.store (c.adminQueue + 64 * n) (c.order n) 0, .write (c.chip.tail 0) (n + 1)]) ++ t =
        .write (c.chip.tail 0) (n + 1) :: .store (c.adminQueue + 64 * n) (c.order n) 0 :: u ∧
      Over c (fun _ => True) t u ∧ Trace.Kept (hardware c.chip).Careful u ∧
      (∀ k a, (hardware c.chip).At u (.command k a) → (hardware c.chip).At t (.command k a)) ∧
      (∀ v, Bell u (c.chip.tail 0) v → Bell t (c.chip.tail 0) v) ∧ (∀ v, Bell u (c.chip.tail 1) v → Bell t (c.chip.tail 1) v) ∧
      (∀ p, (hardware c.chip).Follows t p → (hardware c.chip).Follows u p) ∧ ∀ x v, Seen t x v → Seen u x v := by
    unfold Config.heard
    by_cases e : n = 0
    · rw [ite_eq_left e]
      exact ⟨t, rfl, ⟨List.suffix_rfl, id, fun _ => id, fun _ _ _ _ => id⟩, m.places.careful, fun _ _ => id, fun _ => id, fun _ => id, fun _ => id,
        fun _ _ => id⟩
    · rw [ite_eq_right e]
      have a1 : Allows c (.write (c.chip.head 0) n) t := head_allowed (.inl rfl)
      have hc : c.chip.head 0 ≠ control := by unfold control; omega
      obtain ⟨w1, w2⟩ := where_write z m a1 (.inr ⟨0, .inr rfl⟩) (head_tail 0)
      refine ⟨.write (c.chip.head 0) n :: t, rfl, over_event z a1 fun _ _ _ _ _ => trivial, w1, w2, fun v hv => ?_, fun v hv => ?_, fun _ => .stays _, fun _ _ h => h⟩
      · rwa [bell_write, ite_eq_right (by simp [stops, hc]), ite_eq_right db.2.2.1.1] at hv
      · rwa [bell_write, ite_eq_right (by simp [stops, hc]), ite_eq_right db.2.2.1.2] at hv
  have zero1 : ∀ a, (hardware c.chip).At u (.command 0 a) → ∃ i, i < n ∧ a = c.adminQueue + 64 * i := fun a h => by
    obtain ⟨i, -, h2, h3, h4⟩ := m.places.zero a (w2 _ _ h)
    rcases hp with ⟨h, -⟩ | ⟨h, e⟩
    · exact absurd h h3
    · exact ⟨i, by have := h4 h; omega, h2⟩
  -- The store.
  have a2 : Allows c (.store (c.adminQueue + 64 * n) (c.order n) 0) u := .inl ⟨n, hn, rfl, rfl⟩
  have o2 := o1.trans (over_event z a2 fun _ _ _ _ _ => trivial)
  have m1 : ∀ p s', (hardware c.chip).At u p → (hardware c.chip).Uses u p s' →
      Span.Apart ⟨c.adminQueue + 64 * n, 4 * (c.order n).length⟩ s' := by
    intro p s' f u
    have l : (c.order n).length = 16 := order_length n
    have pr := (rules z).follows f.follows (o1.kept m.kept)
    have pl := places c
    unfold Span.Apart
    simp only [l]
    cases p with
    | queue => exact absurd u id
    | answers base size =>
      cases u
      rcases pr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only <;> omega
    | page a =>
      cases u
      rcases pr with rfl | rfl <;> simp only <;> omega
    | command k a =>
      rcases pr with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · obtain ⟨i, hi, rfl⟩ := zero1 a f
        rcases u with rfl | ⟨h, -⟩
        · simp only; omega
        · exact absurd rfl h
      · exact absurd (w2 _ _ f) (m.no_one ⟨ph.1, ph.2.1⟩ a)
  -- The doorbell.
  have bell : ∀ v, Bell (.store (c.adminQueue + 64 * n) (c.order n) 0 :: u) (c.chip.tail 0) v → v = n := fun v hv => by
    have := m.regs.bell0 ph.2.1 v (b0 v (bell_store.mp hv))
    rcases hp with ⟨h, e⟩ | ⟨h, e⟩
    · rw [ite_eq_right (by rw [h]; decide)] at this; omega
    · rw [ite_eq_left h] at this; omega
  have one' : ∀ i, Handed 16 n (n + 1) i → i = n := fun i h => by
    unfold Handed at h; rw [ite_eq_left (by omega), ite_eq_left (by omega)] at h; omega
  have so : Sent (.store (c.adminQueue + 64 * n) (c.order n) 0 :: u) (c.adminQueue + 64 * n) (at_ (c.order n)) :=
    sent_same (order_length n)
  have a3 : Allows c (.write (c.chip.tail 0) (n + 1)) (.store (c.adminQueue + 64 * n) (c.order n) 0 :: u) := by
    refine ⟨aim_other ?_, fun e => absurd e.symm (control_tail 0), fun _ old i hb hh => ?_, fun e => absurd e db.2.1⟩
    · unfold adminSizes adminQueueLow adminQueueHigh adminDoneLow adminDoneHigh; omega
    · rw [bell old hb] at hh; rw [one' i hh]; exact ⟨hn, so⟩
  have o := o2.trans (over_event z a3 fun _ _ _ _ _ => trivial)
  have kp := o.kept m.kept
  have before : ∀ {k a}, (hardware c.chip).At (.write (c.chip.tail 0) (n + 1) :: .store (c.adminQueue + 64 * n) (c.order n) 0 :: u)
      (.command k a) → (hardware c.chip).At u (.command k a) ∨ k = 0 ∧ a = c.adminQueue + 64 * n := fun {k a} h => by
    rcases at_command z kp _ h k a rfl with ⟨h, -⟩ | ⟨new, old, i, e, hb, h⟩
    · exact .inl (at_before z (o2.kept m.kept) (fun _ _ => nofun) h).1
    · simp only [Event.write.injEq] at e
      rcases h with ⟨rfl, hh, rfl⟩ | ⟨rfl, -⟩
      · rw [bell old hb, ← e.2] at hh; rw [one' i hh]; exact .inr ⟨rfl, rfl⟩
      · exact absurd e.1 db.2.1
  have cm : ∀ {t' : Trace}, t' = .write (c.chip.tail 0) (n + 1) :: .store (c.adminQueue + 64 * n) (c.order n) 0 :: u →
      (hardware c.chip).Follows t' (.command 0 (c.adminQueue + 64 * n)) ∧ Command t' (c.adminQueue + 64 * n) (at_ (c.order n)) := by
    rintro t' rfl
    obtain ⟨old, hold⟩ := bell_exists (.store (c.adminQueue + 64 * n) (c.order n) 0 :: u) (c.chip.tail 0)
    refine ⟨.moves (.stays _ (.stays _ (fu _ fq))) ⟨rfl, n + 1, _, old, n, rfl, hold, ?_, rfl⟩, fun k hk => (so k hk).word⟩
    rw [bell old hold]; unfold Handed; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; omega
  obtain ⟨k1, k2, k3, k4, k5⟩ := order_kinds z
  have more : ∀ {p : Place}, (hardware c.chip).Follows t p → (hardware c.chip).Follows (.write (c.chip.tail 0) (n + 1) ::
      .store (c.adminQueue + 64 * n) (c.order n) 0 :: u) p := fun f => .stays _ (.stays _ (fu _ f))
  have st := number_is step
  have ss := number_is s.step
  unfold send
  simp only
  generalize later s.now 1000 = rest
  generalize later s.now c.limit = due
  refine goes_acts (added_u ▸ ⟨?_, ?_⟩) rfl
  · show Most c _ (.write (c.chip.tail 0) (n + 1) :: .store (c.adminQueue + 64 * n) (c.order n) 0 :: u) time loans
    refine m.starts ⟨ph.1, ph.2.1⟩ (show asking ≠ _ by decide) o ⟨rfl, rfl, rfl⟩ rfl ⟨sm.head, sm.turn, sm.tail⟩ sm.most ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨fun _ h => absurd rfl h, fun _ v hv => ?_, fun v hv => ?_⟩
      · rw [bell_write, ite_eq_right (by simp [stops, (control_tail 0).symm]), ite_eq_left rfl] at hv
        show v = if asking = asking then number step + 1 else 0
        rw [ite_eq_left rfl, hs.1]; exact hv
      · rw [bell_write, ite_eq_right (by simp [stops, (control_tail 0).symm]), ite_eq_right db.2.1, bell_store] at hv
        have := m.regs.bell1 v (b1 v hv); rw [ite_eq_right ph.2.1] at this; exact this
    · exact ⟨.inr ⟨0, .inl rfl⟩, m1, w1⟩
    · intro a h
      rcases before h with h | ⟨h, -⟩
      · exact m.no_one ⟨ph.1, ph.2.1⟩ a (w2 _ _ h)
      · cases h
    · intro a h
      rcases before h with h | ⟨-, h⟩
      · obtain ⟨i, hi, e⟩ := zero1 a h
        exact ⟨i, by omega, e, show asking ≠ _ by decide, fun _ => by show i ≤ number step; omega⟩
      · exact ⟨n, hn, h, show asking ≠ _ by decide, fun _ => by show n ≤ number step; omega⟩
    · intro h; rcases h with h | h | h <;> exact absurd (show asking = _ from h) (by decide)
    · refine ⟨?_, nofun, fun _ => more fq, fun _ h2 => ?_, fun h => ?_, fun _ => hs.2.2, fun _ h => absurd h hs.2.1, fun h => ?_⟩
      · show if asking = filling then _ else _
        rw [ite_eq_right (by decide)]; exact o.tabled _ t1
      · have h2 : 2 ≤ step := h2
        by_cases e : n = 1
        · subst e
          obtain ⟨f, w⟩ := cm rfl
          exact .moves f ⟨_, w, k1, k2.symm⟩
        · rcases hp with ⟨-, h⟩ | ⟨h, h'⟩
          · omega
          · refine more (m.talk.page h ?_)
            omega
      · rcases h with ⟨-, h⟩ | h
        · have h : 6 ≤ step := h
          by_cases e : n = 3
          · subst e
            obtain ⟨f, w⟩ := cm rfl
            exact .moves f ⟨_, w, k3, k4.symm, k5.symm⟩
          · rcases hp with ⟨-, h'⟩ | ⟨h', h''⟩
            · omega
            · refine more (m.talk.answers (.inl ⟨h', ?_⟩))
              omega
        · exact absurd (show asking = _ from h) (by decide)
      · rcases h with ⟨-, h⟩ | h
        · obtain ⟨page, words, format, h1, h2, h3⟩ := hf h
          exact ⟨page, words, format, more h1, .tail _ (.tail _ (o1.more.subset h2)), .tail _ (.tail _ (o1.more.subset h3.1)), h3.2⟩
        · exact absurd (show asking = _ from h) (by decide)
  · intro i hi
    refine ⟨nofun, fun _ => ?_, nofun⟩
    have := (g.seens i hi).2.1 (hp.imp (·.1) (·.1))
    show Seen (.store (c.adminQueue + 64 * n) (c.order n) 0 :: u) _ _
    refine seen_more (seen _ _ this) fun a ws l e => ?_
    rcases e with e | e <;> cases e
    have pl := places c
    right; rw [order_length]; unfold Config.sign; omega

/-- **Requests can be made.** -/
theorem Good.runs (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = asking) (hs : s.step = 7) (rest due : Nat) :
    Goes c s t time loans ({ s with phase := running, step := 0, rest, due, head := 0, turn := 1, owed := 0, tail := 0 },
      [.write (c.chip.head 0) 5], []) := by
  have m := g.most
  have sm := m.small
  have ph : s.phase ≠ halting ∧ s.phase ≠ running := by rw [hp]; decide
  have db := doorbells c
  have ge := (db.1 0).2
  have a1 : Allows c (.write (c.chip.head 0) 5) t := head_allowed (.inl rfl)
  have o1 : Over c (fun _ => True) t (.write (c.chip.head 0) 5 :: t) := over_event z a1 fun _ _ _ _ _ => trivial
  obtain ⟨w1, w2⟩ := where_write z m a1 (.inr ⟨0, .inr rfl⟩) (head_tail 0)
  have d := z.depth
  have t1 := m.talk.tables
  rw [ite_eq_right (by rw [hp]; decide)] at t1
  refine goes_acts ⟨?_, ?_⟩ rfl
  · show Most c _ (.write (c.chip.head 0) 5 :: t) time loans
    refine m.starts ph (show running ≠ _ by decide) o1 ⟨rfl, rfl, rfl⟩ rfl ⟨show 0 < _ by omega, Nat.le_refl _, show 0 < _ by omega⟩ sm.most
      ?_ w1 (fun a h => m.no_one ph a (w2 _ _ h)) (fun a h => ?_) ?_ ?_
    · refine ⟨fun _ _ h => absurd rfl h, fun h => absurd rfl h, fun v hv => ?_⟩
      have hc : c.chip.head 0 ≠ control := by unfold control; omega
      rw [bell_write, ite_eq_right (by simp [stops]), ite_eq_right db.2.2.1.2] at hv
      have := m.regs.bell1 v hv; rw [ite_eq_right ph.2] at this
      show v = if running = running then 0 else 0
      rw [ite_eq_left rfl]; exact this
    · obtain ⟨i, h1, h2, -⟩ := m.places.zero a (w2 _ _ h)
      exact ⟨i, h1, h2, show running ≠ _ by decide, nofun⟩
    · intro h; rcases h with h | h | h <;> exact absurd (show running = _ from h) (by decide)
    · refine ⟨?_, nofun, ?_, nofun, fun _ => .stays _ (m.talk.answers (.inl ⟨hp, by omega⟩)), nofun, nofun, fun _ => ?_⟩
      · show if running = filling then _ else _
        rw [ite_eq_right (by decide)]; exact o1.tabled _ t1
      · intro h; rcases h with h | h <;> exact absurd (show running = _ from h) (by decide)
      · obtain ⟨page, words, format, h1, h2, h3⟩ := m.talk.formatted (.inl ⟨hp, by omega⟩)
        exact ⟨page, words, format, .stays _ h1, .tail _ h2, .tail _ h3.1, h3.2⟩
  · intro i hi
    refine ⟨nofun, ?_, fun _ => ⟨0, (g.seens i hi).2.1 (.inr hp), ?_⟩⟩
    · intro h; rcases h with h | h <;> exact absurd (show running = _ from h) (by decide)
    · show bit 0 16 = true ↔ (i < 0 ↔ 1 = 1)
      simp

/-- The disk is not what the caller said. -/
theorem Good.refuses (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = asking) (found : Nat) :
    Goes c s t time loans (refuse s found) := by
  have m := g.most
  have sm := m.small
  have ph : s.phase ≠ halting ∧ s.phase ≠ running := by rw [hp]; decide
  have o : Over c (fun _ => True) t (.write control still :: t) := over_event z still_allowed fun _ _ _ _ _ => trivial
  obtain ⟨h1, h2⟩ := told_still t
  obtain ⟨w1, w2⟩ := where_write z m still_allowed (.inl (.head _)) control_tail
  have t1 := m.talk.tables
  rw [ite_eq_right (by rw [hp]; decide)] at t1
  unfold refuse
  refine goes_acts ⟨?_, ?_⟩ rfl
  · show Most c _ (.write control still :: t) time loans
    refine m.starts ph (show unfit ≠ _ by decide) o ⟨rfl, rfl, rfl⟩ rfl ⟨sm.head, sm.turn, sm.tail⟩ sm.most
      ⟨fun _ _ _ => h1, fun _ v hv => h2 _ v hv, fun v hv => h2 _ v hv⟩ w1 (fun a h => m.no_one ph a (w2 _ _ h)) (fun a h => ?_) ?_ ?_
    · obtain ⟨i, h1, h2, -⟩ := m.places.zero a (w2 _ _ h)
      exact ⟨i, h1, h2, show unfit ≠ _ by decide, nofun⟩
    · intro h; rcases h with h | h | h <;> exact absurd (show unfit = _ from h) (by decide)
    · refine ⟨?_, nofun, ?_, nofun, ?_, nofun, nofun, ?_⟩
      · show if unfit = filling then _ else _
        rw [ite_eq_right (by decide)]; exact o.tabled _ t1
      · intro h; rcases h with h | h <;> exact absurd (show unfit = _ from h) (by decide)
      · intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show unfit = _ from h) (by decide)
      · intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show unfit = _ from h) (by decide)
  · exact seens_none (show unfit ≠ _ by decide) (show unfit ≠ _ by decide) (show unfit ≠ _ by decide) (show unfit ≠ _ by decide)

end OdoDrive.Nvme
