-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Theorems.Steps

/-!
# The steps of the driver of an SMMU keep its facts: one device

Its tables are drawn, its entry is written and becomes valid, and later it is made invalid again. Nothing that the SMMU may be reading is
written on the way, but for the first word of an entry.
-/

namespace OdoDrive.Smmu

variable {c : Config} {s s' : State} {t : Trace} {e : Event}

/-- The phases in which nothing is waited for, and memory can be given. -/
theorem Stage.busy (g : Stage c s t) (hp : s.phase = running ∨ s.phase = drawing) :
    Live s ∧ (Aimed c t ∧ Orders c t) ∧ Idle t s.bell := by
  refine ⟨by unfold Live; rcases hp with h | h <;> rw [h] <;> decide, g.aimed ?_, g.idle (by omega)⟩ <;> rcases hp with h | h <;> rw [h] <;> decide

/-- A state in which nothing goes on. -/
theorem stage_running (a : Aimed c t ∧ Orders c t) (sd : Calm c.chip t ∧ Settled t) (sr : Sure c t) (i : Idle t s.bell) (h : Fixed t control (c.queue + 1)) (m : Mapped c s t)
    (o : ∀ key, Linked c s key → (s.slots key).link = 2 → t.Wrote (c.entry (s.slots key).stream) valid) (hp : s.phase = running) : Stage c s t := by
  have no : ∀ x, x ≠ running → s.phase ≠ x := fun x hx h => hx (h.symm.trans hp)
  exact {
    phases := by rw [hp]; decide
    past := sd.1, settled := fun _ => sd.2
    off := fun h => (h.elim (no _ (by decide)) (·.elim (no _ (by decide)) (no _ (by decide)))).elim
    away := fun h => absurd h (no _ (by decide)), fill := fun h => absurd h (no _ (by decide)), aimed := fun _ => a, sure := sr
    quiet := fun h => by rcases h with h | h | h | h <;> exact absurd h (no _ (by decide))
    again := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim
    ending := fun h => absurd (Nat.le_trans h.1 (Nat.le_of_eq hp)) (by decide), left := fun h => absurd h (no _ (by decide))
    queue := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim
    none := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    idle := fun _ => i
    ordered := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    live := fun _ => ⟨h, m, o⟩
    draw := fun h => absurd h (no _ (by decide)), settle := fun h => absurd h (no _ (by decide))
    open_ := fun h => absurd h (no _ (by decide)), cut := fun h => absurd h (no _ (by decide)) }

/-- A state in which the tables of a device are drawn. -/
theorem stage_drawing (a : Aimed c t ∧ Orders c t) (sd : Calm c.chip t ∧ Settled t) (sr : Sure c t) (i : Idle t s.bell) (h : Fixed t control (c.queue + 1)) (m : Mapped c s t)
    (o : ∀ key, Linked c s key → (s.slots key).link = 2 → t.Wrote (c.entry (s.slots key).stream) valid) (hp : s.phase = drawing)
    (d : Owned c s s.key ∧ (s.slots s.key).link = 0 ∧ s.step ≤ c.pieces ∧ Drawn c t s.key (s.slots s.key) s.step) : Stage c s t := by
  have no : ∀ x, x ≠ drawing → s.phase ≠ x := fun x hx h => hx (h.symm.trans hp)
  exact {
    phases := by rw [hp]; decide
    past := sd.1, settled := fun _ => sd.2
    off := fun h => (h.elim (no _ (by decide)) (·.elim (no _ (by decide)) (no _ (by decide)))).elim
    away := fun h => absurd h (no _ (by decide)), fill := fun h => absurd h (no _ (by decide)), aimed := fun _ => a, sure := sr
    quiet := fun h => by rcases h with h | h | h | h <;> exact absurd h (no _ (by decide))
    again := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim
    ending := fun h => absurd (Nat.le_trans h.1 (Nat.le_of_eq hp)) (by decide), left := fun h => absurd h (no _ (by decide))
    queue := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim
    none := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    idle := fun _ => i
    ordered := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    live := fun _ => ⟨h, m, o⟩
    draw := fun _ => d, settle := fun h => absurd h (no _ (by decide))
    open_ := fun h => absurd h (no _ (by decide)), cut := fun h => absurd h (no _ (by decide)) }

/-- A state in which the SMMU has forgotten everything and has to stop. -/
theorem stage_resting (a : Aimed c t ∧ Orders c t) (pt : Calm c.chip t) (o : Fixed t control 0) (q : Quiet c.chip t) (l : ∀ p, (hardware c.chip).At t p → p = .orders c.orders)
    (n : ∀ key, ¬ Owned c s key) (hp : s.phase = resting) : Stage c s t := by
  have no : ∀ x, x ≠ resting → s.phase ≠ x := fun x hx h => hx (h.symm.trans hp)
  exact {
    phases := by rw [hp]; decide
    past := pt, settled := fun h => absurd (by rw [hp]; decide) h
    off := fun _ => o, away := fun h => absurd h (no _ (by decide)), fill := fun h => absurd h (no _ (by decide)), aimed := fun _ => a
    sure := q.sure, quiet := fun _ => q
    again := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim
    ending := fun _ => .inl q, left := fun _ => l
    queue := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim, none := fun _ => n
    idle := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    ordered := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    live := fun h => by unfold Live at h; rw [hp] at h; exact absurd h.2 (by decide)
    draw := fun h => absurd h (no _ (by decide)), settle := fun h => absurd h (no _ (by decide))
    open_ := fun h => absurd h (no _ (by decide)), cut := fun h => absurd h (no _ (by decide)) }

/-- What a store in the memory for tables, before the orders, leaves as it was. -/
theorem store_keeps {a : Nat} {ws : List Nat} {l : Nat} (g : (Aimed c t ∧ Orders c t) ∧ Idle t s.bell ∧ Fixed t control (c.queue + 1))
    (h : a + 4 * ws.length ≤ c.orders) : (Aimed c (.store a ws l :: t) ∧ Orders c (.store a ws l :: t)) ∧ Idle (.store a ws l :: t) s.bell ∧
      Fixed (.store a ws l :: t) control (c.queue + 1) :=
  ⟨⟨g.1.1.stays nofun, g.1.2.stays fun k _ a' ws' l' he => by cases he; exact .inr (by omega)⟩, g.2.1.stays nofun, g.2.2.stays nofun⟩

/-- **One piece more of a device's tables.** The SMMU does not know them. -/
theorem Base.draws (z : c.Sizes) (b : Base c s t) (hp : s.phase = drawing) (hs : s.step < c.pieces) (now rest due : Nat) :
    Base c { s with step := s.step + 1, now, rest, due } (added [c.piece s.key (s.slots s.key) s.step] ++ t) := by
  have g := b.stage
  obtain ⟨live, ao, i⟩ := g.busy (.inr hp)
  obtain ⟨l1, l2, l3⟩ := g.live live
  obtain ⟨d1, d2, d3, d4⟩ := g.draw hp
  have dm := d4.more z (l := 0) d1.1 hs
  rw [piece_is]
  show Base c _ (.store (c.spot s.key s.step) (c.eight s.key (s.slots s.key) (c.rung s.step) (c.from_ (s.slots s.key) s.step)) 0 :: t)
  have sp := spot_place z d1.1 hs
  have pl := z.places d1.1
  have len := eight_length (c := c) s.key (s.slots s.key) (c.rung s.step) (c.from_ (s.slots s.key) s.step)
  generalize c.eight s.key (s.slots s.key) (c.rung s.step) (c.from_ (s.slots s.key) s.step) = ws at *
  have dv := d1.1
  have area : c.table + 64 * 2 ^ c.depth ≤ c.spot s.key s.step ∧ c.spot s.key s.step + 64 ≤ c.orders := by omega
  have ne : ∀ key, Linked c s key → s.key ≠ key := fun key l e => l.2 (e ▸ d2)
  have tabs : ∀ key, Linked c s key → ∀ level first base count, TableOf c key (s.slots key) level first base count →
      c.spot s.key s.step + 64 ≤ base ∨ base + 8 * count ≤ c.spot s.key s.step := fun key l _ _ _ _ tb => spot_table z d1.1 l.1.1 (ne key l) hs tb
  have ents : ∀ n, n < 2 ^ c.depth → ∀ k, k < 16 → Misses (.store (c.spot s.key s.step) ws 0) (c.entry n + 4 * k) := fun n hn k hk a ws l he => by
    cases he; unfold Config.entry; omega
  have same : Same c s { s with step := s.step + 1, now, rest, due } := .of_eq rfl rfl
  have keeps := store_keeps (a := c.spot s.key s.step) (ws := ws) (l := 0) ⟨ao, i, l1⟩ (by omega)
  refine b.step z (stage_drawing keeps.1 (g.steps z (by rw [hp]; decide) nofun) (g.sure.stays keeps.1.1) keeps.2.1 keeps.2.2 ?_ ?_ hp ⟨d1, d2, hs, dm⟩) ⟨b.slots.placed, b.slots.clear⟩ nofun (fun a ws' l he => ?_)
    fun p _ h _ => same.ours h
  · refine l2.stays same (fun key l _ _ _ _ i tb hi => ?_) ents b.slots
    have := tabs key l _ _ _ _ tb
    constructor <;> (intro a ws' l' he; cases he; omega)
  · intro key l h2
    exact (misses_wrote (ents _ (b.slots.placed key l.1).stream 0 (by decide))).mpr (l3 key l h2)
  · cases he
    refine ⟨⟨sp.1, rfl, by omega, by omega, by omega⟩, fun p f u hu => ?_⟩
    refine store_free z b.slots (by omega) (by omega) (fun key l => ?_) (fun key l _ _ _ _ tb => ?_) (b.where_ p f) hu
    · have := (b.slots.placed key l.1).stream
      unfold Config.entry; omega
    · have := tabs key l _ _ _ _ tb; omega

/-- **The entry of a device is written,** but is not valid yet. -/
theorem Base.settles (z : c.Sizes) (b : Base c s t) (hb : s.bell = 0 ∨ s.bell = 4) (hp : s.phase = drawing) (hs : ¬ s.step < c.pieces) (now rest due : Nat) :
    Base c { s with phase := settling, bell := 4 - s.bell, now, rest, due }
      (.write ordersEnd (4 - s.bell) :: .store (c.entry (s.slots s.key).stream) (c.words s.key void) 0 :: t) := by
  have g := b.stage
  obtain ⟨live, ao, i⟩ := g.busy (.inr hp)
  obtain ⟨l1, l2, l3⟩ := g.live live
  obtain ⟨d1, d2, d3, d4⟩ := g.draw hp
  have px := b.slots.placed _ d1
  have pl := z.places d1.1
  have hn := px.stream
  have wl : (c.words s.key void).length = 16 := rfl
  have ne : ∀ key, Linked c s key → s.key ≠ key := fun key l e => l.2 (e ▸ d2)
  have nst : ∀ key, Linked c s key → (s.slots key).stream ≠ (s.slots s.key).stream := fun key l => Ne.symm (b.slots.clear _ _ d1 l.1 (ne key l)).1
  have en : c.entry (s.slots s.key).stream + 64 ≤ c.orders ∧ c.table ≤ c.entry (s.slots s.key).stream := by
    have := d1.1; unfold Config.entry; omega
  have same : Same c s s := .of_eq rfl rfl
  have keeps := store_keeps (a := c.entry (s.slots s.key).stream) (ws := c.words s.key void) (l := 0) ⟨ao, i, l1⟩ (by omega)
  have b1 : Base c s (.store (c.entry (s.slots s.key).stream) (c.words s.key void) 0 :: t) := by
    refine b.step z (stage_drawing keeps.1 (g.steps z (by rw [hp]; decide) nofun) (g.sure.stays keeps.1.1) keeps.2.1 keeps.2.2 ?_ ?_ hp ⟨d1, d2, d3, d4.stays fun n hn' j hj a ws l he => ?_⟩) b.slots nofun (fun a ws l he => ?_)
      fun p _ h _ => h
    · refine ⟨fun key l => ?_, fun key l v hv => ?_, fun key l => ?_, fun n h1 h2 => ?_⟩
      · exact (l2.entry key l).stays fun k _ hk => entry_miss (by omega) hk (.inl (nst key l))
      · exact l2.first key l v (held_before (entry_miss (k := 0) (by omega) (by decide) (.inl (nst key l))) hv)
      · exact (l2.tables key l).stays fun _ _ _ _ i tb hi => entry_table z l.1.1 hn tb (by omega) hi
      · by_cases x : n = (s.slots s.key).stream
        · subst x
          intro v hv
          rcases hv with hv | hv
          · have := (Trace.word_stored (t := t) (a := c.entry (s.slots s.key).stream) (last := 0) (k := 0) (v := v) (words := c.words s.key void) (by omega)).mp hv
            have : void = v := by simpa [Config.words] using this
            rw [← this]; decide
          · exact l2.blank _ h1 h2 v hv.2
        · exact (l2.blank n h1 h2).stays (entry_miss (k := 0) (by omega) (by decide) (.inl x))
    · intro key l h2
      exact (misses_wrote (entry_miss (k := 0) (by omega) (by decide) (.inl (nst key l)))).mpr (l3 key l h2)
    · cases he
      have := (spot_place z d1.1 (show n < c.pieces by omega)).2
      unfold Config.entry; omega
    · cases he
      refine ⟨⟨by have := z.aligned; have := z.base; unfold Config.entry; omega, rfl, by omega, en.2, by omega⟩, fun p f u hu => ?_⟩
      refine store_free z b.slots en.2 (by omega) (fun key l => ?_) (fun key l _ _ _ _ tb => ?_) (b.where_ p f) hu
      · have := nst key l; unfold Config.entry; omega
      · have := areas z l.1.1 hn tb; omega
  exact b1.rings z hb (b1.stage.busy (.inr hp)).2.2 (b1.stage.settled (by rw [hp]; decide)) now rest due (.inr (.inl ⟨live, .inl rfl⟩))
    (fun _ => ⟨d1, d2, by have := (b1.stage.draw hp).2.2.2; rwa [show s.step = c.pieces by omega] at this, fun k hk => wrote_same (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)⟩) nofun nofun

theorem relinked_slots (s : State) (key link k : Nat) : Like (s.slots k) ((s.relink key link).slots k) ∧
    ((s.relink key link).slots k).mark = (s.slots k).mark := by
  unfold State.relink State.put
  by_cases h : k = key
  · subst h; simp only [ite_true]; exact ⟨⟨_, link, rfl⟩, trivial⟩
  · simp only [h, ite_false]; exact ⟨.rfl_ _, trivial⟩

theorem relinked_owned {key link k : Nat} : Owned c (s.relink key link) k ↔ Owned c s k := by
  unfold Owned State.Taken; rw [(relinked_slots s key link k).2]; rfl

theorem relinked_self (s : State) (key link : Nat) : (s.relink key link).slots key = { s.slots key with link } := by simp [State.relink, State.put]
theorem relinked_other {key link k : Nat} (h : k ≠ key) : (s.relink key link).slots k = s.slots k := by simp [State.relink, State.put, h]

theorem Slots.like (h : Slots c s) (hs : ∀ k, Owned c s' k → Owned c s k ∧ Like (s.slots k) (s'.slots k)) : Slots c s' := by
  constructor
  · intro key o
    obtain ⟨o, m, l, e⟩ := hs key o
    have p := h.placed key o
    rw [e]; exact ⟨⟨p.rings, p.data⟩, p.stream, p.inside, p.two⟩
  · intro i j hi hj ne
    obtain ⟨hi, m, l, e⟩ := hs i hi
    obtain ⟨hj, m', l', e'⟩ := hs j hj
    rw [e, e']; exact h.clear i j hi hj ne

theorem Slots.relink (h : Slots c s) (key link : Nat) : Slots c (s.relink key link) := h.like fun k o => ⟨relinked_owned.mp o, (relinked_slots s key link k).1⟩

/-- **A device gets its memory:** the SMMU has forgotten what was there before, and the entry becomes valid. -/
theorem Base.opens (z : c.Sizes) (b : Base c s t) (hb : s.bell = 0 ∨ s.bell = 4) (hp : s.phase = settling) (now rest due : Nat) :
    Base c { s.relink s.key 1 with phase := opening, bell := 4 - s.bell, now, rest, due }
      (.write ordersEnd (4 - s.bell) :: .store (c.entry (s.slots s.key).stream) [valid] 0 :: .read ordersDone s.bell :: t) := by
  have g := b.stage
  have fl : Flushes (.read ordersDone s.bell) t := (g.ordered (.inr (.inl hp))).flushes
  have i := (g.ordered (.inr (.inl hp))).idle
  obtain ⟨d1, d2, d3, d4⟩ := g.settle hp
  have b1 := b.told z (e := .read ordersDone s.bell) trivial
  have g1 := b1.stage
  have ao := g1.aimed (by rw [hp]; decide)
  obtain ⟨l1, l2, l3⟩ := g1.live (by unfold Live; rw [hp]; decide)
  have px := b.slots.placed _ d1
  have pl := z.places d1.1
  have hn := px.stream
  have ne : ∀ key, Linked c s key → s.key ≠ key := fun key l e => l.2 (e ▸ d2)
  have nst : ∀ key, Linked c s key → (s.slots key).stream ≠ (s.slots s.key).stream := fun key l => Ne.symm (b.slots.clear _ _ d1 l.1 (ne key l)).1
  have en : c.entry (s.slots s.key).stream + 64 ≤ c.orders ∧ c.table ≤ c.entry (s.slots s.key).stream := by
    have := d1.1; unfold Config.entry; omega
  have keeps := store_keeps (a := c.entry (s.slots s.key).stream) (ws := [valid]) (l := 0) ⟨ao, i, l1⟩ (by simp only [List.length_singleton]; omega)
  -- The devices that the SMMU knows from now on.
  have lk : ∀ k, Linked c { s.relink s.key 1 with phase := running } k → k = s.key ∨ k ≠ s.key ∧ Linked c s k := fun k l => by
    by_cases x : k = s.key
    · exact .inl x
    · refine .inr ⟨x, relinked_owned.mp l.1, ?_⟩
      have := l.2
      rwa [show ({ s.relink s.key 1 with phase := running } : State).slots k = s.slots k from relinked_other x] at this
  have sf : ({ s.relink s.key 1 with phase := running } : State).slots s.key = { s.slots s.key with link := 1 } := relinked_self ..
  have ot : ∀ {k}, k ≠ s.key → ({ s.relink s.key 1 with phase := running } : State).slots k = s.slots k := fun h => relinked_other h
  have ln : ∀ k, Linked c s k → Linked c { s.relink s.key 1 with phase := running } k ∧ Like (s.slots k) (({ s.relink s.key 1 with phase := running } : State).slots k) :=
    fun k l => ⟨⟨relinked_owned.mpr l.1, by rw [ot (Ne.symm (ne k l))]; exact l.2⟩, (relinked_slots s s.key 1 k).1⟩
  have b2 : Base c { s.relink s.key 1 with phase := running } (.store (c.entry (s.slots s.key).stream) [valid] 0 :: .read ordersDone s.bell :: t) := by
    refine b1.step z (stage_running keeps.1 (g1.steps z (by rw [hp]; decide) nofun) (g1.sure.stays keeps.1.1) keeps.2.1 keeps.2.2 ?_ ?_ rfl) (b.slots.like fun k o => ⟨relinked_owned.mp o, (relinked_slots s s.key 1 k).1⟩) nofun
      (fun a ws l he => ?_) fun p _ h _ => h.mono ln
    · refine ⟨fun key l => ?_, fun key l v hv => ?_, fun key l => ?_, fun n h1 h2 => ?_⟩
      · rcases lk key l with rfl | ⟨x, l'⟩
        · rw [sf]
          intro k h1 h2
          have := flushed_only fl (d4 k h2)
          have e : (c.words s.key void).getD k 0 = (c.words s.key valid).getD k 0 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
            rfl
          rw [e] at this
          exact this.stays (entry_miss (by decide) h2 (.inr h1))
        · rw [ot x]
          exact (l2.entry key l').stays fun k _ hk => entry_miss (by decide) hk (.inl (nst key l'))
      · rcases lk key l with rfl | ⟨x, l'⟩
        · rw [sf] at hv
          rcases held_stored hv with hv | hv
          · exact .inl hv
          · exact .inr (flushed_only fl (d4 0 (by decide)) v hv)
        · rw [ot x] at hv
          exact l2.first key l' v (held_before (entry_miss (k := 0) (by decide) (by decide) (.inl (nst key l'))) hv)
      · rcases lk key l with rfl | ⟨x, l'⟩
        · rw [sf]
          exact (d3.sure z fl).stays fun _ _ _ _ i tb hi => entry_table z d1.1 hn tb (by decide) hi
        · rw [ot x]
          exact (l2.tables key l').stays fun _ _ _ _ i tb hi => entry_table z l'.1.1 hn tb (by decide) hi
      · have x : (s.slots s.key).stream ≠ n := by
          have := h2 s.key ⟨relinked_owned.mpr d1, by rw [sf]; exact Nat.one_ne_zero⟩
          rwa [sf] at this
        refine (l2.blank n h1 fun key l e => h2 key (ln key l).1 ?_).stays (entry_miss (k := 0) (by decide) (by decide) (.inl (Ne.symm x)))
        rw [ot (Ne.symm (ne key l))]; exact e
    · intro key l h2
      rcases lk key l with rfl | ⟨x, l'⟩
      · rw [sf] at h2; exact absurd h2 (show ¬ 1 = 2 by decide)
      · rw [ot x] at h2 ⊢
        exact (misses_wrote (entry_miss (k := 0) (by decide) (by decide) (.inl (nst key l')))).mpr (l3 key l' h2)
    · cases he
      refine ⟨⟨by have := z.aligned; have := z.base; unfold Config.entry; omega, rfl, by decide, en.2, by omega⟩, fun p f u hu => ?_⟩
      refine store_free z b.slots en.2 (by simp only [List.length_singleton]; omega) (fun key l => ?_) (fun key l _ _ _ _ tb => ?_) (b1.where_ p f) hu
      · have := nst key l; simp only [List.length_singleton]; unfold Config.entry; omega
      · have := areas z l.1.1 hn tb; simp only [List.length_singleton]; omega
  exact b2.rings z hb (b2.stage.busy (.inl rfl)).2.2 (b2.stage.settled (show ¬ Changing running by decide)) now rest due (.inr (.inl ⟨(show 3 ≤ 4 ∧ 4 ≤ 8 by decide), .inr (.inl rfl)⟩)) nofun
    (fun _ => ⟨relinked_owned.mpr d1, by
      show (({ s.relink s.key 1 with phase := running } : State).slots s.key).link = 1
      rw [sf], by
      show Trace.Wrote _ (c.entry (({ s.relink s.key 1 with phase := running } : State).slots s.key).stream) valid
      rw [sf]; exact wrote_same (k := 0) rfl⟩) nofun

/-- **A device is told off:** its entry is not valid any more. -/
theorem Base.cuts (z : c.Sizes) (b : Base c s t) (hb : s.bell = 0 ∨ s.bell = 4) (hp : s.phase = running) {key : Nat} (o : Owned c s key) (now rest due : Nat)
    (hl : (s.slots key).link ≠ 0) :
    Base c { s.relink key 1 with phase := cutting, bell := 4 - s.bell, now, rest, due, key }
      (.write ordersEnd (4 - s.bell) :: .store (c.entry (s.slots key).stream) [void] 0 :: t) := by
  have g := b.stage
  obtain ⟨live, ao, i⟩ := g.busy (.inl hp)
  obtain ⟨l1, l2, l3⟩ := g.live live
  have px := b.slots.placed _ o
  have pl := z.places o.1
  have ok := o.1
  have hn := px.stream
  have lself : Linked c s key := ⟨o, hl⟩
  have nst : ∀ k, Linked c s k → k ≠ key → (s.slots k).stream ≠ (s.slots key).stream := fun k l n => (b.slots.clear _ _ l.1 o n).1
  have en : c.entry (s.slots key).stream + 64 ≤ c.orders ∧ c.table ≤ c.entry (s.slots key).stream := by unfold Config.entry; omega
  have keeps := store_keeps (a := c.entry (s.slots key).stream) (ws := [void]) (l := 0) ⟨ao, i, l1⟩ (by simp only [List.length_singleton]; omega)
  have sf : ({ s.relink key 1 with key } : State).slots key = { s.slots key with link := 1 } := relinked_self ..
  have ot : ∀ {k}, k ≠ key → ({ s.relink key 1 with key } : State).slots k = s.slots k := fun h => relinked_other h
  have same : Same c s { s.relink key 1 with key } := fun k => by
    refine ⟨?_, fun _ => (relinked_slots s key 1 k).1⟩
    by_cases x : k = key
    · subst x; exact ⟨fun _ => lself, fun _ => ⟨relinked_owned.mpr o, by rw [sf]; exact Nat.one_ne_zero⟩⟩
    · exact ⟨fun l => ⟨relinked_owned.mp l.1, by have := l.2; rwa [ot x] at this⟩, fun l => ⟨relinked_owned.mpr l.1, by rw [ot x]; exact l.2⟩⟩
  have b2 : Base c { s.relink key 1 with key } (.store (c.entry (s.slots key).stream) [void] 0 :: t) := by
    refine b.step z (stage_running keeps.1 (g.steps z (by rw [hp]; decide) nofun) (g.sure.stays keeps.1.1) keeps.2.1 keeps.2.2 ?_ ?_ hp) (b.slots.like fun k o => ⟨relinked_owned.mp o, (relinked_slots s key 1 k).1⟩) nofun
      (fun a ws l he => ?_) fun p _ h _ => same.ours h
    · refine ⟨fun k l => ?_, fun k l v hv => ?_, fun k l => ?_, fun n h1 h2 => ?_⟩
      · have l := (same k).1.mp l
        obtain ⟨m', k', q⟩ := (same k).2 l
        rw [q]
        exact (l2.entry k l).stays fun j h1 hj => entry_miss (by decide) hj (.inr h1)
      · have l := (same k).1.mp l
        by_cases x : k = key
        · subst x
          rw [sf] at hv
          rcases held_stored hv with hv | hv
          · exact .inr hv
          · exact l2.first k lself v hv
        · rw [ot x] at hv
          exact l2.first k l v (held_before (entry_miss (k := 0) (by decide) (by decide) (.inl (nst k l x))) hv)
      · have l := (same k).1.mp l
        obtain ⟨m', k', q⟩ := (same k).2 l
        rw [q]
        exact (l2.tables k l).stays fun _ _ _ _ i tb hi => entry_table z l.1.1 hn tb (by decide) hi
      · have x : (s.slots key).stream ≠ n := by
          have := h2 key ((same key).1.mpr lself)
          rwa [sf] at this
        refine (l2.blank n h1 fun k l e => ?_).stays (entry_miss (k := 0) (by decide) (by decide) (.inl (Ne.symm x)))
        have r := h2 k ((same k).1.mpr l)
        obtain ⟨m', k', q⟩ := (same k).2 l
        rw [q] at r; exact r e
    · intro k l h2
      have l := (same k).1.mp l
      by_cases x : k = key
      · subst x; rw [sf] at h2; exact absurd h2 (show ¬ 1 = 2 by decide)
      · rw [ot x] at h2 ⊢
        exact (misses_wrote (entry_miss (k := 0) (by decide) (by decide) (.inl (nst k l x)))).mpr (l3 k l h2)
    · cases he
      refine ⟨⟨by have := z.aligned; have := z.base; unfold Config.entry; omega, rfl, by decide, en.2, by omega⟩, fun p f u hu => ?_⟩
      refine store_free z b.slots en.2 (by simp only [List.length_singleton]; omega) (fun k l => ?_) (fun k l _ _ _ _ tb => ?_) (b.where_ p f) hu
      · simp only [List.length_singleton]
        by_cases x : k = key
        · subst x; omega
        · have := nst k l x; unfold Config.entry; omega
      · have := areas z l.1.1 hn tb; simp only [List.length_singleton]; omega
  exact b2.rings z hb (b2.stage.busy (.inl hp)).2.2 (b2.stage.settled (show ¬ Changing s.phase by rw [hp]; decide)) now rest due (.inr (.inl ⟨live, .inr (.inr rfl)⟩)) nofun nofun fun _ => ⟨relinked_owned.mpr o, by rw [sf], by
    rw [sf]; exact wrote_same (k := 0) rfl⟩

end OdoDrive.Smmu
