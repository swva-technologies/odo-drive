-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Theorems.Good

/-!
# The steps of the driver of an SMMU keep its facts: registers and tables

Each theorem is about one event: a store or a write to a register. None is about requests.
-/

namespace OdoDrive.Smmu

variable {c : Config} {s s' : State} {t : Trace} {e : Event}

/-! ## Stores miss what is in use -/

theorem entry_miss {n i k : Nat} {ws : List Nat} {l : Nat} (hw : ws.length ≤ 16) (hk : k < 16) (h : i ≠ n ∨ ws.length ≤ k) :
    Misses (.store (c.entry n) ws l) (c.entry i + 4 * k) := by
  intro a ws' l' he
  cases he
  unfold Config.entry; omega

/-- Where the entries are, and where everything else is. -/
theorem areas (z : c.Sizes) {key n : Nat} (hk : key < c.devices) (hn : n < 2 ^ c.depth) {level first base count : Nat} {x : Slot}
    (tb : TableOf c key x level first base count) : c.entry n + 64 ≤ base ∧ base + 8 * count ≤ c.orders := by
  have := tb.place z
  have := z.places hk
  unfold Config.entry; omega

/-- A store to an entry misses every table. -/
theorem entry_table (z : c.Sizes) {key n : Nat} (hk : key < c.devices) (hn : n < 2 ^ c.depth) {level first base count i : Nat} {x : Slot}
    (tb : TableOf c key x level first base count) {ws : List Nat} {l : Nat} (hw : ws.length ≤ 16) (_ : i < count) :
    Misses (.store (c.entry n) ws l) (base + 8 * i) ∧ Misses (.store (c.entry n) ws l) (base + 8 * i + 4) := by
  have := areas z hk hn tb
  constructor <;> (intro a ws' l' he; cases he; omega)

/-- The tables of two devices share nothing. -/
theorem spot_table (z : c.Sizes) {key other n : Nat} (hk : key < c.devices) (ho : other < c.devices) (ne : key ≠ other) (hn : n < c.pieces)
    {level first base count : Nat} {x : Slot} (tb : TableOf c other x level first base count) :
    c.spot key n + 64 ≤ base ∨ base + 8 * count ≤ c.spot key n := by
  have h1 := tb.place z
  have h2 := (spot_place z hk hn).2
  have h3 := z.places hk
  have h4 := z.places ho
  have h5 := roots_apart (c := c) ne
  omega

theorem eight_length (key : Nat) (x : Slot) (level p : Nat) : (c.eight key x level p).length = 16 := rfl

/-- **A store where nothing is that the SMMU has.** -/
theorem store_free (z : c.Sizes) (sl : Slots c s) {a n : Nat} (h1 : c.table ≤ a) (h2 : a + n ≤ c.orders)
    (hE : ∀ key, Linked c s key → a + n ≤ c.entry (s.slots key).stream + 4 ∨ c.entry (s.slots key).stream + 64 ≤ a)
    (hT : ∀ key, Linked c s key → ∀ level first base count, TableOf c key (s.slots key) level first base count → a + n ≤ base ∨ base + 8 * count ≤ a)
    {p : Place} (o : Ours c s p) {u : Span} (hu : (hardware c.chip).Uses t p u) : Span.Apart ⟨a, n⟩ u := by
  cases p with
  | orders base => cases o; cases hu; exact .inr (.inr (.inl h2))
  | streams => exact hu.elim
  | entry stream address name =>
    obtain ⟨key, l, rfl, rfl, -⟩ := o
    cases hu
    have := hE key l
    refine .inr (.inr ?_)
    show a + n ≤ _ ∨ _ + 4 + 60 ≤ a
    omega
  | table stream level first base count =>
    obtain ⟨key, l, -, tb⟩ := o
    cases hu
    exact .inr (.inr (hT key l _ _ _ _ tb))
  | page stream first base size write =>
    cases hu
    have f := o.fine z fun key l => sl.placed key l.1
    have f : c.data.start ≤ base ∧ _ := f
    have d := z.data.2.2
    have r := z.room
    unfold Span.Apart at *
    have e : c.memory.grant.rings.start = c.table := rfl
    simp only [Named]
    omega

/-! ## Filling -/

/-- **A store while the SMMU is nowhere.** -/
theorem Base.fills (z : c.Sizes) (b : Base c s t) (hp : s.phase = filling) {a : Nat} {ws : List Nat} (hs : Stores c a ws 0) (now rest due : Nat)
    (hf : s.step + 1 ≤ 2 ^ c.depth + 1 ∧ Zeroed c (.store a ws 0 :: t) (s.step + 1) ∧ (s.step + 1 = 2 ^ c.depth + 1 → Orders c (.store a ws 0 :: t))) :
    Base c { s with step := s.step + 1, now, rest, due } (.store a ws 0 :: t) := by
  have g := b.stage
  have aw := g.away hp
  have sd := g.steady (by rw [hp]; decide)
  have o := (g.off (.inl hp)).stays (e := .store a ws 0) nofun
  have qt := (g.quiet (.inl hp)).stays o rfl
  have sd := sd.stays (e := .store a ws 0) nofun
  have on := g.off_next z hp o sd qt (silent_right nofun)
  refine b.step z ?_ ⟨b.slots.placed, b.slots.clear⟩ nofun (fun a' ws' l he => ?_) fun p f => absurd f (aw p)
  · have no : ∀ x, x ≠ filling → s.phase ≠ x := fun x hx h => hx (h.symm.trans hp)
    exact {
      phases := g.phases, past := on.1, settled := fun _ => sd.2, off := fun _ => o
      away := fun _ => on.2
      fill := fun _ => hf, aimed := fun h => absurd hp h
      sure := qt.sure, quiet := fun _ => qt, again := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim
      ending := fun h => absurd (Nat.le_trans h.1 (Nat.le_of_eq hp)) (by decide), left := fun h => absurd h (no _ (by decide))
      queue := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim, none := g.none
      idle := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
      ordered := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
      live := fun h => by have h : Live s := h; unfold Live at h; rw [hp] at h; exact absurd h.1 (by decide)
      draw := fun h => absurd h (no _ (by decide)), settle := fun h => absurd h (no _ (by decide))
      open_ := fun h => absurd h (no _ (by decide)), cut := fun h => absurd h (no _ (by decide)) }
  · cases he; exact ⟨hs, fun p f => absurd f (aw p)⟩

theorem zeroed_more {n : Nat} (h : Zeroed c t n) : Zeroed c (.store (c.entry n) zeros 0 :: t) (n + 1) := by
  intro i h1 h2 k hk
  by_cases e : i = n
  · subst e
    refine wrote_same ?_
    revert k; decide
  · exact (misses_wrote (entry_miss (by decide) hk (.inl e))).mpr (h i (by omega) h2 k hk)

theorem orders_written (t : Trace) : Orders c (.store c.orders flush 0 :: t) := by
  intro k hk
  refine wrote_same ?_
  revert k; decide

/-! ## Writing registers -/

/-- A register while the SMMU is off. -/
theorem Base.aims (z : c.Sizes) (b : Base c s t) (hp : s.phase = filling) {r v : Nat} (hr : r ≠ control) (hk : Known r) (hb : r ≠ bypass)
    (hi : r ≠ interrupts) : Base c s (.write r v :: t) := by
  have g := b.stage
  have aw := g.away hp
  have sd := g.steady (by rw [hp]; decide)
  have o := (g.off (.inl hp)).stays (e := .write r v) fun x h => by cases h; exact hr rfl
  have qt := (g.quiet (.inl hp)).stays o rfl
  have wr := off_right (g.steady (by rw [hp]; decide)).2 (fun x hx => ((g.off (.inl hp)) x).mp hx) hb hi v
  have sd := sd.stays (e := .write r v) fun x h => by cases h; exact hr rfl
  have on := g.off_next z hp o sd qt wr
  refine b.step z ?_ b.slots (fun r' v' he => by cases he; exact hk) nofun fun p f => absurd f (aw p)
  have no : ∀ x, x ≠ filling → s.phase ≠ x := fun x hx h => hx (h.symm.trans hp)
  exact {
    phases := g.phases, past := on.1, settled := fun _ => sd.2, off := fun _ => o
    away := fun _ => on.2
    fill := fun h => ⟨(g.fill h).1, (g.fill h).2.1.stays nofun, fun y => ((g.fill h).2.2 y).stays nofun⟩, aimed := fun h => absurd hp h
    sure := qt.sure, quiet := fun _ => qt, again := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim
    ending := fun h => absurd (Nat.le_trans h.1 (Nat.le_of_eq hp)) (by decide), left := fun h => absurd h (no _ (by decide))
    queue := fun h => (h.elim (no _ (by decide)) (no _ (by decide))).elim, none := g.none
    idle := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    ordered := fun h => by rcases h with h | h | h | h | h <;> exact absurd h (no _ (by decide))
    live := fun h => by unfold Live at h; rw [hp] at h; exact absurd h.1 (by decide)
    draw := fun h => absurd h (no _ (by decide)), settle := fun h => absurd h (no _ (by decide))
    open_ := fun h => absurd h (no _ (by decide)), cut := fun h => absurd h (no _ (by decide)) }

/-- **The SMMU takes orders.** -/
theorem Base.begins (z : c.Sizes) (b : Base c s t) (hp : s.phase = filling) (hs : ¬ s.step < 2 ^ c.depth) (hs' : s.step ≠ 2 ^ c.depth) (now rest due : Nat) :
    Base c { s with phase := starting, bell := 0, now, rest, due } (added (begin_ c s).2.1 ++ t) := by
  have b1 := b.aims z hp (r := attributes) (v := if c.cached then 0xd75 else 0) (by decide) (by decide) (by decide) (by decide)
  have b2 := b1.aims z hp (r := options) (v := 4) (by decide) (by decide) (by decide) (by decide)
  have b3 := b2.aims z hp (r := streamsLow) (v := low c.table) (by decide) (by decide) (by decide) (by decide)
  have b4 := b3.aims z hp (r := streamsHigh) (v := high c.table) (by decide) (by decide) (by decide) (by decide)
  have b5 := b4.aims z hp (r := streamsSize) (v := c.depth) (by decide) (by decide) (by decide) (by decide)
  have b6 := b5.aims z hp (r := ordersLow) (v := low c.orders + 2) (by decide) (by decide) (by decide) (by decide)
  have b7 := b6.aims z hp (r := ordersHigh) (v := high c.orders) (by decide) (by decide) (by decide) (by decide)
  have b8 := b7.aims z hp (r := ordersEnd) (v := 0) (by decide) (by decide) (by decide) (by decide)
  have b9 := b8.aims z hp (r := ordersDone) (v := 0) (by decide) (by decide) (by decide) (by decide)
  have g := b9.stage
  have f := g.fill hp
  show Base c _ (.write control c.queue :: .write ordersDone 0 :: .write ordersEnd 0 :: .write ordersHigh (high c.orders) :: .write ordersLow (low c.orders + 2) ::
    .write streamsSize c.depth :: .write streamsHigh (high c.table) :: .write streamsLow (low c.table) :: .write options 4 ::
    .write attributes (if c.cached then 0xd75 else 0) :: t)
  have id8 : Idle (.write ordersDone 0 :: .write ordersEnd 0 :: .write ordersHigh (high c.orders) :: .write ordersLow (low c.orders + 2) ::
      .write streamsSize c.depth :: .write streamsHigh (high c.table) :: .write streamsLow (low c.table) :: .write options 4 ::
      .write attributes (if c.cached then 0xd75 else 0) :: t) 0 := ⟨[], _, 0, .inl rfl, (set_write _ _).is, nofun⟩
  have ne : ∀ {r r' v : Nat}, r' ≠ r → ∀ x, Event.write r' v ≠ .write r x := fun h x he => by cases he; exact h rfl
  have aimed : Aimed c (.write control c.queue :: .write ordersDone 0 :: .write ordersEnd 0 :: .write ordersHigh (high c.orders) :: .write ordersLow (low c.orders + 2) ::
      .write streamsSize c.depth :: .write streamsHigh (high c.table) :: .write streamsLow (low c.table) :: .write options 4 ::
      .write attributes (if c.cached then 0xd75 else 0) :: t) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact ((((((((set_write _ _).stays (ne (by decide))).stays (ne (by decide))).stays (ne (by decide))).stays (ne (by decide))).stays (ne (by decide))).stays
        (ne (by decide)))).stays (ne (by decide))
    · exact (((((((set_write _ _).stays (ne (by decide))).stays (ne (by decide))).stays (ne (by decide))).stays (ne (by decide))).stays (ne (by decide)))).stays (ne (by decide))
    · exact ((((((set_write _ _).stays (ne (by decide))).stays (ne (by decide))).stays (ne (by decide))).stays (ne (by decide)))).stays (ne (by decide))
    · exact (((((set_write _ _).stays (ne (by decide))).stays (ne (by decide))).stays (ne (by decide)))).stays (ne (by decide))
    · exact ((((set_write _ _).stays (ne (by decide))).stays (ne (by decide)))).stays (ne (by decide))
  have qt := (g.quiet (.inl hp)).stays (e := .write control c.queue) (set_write _ _) (queue_off c)
  refine b9.step z ?_ ⟨b.slots.placed, b.slots.clear⟩ (fun r v he => by cases he; decide) nofun fun p a => absurd a (g.away hp p)
  exact {
    phases := by show 1 ≤ 12; decide
    past := g.next z ((g.steady (by rw [hp]; decide)).changes _) (control_right _), settled := fun h => absurd (.inl rfl) h
    off := nofun, away := nofun, fill := nofun
    aimed := fun _ => ⟨aimed, (f.2.2 (by have := f.1; omega)).stays nofun⟩
    sure := qt.sure, quiet := fun _ => qt, again := nofun, ending := fun h => absurd h.1 (show ¬ 9 ≤ 1 by decide), left := nofun
    queue := fun _ => ⟨set_write _ _, fun i h1 h2 => f.2.1 i (by have := f.1; omega) h2⟩
    none := fun _ => b.stage.none (.inl hp)
    idle := fun _ => id8.stays fun r v he => by cases he; decide
    ordered := by rintro (h | h | h | h | h) <;> cases h
    live := fun h => absurd h.1 (show ¬ 3 ≤ 1 by decide)
    draw := nofun, settle := nofun, open_ := nofun, cut := nofun }

/-- The driver gives the orders of a flush. -/
theorem rings (z : c.Sizes) (a : Aimed c t) (o : Orders c t) (i : Idle t s.bell) (hb : s.bell = 0 ∨ s.bell = 4) {v : Nat} (h : Register t control v) (b : bit v 3) :
    Ordered (.write ordersEnd (4 - s.bell) :: t) (4 - s.bell) :=
  ⟨s.bell, by rcases hb with h | h <;> rw [h], [], t, c.orders, rfl, nofun, i, by rcases hb with h | h <;> rw [h] <;> decide, by decide, Nat.le_refl _,
    by rcases hb with h | h <;> rw [h], a.queue z h b, fun k hk j hj => by
      have hk' : (s.bell + k) % 4 = k := by rcases hb with h | h <;> rw [h] <;> omega
      rw [hk', show c.orders + 16 * k + 4 * j = c.orders + 4 * (4 * k + j) by omega]
      exact o _ (by omega)⟩

/-- **The doorbell for a flush.** The new phase is one that waits for it. -/
theorem Base.rings (z : c.Sizes) (b : Base c s t) (hb : s.bell = 0 ∨ s.bell = 4) (hi : Idle t s.bell) (se : Settled t) (now rest due : Nat) {phase : Nat}
    (hp : s.phase = starting ∧ phase = clearing ∨ Live s ∧ (phase = settling ∨ phase = opening ∨ phase = cutting) ∨ s.phase = resuming ∧ phase = emptying)
    (settle : phase = settling → Owned c s s.key ∧ (s.slots s.key).link = 0 ∧ Drawn c t s.key (s.slots s.key) c.pieces ∧
      ∀ k, k < 16 → t.Wrote (c.entry (s.slots s.key).stream + 4 * k) ((c.words s.key void).getD k 0))
    (open_ : phase = opening → Owned c s s.key ∧ (s.slots s.key).link = 1 ∧ t.Wrote (c.entry (s.slots s.key).stream) valid)
    (cut : phase = cutting → Owned c s s.key ∧ (s.slots s.key).link = 1 ∧ t.Wrote (c.entry (s.slots s.key).stream) void) :
    Base c { s with phase, bell := 4 - s.bell, now, rest, due } (.write ordersEnd (4 - s.bell) :: t) := by
  have g := b.stage
  have w : NoStore (.write ordersEnd (4 - s.bell)) := nofun
  have ph : s.phase ≠ filling := by
    rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; decide
    · unfold Live at h; simp only [filling]; omega
    · rw [h]; decide
  obtain ⟨a, o⟩ := g.aimed ph
  have run : ∃ v, Register t control v ∧ bit v 3 := by
    rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨_, (g.queue (.inl h)).1.is, by rcases queue_says c with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] <;> decide⟩
    · exact ⟨_, (g.live h).1.is, by rcases queue_says c with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] <;> decide⟩
    · exact ⟨_, (g.again (.inl h)).is, by rcases queue_says c with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] <;> decide⟩
  obtain ⟨v, h1, h2⟩ := run
  have ord := Smmu.rings z a o hi hb h1 h2
  have ne : ∀ r, r ≠ ordersEnd → ∀ x, Event.write ordersEnd (4 - s.bell) ≠ .write r x := fun r h x he => by cases he; exact h rfl
  have a' : Aimed c (.write ordersEnd (4 - s.bell) :: t) := a.stays fun r v he => by cases he; exact .inr (.inl rfl)
  have o' : Orders c (.write ordersEnd (4 - s.bell) :: t) := o.stays fun _ _ => w.misses _
  have same : Same c s { s with phase, bell := 4 - s.bell, now, rest, due } := .of_eq rfl rfl
  refine b.step z ?_ ⟨b.slots.placed, b.slots.clear⟩ (fun r v he => by cases he; decide) nofun fun p _ h _ => same.ours h
  have sr := g.sure.stays a'
  have sd := Steady.stays ⟨g.patient, se⟩ (ne control (by decide))
  have wr : ¬ Wrong t (.write ordersEnd (4 - s.bell)) := by
    rw [show 4 - s.bell = (s.bell + 4) % 8 by rcases hb with h | h <;> rw [h]]
    exact adds_right hi (by rcases hb with h | h <;> rw [h] <;> decide) (by decide) (Nat.le_refl _)
  have pa := g.next z sd.1 wr
  rcases hp with ⟨h, rfl⟩ | ⟨h, h'⟩ | ⟨h, rfl⟩
  · obtain ⟨q1, q2⟩ := g.queue (.inl h)
    exact {
      phases := by show 2 ≤ 12; decide
      past := pa, settled := fun _ => sd.2
      off := by rintro (h | h | h) <;> cases h
      away := nofun, fill := nofun, aimed := fun _ => ⟨a', o'⟩
      sure := sr, quiet := fun _ => (g.quiet (.inr (.inl h))).stays (q1.stays (ne _ (by decide))) (queue_off c)
      again := by rintro (h | h) <;> cases h
      ending := fun h => absurd h.1 (show ¬ 9 ≤ 2 by decide), left := nofun
      queue := fun _ => ⟨q1.stays (ne _ (by decide)), q2.stays w⟩
      none := fun _ => g.none (.inr (.inl h))
      idle := by rintro (h | h | h | h | h) <;> cases h
      ordered := fun _ => ord
      live := fun h => absurd h.1 (show ¬ 3 ≤ 2 by decide)
      draw := nofun, settle := nofun, open_ := nofun, cut := nofun }
  · obtain ⟨l1, l2, l3⟩ := g.live h
    have no : phase ≠ filling ∧ phase ≠ halting ∧ phase ≠ starting ∧ phase ≠ clearing ∧ phase ≠ enabling ∧ phase ≠ running ∧ phase ≠ drawing ∧ phase < 9 := by
      rcases h' with rfl | rfl | rfl <;> decide
    have rs : phase ≠ resting := Nat.ne_of_lt (Nat.lt_trans no.2.2.2.2.2.2.2 (by decide))
    have r1 : phase ≠ resuming := Nat.ne_of_lt (Nat.lt_trans no.2.2.2.2.2.2.2 (by decide))
    have r2 : phase ≠ emptying := Nat.ne_of_lt (Nat.lt_trans no.2.2.2.2.2.2.2 (by decide))
    exact {
      phases := by show phase ≤ 12; omega
      past := pa, settled := fun _ => sd.2
      off := fun h => (h.elim no.1 (·.elim no.2.1 rs)).elim
      away := fun h => absurd h no.1, fill := fun h => absurd h no.1, aimed := fun _ => ⟨a', o'⟩
      sure := sr, quiet := fun h => (h.elim no.1 (·.elim no.2.2.1 (·.elim no.2.2.2.1 rs))).elim
      again := fun h => (h.elim r1 r2).elim
      ending := fun h => absurd h.1 (Nat.not_le.mpr no.2.2.2.2.2.2.2), left := fun h => absurd h rs
      queue := fun h => (h.elim no.2.2.1 no.2.2.2.1).elim
      none := fun h => (h.elim no.1 (·.elim no.2.2.1 (·.elim no.2.2.2.1 (·.elim no.2.2.2.2.1 rs)))).elim
      idle := fun h => (h.elim no.2.2.1 (·.elim no.2.2.2.2.1 (·.elim no.2.2.2.2.2.1 (·.elim no.2.2.2.2.2.2.1 r1)))).elim
      ordered := fun _ => ord
      live := fun _ => ⟨l1.stays (ne _ (by decide)), l2.quiet same w b.slots, l3⟩
      draw := fun h => absurd h no.2.2.2.2.2.2.1
      settle := fun h => ⟨(settle h).1, (settle h).2.1, (settle h).2.2.1.stays fun _ _ _ _ => w.misses _, (settle h).2.2.2⟩
      open_ := open_, cut := cut }
  · have q := (g.again (.inl h)).stays (ne _ (by decide))
    exact {
      phases := by show 11 ≤ 12; decide
      past := pa, settled := fun _ => sd.2
      off := by rintro (h | h | h) <;> cases h
      away := nofun, fill := nofun, aimed := fun _ => ⟨a', o'⟩
      sure := sr, quiet := by rintro (h | h | h | h) <;> cases h
      again := fun _ => q
      ending := fun _ => (g.ending (by rw [h]; decide)).imp (·.stays q (queue_off c)) (·.quiet same w b.slots)
      left := nofun
      queue := by rintro (h | h) <;> cases h
      none := by rintro (h | h | h | h | h) <;> cases h
      idle := by rintro (h | h | h | h | h) <;> cases h
      ordered := fun _ => ord
      live := fun h => absurd h.2 (show ¬ 11 ≤ 8 by decide)
      draw := nofun, settle := nofun, open_ := nofun, cut := nofun }

/-- **The SMMU is let translate,** after it forgot everything. `t` ends with its sign for that. -/
theorem Base.enables (z : c.Sizes) (b : Base c s t) (hp : s.phase = clearing) (now rest due : Nat) :
    Base c { s with phase := enabling, now, rest, due } (.write control (c.queue + 1) :: .read ordersDone s.bell :: t) := by
  have g := b.stage
  have fl : Flushes (.read ordersDone s.bell) t := (g.ordered (.inl hp)).flushes
  have i := (g.ordered (.inl hp)).idle
  have b1 := b.told z (e := .read ordersDone s.bell) trivial
  have g1 := b1.stage
  obtain ⟨a, o⟩ := g1.aimed (by rw [hp]; decide)
  have a2 : Aimed c (.write control (c.queue + 1) :: .read ordersDone s.bell :: t) := a.stays fun r v he => by cases he; exact .inl rfl
  have nn := g.none (.inr (.inr (.inl hp)))
  have nl : ∀ key, ¬ Linked c s key := fun key l => nn key l.1
  have same : Same c s { s with phase := enabling, now, rest, due } := .of_eq rfl rfl
  have m : Mapped c s (.read ordersDone s.bell :: t) := by
    refine ⟨fun key l => absurd l (nl key), fun key l => absurd l (nl key), fun key l => absurd l (nl key), fun n hn _ v hv => ?_⟩
    have := (g.queue (.inr hp)).2 n hn hn 0 (by decide)
    rw [flushed_only fl this v hv]; rfl
  refine b1.step z ?_ ⟨b.slots.placed, b.slots.clear⟩ (fun r v he => by cases he; decide) nofun fun p _ h _ => same.ours h
  exact {
    phases := by show 3 ≤ 12; decide
    past := g1.next z ((g1.steady (by rw [hp]; decide)).changes _) (control_right _), settled := fun h => absurd (.inr (.inl rfl)) h
    off := by rintro (h | h | h) <;> cases h
    away := nofun, fill := nofun, aimed := fun _ => ⟨a2, o.stays nofun⟩
    sure := g1.sure.stays a2, quiet := by rintro (h | h | h | h) <;> cases h
    again := by rintro (h | h) <;> cases h
    ending := fun h => absurd h.1 (show ¬ 9 ≤ 3 by decide), left := nofun
    queue := by rintro (h | h) <;> cases h
    none := fun _ => nn
    idle := fun _ => i.stays fun r v he => by cases he; decide
    ordered := by rintro (h | h | h | h | h) <;> cases h
    live := fun _ => ⟨set_write _ _, m.quiet same nofun b.slots, fun key l => absurd l (nl key)⟩
    draw := nofun, settle := nofun, open_ := nofun, cut := nofun }

end OdoDrive.Smmu
