-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Theorems.Tables

/-!
# Where the SMMU gets, and its devices

`Ours` says for each place that the SMMU may be at what it is in the driver's plan. `walks` shows that a walk leads only to such places, if the registers
and the words of memory are what the driver knows them to be. `reaches_all` is the other direction: a device reaches all that it was lent.
-/

namespace OdoDrive.Smmu

variable {c : Config} {s : State} {t u : Trace} {e : Event}

/-- The SMMU was told of the device at this place. -/
def Linked (c : Config) (s : State) (key : Nat) : Prop := (key < c.devices ∧ s.Taken key) ∧ (s.slots key).link ≠ 0

/-- What a place is in the driver's plan. The addresses of the device at place `key` are kept under the name `key + 1`. -/
def Ours (c : Config) (s : State) : Place → Prop
  | .orders base => base = c.orders
  | .streams base count => base = c.table ∧ count = 2 ^ c.depth
  | .entry stream address name => ∃ key, Linked c s key ∧ (s.slots key).stream = stream ∧ address = c.entry stream ∧ name = key + 1
  | .table name level first base count => ∃ key, Linked c s key ∧ name = key + 1 ∧ TableOf c key (s.slots key) level first base count
  | .page name first base size _ => ∃ key, Linked c s key ∧ name = key + 1 ∧ base = first ∧ (s.slots key).Covers base size

/-! ## What the words may be -/

/-- The entry of a device, but for its first word. -/
def EntrySure (c : Config) (t : Trace) (key stream : Nat) : Prop :=
  ∀ k, 1 ≤ k → k < 16 → Only t (c.entry stream + 4 * k) ((c.words key valid).getD k 0)

/-- The tables of a device. -/
def TablesSure (c : Config) (t : Trace) (key : Nat) (x : Slot) : Prop := ∀ level first base count i, TableOf c key x level first base count → i < count →
  Only t (base + 8 * i) (low (c.descriptor key x level (first + span level * i))) ∧
    Only t (base + 8 * i + 4) (high (c.descriptor key x level (first + span level * i)))

/-- This stream is refused. -/
def Blank (c : Config) (t : Trace) (stream : Nat) : Prop := ∀ v, Held t (c.entry stream) v → bit v 0 = false

/-- **What the driver knows of the tables,** from the time when the SMMU translates. -/
structure Mapped (c : Config) (s : State) (t : Trace) : Prop where
  /-- The entry of a device that the SMMU was told of. Its first word may still be the old one. -/
  entry : ∀ key, Linked c s key → EntrySure c t key (s.slots key).stream
  /-- That first word. -/
  first : ∀ key, Linked c s key → ∀ v, Held t (c.entry (s.slots key).stream) v → v = valid ∨ v = void
  /-- Its tables. -/
  tables : ∀ key, Linked c s key → TablesSure c t key (s.slots key)
  /-- Every other stream is refused. -/
  blank : ∀ stream, stream < 2 ^ c.depth → (∀ key, Linked c s key → (s.slots key).stream ≠ stream) → Blank c t stream

/-- The registers that say where things are. -/
structure Aimed (c : Config) (t : Trace) : Prop where
  /-- The table of streams. -/
  streams : Fixed t streamsLow (low c.table) ∧ Fixed t streamsHigh (high c.table) ∧ Fixed t streamsSize c.depth
  /-- The queue. -/
  orders : Fixed t ordersLow (low c.orders + 2) ∧ Fixed t ordersHigh (high c.orders)

/-- Every walk that may be on its way began in the driver's table of streams. -/
def Sure (c : Config) (t : Trace) : Prop := ∀ lo hi size, Streams t lo hi size → lo = low c.table ∧ hi = high c.table ∧ size = c.depth

theorem Quiet.sure {chip : Chip} (q : Quiet chip t) : Sure c t := fun _ _ _ h => absurd h (q.1 _ _ _)

theorem Sure.stays {e : Event} (h : Sure c t) (a : Aimed c (e :: t)) : Sure c (e :: t) := by
  rintro lo hi size (⟨v, -, -, h1, h2, h3⟩ | ⟨-, x⟩)
  · exact ⟨(a.streams.1 _).mp h1, (a.streams.2.1 _).mp h2, (a.streams.2.2 _).mp h3⟩
  · exact h _ _ _ x

/-- The orders are there. -/
def Orders (c : Config) (t : Trace) : Prop := ∀ k, k < 16 → t.Wrote (c.orders + 4 * k) (flush.getD k 0)

/-! ## Numbers in registers and entries -/

theorem queue_says (c : Config) : (c.queue = 8 ∧ c.chip.ats = false ∨ c.queue = 0x18 ∧ c.chip.ats = true) := by
  unfold Config.queue; cases c.chip.ats <;> simp

theorem queue_off (c : Config) : bit c.queue 0 = false := by rcases queue_says c with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] <;> decide

theorem orders_page (z : c.Sizes) : c.orders % 4096 = 0 := by
  have := z.places (key := 0) z.devices.1
  omega

theorem orders_low (z : c.Sizes) : bits (low c.orders + 2) 0 5 = 2 ∧ wide ((low c.orders + 2) / 64 * 64) (high c.orders % 2 ^ 24) = c.orders := by
  have := orders_page z
  have := z.room
  have := z.top
  unfold bits low high wide; omega

theorem Aimed.queue (z : c.Sizes) (a : Aimed c t) {v : Nat} (h : Register t control v) (b : bit v 3) : Queue t c.orders :=
  ⟨_, _, .inl ⟨v, h, b⟩, a.orders.1.is, a.orders.2.is, (orders_low z).1, (orders_low z).2.symm⟩

/-- The queue that the SMMU may have is the driver's. -/
theorem Aimed.at_queue (z : c.Sizes) (a : Aimed c t) {base : Nat} (q : Queue t base) : base = c.orders := by
  obtain ⟨lo, hi, -, h1, h2, -, rfl⟩ := q
  rw [(a.orders.1 lo).mp h1, (a.orders.2 hi).mp h2, (orders_low z).2]

/-- The kind of an entry. -/
theorem kind_says (z : c.Sizes) : c.kind / 2 ^ 19 = 1 ∧ bits c.kind 14 2 = 0 ∧ bits c.kind 6 2 = 1 ∧ bits c.kind 0 6 = 64 - c.memory.addressBits := by
  have b := z.bits.1
  have h : c.chip.code ≤ 5 := by unfold DmaIsolation.Arm.SmmuV3.Chip.code; repeat' split
                                 all_goals decide
  have h' : (if c.cached then 0x3500 else 0) = 0x3500 ∨ (if c.cached then 0x3500 else 0) = 0 := by cases c.cached <;> simp
  unfold Config.kind bits
  rcases h' with h' | h' <;> rw [h'] <;> omega

/-- An entry of ours is one that is described. -/
theorem ours_plain (z : c.Sizes) {key : Nat} {w : Nat → Nat} (hk : key < c.devices) (h0 : w 0 = valid)
    (h : ∀ k, 1 ≤ k → k < 16 → w k = (c.words key valid).getD k 0) : Plain c.chip w ∧ wide (w 6) (w 7) = c.root key ∧
      2 ^ (34 - bits (w 5) 0 6) = 2 ^ (c.memory.addressBits - 30) := by
  have b := z.bits.1
  have d := z.devices
  obtain ⟨k1, k2, k3, k4⟩ := kind_says z
  have pl := z.places hk
  have tp := z.top
  have rm := z.room
  have h4 : w 4 = key + 1 := h 4 (by decide) (by decide)
  have h5 : w 5 = c.kind := h 5 (by decide) (by decide)
  have h6 : w 6 = low (c.root key) := h 6 (by decide) (by decide)
  have h7 : w 7 = high (c.root key) := h 7 (by decide) (by decide)
  refine ⟨⟨by rw [h0]; decide, by rw [h0]; decide, ?_, by omega, by rw [h5]; exact k1, by rw [h5]; exact k2, by rw [h5]; exact k3, ?_,
    by rw [h6]; unfold low; omega, ?_⟩, ?_, ?_⟩
  · intro k hk m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _ (by decide) (by decide)
  · have := z.bits.2; rw [h5, k4]; omega
  · rw [h7]; unfold high; omega
  · rw [h6, h7, wide_low_high]
  · rw [h5, k4]; congr 1; omega

/-! ## Nothing strange -/

theorem div_mul_self {a b : Nat} (h : a % b = 0) : a / b * b = a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)

/-- Nothing that the SMMU did before now was strange: what runs was never changed in haste, no register was written when it must not be, and
before now its settings were always described. -/
def Calm (chip : Chip) (t : Trace) : Prop :=
  ¬ Hasty t ∧ ¬ Unruly t ∧ ∀ l t', t = l ++ t' → l ≠ [] → ¬ StrangeNow chip t'

theorem calm_first {chip : Chip} : Calm chip [] :=
  ⟨id, id, fun _ _ he hl => absurd (List.append_eq_nil_iff.mp he.symm).1 hl⟩

/-- If its settings are described now too, nothing is strange. -/
theorem Calm.plain {chip : Chip} (h : Calm chip t) (n : ¬ StrangeNow chip t) : ¬ Strange chip t := by
  rintro (⟨l, t', he, x⟩ | x | x)
  · cases l with
    | nil => rw [List.nil_append] at he; subst he; exact n x
    | cons a l => exact h.2.2 _ _ he (List.cons_ne_nil _ _) x
  · exact h.1 x
  · exact h.2.1 x

/-- It stays calm after an event that changes what runs in time and writes no register when it must not. -/
theorem Calm.next {chip : Chip} (h : Calm chip t) (n : ¬ StrangeNow chip t) (pt : ¬ Hasty (e :: t)) (w : ¬ Wrong t e) : Calm chip (e :: t) := by
  refine ⟨pt, fun x => x.elim w h.2.1, fun l t' he hl x => ?_⟩
  cases l with
  | nil => exact hl rfl
  | cons a l =>
    rw [List.cons_append] at he
    obtain ⟨-, he⟩ := List.cons.inj he
    cases l with
    | nil => rw [List.nil_append] at he; subst he; exact n x
    | cons b l => exact h.2.2 _ _ he (List.cons_ne_nil _ _) x

/-- An event that writes no register is never one that must not be. -/
theorem silent_right (h : ∀ r v, e ≠ .write r v) : ¬ Wrong t e := by
  cases e with
  | write r v => exact absurd rfl (h r v)
  | _ => exact id

/-- Neither is a write of what runs. -/
theorem control_right (v : Nat) : ¬ Wrong t (.write control v) := by
  simp [Wrong, Guarded, control, streamsLow, streamsHigh, streamsSize, options, attributes, ordersLow, ordersHigh, ordersDone, bypass,
    interrupts, ordersEnd]

/-- While the SMMU is off, and seen to be off, any register may be written but those for requests and interrupts. -/
theorem off_right (se : Settled t) (h : ∀ v, Register t control v → v = 0) {r : Nat} (hb : r ≠ bypass) (hi : r ≠ interrupts) (v : Nat) :
    ¬ Wrong t (.write r v) := by
  have b : ∀ n, ¬ ∃ x, Register t control x ∧ bit x n := fun n ⟨x, hx, hn⟩ => by rw [h x hx] at hn; simp at hn
  intro x
  rcases x with (⟨-, x⟩ | ⟨-, x⟩ | ⟨-, x⟩) | ⟨x, -⟩ | ⟨x, -⟩ | ⟨-, x⟩
  · exact x se
  · exact b 0 x
  · exact b 3 x
  · exact hb x
  · exact hi x
  · exact x (.inl ⟨fun c hc => by rw [h c hc]; rfl, se⟩)

/-- From where the SMMU is idle, from one to four orders may be added. -/
theorem adds_right {old k : Nat} (i : Idle t old) (ho : old < 8) (h0 : 0 < k) (h4 : k ≤ 4) : ¬ Wrong t (.write ordersEnd ((old + k) % 8)) := by
  intro x
  rcases x with (⟨m, -⟩ | ⟨m, -⟩ | ⟨m, -⟩) | ⟨x, -⟩ | ⟨x, -⟩ | ⟨-, x⟩
  · exact absurd m (by decide)
  · exact absurd m (by decide)
  · exact absurd m (by decide)
  · exact absurd x (by decide)
  · exact absurd x (by decide)
  · exact x (.inr ⟨old, k, i, ho, h0, h4, rfl⟩)

/-- The orders are harmless. -/
theorem flush_harmless (o : Orders c t) {k : Nat} {w : Nat → Nat} (hk : k < 4) (h : Order t c.orders k w) : Harmless w := by
  have e : w 0 = flush.getD (4 * k) 0 := by
    have := o (4 * k) (by omega)
    rw [show c.orders + 4 * (4 * k) = c.orders + 16 * k + 4 * 0 by omega] at this
    exact wrote_word this (h 0 (by decide))
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  unfold Harmless
  rcases this with rfl | rfl | rfl | rfl <;> rw [e] <;> decide

/-- **With these settings what the SMMU does now is described.** Its queue is the driver's, with the orders of a flush, whenever it may run. -/
theorem calm_now (z : c.Sizes) {w : Nat} (h : Fixed u control w) (hw : w = 0 ∨ w = c.queue ∨ w = c.queue + 1)
    (a : ((∃ v, Register u control v ∧ bit v 3) ∨ ¬ Settled u) → Aimed c u ∧ Orders c u) : ¬ StrangeNow c.chip u := by
  have ch := z.chip
  rintro (hp | ho | ⟨v, hv, h0, h1⟩ | ⟨v, lo, hv, b3, hl, h2⟩ | ⟨base, k, w', q, hk, ho, hh⟩)
  · rw [ch.1] at hp; cases hp
  · omega
  · rw [(h v).mp hv] at h1 h0
    rcases hw with hw | hw
    · exact h0 hw
    rcases queue_says c with ⟨q, ats⟩ | ⟨q, ats⟩ <;> rcases hw with rfl | rfl <;> rw [q, ats] at h1 <;> revert h1 <;> decide
  · obtain ⟨a, -⟩ := a (.inl ⟨v, hv, b3⟩)
    rw [(a.orders.1 lo).mp hl] at h2; exact h2 (orders_low z).1
  · have hc : (∃ v, Register u control v ∧ bit v 3) ∨ ¬ Settled u := by obtain ⟨_, _, hc, -⟩ := q; exact hc
    obtain ⟨a, o⟩ := a hc
    obtain rfl := a.at_queue z q
    exact hh (flush_harmless o hk ho)

/-- While the SMMU is off, and seen to be off, what it does is described. -/
theorem off_now (z : c.Sizes) (h : Fixed u control 0) (se : Settled u) : ¬ StrangeNow c.chip u :=
  calm_now z h (.inl rfl) fun x => (x.elim (fun ⟨v, hv, b⟩ => by rw [(h v).mp hv] at b; cases b) (fun n => n se)).elim

/-! ## Where a walk begins and goes -/

/-- A walk begins only where the driver planned. -/
theorem begins_ours (z : c.Sizes) (ns : ¬ Strange c.chip u) (a : Aimed c u) (sr : Sure c u) {p : Place} (b : Begin c.chip u p) : Ours c s p := by
  have d := z.depth
  cases b with
  | strange x => exact absurd x ns
  | orders q => exact a.at_queue z q
  | streams h =>
    obtain ⟨rfl, rfl, rfl⟩ := sr _ _ _ h
    have tb : high c.table % 2 ^ 24 = high c.table := by have := z.room; have := z.top; unfold high; omega
    have e : bits c.depth 0 6 = c.depth := by unfold bits; omega
    rw [tb, e, wide_low_high, div_mul_self z.aligned, Nat.min_eq_left z.chip.2.2]
    exact ⟨rfl, rfl⟩
  | twoLevel h hb =>
    obtain ⟨-, -, rfl⟩ := sr _ _ _ h
    exact absurd (by unfold bits; omega) hb

/-- While no walk may begin, the SMMU is at its queue only. -/
theorem begins_orders (z : c.Sizes) (ns : ¬ Strange c.chip u) (a : Aimed c u) (n : ∀ low high size, ¬ Streams u low high size) {p : Place}
    (b : Begin c.chip u p) : p = .orders c.orders := by
  cases b with
  | strange x => exact absurd x ns
  | orders q => rw [a.at_queue z q]
  | streams x => exact absurd x (n _ _ _)
  | twoLevel x => exact absurd x (n _ _ _)

theorem quiet_orders (ns : ¬ Strange c.chip u) (qt : Quiet c.chip u) {p : Place} (h : (walks c.chip).At u p) : ∃ base, p = .orders base :=
  (qt.2 p h).resolve_left ns

/-- From the queue no step leads anywhere. -/
theorem quiet_steps (ns : ¬ Strange c.chip u) (qt : Quiet c.chip u) {I : Place → Prop} : ∀ p q, (walks c.chip).At u p → I p → Step c.chip u p q → I q :=
  fun _ _ f _ m => by obtain ⟨_, rfl⟩ := quiet_orders ns qt f; cases m

theorem held_entry {chip : Chip} {stream x v : Nat} (h : u.Word x v) : HeldEntry chip u stream x v := by
  cases u with
  | nil => trivial
  | cons => exact .inl h

theorem held_descriptor {name first size x v : Nat} (h : u.Word x v) : HeldDescriptor u name first size x v := by
  cases u with
  | nil => trivial
  | cons => exact .inl h

theorem Only.word {x v : Nat} (h : Only t x v) : t.Word x v := by
  obtain ⟨w, hw⟩ := word_exists t x
  have := h w (word_held hw); subst this
  exact hw

theorem descriptorAddress_eq {lo hi : Nat} (h : hi < 2 ^ 16) : descriptorAddress lo hi = wide lo hi := by
  unfold descriptorAddress; rw [Nat.mod_eq_of_lt h]

/-- The words of a descriptor. -/
theorem table_words {key level first base count i lo hi : Nat} (m : Mapped c s t) (l : Linked c s key)
    (tb : TableOf c key (s.slots key) level first base count) (h : i < count) (h1 : Held t (base + 8 * i) lo) (h2 : Held t (base + 8 * i + 4) hi) :
    lo = low (c.descriptor key (s.slots key) level (first + span level * i)) ∧ hi = high (c.descriptor key (s.slots key) level (first + span level * i)) :=
  have r := m.tables key l level first base count i tb h
  ⟨r.1 _ h1, r.2 _ h2⟩

theorem stream_small (z : c.Sizes) {stream : Nat} (h : stream < 2 ^ c.depth) : stream < 2 ^ 32 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by have := z.depth; omega))

/-- **A step leads only where the driver planned,** while the tables are as it knows them. -/
theorem mapped_steps (z : c.Sizes) (m : Mapped c s u) (fits : ∀ key, Linked c s key → (s.slots key).Fits c)
    (streams : ∀ key, Linked c s key → (s.slots key).stream < 2 ^ c.depth) {p q : Place} (o : Ours c s p) (st : Step c.chip u p q) : Ours c s q := by
  -- The words of an entry of ours.
  have words : ∀ {key : Nat} {w : Nat → Nat}, Linked c s key →
      (∀ k, k < 16 → HeldEntry c.chip u (s.slots key).stream (c.entry (s.slots key).stream + 4 * k) (w k)) → bit (w 0) 0 →
      Plain c.chip w ∧ w 4 = key + 1 ∧ wide (w 6) (w 7) = c.root key ∧ 2 ^ (34 - bits (w 5) 0 6) = 2 ^ (c.memory.addressBits - 30) := fun {key w} l hw hb => by
    have hw' := fun k hk => (hw k hk).held (stream_small z (streams key l))
    have h0 : w 0 = valid := by
      rcases m.first key l (w 0) (hw' 0 (by decide)) with h | h
      · exact h
      · rw [h] at hb; exact absurd hb (by decide)
    obtain ⟨a1, a2, a3⟩ := ours_plain z l.1.1 h0 fun k h1 h2 => m.entry key l k h1 h2 _ (hw' k h2)
    exact ⟨a1, m.entry key l 4 (by decide) (by decide) _ (hw' 4 (by decide)), a2, a3⟩
  cases st with
  | @entry base count stream v name hs hv hb hn =>
    obtain ⟨rfl, rfl⟩ := o
    have h32 := stream_small z hs
    by_cases l : ∀ key, Linked c s key → (s.slots key).stream ≠ stream
    · have := m.blank stream hs l v (hv.held h32); rw [this] at hb; cases hb
    · obtain ⟨key, x⟩ := Classical.not_forall.mp l
      obtain ⟨g, e⟩ := Classical.not_imp.mp x
      obtain rfl := Classical.not_not.mp e
      exact ⟨key, g, rfl, rfl, m.entry key g 4 (by decide) (by decide) name (hn.held h32)⟩
  | odd hw hb _ hn =>
    obtain ⟨key, l, rfl, rfl, -⟩ := o
    exact absurd (words l hw hb).1 hn
  | root hw hb _ hn =>
    obtain ⟨key, l, rfl, rfl, rfl⟩ := o
    obtain ⟨-, -, h1, h2⟩ := words l hw hb
    refine ⟨key, l, rfl, .inl ⟨rfl, rfl, ?_, h2⟩⟩
    unfold rootBase rootCount; rw [h2, h1, div_mul_self (z.roots key)]
  | wild hi h1 h2 _ hh =>
    obtain ⟨key, l, rfl, tb⟩ := o
    obtain ⟨rfl, rfl⟩ := table_words m l tb hi h1.held h2.held
    obtain ⟨r1, -, r2⟩ := tb.region z (fits key l)
    exact absurd hh (tame z l.1.1 r1 (r2 _ hi).1 (r2 _ hi).2)
  | table hi h1 h2 hb hb1 hl =>
    obtain ⟨key, l, rfl, tb⟩ := o
    obtain ⟨rfl, rfl⟩ := table_words m l tb hi h1.held h2.held
    obtain ⟨r1, -, r2⟩ := tb.region z (fits key l)
    have sy := says z (x := s.slots key) l.1.1 r1 (r2 _ hi).1 (r2 _ hi).2
    rw [descriptorAddress_eq sy.1]
    rcases sy.2 with ⟨-, -, g, -⟩ | ⟨-, -, -, -, g⟩ | ⟨-, -, g⟩
    · have := g.mp hb1; omega
    · exact ⟨key, l, rfl, g⟩
    · rw [g] at hb; cases hb
  | page hi h1 h2 hb hb1 =>
    obtain ⟨key, l, rfl, tb⟩ := o
    obtain ⟨rfl, rfl⟩ := table_words m l tb hi h1.held h2.held
    obtain ⟨r1, -, r2⟩ := tb.region z (fits key l)
    have sy := says z (x := s.slots key) l.1.1 r1 (r2 _ hi).1 (r2 _ hi).2
    rw [descriptorAddress_eq sy.1]
    rcases sy.2 with ⟨g, -, -, g'⟩ | ⟨g, -, -, g', -⟩ | ⟨-, -, g⟩
    · rw [g']; exact ⟨key, l, rfl, rfl, g⟩
    · have := hb1.mp g'; omega
    · rw [g] at hb; cases hb

/-- **The SMMU comes only where the driver planned,** if every step leads there, and every place where it stays is so. -/
theorem walks_ours (z : c.Sizes) (ns : ¬ Strange c.chip (e :: t)) (a : Aimed c (e :: t)) (sr : Sure c (e :: t))
    (steps : ∀ p q, (walks c.chip).At (e :: t) p → Ours c s p → Step c.chip (e :: t) p q → Ours c s q)
    (old : ∀ p, (walks c.chip).At t p → ¬ (walks c.chip).Leaves e t p → Ours c s p) : ∀ p, (walks c.chip).At (e :: t) p → Ours c s p :=
  Hardware.at_next (h := walks c.chip) (fun _ b => begins_ours z ns a sr b) old steps

/-- While nothing may begin a walk, and the SMMU does not run its queue, it comes nowhere. -/
theorem off_away (ns : ¬ Strange c.chip (e :: t)) (h : Fixed (e :: t) control 0) (se : Settled (e :: t)) (qt : Quiet c.chip (e :: t))
    (aw : ∀ p, (walks c.chip).At t p → (walks c.chip).Leaves e t p) : ∀ p, ¬ (walks c.chip).At (e :: t) p := fun p f =>
  Hardware.at_next (h := walks c.chip) (I := fun _ => False) (fun p b => by
      cases b with
      | strange x => exact ns x
      | orders q =>
        obtain ⟨_, _, hc, -⟩ := q
        rcases hc with ⟨v, hv, b⟩ | n
        · rw [(h v).mp hv] at b; cases b
        · exact n se
      | streams x => exact qt.1 _ _ _ x
      | twoLevel x => exact qt.1 _ _ _ x)
    (fun p f l => l (aw p f)) (fun _ _ _ i _ => i) p f

/-- While nothing may begin a walk, the SMMU is at most at the driver's queue. -/
theorem quiet_left (z : c.Sizes) (ns : ¬ Strange c.chip (e :: t)) (a : Aimed c (e :: t)) (qt : Quiet c.chip (e :: t))
    (old : ∀ p, (walks c.chip).At t p → ¬ (walks c.chip).Leaves e t p → p = .orders c.orders) :
    ∀ p, (walks c.chip).At (e :: t) p → p = .orders c.orders :=
  Hardware.at_next (h := walks c.chip) (fun _ b => begins_orders z ns a qt.1 b) old (quiet_steps ns qt)

/-- Before anything happened, the SMMU was off. -/
theorem fixed_first : Fixed [] control 0 := fun _ => ⟨fun h => h rfl, fun h _ => h⟩

/-- And it is nowhere. -/
theorem nowhere_first (z : c.Sizes) : ∀ p, ¬ (walks c.chip).At [] p := by
  have ns : ¬ Strange c.chip [] := calm_first.plain (off_now z fixed_first trivial)
  intro p f
  generalize ht : ([] : Trace) = u at f
  induction f with
  | begins b =>
    subst ht
    cases b with
    | strange x => exact ns x
    | orders q =>
      obtain ⟨_, _, hc, -⟩ := q
      rcases hc with ⟨v, hv, b⟩ | n
      · rw [(fixed_first v).mp hv] at b; cases b
      · exact n trivial
    | streams x => exact x
    | twoLevel x => exact x
  | moves _ _ ih => exact ih ht
  | stays _ _ _ => cases ht

/-! ## A device reaches all that it was lent -/

/-- If the memory around an address is not lent as a whole, a range begins or ends there. -/
theorem edge_near {x : Slot} (f : x.Fits c) {level p a : Nat} (hl : level = 1 ∨ level = 2) (hp : p % span level = 0) (h1 : p ≤ a) (h2 : a < p + span level)
    (ha : x.start ≤ a ∧ a < x.start + x.length ∨ x.data ≤ a ∧ a < x.data + x.size) (n : ¬ x.Covers p (span level)) : x.hit p (span level) < 4 := by
  refine Decidable.byContradiction fun h => ?_
  have e0 := hit_not h 0 (by decide)
  have e1 := hit_not h 1 (by decide)
  have e2 := hit_not h 2 (by decide)
  have e3 := hit_not h 3 (by decide)
  obtain ⟨⟨-, -, l1, -⟩, -, -, l2, -⟩ := f
  unfold Slot.Covers at n
  clear h
  simp only [Slot.edge, ite_true, ite_false, Nat.reduceEqDiff, Nat.succ_ne_self, show ¬ (1 = 0) by decide] at e0 e1 e2 e3
  rcases hl with rfl | rfl <;> simp only [spans] at * <;> omega

/-- From a table to the page of an address. -/
theorem climbs (z : c.Sizes) (m : Mapped c s t) {key a : Nat} (l : Linked c s key) (f : (s.slots key).Fits c)
    (ha : (s.slots key).start ≤ a ∧ a < (s.slots key).start + (s.slots key).length ∨ (s.slots key).data ≤ a ∧ a < (s.slots key).data + (s.slots key).size) :
    ∀ n level first base count, level + n = 3 → TableOf c key (s.slots key) level first base count →
      (walks c.chip).At t (.table (key + 1) level first base count) → first ≤ a → a < first + span level * count →
      ∃ page size write, (walks c.chip).At t (.page (key + 1) page page size write) ∧ page ≤ a ∧ a < page + size := by
  intro n
  induction n with
  | zero | succ n ih =>
    intro level first base count hn tb w h1 h2
    obtain ⟨r1, r0, r2⟩ := tb.region z f
    have pos : 0 < span level := Nat.two_pow_pos _
    have hi : (a - first) / span level < count := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; omega
    have e := Nat.div_add_mod (a - first) (span level)
    have e' := Nat.mod_lt (a - first) pos
    obtain ⟨h3, h4⟩ := r2 _ hi
    obtain ⟨g1, g2⟩ := m.tables key l _ _ _ _ _ tb hi
    have sy := says z (x := s.slots key) l.1.1 r1 h3 h4
    have ad := descriptorAddress_eq (lo := low (c.descriptor key (s.slots key) level (first + span level * ((a - first) / span level)))) sy.1
    have d1 := held_descriptor (name := key + 1) (first := first + span level * ((a - first) / span level)) (size := span level) g1.word
    have d2 := held_descriptor (name := key + 1) (first := first + span level * ((a - first) / span level)) (size := span level) g2.word
    generalize (a - first) / span level = i at *
    rcases sy.2 with ⟨-, b0, b1, w1⟩ | ⟨lt, -, b0, b1, w1⟩ | ⟨no, hit, -⟩
    · have := Hardware.At.moves w (Step.page (chip := c.chip) hi d1 d2 b0 b1)
      rw [ad, w1] at this
      exact ⟨_, _, _, this, by omega, by omega⟩
    · first
        | omega
        | (refine ih (level + 1) _ _ 512 (by omega) w1 ?_ (by omega) ?_
           · have := Hardware.At.moves w (Step.table (chip := c.chip) hi d1 d2 b0 b1 lt)
             rw [ad] at this; exact this
           have : span (level + 1) * 512 = span level := by
             rcases level_cases r1 with rfl | rfl | rfl
             · decide
             · decide
             · exact absurd lt (by decide)
           omega)
    · exfalso
      by_cases l3 : level = 3
      · subst l3
        obtain ⟨⟨f1, f2, -, -⟩, f3, f4, -, -⟩ := f
        unfold Slot.Covers at no
        simp only [spans] at *
        omega
      · exact hit (by omega) (edge_near f (by omega) h3 (by omega) (by omega) ha no)

/-- **A device reaches all that it was lent.** -/
theorem reaches_all (z : c.Sizes) (a : Aimed c t) (h : Fixed t control (c.queue + 1)) (m : Mapped c s t) {key x : Nat} (l : Linked c s key)
    (f : (s.slots key).Fits c) (hs : (s.slots key).stream < 2 ^ c.depth) (hv : t.Word (c.entry (s.slots key).stream) valid)
    (hx : (s.slots key).start ≤ x ∧ x < (s.slots key).start + (s.slots key).length ∨ (s.slots key).data ≤ x ∧ x < (s.slots key).data + (s.slots key).size) :
    Reaches c.chip t (s.slots key).stream x x := by
  have b0 : bit (c.queue + 1) 0 = true := by rcases queue_says c with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] <;> decide
  have d := z.depth
  have w1 := Hardware.At.begins (h := walks c.chip) (Begin.streams (chip := c.chip)
    (streams_now h.is b0 a.streams.1.is a.streams.2.1.is a.streams.2.2.is))
  have tb : high c.table % 2 ^ 24 = high c.table := by have := z.room; have := z.top; unfold high; omega
  have e : bits c.depth 0 6 = c.depth := by unfold bits; omega
  rw [tb, e, wide_low_high, div_mul_self z.aligned, Nat.min_eq_left z.chip.2.2] at w1
  have w2 := Hardware.At.moves w1 (Step.entry (chip := c.chip) hs (held_entry hv) (show bit valid 0 = true by decide)
    (held_entry (m.entry key l 4 (by decide) (by decide)).word))
  have words : ∀ k, k < 16 → HeldEntry c.chip t (s.slots key).stream (c.entry (s.slots key).stream + 4 * k) ((c.words key valid).getD k 0) := fun k hk => by
    by_cases e : k = 0
    · subst e; exact held_entry hv
    · exact held_entry (m.entry key l k (by omega) hk).word
  obtain ⟨p, r1, r2⟩ := ours_plain z (w := fun k => (c.words key valid).getD k 0) l.1.1 rfl fun _ _ _ => rfl
  have w3 := Hardware.At.moves w2 (Step.root (chip := c.chip) words (show bit valid 0 = true by decide) p rfl)
  have rc : rootCount (fun k => (c.words key valid).getD k 0) = 2 ^ (c.memory.addressBits - 30) := r2
  have rb : rootBase (fun k => (c.words key valid).getD k 0) = c.root key := by
    unfold rootBase; rw [rc, r1, div_mul_self (z.roots key)]
  rw [rb, rc] at w3
  have top : x < 2 ^ c.memory.addressBits := by obtain ⟨⟨-, -, -, f1⟩, -, -, -, f2⟩ := f; omega
  obtain ⟨page, size, write, w, g1, g2⟩ := climbs z m l f hx 2 1 0 _ _ rfl (.inl ⟨rfl, rfl, rfl, rfl⟩) w3 (Nat.zero_le _) (by
    rw [spans.1, z.count.2.2]; omega)
  exact ⟨_, _, page, page, size, write, x - page, at_walks.mpr w2, at_walks.mpr w, by omega, by omega, by omega⟩

/-! ## The rules for the main theorem -/

/-- What a place is, whatever the driver does. -/
def Fine (c : Config) : Place → Prop
  | .orders base => base = c.orders
  | .streams base count => base = c.table ∧ count = 2 ^ c.depth
  | .entry _ address _ => ∃ stream, stream < 2 ^ c.depth ∧ address = c.entry stream
  | .table _ _ _ base count => c.table ≤ base ∧ base + 8 * count ≤ c.orders
  | .page _ _ base size _ => c.data.start ≤ base ∧ base + size ≤ c.data.start + c.data.length

/-- A slot that a device can have. -/
structure Slot.Placed (x : Slot) (c : Config) : Prop extends x.Fits c where
  /-- Its stream has an entry. -/
  stream : x.stream < 2 ^ c.depth
  /-- Its ranges are memory for devices. -/
  inside : (c.data.start ≤ x.start ∧ x.start + x.length ≤ c.data.start + c.data.length) ∧
    c.data.start ≤ x.data ∧ x.data + x.size ≤ c.data.start + c.data.length
  /-- And two. -/
  two : x.start + x.length ≤ x.data ∨ x.data + x.size ≤ x.start

theorem Ours.fine (z : c.Sizes) (pl : ∀ key, Linked c s key → (s.slots key).Placed c) {p : Place} (h : Ours c s p) : Fine c p := by
  cases p with
  | orders => exact h
  | streams => exact h
  | entry stream address name =>
    obtain ⟨key, l, rfl, rfl, -⟩ := h
    exact ⟨_, (pl key l).stream, rfl⟩
  | table name level first base count =>
    obtain ⟨key, l, -, tb⟩ := h
    have := tb.place z
    have := z.places l.1.1
    have := l.1.1
    show _ ≤ _ ∧ _ ≤ _
    omega
  | page name first base size write =>
    obtain ⟨key, l, -, -, cv⟩ := h
    have := (pl key l).inside
    unfold Slot.Covers at cv
    show _ ≤ _ ∧ _ ≤ _
    omega

/-- What the driver may store: up to 64 bytes in the memory for its tables. -/
def Stores (c : Config) (a : Nat) (ws : List Nat) (last : Nat) : Prop :=
  a % 64 = 0 ∧ last = 0 ∧ (1 ≤ ws.length ∧ ws.length ≤ 16) ∧ c.table ≤ a ∧ a + 64 ≤ c.orders + 64

/-- What the driver lets happen: the SMMU comes only to fine places afterwards, and the driver stores only where it may. -/
def Allows (c : Config) (e : Event) (t : Trace) : Prop :=
  (∀ p, (walks c.chip).At (e :: t) p → Fine c p) ∧ ∀ a ws l, e = .store a ws l → Stores c a ws l

theorem kept_fine (z : c.Sizes) (k : t.Kept (Allows c)) {p : Place} (w : (walks c.chip).At t p) : Fine c p := by
  cases t with
  | nil => exact (nowhere_first z p w).elim
  | cons e t => exact k.1.1 p w

theorem Fine.named (z : c.Sizes) {p : Place} (h : Fine c p) :
    (c.table ≤ (Named p).start ∧ (Named p).start + (Named p).length ≤ c.orders + 64) ∨
      ((c.data.start ≤ (Named p).start ∧ (Named p).start + (Named p).length ≤ c.data.start + c.data.length) ∧ ∃ s f b n w, p = .page s f b n w) := by
  have pl := z.places z.devices.1
  cases p with
  | orders base => cases h; exact .inl ⟨by simp only [Named]; omega, Nat.le_refl _⟩
  | streams base count => obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨Nat.le_refl _, by simp only [Named]; omega⟩
  | entry stream address name =>
    obtain ⟨n, h, rfl⟩ := h
    exact .inl ⟨by simp only [Named, Config.entry]; omega, by simp only [Named, Config.entry]; omega⟩
  | table name level first base count =>
    have h : _ ≤ _ ∧ _ ≤ _ := h
    exact .inl ⟨h.1, by simp only [Named]; omega⟩
  | page name first base size write => exact .inr ⟨h, _, _, _, _, _, rfl⟩

/-- A fine place lies where the SMMU can go. -/
theorem Fine.not_past (z : c.Sizes) {p : Place} (h : Fine c p) : ¬ (Named p).Past c.chip.reach := by
  have r := z.room
  have tp := z.top
  have d := z.data
  have n := h.named z
  unfold Span.Past; omega

theorem Fine.touches (z : c.Sizes) {p : Place} {s : Span} (h : Fine c p) (w : s = Named p ∨ (Named p).Past c.chip.reach) :
    s = Named p ∧ c.memory.grant.Covers s := by
  have r := z.room
  have tp := z.top
  have d := z.data
  have n := h.named z
  have np : ¬ (Named p).Past c.chip.reach := by unfold Span.Past; omega
  obtain rfl := w.resolve_right np
  refine ⟨rfl, ?_⟩
  rcases n with n | n
  · exact .inl (.inr (by show c.table ≤ _ ∧ _ ≤ c.table + _; omega))
  · exact .inr ⟨c.data, by rw [d.1]; exact .head _, .inr n.1⟩

/-- **The rules that the driver keeps.** -/
def rules (z : c.Sizes) : (hardware c.chip).Rules c.memory.grant where
  Allows := Allows c
  Prepared _ := Fine c
  begins k w := kept_fine z k w
  moves _ _ m := m.elim
  stays _ _ h := h
  touches _ h w := (h.touches z w).2
  stores := fun {a ws last t} h => by
    obtain ⟨-, -, h3, h4, h5⟩ := h.2 _ _ _ rfl
    have r := z.room
    refine .inr ?_
    show c.table ≤ _ ∧ _ ≤ c.table + _
    simp only; omega

end OdoDrive.Smmu
