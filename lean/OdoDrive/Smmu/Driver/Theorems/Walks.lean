-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Theorems.Tables

/-!
# Where the SMMU gets, and its devices

`Ours` says for each place that the SMMU may be at what it is in the driver's plan. `walks` shows that a walk leads only to such places, if the registers
and the words of memory are what the driver knows them to be. `reaches_all` is the other direction: a device reaches all that it was lent.
-/

namespace OdoDrive.Smmu

variable {c : Config} {s : State} {t : Trace}

/-- The SMMU was told of the device at this place. -/
def Linked (c : Config) (s : State) (key : Nat) : Prop := (key < c.devices ∧ s.Taken key) ∧ (s.slots key).link ≠ 0

/-- What a place is in the driver's plan. -/
def Ours (c : Config) (s : State) : Place → Prop
  | .orders base => base = c.orders
  | .streams base count => base = c.table ∧ count = 2 ^ c.depth
  | .entry stream address name => ∃ key, Linked c s key ∧ (s.slots key).stream = stream ∧ address = c.entry stream ∧ name = key + 1
  | .table stream level first base count => ∃ key, Linked c s key ∧ (s.slots key).stream = stream ∧
      TableOf c key (s.slots key) level first base count
  | .page stream first base size => ∃ key, Linked c s key ∧ (s.slots key).stream = stream ∧ base = first ∧ (s.slots key).Covers base size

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

theorem Quiet.sure (q : Quiet t) : Sure c t := fun _ _ _ h => absurd h (q _ _ _)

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

theorem orders_low (z : c.Sizes) : bits (low c.orders + 2) 0 5 = 2 ∧ wide ((low c.orders + 2) / 64 * 64) (high c.orders) = c.orders := by
  have := orders_page z
  unfold bits low high wide; omega

theorem Aimed.queue (z : c.Sizes) (a : Aimed c t) {v : Nat} (h : Register t control v) (b : bit v 3) : Queue t c.orders :=
  ⟨v, _, _, h, b, a.orders.1.is, a.orders.2.is, (orders_low z).1, (orders_low z).2.symm⟩

/-- The kind of an entry. -/
theorem kind_says (z : c.Sizes) : c.kind / 2 ^ 19 = 1 ∧ bits c.kind 14 2 = 0 ∧ bits c.kind 6 2 = 1 ∧ bits c.kind 0 6 = 64 - c.memory.addressBits := by
  have b := z.bits.1
  have h : c.chip.code ≤ 5 := by unfold Chip.code; repeat' split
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
  refine ⟨⟨by rw [h0]; decide, by rw [h0]; decide, ?_, by omega, by rw [h5]; exact k1, by rw [h5]; exact k2, by rw [h5]; exact k3, ?_, ?_⟩, ?_, ?_⟩
  · intro k hk m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _ (by decide) (by decide)
  · have := z.bits.2; rw [h5, k4]; omega
  · rw [h7]; unfold high; omega
  · rw [h6, h7, wide_low_high]
  · rw [h5, k4]; congr 1; omega

/-! ## A walk leads nowhere else -/

theorem div_mul_self {a b : Nat} (h : a % b = 0) : a / b * b = a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)

/-- With these settings the SMMU does nothing that is not described. -/
theorem not_strange (z : c.Sizes) (pt : ¬ Hasty t) (a : Aimed c t) {w : Nat} (h : Fixed t control w) (hw : w = 0 ∨ w = c.queue ∨ w = c.queue + 1) : ¬ Strange c.chip t := by
  have d := z.depth
  rintro (⟨v, hv, h0, h1⟩ | ⟨v, lo, -, -, hl, h2⟩ | ⟨v, size, -, -, hs, h2⟩ | x)
  · rw [(h v).mp hv] at h1 h0
    rcases hw with hw | hw
    · exact h0 hw
    rcases queue_says c with ⟨q, ats⟩ | ⟨q, ats⟩ <;> rcases hw with rfl | rfl <;> rw [q, ats] at h1 <;> revert h1 <;> decide
  · rw [(a.orders.1 lo).mp hl] at h2; exact h2 (orders_low z).1
  · rw [(a.streams.2.2 size).mp hs] at h2; omega
  · exact pt x

/-- The orders are harmless. -/
theorem flush_harmless (o : Orders c t) {k : Nat} {w : Nat → Nat} (hk : k < 4) (h : Order t c.orders k w) : Harmless w := by
  have e : w 0 = flush.getD (4 * k) 0 := by
    have := o (4 * k) (by omega)
    rw [show c.orders + 4 * (4 * k) = c.orders + 16 * k + 4 * 0 by omega] at this
    exact wrote_word this (h 0 (by decide))
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  unfold Harmless
  rcases this with rfl | rfl | rfl | rfl <;> rw [e] <;> decide

/-- While only orders are carried out, the SMMU is at the queue. -/
theorem walks_queue (z : c.Sizes) (pt : ¬ Hasty t) (a : Aimed c t) (o : Orders c t) (h : Fixed t control c.queue) (qt : Quiet t) {p : Place} (w : Walk c.chip t p) :
    p = .orders c.orders := by
  have ns := not_strange z pt a h (.inr (.inl rfl))
  induction w with
  | strange x => exact absurd x ns
  | orders q =>
    obtain ⟨v, lo, hi, -, -, h1, h2, -, rfl⟩ := q
    rw [(a.orders.1 lo).mp h1, (a.orders.2 hi).mp h2, (orders_low z).2]
  | order w hk ho hh ih => cases ih; exact absurd (flush_harmless o hk ho) hh
  | streams h => exact absurd h (qt _ _ _)
  | entry _ _ _ _ _ ih => cases ih
  | odd _ _ _ _ _ ih => cases ih
  | root _ _ _ _ ih => cases ih
  | wild _ _ _ _ _ _ ih => cases ih
  | table _ _ _ _ _ _ _ ih => cases ih
  | page _ _ _ _ _ _ ih => cases ih
  | shared _ _ _ _ _ ih => cases ih

/-- With the control register at zero, and nothing on its way, a walk begins nowhere. -/
theorem walks_off (pt : ¬ Hasty t) (h : Fixed t control 0) (qt : Quiet t) {p : Place} (w : Walk c.chip t p) : False := by
  have no : ∀ v n, Register t control v → ¬ bit v n := fun v n hv => by rw [(h v).mp hv]; simp
  induction w with
  | strange x =>
    rcases x with ⟨v, hv, h0, -⟩ | ⟨v, lo, hv, hb, -⟩ | ⟨v, size, hv, hb, -⟩ | x
    · exact h0 ((h v).mp hv)
    · exact no _ _ hv hb
    · exact no _ _ hv hb
    · exact pt x
  | orders q => obtain ⟨v, lo, hi, hv, hb, -⟩ := q; exact no _ _ hv hb
  | streams h => exact qt _ _ _ h
  | order _ _ _ _ ih => exact ih
  | entry _ _ _ _ _ ih => exact ih
  | odd _ _ _ _ _ ih => exact ih
  | root _ _ _ _ ih => exact ih
  | wild _ _ _ _ _ _ ih => exact ih
  | table _ _ _ _ _ _ _ ih => exact ih
  | page _ _ _ _ _ _ ih => exact ih
  | shared _ _ _ _ _ ih => exact ih

/-- The words of a descriptor. -/
theorem table_words {key level first base count i lo hi : Nat} (m : Mapped c s t) (l : Linked c s key)
    (tb : TableOf c key (s.slots key) level first base count) (h : i < count) (h1 : Held t (base + 8 * i) lo) (h2 : Held t (base + 8 * i + 4) hi) :
    lo = low (c.descriptor key (s.slots key) level (first + span level * i)) ∧ hi = high (c.descriptor key (s.slots key) level (first + span level * i)) :=
  have r := m.tables key l level first base count i tb h
  ⟨r.1 _ h1, r.2 _ h2⟩

/-- **A walk leads only where the driver planned,** also one that is still on its way after the SMMU stopped. -/
theorem walks (z : c.Sizes) (pt : ¬ Hasty t) (a : Aimed c t) (o : Orders c t) {x : Nat} (h : Fixed t control x) (hx : x = 0 ∨ x = c.queue ∨ x = c.queue + 1) (sr : Sure c t) (m : Mapped c s t)
    (fits : ∀ key, Linked c s key → (s.slots key).Fits c)
    (sole : ∀ i j, Linked c s i → Linked c s j → (s.slots i).stream = (s.slots j).stream → i = j) {p : Place} (w : Walk c.chip t p) : Ours c s p := by
  have ns := not_strange z pt a h hx
  -- The words of an entry of ours.
  have words : ∀ {key : Nat} {w : Nat → Nat}, Linked c s key → (∀ k, k < 16 → Held t (c.entry (s.slots key).stream + 4 * k) (w k)) → bit (w 0) 0 →
      Plain c.chip w ∧ wide (w 6) (w 7) = c.root key ∧ 2 ^ (34 - bits (w 5) 0 6) = 2 ^ (c.memory.addressBits - 30) := fun {key w} l hw hb => by
    refine ours_plain z l.1.1 ?_ fun k h1 h2 => m.entry key l k h1 h2 _ (hw k h2)
    rcases m.first key l (w 0) (hw 0 (by decide)) with h | h
    · exact h
    · rw [h] at hb; exact absurd hb (by decide)
  induction w with
  | strange x => exact absurd x ns
  | orders q =>
    obtain ⟨v, lo, hi, -, -, h1, h2, -, rfl⟩ := q
    show _ = c.orders
    rw [(a.orders.1 lo).mp h1, (a.orders.2 hi).mp h2, (orders_low z).2]
  | order w hk ho hh ih => cases ih; exact absurd (flush_harmless o hk ho) hh
  | streams h =>
    obtain ⟨rfl, rfl, rfl⟩ := sr _ _ _ h
    rw [wide_low_high, div_mul_self z.aligned]
    exact ⟨rfl, rfl⟩
  | @entry base count stream v name _ hs hv hb hn ih =>
    obtain ⟨rfl, rfl⟩ := ih
    by_cases l : ∀ key, Linked c s key → (s.slots key).stream ≠ stream
    · have := m.blank stream hs l v hv; rw [this] at hb; cases hb
    · obtain ⟨key, x⟩ := Classical.not_forall.mp l
      obtain ⟨g, e⟩ := Classical.not_imp.mp x
      obtain rfl := Classical.not_not.mp e
      exact ⟨key, g, rfl, rfl, m.entry key g 4 (by decide) (by decide) name hn⟩
  | odd _ hw hb _ hn ih =>
    obtain ⟨key, l, rfl, rfl, -⟩ := ih
    exact absurd (words l hw hb).1 hn
  | root _ hw hb _ ih =>
    obtain ⟨key, l, rfl, rfl, -⟩ := ih
    obtain ⟨-, h1, h2⟩ := words l hw hb
    rw [h1, h2, div_mul_self (z.roots key)]
    exact ⟨key, l, rfl, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  | wild _ hi h1 h2 hb hh ih =>
    obtain ⟨key, l, rfl, tb⟩ := ih
    obtain ⟨rfl, rfl⟩ := table_words m l tb hi h1 h2
    obtain ⟨r1, -, r2⟩ := tb.region z (fits key l)
    have := (says z (x := s.slots key) l.1.1 r1 (r2 _ hi).1 (r2 _ hi).2).1
    omega
  | table _ hi h1 h2 hb hb1 hl ih =>
    obtain ⟨key, l, rfl, tb⟩ := ih
    obtain ⟨rfl, rfl⟩ := table_words m l tb hi h1 h2
    obtain ⟨r1, -, r2⟩ := tb.region z (fits key l)
    rcases (says z (x := s.slots key) l.1.1 r1 (r2 _ hi).1 (r2 _ hi).2).2 with ⟨-, -, g, -⟩ | ⟨-, -, -, -, g⟩ | ⟨-, -, g⟩
    · have := g.mp hb1; omega
    · exact ⟨key, l, rfl, g⟩
    · rw [g] at hb; cases hb
  | page _ hi h1 h2 hb hb1 ih =>
    obtain ⟨key, l, rfl, tb⟩ := ih
    obtain ⟨rfl, rfl⟩ := table_words m l tb hi h1 h2
    obtain ⟨r1, -, r2⟩ := tb.region z (fits key l)
    rcases (says z (x := s.slots key) l.1.1 r1 (r2 _ hi).1 (r2 _ hi).2).2 with ⟨g, -, -, g'⟩ | ⟨g, -, -, g', -⟩ | ⟨-, -, g⟩
    · rw [g']; exact ⟨key, l, rfl, rfl, g⟩
    · have := hb1.mp g'; omega
    · rw [g] at hb; cases hb
  | shared _ _ _ ih1 ih2 ih3 =>
    obtain ⟨key, l, rfl, -, rfl⟩ := ih1
    obtain ⟨key', l', rfl, -, e⟩ := ih2
    obtain rfl : key = key' := by omega
    obtain ⟨_, g, h1, h2, h3⟩ := ih3
    obtain rfl := sole _ _ g l h1
    exact ⟨_, g, rfl, h2, h3⟩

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
      Walk c.chip t (.table (s.slots key).stream level first base count) → first ≤ a → a < first + span level * count →
      ∃ page size, Walk c.chip t (.page (s.slots key).stream page page size) ∧ page ≤ a ∧ a < page + size := by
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
    have sy := (says z (x := s.slots key) l.1.1 r1 h3 h4).2
    generalize (a - first) / span level = i at *
    rcases sy with ⟨-, b0, b1, w1⟩ | ⟨lt, -, b0, b1, w1⟩ | ⟨no, hit, -⟩
    · refine ⟨first + span level * i, span level, ?_, by omega, by omega⟩
      have := w.page hi g1.held g2.held b0 b1
      rw [w1] at this; exact this
    · first
        | omega
        | (refine ih (level + 1) _ _ 512 (by omega) w1 (w.table hi g1.held g2.held b0 b1 lt) (by omega) ?_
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
    (f : (s.slots key).Fits c) (hs : (s.slots key).stream < 2 ^ c.depth) (hv : Held t (c.entry (s.slots key).stream) valid)
    (hx : (s.slots key).start ≤ x ∧ x < (s.slots key).start + (s.slots key).length ∨ (s.slots key).data ≤ x ∧ x < (s.slots key).data + (s.slots key).size) :
    Reaches c.chip t (s.slots key).stream x x := by
  have b0 : bit (c.queue + 1) 0 = true := by rcases queue_says c with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] <;> decide
  have w1 := Walk.streams (chip := c.chip) (streams_now h.is b0 a.streams.1.is a.streams.2.1.is a.streams.2.2.is)
  rw [wide_low_high, div_mul_self z.aligned] at w1
  have w2 := w1.entry hs hv (by decide) (m.entry key l 4 (by decide) (by decide)).held
  have words : ∀ k, k < 16 → Held t (c.entry (s.slots key).stream + 4 * k) ((c.words key valid).getD k 0) := fun k hk => by
    by_cases e : k = 0
    · subst e; exact hv
    · exact (m.entry key l k (by omega) hk).held
  obtain ⟨p, r1, r2⟩ := ours_plain z (w := fun k => (c.words key valid).getD k 0) l.1.1 rfl fun _ _ _ => rfl
  have w3 := w2.root words (show bit valid 0 = true by decide) p
  rw [r1, r2, div_mul_self (z.roots key)] at w3
  have top : x < 2 ^ c.memory.addressBits := by obtain ⟨⟨-, -, -, f1⟩, -, -, -, f2⟩ := f; omega
  obtain ⟨page, size, w, g1, g2⟩ := climbs z m l f hx 2 1 0 _ _ rfl (.inl ⟨rfl, rfl, rfl, rfl⟩) w3 (Nat.zero_le _) (by
    rw [spans.1, z.count.2.2]; omega)
  exact ⟨page, page, size, x - page, .begins w, by omega, by omega, by omega⟩

/-! ## The rules for the main theorem -/

/-- What a place is, whatever the driver does. -/
def Fine (c : Config) : Place → Prop
  | .orders base => base = c.orders
  | .streams base count => base = c.table ∧ count = 2 ^ c.depth
  | .entry _ address _ => ∃ stream, stream < 2 ^ c.depth ∧ address = c.entry stream
  | .table _ _ _ base count => c.table ≤ base ∧ base + 8 * count ≤ c.orders
  | .page _ _ base size => c.data.start ≤ base ∧ base + size ≤ c.data.start + c.data.length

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
  | table stream level first base count =>
    obtain ⟨key, l, -, tb⟩ := h
    have := tb.place z
    have := z.places l.1.1
    have := l.1.1
    show _ ≤ _ ∧ _ ≤ _
    omega
  | page stream first base size =>
    obtain ⟨key, l, -, -, cv⟩ := h
    have := (pl key l).inside
    unfold Slot.Covers at cv
    show _ ≤ _ ∧ _ ≤ _
    omega

/-- What the driver may store: up to 64 bytes in the memory for its tables. -/
def Stores (c : Config) (a : Nat) (ws : List Nat) (last : Nat) : Prop :=
  a % 64 = 0 ∧ last = 0 ∧ (1 ≤ ws.length ∧ ws.length ≤ 16) ∧ c.table ≤ a ∧ a + 64 ≤ c.orders + 64

/-- What the driver lets happen: a walk leads only to fine places afterwards, and it stores only where it may. -/
def Allows (c : Config) (e : Event) (t : Trace) : Prop :=
  (∀ p, Walk c.chip (e :: t) p → Fine c p) ∧ ∀ a ws l, e = .store a ws l → Stores c a ws l

/-- Before anything happened, a walk begins nowhere. -/
theorem fixed_first : Fixed [] control 0 := fun _ => ⟨fun h => h rfl, fun h _ => h⟩

theorem kept_fine (k : t.Kept (Allows c)) {p : Place} (w : Walk c.chip t p) : Fine c p := by
  cases t with
  | nil => exact (walks_off id fixed_first quiet_first w).elim
  | cons e t => exact k.1.1 p w

theorem Fine.named (z : c.Sizes) {p : Place} (h : Fine c p) :
    (c.table ≤ (Named p).start ∧ (Named p).start + (Named p).length ≤ c.orders + 64) ∨
      ((c.data.start ≤ (Named p).start ∧ (Named p).start + (Named p).length ≤ c.data.start + c.data.length) ∧ ∃ s f b n, p = .page s f b n) := by
  have pl := z.places z.devices.1
  cases p with
  | orders base => cases h; exact .inl ⟨by simp only [Named]; omega, Nat.le_refl _⟩
  | streams base count => obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨Nat.le_refl _, by simp only [Named]; omega⟩
  | entry stream address name =>
    obtain ⟨n, h, rfl⟩ := h
    exact .inl ⟨by simp only [Named, Config.entry]; omega, by simp only [Named, Config.entry]; omega⟩
  | table stream level first base count =>
    have h : _ ≤ _ ∧ _ ≤ _ := h
    exact .inl ⟨h.1, by simp only [Named]; omega⟩
  | page stream first base size => exact .inr ⟨h, _, _, _, _, rfl⟩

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
  begins k w := kept_fine k w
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
