-- SPDX-License-Identifier: MIT
import OdoDrive.Tickets.Theorems
import OdoDrive.Nvme.Driver.Theorems.Rules

/-!
# What the NVMe driver's events leave as it was

What stays true after an event that the rules allow (`Over`), and where the controller can be after one (`at_command`).
-/

namespace OdoDrive.Nvme

variable {c : Config} {t t' t'' : Trace}

/-! ## Registers -/

/-- The controller stands still, or was told to. -/
def Halted (t : Trace) : Prop := ∃ v, Register t control v ∧ ¬ bit v 0

theorem control_unique {v v' : Nat} (h : Register t control v) (h' : Register t control v') : v = v' := by
  induction t with
  | nil => rw [h rfl, h' rfl]
  | cons e t ih =>
    cases e with
    | write r x =>
      rw [register_write] at h h'
      split at h
      · next e => rw [ite_eq_left e] at h'; rw [h, h']
      · next e => rw [ite_eq_right e] at h'; exact ih h h'
    | store => exact ih (register_store.mp h) (register_store.mp h')
    | read => exact ih (register_read.mp h) (register_read.mp h')
    | load => exact ih (register_load.mp h) (register_load.mp h')
    | board => exact ih (register_board.mp h) (register_board.mp h')

theorem bell_exists (t : Trace) (r : Nat) : ∃ v, Bell t r v := by
  induction t with
  | nil => exact ⟨0, fun _ => rfl⟩
  | cons e t ih =>
    obtain ⟨v, hv⟩ := ih
    cases e with
    | write r' v' =>
      by_cases h : stops (.write r' v') = true
      · exact ⟨0, bell_write.mpr (by rw [ite_eq_left h])⟩
      by_cases h' : r' = r
      · exact ⟨v', bell_write.mpr (by rw [ite_eq_right h, ite_eq_left h'])⟩
      · exact ⟨v, bell_write.mpr (by rw [ite_eq_right h, ite_eq_right h']; exact hv)⟩
    | store => exact ⟨v, bell_store.mpr hv⟩
    | read => exact ⟨v, bell_read.mpr hv⟩
    | load => exact ⟨v, bell_load.mpr hv⟩
    | board => exact ⟨v, bell_board.mpr hv⟩

/-- A controller that stands still begins nowhere. -/
theorem Halted.begins (h : Halted t) (p : Place) : ¬ Begins t p := by
  rintro ⟨v, sizes, a, a', b, b', h1, h2, -⟩
  obtain ⟨w, hw, h0⟩ := h
  exact h0 (control_unique h1 hw ▸ h2)

/-- It stays so until Controller Configuration is written. -/
theorem Halted.more {e : Event} (h : Halted t) (he : ∀ v, e ≠ .write control v) : Halted (e :: t) := by
  obtain ⟨v, hv, h0⟩ := h
  refine ⟨v, ?_, h0⟩
  cases e with
  | write r x => rw [register_write, ite_eq_right fun e => he x (by rw [e])]; exact hv
  | store => exact register_store.mpr hv
  | read => exact register_read.mpr hv
  | load => exact register_load.mpr hv
  | board => exact register_board.mpr hv

/-- A controller that is nowhere stays so while it stands still. -/
theorem away_more {e : Event} (h : (hardware c.chip).Away t) (hh : Halted (e :: t)) : (hardware c.chip).Away (e :: t) :=
  Hardware.away_next (h := hardware c.chip) (fun p => hh.begins p) fun p hp => absurd hp (h p)

/-! ## Events that the rules allow -/

/-- What stays as it was, but for the commands at the places that `P` names. -/
structure Over (c : Config) (P : Nat → Prop) (t t' : Trace) : Prop where
  /-- Something was added. -/
  more : t <:+ t'
  /-- The rules were kept. -/
  kept : t.Kept (Allows c) → t'.Kept (Allows c)
  /-- The lists of pages. -/
  tabled : ∀ n, TabledTo c t n → TabledTo c t' n
  /-- The commands that are not named. -/
  sents : ∀ key, key < c.depth → ¬ P key → ∀ w, Sent t (c.queue + 64 * key) w → Sent t' (c.queue + 64 * key) w

variable {P : Nat → Prop}

theorem Over.rfl : Over c P t t := ⟨List.suffix_refl _, id, fun _ => id, fun _ _ _ _ => id⟩

theorem Over.trans (h : Over c P t t') (h' : Over c P t' t'') : Over c P t t'' :=
  ⟨h.more.trans h'.more, h'.kept ∘ h.kept, fun n => h'.tabled n ∘ h.tabled n,
    fun key hk hp w => h'.sents key hk hp w ∘ h.sents key hk hp w⟩

theorem over_event (z : c.Sizes) {e : Event} (ha : Allows c e t)
    (hp : ∀ key ws l, key < c.depth → e = .store (c.queue + 64 * key) ws l → P key) : Over c P t (e :: t) := by
  refine ⟨List.suffix_cons _ _, fun k => ⟨ha, k⟩, fun _ => tabled_stays z ha, fun key hk hn w hs => ?_⟩
  cases e with
  | store a ws l =>
    have p := places c
    have d := z.depth
    refine sent_other (Stores.length ha) ?_ hs
    rcases ha with ⟨n, h, rfl, -⟩ | ⟨n, h, rfl, -⟩ | ⟨n, h, rfl, -⟩ | ⟨n, job, h, -, rfl, -⟩
    · omega
    · omega
    · unfold Config.cleared; split <;> omega
    · have : key ≠ n := fun e => hn (e ▸ hp n ws l h _root_.rfl)
      omega
  | write | read | load | board => exact hs

/-- An answer to a question changes nothing. -/
theorem over_read (z : c.Sizes) {r v : Nat} : Over c P t (.read r v :: t) := over_event z trivial nofun
theorem over_load (z : c.Sizes) {a f : Nat} {ws : List Nat} : Over c P t (.load a ws f :: t) := over_event z trivial nofun

/-- The controller has come somewhere, and that stays so. -/
theorem follows_more {h : Hardware} {p : h.Place} (m : t <:+ t') (f : h.Follows t p) : h.Follows t' p := by
  obtain ⟨l, rfl⟩ := m
  induction l with
  | nil => exact f
  | cons e l ih => exact .stays e ih

/-- Where it can come to does not depend on what shows that it left. -/
theorem follows_hardware {chip : Chip} {p : (paths chip).Place} (f : (paths chip).Follows t p) : (hardware chip).Follows t p := by
  induction f with
  | begins b => exact .begins b
  | moves _ m ih => exact .moves ih m
  | stays e _ ih => exact .stays e ih

theorem follows_paths {chip : Chip} {p : (hardware chip).Place} (f : (hardware chip).Follows t p) : (paths chip).Follows t p := by
  induction f with
  | begins b => exact .begins b
  | moves _ m ih => exact .moves ih m
  | stays e _ ih => exact .stays e ih

/-! ## Where the controller is -/

/-- **Where a command can be that the controller has.** It had it before and did not show that it is done, or the driver
has just handed it over. -/
theorem at_command (z : c.Sizes) {e : Event} (k : Trace.Kept (Allows c) (e :: t)) :
    ∀ p, (hardware c.chip).At (e :: t) p → ∀ n a, p = .command n a →
      ((hardware c.chip).At t (.command n a) ∧ ¬ (hardware c.chip).Leaves e t (.command n a)) ∨
      ∃ new old i, e = .write (c.chip.tail n) new ∧ Bell t (c.chip.tail n) old ∧
        (n = 0 ∧ Handed 16 old new i ∧ a = c.adminQueue + 64 * i ∨ n = 1 ∧ Handed c.depth old new i ∧ a = c.queue + 64 * i) := by
  refine Hardware.at_next (h := hardware c.chip) (I := fun p => ∀ n a, p = .command n a → _) ?_ ?_ ?_
  · rintro p ⟨v, sizes, a, a', b, b', h1, h2, -, -, -, -, -, h⟩ n x rfl
    obtain ⟨rfl, -⟩ := runs_ready k h1 h2
    rcases h with h | h | h
    · exact absurd (by unfold Plain bits; decide) h
    · cases h
    · cases h
  · rintro p hp hl n a rfl
    exact .inl ⟨hp, hl⟩
  · intro p q hp _ m n a e'
    have pr := (rules z).follows hp.follows k
    subst e'
    cases p with
    | queue n' base size =>
      obtain ⟨rfl, new, rest, old, i, he, hb, hh, rfl⟩ := m
      cases he
      refine .inr ⟨new, old, i, rfl, hb, ?_⟩
      rcases pr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨rfl, hh, rfl⟩
      · exact .inr ⟨rfl, hh, rfl⟩
    | command n' a' => cases n' <;> exact m.elim
    | answers => exact m.elim
    | page => exact m.elim

/-- An event that hands nothing over. -/
theorem at_before (z : c.Sizes) {e : Event} (k : Trace.Kept (Allows c) (e :: t)) (he : ∀ n v, e ≠ .write (c.chip.tail n) v) {n a : Nat}
    (h : (hardware c.chip).At (e :: t) (.command n a)) :
    (hardware c.chip).At t (.command n a) ∧ ¬ (hardware c.chip).Leaves e t (.command n a) := by
  rcases at_command z k _ h n a rfl with h | ⟨new, _, _, h, _⟩
  · exact h
  · exact absurd h (he n new)

/-! ## What was read or written last -/

theorem seen_unique {x v v' : Nat} (h : Seen t x v) (h' : Seen t x v') : v = v' := by
  induction t with
  | nil => exact h.elim
  | cons e t ih =>
    cases e with
    | store | load =>
      unfold Seen at h h'
      split at h
      · next p => rw [ite_eq_left p, h] at h'; cases h'; rfl
      · next p => rw [ite_eq_right p] at h'; exact ih h h'
    | write | read | board => exact ih h h'

/-- An event elsewhere does not change it. -/
theorem seen_more {e : Event} {x v : Nat} (h : Seen t x v)
    (he : ∀ a ws l, e = .store a ws l ∨ e = .load a ws l → x < a ∨ a + 4 * ws.length ≤ x) : Seen (e :: t) x v := by
  cases e with
  | store a ws l => have := he a ws l (.inl rfl); unfold Seen; rw [ite_eq_right (by omega)]; exact h
  | load a ws l => have := he a ws l (.inr rfl); unfold Seen; rw [ite_eq_right (by omega)]; exact h
  | write | read | board => exact h

end OdoDrive.Nvme
