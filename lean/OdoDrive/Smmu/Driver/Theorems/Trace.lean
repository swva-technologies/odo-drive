-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Theorems
import OdoDrive.Smmu.Driver.Spec
import OdoDrive.Hardware.Smmu.Theorems

/-!
# What the SMMU can take registers and words for

`Fixed` is a register that holds one known value. `Only` is a word that the SMMU can take for nothing but such values. A flush makes the second out of what the
driver wrote (`flushed_word`), and nothing but a store at that place undoes it (`Only.stays`).
-/

namespace OdoDrive.Smmu

variable {t t' : Trace} {e : Event}

/-! ## Registers -/

theorem register_write {r' v' r v : Nat} : Register (.write r' v' :: t) r v ↔ if r' = r then v = v' else Register t r v := by
  simp [Register, Trace.Register]

/-- Only a write changes a register. -/
theorem register_other (h : ∀ r v, e ≠ .write r v) {r v : Nat} : Register (e :: t) r v ↔ Register t r v := by
  cases e with
  | write r' v' => exact absurd rfl (h r' v')
  | _ => simp [Register, Trace.Register]

/-- The register holds this value, and no other. -/
def Fixed (t : Trace) (r v : Nat) : Prop := ∀ w, Register t r w ↔ w = v

theorem Fixed.is {r v : Nat} (h : Fixed t r v) : Register t r v := (h v).mpr rfl

theorem set_write (r v : Nat) : Fixed (.write r v :: t) r v := fun w => by rw [register_write, ite_eq_left rfl]

/-- It keeps it until it is written. -/
theorem Fixed.stays {r v : Nat} (h : Fixed t r v) (he : ∀ x, e ≠ .write r x) : Fixed (e :: t) r v := fun w => by
  cases e with
  | write r' v' => rw [register_write, ite_eq_right fun x => he v' (by rw [x])]; exact h w
  | _ => exact (register_other (fun _ _ x => by cases x)).trans (h w)

/-! ## Words -/

/-- An event that is no store. -/
def NoStore (e : Event) : Prop := ∀ a ws l, e ≠ .store a ws l

theorem still_word (h : NoStore e) {x v : Nat} : Trace.Word (e :: t) x v ↔ t.Word x v := by
  cases e with
  | store a ws l => exact absurd rfl (h a ws l)
  | _ => rfl

theorem still_wrote (h : NoStore e) {x v : Nat} : Trace.Wrote (e :: t) x v ↔ t.Wrote x v := by
  cases e with
  | store a ws l => exact absurd rfl (h a ws l)
  | _ => rfl

/-- This event does not touch the word at `x`. -/
def Misses (e : Event) (x : Nat) : Prop := ∀ a ws l, e = .store a ws l → x < a ∨ a + 4 * ws.length ≤ x

theorem NoStore.misses (h : NoStore e) (x : Nat) : Misses e x := fun a ws l he => absurd he (h a ws l)

theorem misses_word {x v : Nat} (h : Misses e x) : Trace.Word (e :: t) x v ↔ t.Word x v := by
  cases e with
  | store a ws l => exact Trace.word_apart (h a ws l rfl)
  | _ => rfl

theorem misses_wrote {x v : Nat} (h : Misses e x) : Trace.Wrote (e :: t) x v ↔ t.Wrote x v := by
  cases e with
  | store a ws l => exact wrote_other (h a ws l rfl)
  | _ => rfl

/-- What is there is held. -/
theorem word_held {x v : Nat} (h : t.Word x v) : Held t x v := by
  cases t with
  | nil => trivial
  | cons e t => exact .inl h

/-- What is held after an event was held before, unless the event stored it. -/
theorem held_before {x v : Nat} (h : Misses e x) (hv : Held (e :: t) x v) : Held t x v := by
  rcases hv with hv | hv
  · exact word_held ((misses_word h).mp hv)
  · exact hv.2

/-- After a flush only what is there is held. -/
theorem flushed_word {x v : Nat} (h : Flushes e t) (hv : Held (e :: t) x v) : t.Word x v := by
  rcases hv with hv | hv
  · obtain ⟨_, _, rfl, -⟩ := h; exact hv
  · exact absurd h hv.1

/-- The SMMU can take this word for nothing but this value. -/
def Only (t : Trace) (x v : Nat) : Prop := ∀ w, Held t x w → w = v

theorem Only.stays {x v : Nat} (h : Only t x v) (he : Misses e x) : Only (e :: t) x v := fun w hw => h w (held_before he hw)

theorem flushed_only {x v : Nat} (h : Flushes e t) (hw : t.Wrote x v) : Only (e :: t) x v := fun _ hv => wrote_word hw (flushed_word h hv)

theorem Only.held {x v : Nat} (h : Only t x v) : Held t x v := by
  obtain ⟨w, hw⟩ := word_exists t x
  have := h w (word_held hw); subst this
  exact word_held hw

/-- A store of one word adds one value. -/
theorem held_stored {a l v w : Nat} (h : Held (.store a [v] l :: t) a w) : w = v ∨ Held t a w := by
  rcases h with h | h
  · refine .inl ?_
    have := (Trace.word_stored (t := t) (a := a) (last := l) (k := 0) (v := w) (words := [v]) (by simp)).mp h
    simpa using this.symm
  · exact .inr h.2

/-! ## Where walks may begin -/

/-- No walk may begin, nor is one on its way that began before, and the SMMU is at most at its queue, unless what it does is not
described. -/
def Quiet (chip : Chip) (t : Trace) : Prop :=
  (∀ low high size, ¬ Streams t low high size) ∧ ∀ p, (walks chip).At t p → Strange chip t ∨ ∃ base, p = .orders base

/-- Where the SMMU may be after an event, if it begins and moves only to its queue. -/
theorem queue_next {chip : Chip} (q : ∀ p, (walks chip).At t p → Strange chip t ∨ ∃ base, p = .orders base)
    (b : ∀ p, Begin chip (e :: t) p → Strange chip (e :: t) ∨ ∃ base, p = .orders base) :
    ∀ p, (walks chip).At (e :: t) p → Strange chip (e :: t) ∨ ∃ base, p = .orders base :=
  Hardware.at_next (h := walks chip) (I := fun p => Strange chip (e :: t) ∨ ∃ base, p = .orders base) b
    (fun p f _ => (q p f).imp Strange.cons id) fun p q _ i m => i.imp_right fun ⟨base, hp⟩ => by subst hp; cases m

/-- Where a walk may begin while none may. -/
theorem begins_quiet {chip : Chip} {u : Trace} (h : ∀ low high size, ¬ Streams u low high size) {p : Place} (b : Begin chip u p) :
    Strange chip u ∨ ∃ base, p = .orders base := by
  cases b with
  | strange x => exact .inl x
  | orders => exact .inr ⟨_, rfl⟩
  | streams x => exact absurd x (h _ _ _)
  | twoLevel x => exact absurd x (h _ _ _)

theorem quiet_first {chip : Chip} : Quiet chip [] := by
  refine ⟨fun _ _ _ => id, fun p f => ?_⟩
  generalize ht : ([] : Trace) = u at f
  induction f with
  | begins b => subst ht; exact begins_quiet (fun _ _ _ => id) b
  | moves _ m ih =>
    subst ht
    rcases ih rfl with x | ⟨base, rfl⟩
    · exact .inl x
    · cases m
  | stays _ _ _ => cases ht

/-- It stays so while the SMMU does not translate. -/
theorem Quiet.stays {chip : Chip} (q : Quiet chip t) {v : Nat} (h : Fixed (e :: t) control v) (b : bit v 0 = false) : Quiet chip (e :: t) := by
  have n : ∀ low high size, ¬ Streams (e :: t) low high size := by
    rintro low high size (⟨w, hw, b', -⟩ | ⟨-, x⟩)
    · rw [(h w).mp hw, b] at b'; cases b'
    · exact q.1 _ _ _ x
  exact ⟨n, queue_next q.2 fun _ => begins_quiet n⟩

/-- A flush forgets the table of streams. -/
theorem flushes_table (f : Flushes e t) : ForgetsTable e t := (Flushes.forgets (chip := ⟨0, false, 0, 0, false⟩) f).1

/-- **A flush while the SMMU does not translate** ends every walk, if the SMMU is at no stream that it does not forget. -/
theorem flushed_quiet {chip : Chip} (f : Flushes e t) {v : Nat} (h : Fixed (e :: t) control v) (b : bit v 0 = false)
    (hs : ∀ stream address name, (walks chip).At t (.entry stream address name) → stream < 2 ^ 32) : Quiet chip (e :: t) := by
  have n : ∀ low high size, ¬ Streams (e :: t) low high size := by
    rintro low high size (⟨w, hw, b', -⟩ | ⟨x, -⟩)
    · rw [(h w).mp hw, b] at b'; cases b'
    · exact x (flushes_table f)
  have fo := Flushes.forgets (chip := chip) f
  refine ⟨n, Hardware.at_next (h := walks chip) (I := fun p => Strange chip (e :: t) ∨ ∃ base, p = .orders base) (fun _ => begins_quiet n)
    (fun p a l => ?_) fun p q _ i m => i.imp_right fun ⟨base, hp⟩ => by subst hp; cases m⟩
  cases p with
  | orders base => exact .inr ⟨_, rfl⟩
  | streams => exact absurd fo.1 l
  | entry stream address name => exact absurd (fo.2.1 _ (hs _ _ _ a)) l
  | table => exact absurd (fo.2.2 _ _ _) l
  | page => exact absurd (fo.2.2 _ _ _) l

/-- While the SMMU translates, walks begin where its registers say. -/
theorem streams_now {v low high size : Nat} (h : Register t control v) (b : bit v 0) (h1 : Register t streamsLow low) (h2 : Register t streamsHigh high)
    (h3 : Register t streamsSize size) : Streams t low high size := by
  cases t with
  | nil => rw [show v = 0 from h rfl] at b; exact absurd b (by decide)
  | cons e t => exact .inl ⟨v, h, b, h1, h2, h3⟩

/-! ## Changes of what runs -/

/-- What runs was never changed too early, and the last change has taken effect. -/
def Steady (t : Trace) : Prop := ¬ Hasty t ∧ Settled t

theorem _root_.DmaIsolation.Arm.SmmuV3.Settled.stays (h : Settled t) (he : ∀ v, e ≠ .write control v) : Settled (e :: t) := by
  cases e with
  | write r v => exact ⟨fun x => he v (by rw [x]), h⟩
  | read r v => exact .inl h
  | _ => exact h

theorem patient_stays (h : ¬ Hasty t) (he : ∀ v, e ≠ .write control v) : ¬ Hasty (e :: t) := by
  cases e with
  | write r v => exact fun x => x.elim (fun y => he v (by rw [y.1])) h
  | _ => exact h

theorem Steady.stays (h : Steady t) (he : ∀ v, e ≠ .write control v) : Steady (e :: t) := ⟨patient_stays h.1 he, h.2.stays he⟩

/-- A change that comes in time. -/
theorem Steady.changes (h : Steady t) (v : Nat) : ¬ Hasty (.write control v :: t) := fun x => x.elim (fun y => y.2 h.2) h.1

/-- The SMMU says that the change has taken effect. -/
theorem settled_says {v x : Nat} (h : Fixed t control x) (hv : bits v 0 5 = x) : Settled (.read controlDone v :: t) := .inr ⟨rfl, (h _).mpr hv⟩

/-! ## Orders -/

/-- No order is given or counted by this event. -/
def Silent (e : Event) : Prop := ∀ r v, e = .write r v → r ≠ ordersEnd ∧ r ≠ ordersDone

theorem _root_.DmaIsolation.Arm.SmmuV3.Idle.stays {n : Nat} (h : Idle t n) (he : Silent e) : Idle (e :: t) n := by
  obtain ⟨l, t', v, h1, h2, h3⟩ := h
  refine ⟨e :: l, t', v, ?_, h2, fun x hx => ?_⟩
  · rcases h1 with rfl | ⟨rfl, hv⟩
    · exact .inl rfl
    · exact .inr ⟨rfl, hv⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact h3 x hx

theorem _root_.DmaIsolation.Arm.SmmuV3.Ordered.stays {n : Nat} (h : Ordered t n) (he : Asked e) : Ordered (e :: t) n := by
  obtain ⟨old, o, l, t', base, rfl, h2, h⟩ := h
  refine ⟨old, o, e :: l, t', base, rfl, fun x hx => ?_, h⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact h2 x hx

theorem asked_end {l : Trace} (h : ∀ x ∈ l, Asked x) {r v : Nat} : Register (l ++ t) r v ↔ Register t r v := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.cons_append, register_other]
    · exact ih fun x hx => h x (.tail _ hx)
    · rintro r v rfl; exact h _ (.head _)

/-- When the orders are carried out, the SMMU is idle. -/
theorem _root_.DmaIsolation.Arm.SmmuV3.Ordered.idle {n : Nat} (h : Ordered t n) : Idle (.read ordersDone n :: t) n := by
  obtain ⟨old, -, l, t', base, rfl, h2, -, -, -, -, hn, -⟩ := h
  exact ⟨[], _, n, .inr ⟨rfl, by omega⟩, (asked_end h2).mpr (register_write.mpr (by rw [ite_eq_left rfl])), nofun⟩

/-- Orders of a flush were given up to a place of the queue. -/
theorem _root_.DmaIsolation.Arm.SmmuV3.Ordered.small {n : Nat} (h : Ordered t n) : n < 8 := by
  obtain ⟨old, -, l, t', base, -, -, -, -, -, -, hn, -⟩ := h
  rw [hn]; exact Nat.mod_lt _ (by decide)

/-- When the SMMU says that it is there, it forgot everything. -/
theorem _root_.DmaIsolation.Arm.SmmuV3.Ordered.flushes {n : Nat} (h : Ordered t n) : Flushes (.read ordersDone n) t :=
  ⟨n, n, rfl, Nat.mod_eq_of_lt (Nat.lt_trans h.small (by decide)), h⟩

export DmaIsolation.Arm.SmmuV3 (Settled.stays Idle.stays Ordered.stays Ordered.idle Ordered.small Ordered.flushes)

end OdoDrive.Smmu
