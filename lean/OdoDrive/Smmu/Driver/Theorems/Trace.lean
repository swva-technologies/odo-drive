-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Theorems
import OdoDrive.Smmu.Driver.Spec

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
  · obtain ⟨_, rfl, -⟩ := h; exact hv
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

/-! ## Orders -/

/-- No order is given or counted by this event. -/
def Silent (e : Event) : Prop := ∀ r v, e = .write r v → r ≠ ordersEnd ∧ r ≠ ordersDone

theorem Idle.stays {n : Nat} (h : Idle t n) (he : Silent e) : Idle (e :: t) n := by
  obtain ⟨l, t', h1, h2, h3⟩ := h
  refine ⟨e :: l, t', ?_, h2, fun x hx => ?_⟩
  · rcases h1 with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · exact h3 x hx

theorem Ordered.stays {n : Nat} (h : Ordered t n) (he : Asked e) : Ordered (e :: t) n := by
  obtain ⟨old, l, t', base, rfl, h2, h⟩ := h
  refine ⟨old, e :: l, t', base, rfl, fun x hx => ?_, h⟩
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
theorem Ordered.idle {n : Nat} (h : Ordered t n) : Idle (.read ordersDone n :: t) n := by
  obtain ⟨old, l, t', base, rfl, h2, h⟩ := h
  exact ⟨[], _, .inr rfl, (asked_end h2).mpr (register_write.mpr (by rw [ite_eq_left rfl])), nofun⟩

end OdoDrive.Smmu
