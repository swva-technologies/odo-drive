-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Spec

/-!
# The main theorem in its general form

A driver that keeps the rules in `OdoDrive.Confined.Spec` is confined. This is proved once, for every kind of
controller: `Rules.confined` turns the rules into the main theorem, and `Driver.confined_of_rules` into the first
two promises of a driver.
-/

namespace OdoDrive

/-- What was kept at the end was kept at every moment before. -/
theorem _root_.DmaIsolation.Trace.Kept.suffix {allows : Event → Trace → Prop} {t t' : Trace} (h : t.Kept allows)
    (hs : t' <:+ t) : t'.Kept allows := by
  induction t with
  | nil => rw [List.suffix_nil.mp hs]; trivial
  | cons e t ih =>
    rcases List.suffix_cons_iff.mp hs with rfl | hs
    · exact h
    · exact ih h.2 hs

end OdoDrive

namespace DmaIsolation.Hardware.Rules

open OdoDrive

variable {h : Hardware} {g : Grant}

/-- The controller is only ever at places that were prepared. -/
theorem follows (r : h.Rules g) {t : Trace} {p : h.Place} (f : h.Follows t p)
    (k : t.Kept r.Allows) : r.Prepared t p := by
  induction f with
  | begins b => exact r.begins k b
  | moves _ m ih => exact r.moves k (ih k) m
  | stays _ _ ih => exact r.stays k.1 k.2 (ih k.2)

/-- **The main theorem, for every controller:** if each event was allowed, then at every moment all
memory that the controller may touch is memory of the grant. -/
theorem confined (r : h.Rules g) {t : Trace} (k : t.Kept r.Allows) :
    ∀ t', t' <:+ t → h.Confined g t' :=
  fun _ hs _ ⟨_, f, ht⟩ => r.touches (k.suffix hs) (r.follows f (k.suffix hs)) ht

/-- Every descriptor that was written lies in the memory for descriptors. -/
theorem stores_inside (r : h.Rules g) {t : Trace} (k : t.Kept r.Allows) {a last : Nat}
    {words : List Nat} (hs : .store a words last ∈ t) :
    Span.Within ⟨a, 4 * words.length⟩ g.rings := by
  obtain ⟨later, before, rfl⟩ := List.append_of_mem hs
  exact r.stores (k.suffix (List.suffix_append later _)).1

end DmaIsolation.Hardware.Rules

namespace OdoDrive

/-! ## Where the controller may be right now -/

end OdoDrive

namespace DmaIsolation.Hardware

open OdoDrive

variable {h : Hardware} {t : Trace} {e : Event}

/-- It is only at places that it has come to. -/
theorem At.follows {p : h.Place} (f : h.At t p) : h.Follows t p := by
  induction f with
  | begins b => exact .begins b
  | moves _ m ih => exact .moves ih m
  | stays e _ _ ih => exact .stays e ih

/-- **How to know where it is after an event.** `I` has the places where it begins, those that it did not leave, and those
to which it goes on from there. -/
theorem at_next {I : h.Place → Prop} (begins : ∀ p, h.Begins (e :: t) p → I p)
    (stays : ∀ p, h.At t p → ¬ h.Leaves e t p → I p) (moves : ∀ p q, h.At (e :: t) p → I p → h.Moves (e :: t) p q → I q) :
    ∀ p, h.At (e :: t) p → I p := by
  intro p f
  generalize ht : e :: t = t' at f
  induction f with
  | begins b => subst ht; exact begins _ b
  | moves f m ih => subst ht; exact moves _ _ f (ih rfl) m
  | stays e' f l => cases ht; exact stays _ f l

/-- It is nowhere after an event at which it does not begin, if it was nowhere or left everything. -/
theorem away_next (begins : ∀ p, ¬ h.Begins (e :: t) p) (stays : ∀ p, h.At t p → h.Leaves e t p) : h.Away (e :: t) :=
  at_next (I := fun _ => False) begins (fun p f l => l (stays p f)) fun _ _ _ => False.elim

/-- Where it is nowhere, a store is careful. -/
theorem Away.careful (a : h.Away t) {x last : Nat} {words : List Nat} : h.Careful (.store x words last) t :=
  fun p _ f => absurd f (a p)

/-- What `Careful` is for. -/
theorem stores_free (k : t.Kept h.Careful) {a last : Nat} {words : List Nat} {before : Trace}
    (hs : (.store a words last :: before) <:+ t) (p : h.Place) (s : Span) (f : h.At before p) (u : h.Uses before p s) :
    Span.Apart ⟨a, 4 * words.length⟩ s := (k.suffix hs).1 p s f u

theorem writes_known (k : t.Kept h.Careful) {r v : Nat} (hs : .write r v ∈ t) : h.Known r := by
  obtain ⟨later, before, rfl⟩ := List.append_of_mem hs
  exact (k.suffix (List.suffix_append later _)).1

end DmaIsolation.Hardware

namespace OdoDrive

/-- **A driver whose every step keeps the rules keeps its first two promises.** `Good` is what it knows of
its own state. -/
theorem Driver.confined_of_rules (d : Driver)
    (rules : ∀ c, d.Valid c → (d.hardware c).Rules (d.memory c).grant)
    (Good : d.Config → d.State → Trace → Prop)
    (start : ∀ c (v : d.Valid c) registers, d.Agrees c registers →
      let t : Trace := d.capabilities.map fun r => .read r (registers r)
      t.Kept (rules c v).Allows ∧ Good c (d.start c) t)
    (step : ∀ c (v : d.Valid c) h i, d.Happens c h → h.trace.Kept (rules c v).Allows →
      Good c h.state h.trace →
      (h.next c i).trace.Kept (rules c v).Allows ∧ Good c (h.next c i).state (h.next c i).trace) :
    ∀ c h, d.Valid c → d.Happens c h →
      (∀ t, t <:+ h.trace → (d.hardware c).Confined (d.memory c).grant t) ∧
      ∀ a words last, .store a words last ∈ h.trace →
        Span.Within ⟨a, 4 * words.length⟩ (d.memory c).grant.rings := by
  intro c h v happens
  have all : h.trace.Kept (rules c v).Allows ∧ Good c h.state h.trace := by
    induction happens with
    | start registers agrees => exact start c v registers agrees
    | next i happens ih => exact step c v _ i happens ih.1 ih.2
  exact ⟨(rules c v).confined all.1, fun _ _ _ => (rules c v).stores_inside all.1⟩

/-! ## What a store changes -/

/-- After a store, a word of the descriptor holds what was stored. -/
theorem _root_.DmaIsolation.Trace.word_stored {t : Trace} {a last k v : Nat} {words : List Nat} (hk : k < words.length) :
    Trace.Word (.store a words last :: t) (a + 4 * k) v ↔ words[k]? = some v := by
  unfold Trace.Word
  rw [ite_eq_left (by omega), show (a + 4 * k - a) / 4 = k by omega]

/-- A word outside of the descriptor holds what it held. -/
theorem _root_.DmaIsolation.Trace.word_apart {t : Trace} {a last x v : Nat} {words : List Nat}
    (hx : x < a ∨ a + 4 * words.length ≤ x) :
    Trace.Word (.store a words last :: t) x v ↔ Trace.Word t x v := by
  rw [Trace.Word, ite_eq_right (by omega)]

@[simp] theorem word_write {t : Trace} {r v x y : Nat} : Trace.Word (.write r v :: t) x y ↔ t.Word x y := .rfl
@[simp] theorem word_read {t : Trace} {r v x y : Nat} : Trace.Word (.read r v :: t) x y ↔ t.Word x y := .rfl
@[simp] theorem word_load {t : Trace} {a f x y : Nat} {ws : List Nat} :
    Trace.Word (.load a ws f :: t) x y ↔ t.Word x y := .rfl
@[simp] theorem word_board {t : Trace} {r v x y : Nat} : Trace.Word (.board r v :: t) x y ↔ t.Word x y := .rfl

/-- Every word may hold something. -/
theorem word_exists (t : Trace) (x : Nat) : ∃ v, t.Word x v := by
  induction t with
  | nil => exact ⟨0, trivial⟩
  | cons e t ih =>
    cases e with
    | store a ws last =>
      by_cases h : a ≤ x ∧ x < a + 4 * ws.length ∧ (x - a) % 4 = 0
      · have : (x - a) / 4 < ws.length := by omega
        exact ⟨ws[(x - a) / 4], by rw [Trace.Word, ite_eq_left h]; exact List.getElem?_eq_getElem this⟩
      · obtain ⟨v, h'⟩ := ih; exact ⟨v, by rw [Trace.Word, ite_eq_right h]; exact h'⟩
    | write | read | load | board => exact ih

/-! ## What was written -/

@[simp] theorem wrote_write {t : Trace} {r v x y : Nat} : Trace.Wrote (.write r v :: t) x y ↔ t.Wrote x y := .rfl
@[simp] theorem wrote_read {t : Trace} {r v x y : Nat} : Trace.Wrote (.read r v :: t) x y ↔ t.Wrote x y := .rfl
@[simp] theorem wrote_load {t : Trace} {a f x y : Nat} {ws : List Nat} :
    Trace.Wrote (.load a ws f :: t) x y ↔ t.Wrote x y := .rfl

theorem wrote_same {t : Trace} {a last k v : Nat} {ws : List Nat} (h : ws[k]? = some v) :
    Trace.Wrote (.store a ws last :: t) (a + 4 * k) v := by
  have hk : k < ws.length := (List.getElem?_eq_some_iff.mp h).1
  rw [Trace.Wrote, ite_eq_left (by omega), show (a + 4 * k - a) / 4 = k by omega]; exact h

theorem wrote_other {t : Trace} {a last x v : Nat} {ws : List Nat} (hx : x < a ∨ a + 4 * ws.length ≤ x) :
    Trace.Wrote (.store a ws last :: t) x v ↔ t.Wrote x v := by
  rw [Trace.Wrote, ite_eq_right (by omega)]

/-- What was written is what is there. -/
theorem wrote_word {t : Trace} {x v w : Nat} (h : t.Wrote x v) (h' : t.Word x w) : w = v := by
  induction t with
  | nil => exact h.elim
  | cons e t ih =>
    cases e with
    | store a ws last =>
      unfold Trace.Wrote at h
      unfold Trace.Word at h'
      split at h
      · next p => rw [ite_eq_left p, h] at h'; cases h'; rfl
      · next p => rw [ite_eq_right p] at h'; exact ih h h'
    | write | read | load | board => exact ih h h'

/-- What was written is there. -/
theorem _root_.DmaIsolation.Trace.Wrote.word {t : Trace} {x v : Nat} (h : t.Wrote x v) : t.Word x v := by
  obtain ⟨w, hw⟩ := word_exists t x
  exact wrote_word h hw ▸ hw

/-! ## Lists of actions -/

/-- What some actions add to the trace. -/
def added (actions : List Action) : Trace := (actions.filterMap Action.event).reverse

@[simp] theorem added_nil : added [] = [] := rfl

theorem added_cons (a : Action) (l : List Action) : added (a :: l) = added l ++ a.event.toList := by
  unfold added; rw [List.filterMap_cons]; cases a.event <;> simp

theorem added_append (l l' : List Action) : added (l ++ l') = added l' ++ added l := by
  unfold added; rw [List.filterMap_append, List.reverse_append]

/-! The theorems above are about the package's words; these names let `OdoDrive` call them as before. -/

export DmaIsolation (Trace.Kept.suffix Hardware.Rules.follows Hardware.Rules.confined Hardware.Rules.stores_inside Hardware.At.follows
  Hardware.at_next Hardware.away_next Hardware.Away.careful Hardware.stores_free Hardware.writes_known Trace.word_stored
  Trace.word_apart Trace.Wrote.word)

end OdoDrive
