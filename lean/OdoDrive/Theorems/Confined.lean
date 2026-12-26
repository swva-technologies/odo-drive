-- SPDX-License-Identifier: MIT
import OdoDrive.Promises

/-!
# The main theorem in its general form

`Driver.Promise.confined` says that a controller can touch only the memory its driver was given. A
controller may have come to a place long ago, so a proof has to talk about everything that ever happened.
This file does that part once, for every kind of controller.

**What a driver still has to show** is in `Hardware.Rules`: which events it lets happen, which places it
prepared for the controller, and four facts about a single moment. The controller begins only at
prepared places, goes on only to prepared places, finds only memory of the grant there, and
no event that the driver lets happen spoils a place that was prepared. `Rules.confined` turns that into
the main theorem, and `Driver.confined_of_rules` into the first two promises of a driver.

What a device, a cable, a card or a network says comes in as reads and loads with any value. A driver
cannot choose them, so its rules have to allow them all, or its steps could not keep the rules.
-/

namespace OdoDrive

/-- Each event was allowed when it happened. -/
def Trace.Kept (allows : Event → Trace → Prop) : Trace → Prop
  | [] => True
  | e :: t => allows e t ∧ Trace.Kept allows t

/-- What was kept at the end was kept at every moment before. -/
theorem Trace.Kept.suffix {allows : Event → Trace → Prop} {t t' : Trace} (h : t.Kept allows)
    (hs : t' <:+ t) : t'.Kept allows := by
  induction t with
  | nil => rw [List.suffix_nil.mp hs]; trivial
  | cons e t ih =>
    rcases List.suffix_cons_iff.mp hs with rfl | hs
    · exact h
    · exact ih h.2 hs

/-- What a driver shows of the way it uses its controller. -/
structure Hardware.Rules (h : Hardware) (g : Grant) where
  /-- This event may happen after this trace. -/
  Allows : Event → Trace → Prop
  /-- The driver has prepared this place: whatever the controller may find there keeps to the grant. -/
  Prepared : Trace → h.Place → Prop
  /-- The controller begins only at places that are prepared. -/
  begins : ∀ {t p}, t.Kept Allows → h.Begins t p → Prepared t p
  /-- From there it goes on only to others that are. -/
  moves : ∀ {t p q}, t.Kept Allows → Prepared t p → h.Moves t p q → Prepared t q
  /-- What is prepared stays so. -/
  stays : ∀ {e t p}, Allows e t → t.Kept Allows → Prepared t p → Prepared (e :: t) p
  /-- **Every address and length there lies in the memory that the driver was given.** -/
  touches : ∀ {t p s}, t.Kept Allows → Prepared t p → h.Touches t p s → g.Covers s
  /-- The driver writes descriptors only where they belong. -/
  stores : ∀ {a words last t}, Allows (.store a words last) t →
    Span.Within ⟨a, 4 * words.length⟩ g.rings

namespace Hardware.Rules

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

end Hardware.Rules

/-- **A driver whose every step keeps the rules keeps its first two promises.** `Good` is what it knows of
its own state. -/
theorem Driver.confined_of_rules (d : Driver)
    (rules : ∀ c, d.Valid c → d.hardware.Rules (d.memory c).grant)
    (Good : d.Config → d.State → Trace → Prop)
    (start : ∀ c (v : d.Valid c) registers, d.Agrees c registers →
      let t : Trace := d.capabilities.map fun r => .read r (registers r)
      t.Kept (rules c v).Allows ∧ Good c (d.start c) t)
    (step : ∀ c (v : d.Valid c) h i, d.Happens c h → h.trace.Kept (rules c v).Allows →
      Good c h.state h.trace →
      (h.next c i).trace.Kept (rules c v).Allows ∧ Good c (h.next c i).state (h.next c i).trace) :
    ∀ c h, d.Valid c → d.Happens c h →
      (∀ t, t <:+ h.trace → d.hardware.Confined (d.memory c).grant t) ∧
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
theorem Trace.word_stored {t : Trace} {a last k v : Nat} {words : List Nat} (hk : k < words.length) :
    Trace.Word (.store a words last :: t) (a + 4 * k) v ↔ words[k]? = some v := by
  unfold Trace.Word
  rw [ite_eq_left (by omega), show (a + 4 * k - a) / 4 = k by omega]

/-- A word outside of the descriptor holds what it held. -/
theorem Trace.word_apart {t : Trace} {a last x v : Nat} {words : List Nat}
    (hx : x < a ∨ a + 4 * words.length ≤ x) :
    Trace.Word (.store a words last :: t) x v ↔ Trace.Word t x v := by
  rw [Trace.Word, ite_eq_right (by omega)]

end OdoDrive
