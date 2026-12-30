-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# What a driver has to show to be confined

`Driver.Promise.confined` says that a controller can touch only the memory its driver was given. A
controller may have come to a place long ago, so a proof has to talk about everything that ever happened.

**What a driver still has to show** is in `Hardware.Rules`: which events it lets happen, which places it
prepared for the controller, and four facts about a single moment. The controller begins only at
prepared places, goes on only to prepared places, finds only memory of the grant there, and
no event that the driver lets happen spoils a place that was prepared.

What a device, a cable, a card or a network says comes in as reads and loads with any value. A driver
cannot choose them, so its rules have to allow them all, or its steps could not keep the rules.
-/

namespace OdoDrive

/-- Each event was allowed when it happened. -/
def _root_.DmaIsolation.Trace.Kept (allows : Event → Trace → Prop) : Trace → Prop
  | [] => True
  | e :: t => allows e t ∧ DmaIsolation.Trace.Kept allows t

/-- What a driver shows of the way it uses its controller. -/
structure _root_.DmaIsolation.Hardware.Rules (h : Hardware) (g : Grant) where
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

/-- What a driver shows of each event besides: a store is where the controller is not at work, and a register that is
written is known. With `Trace.Kept` this gives `Driver.Promise.stores_free` and `Driver.Promise.writes_known`. -/
def _root_.DmaIsolation.Hardware.Careful (h : Hardware) : Event → Trace → Prop
  | .store a words _, t => ∀ p s, h.At t p → h.Uses t p s → Span.Apart ⟨a, 4 * words.length⟩ s
  | .write r _, _ => h.Known r
  | _, _ => True

/-- The controller is nowhere: it never began, or it left. -/
def _root_.DmaIsolation.Hardware.Away (h : Hardware) (t : Trace) : Prop := ∀ p, ¬ h.At t p

/-! The words above extend the package's; these names let `OdoDrive` call them as before. -/

export DmaIsolation (Trace.Kept Hardware.Rules Hardware.Rules.mk Hardware.Rules.Allows Hardware.Rules.Prepared Hardware.Rules.begins
  Hardware.Rules.moves Hardware.Rules.stays Hardware.Rules.touches Hardware.Rules.stores Hardware.Careful Hardware.Away)

end OdoDrive
