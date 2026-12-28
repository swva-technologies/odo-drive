-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Pipes.Refinement
import OdoDrive.Usb.Devices.Impl
import OdoDrive.Usb.Devices.Spec
import OdoDrive.Usb.Report.Refinement

/-!
# The core of the devices does what the specification says

Both are written line by line in the same way, on the same words. So a step without a loop is equal by definition, and
only the searches, the reader and the writers of acts need more than that.
-/

namespace OdoDrive.Core.Usb

open OdoDrive.Usb.Devices (Words)
open OdoDrive.Usb (Act keyChanges buttonChanges)

/-- The memory holds these words, after at most so many rounds. -/
def Same (m : M) (s : Words) (most : Nat) : Prop := m.words = s ∧ m.rounds ≤ most

variable {m a b : M} {s x y : Words} {n k : Nat}

theorem same_self (m : M) : Same m m.words m.rounds := ⟨rfl, Nat.le_refl _⟩

theorem Same.more (h : Same m s n) (l : n ≤ k) : Same m s k := ⟨h.1, Nat.le_trans h.2 l⟩

theorem Same.ite {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) (h : q → Same a x n) (g : ¬ q → Same b y n) :
    Same (if p then a else b) (if q then x else y) n := by
  by_cases c : q
  · rw [ite_eq_left c, ite_eq_left (e.mpr c)]; exact h c
  · rw [ite_eq_right c, ite_eq_right (mt e.mp c)]; exact g c

theorem Same.put (h : Same m s n) (a v : UInt64) (p : a.toNat < 1056) : Same (put m a v p) (OdoDrive.Usb.Devices.put s a v) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.give (h : Same m s n) (i f v : UInt64) (p : f.toNat < 24) : Same (give m i f v p) (OdoDrive.Usb.Devices.give s i f v) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.hold (h : Same m s n) (i v : UInt64) : Same (hold m i v) (OdoDrive.Usb.Devices.hold s i v) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.restart (h : Same m s n) : Same (restart m) (OdoDrive.Usb.Devices.restart s) n := h.put ..
theorem Same.stay (h : Same m s n) : Same (stay m) (OdoDrive.Usb.Devices.stay s) n := h.put ..

theorem Same.soon (h : Same m s n) (t : UInt64) : Same (soon m t) (OdoDrive.Usb.Devices.soon s t) n := by
  obtain ⟨rfl, r⟩ := h; exact Same.ite Iff.rfl (fun _ => ⟨rfl, r⟩) fun _ => ⟨rfl, r⟩

theorem Same.lose (h : Same m s n) (i : UInt64) : Same (lose m i) (OdoDrive.Usb.Devices.lose s i) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.fail (h : Same m s n) (i : UInt64) : Same (fail m i) (OdoDrive.Usb.Devices.fail s i) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.next (h : Same m s n) : Same (next m) (OdoDrive.Usb.Devices.next s) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.order (h : Same m s n) (k w a b c d e : UInt64) : Same (order m k w a b c d e) (OdoDrive.Usb.Devices.order s k w a b c d e) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.control (h : Same m s n) (k q : UInt64) : Same (control m k q) (OdoDrive.Usb.Devices.control s k q) n := h.order ..

theorem Same.fetch (h : Same m s n) (k q l : UInt64) : Same (fetch m k q l) (OdoDrive.Usb.Devices.fetch s k q l) n := by
  obtain ⟨rfl, r⟩ := h; exact (Same.order ⟨rfl, r⟩ ..)

theorem Same.busied (h : Same m s n) (w i : UInt64) : Same (busied m w i) (OdoDrive.Usb.Devices.busied s w i) n := (h.put ..).put ..

theorem Same.listen (h : Same m s n) (i l : UInt64) : Same (listen m i l) (OdoDrive.Usb.Devices.listen s i l) n := by
  obtain ⟨rfl, r⟩ := h; exact (Same.order ⟨rfl, r⟩ ..).give _ _ _ (by split <;> decide)

theorem Same.command (h : Same m s n) (k i : UInt64) (all : Bool) : Same (command m k i all) (OdoDrive.Usb.Devices.command s k i all) n := by
  obtain ⟨rfl, r⟩ := h
  exact ((((((((Same.order ⟨rfl, r⟩ ..).put ..).put ..).put ..).put ..).put ..).put ..).put ..)

theorem Same.goes (h : Same m s n) (i a w : UInt64) : Same (goes m i a w) (OdoDrive.Usb.Devices.goes s i a w) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.leave (h : Same m s n) (i : UInt64) : Same (leave m i) (OdoDrive.Usb.Devices.leave s i) n := (h.put ..).goes ..

theorem Same.quick (h : Same m s n) (i v : UInt64) : Same (quick m i v) (OdoDrive.Usb.Devices.quick s i v) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.seen (h : Same m s n) (i v : UInt64) : Same (seen m i v) (OdoDrive.Usb.Devices.seen s i v) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.create (h : Same m s n) (i p q t : UInt64) : Same (create m i p q t) (OdoDrive.Usb.Devices.create s i p q t) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.ready (h : Same m s n) (i : UInt64) : Same (ready m i) (OdoDrive.Usb.Devices.ready s i) n := by
  obtain ⟨rfl, r⟩ := h
  unfold ready OdoDrive.Usb.Devices.ready
  refine ((Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_).put ..).goes ..
  · exact ⟨rfl, r⟩
  · exact ⟨rfl, r⟩

theorem perform_does (m : M) (i : UInt64) : Same (perform m i) (OdoDrive.Usb.Devices.perform m.words i) m.rounds := by
  have h := same_self m
  unfold perform OdoDrive.Usb.Devices.perform
  refine Same.busied ?_ ..
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h.order ..) fun _ => h.control ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.fetch ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => (h.command ..).order ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.command ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.fetch ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.command ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.fetch ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.command ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.control ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.fetch ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.control ..) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => h.control ..) fun _ => h.control ..

/-! ## The searches -/

/-- What a search has done after some places. -/
theorem search_does (m : M) (p : UInt64 → Bool) (r : M) (q : UInt64 → M → Bool)
    (hq : ∀ i m', m'.words = m.words → q i m' = p i)
    (hr : r = loop (fun _ _ _ _ => True) 32 0 0 0 m trivial
      (fun _ i _ _ m _ _ => if q i m then .stop (put m 41 i) else .again (i + 1) 0 0 m trivial) (fun _ _ _ m _ => put m 41 32)) :
    Same r (OdoDrive.Usb.Devices.put m.words 41 (OdoDrive.Usb.Devices.search p)) (m.rounds + 32) := by
  subst hr
  refine loop_rule (size := 1056) (known := fun _ _ _ _ => True)
    (inv := fun left i _ _ m' => i.toNat + left.toNat = 32 ∧ m'.words = m.words ∧ m'.rounds + left.toNat = m.rounds + 32 ∧
      ∀ j, j < i.toNat → p j.toUInt64 = false)
    (result := fun r => Same r (OdoDrive.Usb.Devices.put m.words 41 (OdoDrive.Usb.Devices.search p)) (m.rounds + 32)) ?_ ?_ 32 0 0 0 m trivial
    ⟨rfl, rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · intro left i _ _ m' h0 _ ⟨i1, i2, i3, i4⟩
    have l0 : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have l1 : (left - 1).toNat = left.toNat - 1 := room_less h0
    have back : i.toNat.toUInt64 = i := by simp [Nat.toUInt64]
    by_cases c : p i = true
    · rw [ite_eq_left ((hq i m'.tick i2).trans c)]
      have e : OdoDrive.Usb.Devices.search p = i := by
        unfold OdoDrive.Usb.Devices.search
        have : (List.range 32).find? (fun i => p i.toUInt64) = some i.toNat := by
          rw [List.find?_range_eq_some]
          exact ⟨by rw [back]; exact c, List.mem_range.mpr (by omega), fun j hj => by rw [i4 j hj]; rfl⟩
        rw [this]; exact back
      exact ⟨by rw [e]; show OdoDrive.Usb.Devices.put m'.words 41 i = _; rw [i2], by show m'.rounds + 1 ≤ _; omega⟩
    · rw [ite_eq_right (by rw [hq i m'.tick i2]; exact c)]
      have i1' : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 1056) (by simp; omega)
      refine ⟨by omega, i2, by show m'.rounds + 1 + _ = _; omega, fun j hj => ?_⟩
      by_cases e : j = i.toNat
      · subst e; rw [back]; simpa using c
      · exact i4 j (by omega)
  · intro i _ _ m' _ ⟨i1, i2, i3, i4⟩
    have e : OdoDrive.Usb.Devices.search p = 32 := by
      unfold OdoDrive.Usb.Devices.search
      rw [List.find?_eq_none.mpr fun j hj => by
        rw [i4 j (by have := List.mem_range.mp hj; simp at i1; omega)]; exact Bool.false_ne_true]
      rfl
    exact ⟨by rw [e]; show OdoDrive.Usb.Devices.put m'.words 41 32 = _; rw [i2], by simp at i3; show m'.rounds ≤ _; omega⟩

theorem find_does (m : M) (p parent port : UInt64) : Same (find m p parent port)
    (OdoDrive.Usb.Devices.put m.words 41 (OdoDrive.Usb.Devices.find m.words p parent port)) (m.rounds + 32) :=
  search_does m _ _ (fun i m => i / word m 12 = p && (used m i && (!dying m i && (of m i 2 = parent && of m i 3 = port))))
    (fun i m' e => by obtain ⟨w, _⟩ := m'; obtain rfl : w = m.words := e; rfl) rfl

theorem unused_does (m : M) (p : UInt64) : Same (unused m p)
    (OdoDrive.Usb.Devices.put m.words 41 (OdoDrive.Usb.Devices.unused m.words p)) (m.rounds + 32) :=
  search_does m _ _ (fun i m => i / word m 12 = p && !used m i)
    (fun i m' e => by obtain ⟨w, _⟩ := m'; obtain rfl : w = m.words := e; rfl) rfl

/-- What a search leaves in word 41 is its answer. -/
theorem at41 {c : UInt64} (h : Same a (OdoDrive.Usb.Devices.put s 41 c) n) : c = word a 41 := by
  show _ = a.words 41
  rw [h.1]; rfl

/-! ## Answers -/

theorem stored_does (m : M) (i moved : UInt64) : Same (stored m i moved) (OdoDrive.Usb.Devices.stored m.words i moved) (m.rounds + 256) := by
  unfold stored OdoDrive.Usb.Devices.stored
  dsimp only
  have h : Same (readPipes m moved) (OdoDrive.Usb.Devices.put (OdoDrive.Usb.Devices.put m.words 37
      (OdoDrive.Usb.readPipes (OdoDrive.Usb.Devices.sent m.words moved)).out) 38 (OdoDrive.Usb.readPipes (OdoDrive.Usb.Devices.sent m.words moved)).into)
      (m.rounds + 256) := readPipes_does m moved
  generalize readPipes m moved = m1 at h
  generalize OdoDrive.Usb.Devices.put (OdoDrive.Usb.Devices.put m.words _ _) _ _ = s1 at h ⊢
  obtain ⟨rfl, r⟩ := h
  have h : Same m1 m1.words (m.rounds + 256) := ⟨rfl, r⟩
  exact Same.ite Iff.rfl (fun _ => h.leave ..) fun _ => ((h.give ..).give ..).goes ..

theorem configured_does (m : M) (i moved : UInt64) : Same (configured m i moved) (OdoDrive.Usb.Devices.configured m.words i moved) (m.rounds + 512) := by
  unfold configured OdoDrive.Usb.Devices.configured
  dsimp only
  have h : Same (readConfiguration m moved) _ _ := readConfiguration_does m moved
  have e1 : OdoDrive.Usb.bootWord (OdoDrive.Usb.Devices.sent m.words moved) 0 = (readConfiguration m moved).words 37 := by rw [h.1]; rfl
  have h' : Same (readConfiguration m moved) (OdoDrive.Usb.Devices.put (OdoDrive.Usb.Devices.put (OdoDrive.Usb.Devices.put m.words 37
      (OdoDrive.Usb.bootWord (OdoDrive.Usb.Devices.sent m.words moved) 0)) 38 (OdoDrive.Usb.bootWord (OdoDrive.Usb.Devices.sent m.words moved) 1)) 39
      (OdoDrive.Usb.readHub (OdoDrive.Usb.Devices.sent m.words moved))) (m.rounds + 256) := h
  generalize readConfiguration m moved = m1 at h'
  generalize OdoDrive.Usb.Devices.put (OdoDrive.Usb.Devices.put (OdoDrive.Usb.Devices.put m.words _ _) _ _) _ _ = s1 at h' ⊢
  have w : word m 896 = m.words 896 := rfl
  rw [w]
  generalize m.words 896 = w
  obtain ⟨rfl, r⟩ := h'
  have h : Same m1 m1.words (m.rounds + 512) := ⟨rfl, by omega⟩
  refine Same.ite Iff.rfl (fun _ => h.fail ..) fun _ => ?_
  have g := h.give i 15 (w / 1099511627776 % 256) (by decide)
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => g.leave ..) fun _ => ?_) fun _ => Same.ite Iff.rfl (fun _ => (stored_does ..).more ?_) fun _ => ?_
  · exact (g.give ..).goes ..
  · show m1.rounds + 256 ≤ _; omega
  · exact ((g.give ..).give ..).goes ..

theorem advance_does (m : M) (i moved granted : UInt64) :
    Same (advance m i moved granted) (OdoDrive.Usb.Devices.advance m.words i moved granted) (m.rounds + 512) := by
  have h := (same_self m).more (Nat.le_add_right _ 512)
  unfold advance OdoDrive.Usb.Devices.advance
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · refine Same.ite Iff.rfl (fun _ => ?_) fun _ => h.goes ..
    exact Same.ite Iff.rfl (fun _ => (h.quick ..).goes ..) fun _ => h.leave ..
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · refine Same.ite Iff.rfl (fun _ => h.fail ..) fun _ => Same.ite Iff.rfl (fun _ => h.goes ..) fun _ => ?_
    exact Same.ite Iff.rfl (fun _ => h.fail ..) fun _ => (h.quick ..).goes ..
  refine Same.ite Iff.rfl (fun _ => ((h.give ..).hold ..).goes ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.goes ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
    · exact Same.ite Iff.rfl (fun _ => h.fail ..) fun _ => Same.ite Iff.rfl (fun _ => h.leave ..) fun _ => h.goes ..
    · exact Same.ite Iff.rfl (fun _ => h.fail ..) fun _ => ((h.give ..).give ..).goes ..
  refine Same.ite Iff.rfl (fun _ => h.goes ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => configured_does ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.goes ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h.ready ..) fun _ => h.goes ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · exact Same.ite Iff.rfl (fun _ => h.leave ..) fun _ => (((h.give ..).give ..).give ..).goes ..
  refine Same.ite Iff.rfl (fun _ => h.goes ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · exact Same.ite Iff.rfl (fun _ => (h.give ..).goes ..) fun _ => h.ready ..
  · exact Same.ite Iff.rfl (fun _ => h.goes ..) fun _ => h.ready ..

theorem heard_does (m : M) (i moved : UInt64) : Same (heard m i moved) (OdoDrive.Usb.Devices.heard m.words i moved) (m.rounds + 64) := by
  unfold heard OdoDrive.Usb.Devices.heard
  dsimp only
  generalize hp : of m i 23 % 16 = port
  rw [show OdoDrive.Usb.Devices.of m.words i OdoDrive.Usb.Devices.Of.look % 16 = port from hp]
  generalize hw : word m 896 = w
  rw [show m.words 896 = w from hw]
  have F := find_does m (i / word m 12) (i % 32 + 1) port
  have e := at41 F
  rw [show OdoDrive.Usb.Devices.find m.words (i / OdoDrive.Usb.Devices.get m.words OdoDrive.Usb.Devices.At.perPort) (i % 32 + 1) port = _ from e]
  rw [e] at F
  generalize find m (i / word m 12) (i % 32 + 1) port = m1 at F
  rw [show OdoDrive.Usb.Devices.put m.words OdoDrive.Usb.Devices.At.found (word m1 41) = m1.words from F.1.symm]
  have h : Same m1 m1.words (m.rounds + 32) := ⟨rfl, F.2⟩
  generalize word m1 41 = child
  have g : Same (give m1 i 5 (later (word m1 0) 1000)) (OdoDrive.Usb.Devices.give m1.words i OdoDrive.Usb.Devices.Of.rest
    (OdoDrive.Usb.Devices.later (OdoDrive.Usb.Devices.get m1.words OdoDrive.Usb.Devices.At.now) 1000)) (m.rounds + 32) := h.give ..
  generalize give m1 i 5 (later (word m1 0) 1000) = m2 at g ⊢
  generalize OdoDrive.Usb.Devices.give m1.words i OdoDrive.Usb.Devices.Of.rest _ = s2 at g ⊢
  obtain ⟨rfl, r⟩ := g
  have h : Same m2 m2.words (m.rounds + 64) := ⟨rfl, by omega⟩
  refine Same.ite Iff.rfl (fun _ => h.fail ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · exact (Same.ite Iff.rfl (fun _ => h.lose ..) fun _ => h).give ..
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · exact (Same.ite Iff.rfl (fun _ => h.lose ..) fun _ => h).seen ..
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · exact Same.ite Iff.rfl (fun _ => h.lose ..) fun _ => h.seen ..
  refine Same.ite Iff.rfl (fun _ => h) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h.seen ..) fun _ => ?_
  have U := unused_does m2 (i / word m2 12)
  have e := at41 U
  rw [show OdoDrive.Usb.Devices.unused m2.words (i / OdoDrive.Usb.Devices.get m2.words OdoDrive.Usb.Devices.At.perPort) = _ from e]
  rw [e] at U
  generalize unused m2 (i / word m2 12) = m3 at U
  rw [show OdoDrive.Usb.Devices.put m2.words OdoDrive.Usb.Devices.At.found (word m3 41) = m3.words from U.1.symm]
  have h : Same m3 m3.words (m.rounds + 64) := ⟨rfl, by have := U.2; omega⟩
  exact Same.ite Iff.rfl (fun _ => (h.create ..).seen ..) fun _ => h.give ..

theorem answered_does (m : M) (ok : Bool) (moved granted : UInt64) :
    Same (answered m ok moved granted) (OdoDrive.Usb.Devices.answered m.words ok moved granted) (m.rounds + 512) := by
  unfold answered OdoDrive.Usb.Devices.answered
  dsimp only
  rw [show OdoDrive.Usb.Devices.target m.words = target m from rfl, show OdoDrive.Usb.Devices.get m.words OdoDrive.Usb.Devices.At.busy = word m 4 from rfl,
    show OdoDrive.Usb.Devices.get m.words OdoDrive.Usb.Devices.At.who = word m 5 from rfl]
  generalize target m = blame
  generalize word m 4 = work
  generalize word m 5 = i
  have h : Same (restart (put m 4 0)) (OdoDrive.Usb.Devices.restart (OdoDrive.Usb.Devices.put m.words OdoDrive.Usb.Devices.At.busy 0)) m.rounds :=
    ((same_self m).put ..).restart
  generalize restart (put m 4 0) = m1 at h ⊢
  generalize OdoDrive.Usb.Devices.restart _ = s1 at h ⊢
  obtain ⟨rfl, r⟩ := h
  have h : Same m1 m1.words (m.rounds + 512) := ⟨rfl, by omega⟩
  refine Same.ite Iff.rfl (fun _ => h) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => (h.hold ..).give ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · exact Same.ite Iff.rfl (fun _ => (h.give ..).hold ..) fun _ => h
  refine Same.ite Iff.rfl (fun _ => h.fail ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => (advance_does ..).more (by omega)) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => (heard_does ..).more (by omega)) fun _ => h.give ..

/-! ## Acts -/

theorem signed_tells {i : UInt64} {typed : Bool} {acts : List Act} (h : Same a (said (signed m i (if typed then 1 else 0)).words acts) n) :
    Same a (OdoDrive.Usb.Devices.tell m.words i typed acts) n := by
  refine ⟨h.1.trans ?_, h.2⟩
  funext j
  have w : (signed m i (if typed then 1 else 0)).words j = if j = 34 then (if typed then 1 else 0) else if j = 33 then of m i 0 else m.words j := rfl
  unfold said OdoDrive.Usb.Devices.tell
  rw [w]
  by_cases e1 : j = 32
  · rw [ite_eq_left e1, ite_eq_left e1]
  rw [ite_eq_right e1, ite_eq_right e1]
  by_cases e2 : j = 33
  · subst e2; rfl
  rw [ite_eq_right e2]
  by_cases e3 : j = 34
  · subst e3; rfl
  rw [ite_eq_right e3, ite_eq_right e3, ite_eq_right e2]

theorem signed_nil {i t : UInt64} (h : m.words 32 = 0) : (signed m i t).words = said (signed m i t).words [] :=
  (said_nil (s := (signed m i t).words) h).symm

theorem keys_tell {i old new : UInt64} (h : m.words 32 = 0) :
    Same (keyActs (signed m i 1) old new) (OdoDrive.Usb.Devices.tell m.words i true (keyChanges old new)) (m.rounds + 28) := by
  have k := keyActs_does (held := old) (now := new) (signed_nil (m := m) (i := i) (t := 1) h)
  exact signed_tells (typed := true) ⟨k.1, Nat.le_of_eq k.2⟩

theorem buttons_tell {i old new : UInt64} (h : m.words 32 = 0) :
    Same (buttonActs (signed m i 0) old new) (OdoDrive.Usb.Devices.tell m.words i false (buttonChanges old new)) (m.rounds + 28) := by
  have k := buttonActs_does (held := old) (now := new) (signed_nil (m := m) (i := i) (t := 0) h)
  exact signed_tells (typed := false) ⟨k.1, by rw [k.2]; exact Nat.add_le_add_left (by decide) _⟩

theorem moves_tell {i old new : UInt64} {few : Prop} [Decidable few] (h : m.words 32 = 0) (r : UInt64) :
    Same (if few then buttonActs (signed m i 0) old new else moveAct (buttonActs (signed m i 0) old new) r)
      (OdoDrive.Usb.Devices.tell m.words i false (buttonChanges old new ++ if few then [] else OdoDrive.Usb.moveWord r)) (m.rounds + 28) := by
  have k := buttonActs_does (held := old) (now := new) (signed_nil (m := m) (i := i) (t := 0) h)
  have b : (buttonActs (signed m i 0) old new).rounds ≤ m.rounds + 28 := by rw [k.2]; exact Nat.add_le_add_left (by decide) _
  by_cases c : few
  · rw [ite_eq_left c, ite_eq_left c, List.append_nil]; exact buttons_tell h
  · rw [ite_eq_right c, ite_eq_right c]
    have l : (buttonChanges old new).length < 32 := by
      have a := lowBits_length old.toNat new.toNat 3
      have b := lowBits_length new.toNat old.toNat 3
      unfold buttonChanges; rw [List.length_append, List.length_map, List.length_map]; omega
    have g := moveAct_does (r := r) k.1 l
    exact signed_tells (typed := false) ⟨g.1, by rw [g.2]; exact b⟩

theorem report_does (m : M) (h0 : m.words 32 = 0) (i lane moved : UInt64) :
    Same (report m i lane moved) (OdoDrive.Usb.Devices.report m.words i lane moved) (m.rounds + 28) := by
  unfold report OdoDrive.Usb.Devices.report
  refine Same.restart (((Same.give (Same.give ?_ ..) _ _ _ (by split <;> decide)).put ..))
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · dsimp only
    have e : ∀ old, (if moved < 8 ∨ unsure (word m 896) = true then old else pressed (word m 896)) =
        if moved < 8 ∨ OdoDrive.Usb.Unsure (m.words 896) then old else OdoDrive.Usb.pressed (m.words 896) := fun old =>
      ite_congr (propext (or_congr_right (unsure_iff _))) (fun _ => rfl) fun _ => pressed_eq _
    rw [e]
    exact Same.give (keys_tell h0) ..
  · exact Same.give (moves_tell h0 _) ..

theorem reported_does (m : M) (h0 : m.words 32 = 0) (i lane : UInt64) (ok : Bool) (moved : UInt64) :
    Same (reported m i lane ok moved) (OdoDrive.Usb.Devices.reported m.words i lane ok moved) (m.rounds + 28) := by
  have h := (same_self m).more (Nat.le_add_right _ 28)
  unfold reported OdoDrive.Usb.Devices.reported
  refine Same.ite Iff.rfl (fun _ => h) fun _ => Same.ite Iff.rfl (fun _ => h.fail ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => Same.ite Iff.rfl (fun _ => h) fun _ => report_does m h0 ..
  exact (((h.give ..).give ..).give ..).restart

theorem news_does (m : M) (h0 : m.words 32 = 0) (kind ticket moved granted : UInt64) :
    Same (news m kind ticket moved granted) (OdoDrive.Usb.Devices.news m.words kind ticket moved granted) (m.rounds + 512) := by
  have h := (same_self m).more (Nat.le_add_right _ 512)
  unfold news OdoDrive.Usb.Devices.news
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => h
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h) fun _ => answered_does ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h) fun _ => h.give ..) fun _ => ?_
  exact (reported_does m h0 ..).more (by omega)

/-! ## Ports and the controller -/

theorem port_does (m : M) (p status : UInt64) : Same (port m p status) (OdoDrive.Usb.Devices.port m.words p status) (m.rounds + 32) := by
  unfold port OdoDrive.Usb.Devices.port
  refine Same.ite Iff.rfl (fun _ => (same_self m).more (Nat.le_add_right _ 32)) fun _ => ?_
  dsimp only
  have h : Same (restart (giveStatus m p status)) (OdoDrive.Usb.Devices.restart (OdoDrive.Usb.Devices.put m.words (96 + p % 32) status)) m.rounds :=
    Same.restart ⟨rfl, Nat.le_refl _⟩
  generalize restart (giveStatus m p status) = m1 at h ⊢
  generalize OdoDrive.Usb.Devices.restart _ = s1 at h ⊢
  obtain ⟨rfl, r⟩ := h
  have F := find_does m1 p 0 0
  have e := at41 F
  rw [e] at F ⊢
  generalize find m1 p 0 0 = m2 at F ⊢
  rw [show OdoDrive.Usb.Devices.put m1.words OdoDrive.Usb.Devices.At.found (word m2 41) = m2.words from F.1.symm]
  have h : Same m2 m2.words (m.rounds + 32) := ⟨rfl, by have := F.2; omega⟩
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => h.put ..
  exact Same.ite Iff.rfl (fun _ => (h.lose ..).put ..) fun _ => h

theorem controller_does (m : M) (phase work : UInt64) :
    Same (controller m phase work) (OdoDrive.Usb.Devices.controller m.words phase work) m.rounds := by
  have h := (same_self m).put 9 (if phase ≠ 5 then 0 else if work = 0 then 2 else 1) (by decide)
  unfold controller OdoDrive.Usb.Devices.controller
  refine Same.ite Iff.rfl (fun _ => (((h.put ..).put ..).put ..).restart) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => h.restart) fun _ => h

/-! ## Rounds -/

theorem Same.announce (h : Same m s n) (i w : UInt64) : Same (announce m i w) (OdoDrive.Usb.Devices.announce s i w) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem bury_does (m : M) (h0 : m.words 32 = 0) (i : UInt64) : Same (bury m i) (OdoDrive.Usb.Devices.bury m.words i) (m.rounds + 28) := by
  have h := (same_self m).more (Nat.le_add_right _ 28)
  unfold bury OdoDrive.Usb.Devices.bury
  refine Same.ite Iff.rfl (fun _ => h.announce ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · dsimp only
    have s1 : OdoDrive.Usb.Devices.of m.words i OdoDrive.Usb.Devices.Of.held = of m i 18 := rfl
    have s2 : OdoDrive.Usb.Devices.of m.words i OdoDrive.Usb.Devices.Of.first = of m i 16 := rfl
    have s3 : OdoDrive.Usb.Devices.of m.words i OdoDrive.Usb.Devices.Of.second = of m i 17 := rfl
    rw [s1, s2, s3]
    refine Same.stay (Same.give ?_ _ _ _ (by split <;> decide))
    generalize (if of m i 18 = 0 then of m i 17 else of m i 16) / 256 % 2 = f
    by_cases c : f = 1
    · simp only [ite_eq_left c, decide_eq_true c]; exact keys_tell h0
    · simp only [ite_eq_right c, decide_eq_false c]; exact buttons_tell h0
  refine Same.ite Iff.rfl (fun _ => h.put ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · exact Same.ite Iff.rfl (fun _ => ((h.command ..).busied ..).stay) fun _ => h.put ..
  · exact (((Same.ite Iff.rfl (fun _ => h.put ..) fun _ => h).put ..).give ..).next

theorem nurse_does (m : M) (i : UInt64) : Same (nurse m i) (OdoDrive.Usb.Devices.nurse m.words i) m.rounds := by
  have h := same_self m
  unfold nurse OdoDrive.Usb.Devices.nurse
  refine Same.ite Iff.rfl (fun _ => (h.soon ..).next) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => (((h.give ..).control ..).busied ..).stay) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => ((h.fetch ..).busied ..).stay) fun _ => (h.give ..).stay

theorem visit_does (m : M) (i : UInt64) : Same (visit m i) (OdoDrive.Usb.Devices.visit m.words i) m.rounds := by
  have h := same_self m
  unfold visit OdoDrive.Usb.Devices.visit
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · exact Same.ite Iff.rfl (fun _ => (h.create ..).stay) fun _ => h.next
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · exact Same.ite Iff.rfl (fun _ => (((h.put ..).put ..).goes ..).stay) fun _ => h.next
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · refine Same.ite Iff.rfl (fun _ => h.next) fun _ => ?_
    have g := h.soon (later (word m 7) (word m 14))
    have go : ∀ m1 s1, Same m1 s1 m.rounds → ∀ free : Prop, [Decidable free] →
        Same (if word m1 0 < of m1 i 5 then next (soon m1 (of m1 i 5)) else if free then stay (perform m1 i) else next m1)
          (if OdoDrive.Usb.Devices.get s1 OdoDrive.Usb.Devices.At.now < OdoDrive.Usb.Devices.of s1 i OdoDrive.Usb.Devices.Of.rest then
              OdoDrive.Usb.Devices.next (OdoDrive.Usb.Devices.soon s1 (OdoDrive.Usb.Devices.of s1 i OdoDrive.Usb.Devices.Of.rest))
            else if free then OdoDrive.Usb.Devices.stay (OdoDrive.Usb.Devices.perform s1 i) else OdoDrive.Usb.Devices.next s1) m.rounds := by
      rintro m1 _ ⟨rfl, r⟩ free _
      have h : Same m1 m1.words m.rounds := ⟨rfl, r⟩
      refine Same.ite Iff.rfl (fun _ => (h.soon ..).next) fun _ => ?_
      exact Same.ite Iff.rfl (fun _ => ((perform_does ..).more r).stay) fun _ => h.next
    exact go _ _ g _
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => h.next
  refine Same.ite Iff.rfl (fun _ => h.announce ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => (h.listen ..).stay) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => (h.listen ..).stay) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => nurse_does ..) fun _ => h.next

theorem welcome_does (m : M) (p : UInt64) : Same (welcome m p) (OdoDrive.Usb.Devices.welcome m.words p) (m.rounds + 64) := by
  unfold welcome OdoDrive.Usb.Devices.welcome
  dsimp only
  have F := find_does m p 0 0
  have e := at41 F
  rw [e] at F ⊢
  generalize find m p 0 0 = m1 at F ⊢
  rw [show OdoDrive.Usb.Devices.put m.words OdoDrive.Usb.Devices.At.found (word m1 41) = m1.words from F.1.symm]
  have h : Same m1 m1.words (m.rounds + 64) := ⟨rfl, by have := F.2; omega⟩
  refine Same.ite Iff.rfl (fun _ => (h.put ..).stay) fun _ => ?_
  have U := unused_does m1 p
  have e := at41 U
  rw [e] at U ⊢
  generalize unused m1 p = m2 at U ⊢
  rw [show OdoDrive.Usb.Devices.put m1.words OdoDrive.Usb.Devices.At.found (word m2 41) = m2.words from U.1.symm]
  have h : Same m2 m2.words (m.rounds + 64) := ⟨rfl, by have := U.2; have := F.2; omega⟩
  exact Same.ite Iff.rfl (fun _ => ((h.put ..).create ..).stay) fun _ => (visit_does ..).more h.2

theorem tend_does (m : M) (h0 : m.words 32 = 0) (i : UInt64) : Same (tend m i) (OdoDrive.Usb.Devices.tend m.words i) (m.rounds + 64) := by
  unfold tend OdoDrive.Usb.Devices.tend
  refine Same.ite Iff.rfl (fun _ => (bury_does m h0 i).more (by omega)) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => welcome_does ..) fun _ => (visit_does ..).more (by omega)

theorem time_does (m : M) (h0 : m.words 32 = 0) (now : UInt64) :
    Same (time m now) (OdoDrive.Usb.Devices.time m.words now) (m.rounds + 64) := by
  unfold time OdoDrive.Usb.Devices.time
  dsimp only
  have h : Same (put m 0 (if now < word m 0 then word m 0 else now)) (OdoDrive.Usb.Devices.put m.words OdoDrive.Usb.Devices.At.now
    (if now < OdoDrive.Usb.Devices.get m.words OdoDrive.Usb.Devices.At.now then OdoDrive.Usb.Devices.get m.words OdoDrive.Usb.Devices.At.now else now)) m.rounds :=
    (same_self m).put ..
  have h32 : (put m 0 (if now < word m 0 then word m 0 else now)).words 32 = 0 := h0
  rw [show OdoDrive.Usb.Devices.get m.words OdoDrive.Usb.Devices.At.now = word m 0 from rfl] at h ⊢
  generalize (if now < word m 0 then word m 0 else now) = now at h h32 ⊢
  generalize put m 0 now = m1 at h h32 ⊢
  generalize OdoDrive.Usb.Devices.put m.words _ now = s1 at h ⊢
  obtain ⟨rfl, r⟩ := h
  have h : Same m1 m1.words (m.rounds + 64) := ⟨rfl, by omega⟩
  refine Same.ite Iff.rfl (fun _ => (h.fail ..).stay) fun _ => ?_
  have g : Same (if word m1 31 ≤ now then restart (put m1 31 never) else m1)
      (if OdoDrive.Usb.Devices.get m1.words OdoDrive.Usb.Devices.At.wake ≤ now then
        OdoDrive.Usb.Devices.restart (OdoDrive.Usb.Devices.put m1.words OdoDrive.Usb.Devices.At.wake OdoDrive.Usb.Devices.never) else m1.words) m.rounds :=
    Same.ite Iff.rfl (fun _ => (Same.put ⟨rfl, r⟩ ..).restart) fun _ => ⟨rfl, r⟩
  have g32 : (if word m1 31 ≤ now then restart (put m1 31 never) else m1).words 32 = 0 := by split <;> exact h32
  generalize (if word m1 31 ≤ now then restart (put m1 31 never) else m1) = m2 at g g32 ⊢
  generalize (if OdoDrive.Usb.Devices.get m1.words OdoDrive.Usb.Devices.At.wake ≤ now then _ else m1.words) = s2 at g ⊢
  obtain ⟨rfl, r⟩ := g
  have h : Same m2 m2.words (m.rounds + 64) := ⟨rfl, by omega⟩
  refine Same.ite Iff.rfl (fun _ => (tend_does m2 g32 _).more (by omega)) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => (((h.put ..).put ..).restart).stay) fun _ => h.put ..

/-! ## One call -/

theorem step_does (m : M) : Same (step m) (OdoDrive.Usb.Devices.step m.words) (m.rounds + 512) := by
  unfold step OdoDrive.Usb.Devices.step
  dsimp only
  have h : Same (put (put (put (put m 30 0) 32 0) 35 0) 42 0) _ m.rounds := ((((same_self m).put ..).put ..).put ..).put ..
  have h32 : (put (put (put (put m 30 0) 32 0) 35 0) 42 0).words 32 = 0 := rfl
  have e : ∀ j, j ∈ [48, 49, 50, 51, 52] → (put (put (put (put m 30 0) 32 0) 35 0) 42 0).words j = m.words j := fun j hj => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [show word m 49 = m.words 49 from rfl, show word m 50 = m.words 50 from rfl]
  generalize put (put (put (put m 30 0) 32 0) 35 0) 42 0 = m1 at h h32 e ⊢
  generalize OdoDrive.Usb.Devices.put (OdoDrive.Usb.Devices.put (OdoDrive.Usb.Devices.put (OdoDrive.Usb.Devices.put m.words _ _) _ _) _ _) _ _ = s1 at h ⊢
  obtain ⟨rfl, r⟩ := h
  refine Same.ite Iff.rfl (fun _ => (time_does m1 h32 _).more (by omega)) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ((port_does m1 _ _).more (by omega)).stay) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ((news_does m1 h32 _ _ _ _).more (by omega)).stay) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => ((controller_does m1 _ _).more (by omega)).stay) fun _ => ⟨rfl, by omega⟩

/-- The core of the devices beside its specification. Its input are the words of its memory, and so is its answer. -/
def devices : Core Unit Words Words where
  specification _ words := OdoDrive.Usb.Devices.step words
  running _ words := (step ⟨words, 0⟩).words
  rounds _ words := (step ⟨words, 0⟩).rounds
  budget _ := 512

/-- **The core answers what the specification says, in a limited number of rounds,** whatever the words hold. -/
theorem devices_keeps : devices.Promise where
  equal _ words := (step_does ⟨words, 0⟩).1
  bounded _ words := by have := (step_does ⟨words, 0⟩).2; rwa [Nat.zero_add] at this

end OdoDrive.Core.Usb
