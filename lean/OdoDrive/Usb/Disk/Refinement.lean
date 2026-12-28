-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Refinement
import OdoDrive.Promises.Spec
import OdoDrive.Usb.Disk.Impl
import OdoDrive.Usb.Disk.Spec

/-!
# The core of a disk does what the specification says

Both are written line by line in the same way, on the same words, and neither has a loop.
-/

namespace OdoDrive.Core.Usb.Disk

open OdoDrive.Usb.Disk (Words)

/-- The memory holds these words, and no round went by. -/
def Same (m : M) (s : Words) (n : Nat) : Prop := m.words = s ∧ m.rounds = n

variable {m a b : M} {s x y : Words} {n : Nat}

theorem Same.ite {p q : Prop} [Decidable p] [Decidable q] (e : p ↔ q) (h : q → Same a x n) (g : ¬ q → Same b y n) :
    Same (if p then a else b) (if q then x else y) n := by
  by_cases c : q
  · rw [ite_eq_left c, ite_eq_left (e.mpr c)]; exact h c
  · rw [ite_eq_right c, ite_eq_right (mt e.mp c)]; exact g c

theorem Same.put (h : Same m s n) (a v : UInt64) (p : a.toNat < 80) : Same (put m a v p) (OdoDrive.Usb.Disk.put s a v) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.answer (h : Same m s n) (v w : UInt64) : Same (answer m v w) (OdoDrive.Usb.Disk.answer s v w) n :=
  (((h.put ..).put ..).put ..).put ..

theorem Same.give (h : Same m s n) : Same (give m) (OdoDrive.Usb.Disk.give s) n := (h.put ..).put ..
theorem Same.leave (h : Same m s n) : Same (leave m) (OdoDrive.Usb.Disk.leave s) n := (h.put ..).put ..
theorem Same.why (h : Same m s n) (c : UInt64) : Same (why m c) (OdoDrive.Usb.Disk.why s c) n := (h.put ..).put ..

theorem Same.retry (h : Same m s n) (w : UInt64) : Same (retry m w) (OdoDrive.Usb.Disk.retry s w) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem Same.order (h : Same m s n) (l w : UInt64) : Same (order m l w) (OdoDrive.Usb.Disk.order s l w) n := by
  obtain ⟨rfl, r⟩ := h; exact ⟨rfl, r⟩

theorem long_iff (m : M) : long m = true ↔ OdoDrive.Usb.Disk.Long m.words := decide_eq_true_iff
theorem out_iff (m : M) (c : UInt64) : out m c = true ↔ OdoDrive.Usb.Disk.Out m.words c := decide_eq_true_iff

theorem ite_iff {p q : Prop} [Decidable p] [Decidable q] {α : Type} (e : p ↔ q) (x y : α) : (if p then x else y) = if q then x else y := by
  by_cases c : q
  · rw [ite_eq_left c, ite_eq_left (e.mpr c)]
  · rw [ite_eq_right c, ite_eq_right (mt e.mp c)]

theorem Same.start (h : Same m s n) : Same (start m) (OdoDrive.Usb.Disk.start s) n := by
  obtain ⟨rfl, r⟩ := h
  have e1 : ∀ c, opening m c = OdoDrive.Usb.Disk.opening m.words c := fun c => by
    unfold opening OdoDrive.Usb.Disk.opening; simp only [ite_iff (long_iff m)]; rfl
  have e2 : ∀ c, middle m c = OdoDrive.Usb.Disk.middle m.words c := fun c => by
    unfold middle OdoDrive.Usb.Disk.middle; simp only [ite_iff (long_iff m)]; rfl
  have e3 : ∀ c, closing m c = OdoDrive.Usb.Disk.closing m.words c := fun c => by
    unfold closing OdoDrive.Usb.Disk.closing; rw [ite_iff (and_congr_right fun _ => long_iff m)]; rfl
  unfold start OdoDrive.Usb.Disk.start
  dsimp only
  rw [e1, e2, e3, ite_iff (out_iff m _)]
  refine Same.put (Same.put (Same.order ?_ ..) ..) ..
  exact ⟨rfl, r⟩

theorem Same.sized (h : Same m s n) (l z : UInt64) : Same (sized m l z) (OdoDrive.Usb.Disk.sized s l z) n := by
  unfold Disk.sized OdoDrive.Usb.Disk.sized
  exact Same.ite Iff.rfl (fun _ => (((((h.put ..).put ..).put ..).put ..).put ..).put ..) fun _ => h.leave

theorem Same.explained (h : Same m s n) : Same (explained m) (OdoDrive.Usb.Disk.explained s) n := by
  obtain ⟨rfl, r⟩ := h
  have h : Same m m.words n := ⟨rfl, r⟩
  unfold Disk.explained OdoDrive.Usb.Disk.explained
  dsimp only
  have g := Same.ite (p := decide (word m 9 = 6) = true ∧ word m 18 / 65536 % 16 ≠ 2 ∧ word m 18 / 65536 % 16 ≠ 6)
    (q := OdoDrive.Usb.Disk.get m.words 9 = 6 ∧ word m 18 / 65536 % 16 ≠ 2 ∧ word m 18 / 65536 % 16 ≠ 6)
    (and_congr_left' decide_eq_true_iff) (fun _ => h.put 4 0 (by decide))
    fun _ => h.retry (if word m 18 / 65536 % 16 = 6 then 100000 else 1000000)
  exact Same.ite decide_eq_true_iff (fun _ => g.answer ..) fun _ => g

theorem Same.concluded (h : Same m s n) (f w : Bool) : Same (concluded m f w) (OdoDrive.Usb.Disk.concluded s f w) n := by
  obtain ⟨rfl, r⟩ := h
  have h : Same m m.words n := ⟨rfl, r⟩
  unfold Disk.concluded OdoDrive.Usb.Disk.concluded
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h.leave) fun _ => h.put ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h.why _) fun _ => h.put ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h.give) fun _ => h.explained) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h.why _) fun _ => Same.ite Iff.rfl (fun _ => h.give) fun _ =>
    Same.ite Iff.rfl (fun _ => h.put ..) fun _ => h.sized ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h.why _) fun _ => Same.ite Iff.rfl (fun _ => h.give) fun _ => h.sized ..) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => h.why _) fun _ => Same.ite Iff.rfl (fun _ => (h.put ..).answer ..) fun _ => (h.put ..).answer ..

theorem Same.replied (h : Same m s n) (v : UInt64) : Same (replied m v) (OdoDrive.Usb.Disk.replied s v) n := by
  obtain ⟨rfl, r⟩ := h
  have h : Same m m.words n := ⟨rfl, r⟩
  unfold Disk.replied OdoDrive.Usb.Disk.replied
  exact Same.ite Iff.rfl (fun _ => h.give) fun _ => h.concluded ..

theorem Same.ended (h : Same m s n) (ok : Bool) (v : UInt64) : Same (ended m ok v) (OdoDrive.Usb.Disk.ended s ok v) n := by
  unfold Disk.ended OdoDrive.Usb.Disk.ended
  have e : word m 5 = OdoDrive.Usb.Disk.get s 5 := by obtain ⟨rfl, _⟩ := h; rfl
  dsimp only
  rw [e]
  have h := (h.put 5 0 (by decide)).put 26 1 (by decide)
  generalize Disk.put (Disk.put m 5 0) 26 1 = m1 at h ⊢
  generalize OdoDrive.Usb.Disk.put (OdoDrive.Usb.Disk.put s _ 0) _ 1 = s1 at h ⊢
  obtain ⟨rfl, r⟩ := h
  have h : Same m1 m1.words n := ⟨rfl, r⟩
  refine Same.ite Iff.rfl (fun _ => h) fun _ => Same.ite Iff.rfl (fun _ => h.give) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => ?_
  · refine Same.ite Iff.rfl (fun _ => h.give) fun _ => Same.ite Iff.rfl (fun _ => (h.order ..).put ..) fun _ => ?_
    rw [ite_iff (out_iff m1 _)]
    exact (h.order ..).put ..
  refine Same.ite Iff.rfl (fun _ => ?_) fun _ => h.replied _
  exact ((((h.put ..).put ..).put ..).order ..).put ..

theorem Same.bury (h : Same m s n) : Same (bury m) (OdoDrive.Usb.Disk.bury s) n := by
  obtain ⟨rfl, r⟩ := h
  have h : Same m m.words n := ⟨rfl, r⟩
  unfold Disk.bury OdoDrive.Usb.Disk.bury
  refine Same.ite Iff.rfl (fun _ => h) fun _ => Same.ite Iff.rfl (fun _ => h.answer ..) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h) fun _ => Same.ite Iff.rfl (fun _ => ((h.put ..).put ..).put ..) fun _ => (h.put ..).put ..

theorem Same.time (h : Same m s n) (t : UInt64) : Same (time m t) (OdoDrive.Usb.Disk.time s t) n := by
  unfold Disk.time OdoDrive.Usb.Disk.time
  have e : word m 0 = OdoDrive.Usb.Disk.get s 0 := by obtain ⟨rfl, _⟩ := h; rfl
  dsimp only
  rw [e]
  have h := h.put 0 (if t < OdoDrive.Usb.Disk.get s 0 then OdoDrive.Usb.Disk.get s 0 else t) (by decide)
  generalize (if t < OdoDrive.Usb.Disk.get s 0 then OdoDrive.Usb.Disk.get s 0 else t) = t at h ⊢
  generalize Disk.put m 0 t = m1 at h ⊢
  generalize OdoDrive.Usb.Disk.put s _ t = s1 at h ⊢
  obtain ⟨rfl, r⟩ := h
  have h : Same m1 m1.words n := ⟨rfl, r⟩
  refine Same.ite Iff.rfl (fun _ => h.bury) fun _ => Same.ite Iff.rfl (fun _ => h) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => Same.ite Iff.rfl (fun _ => h.give) fun _ => h) fun _ => ?_
  refine Same.ite Iff.rfl (fun _ => h) fun _ => Same.ite Iff.rfl (fun _ => ((h.put ..).put ..).put ..) fun _ => ?_
  exact Same.ite Iff.rfl (fun _ => h.start) fun _ => h

theorem Same.plug (h : Same m s n) (i l : UInt64) : Same (plug m i l) (OdoDrive.Usb.Disk.plug s i l) n := by
  obtain ⟨rfl, r⟩ := h
  exact Same.ite Iff.rfl (fun _ => ⟨rfl, r⟩) fun _ => ⟨rfl, r⟩

theorem Same.gone (h : Same m s n) (i : UInt64) : Same (gone m i) (OdoDrive.Usb.Disk.gone s i) n := by
  obtain ⟨rfl, r⟩ := h
  exact Same.ite Iff.rfl (fun _ => ⟨rfl, r⟩) fun _ => ⟨rfl, r⟩

theorem Same.news (h : Same m s n) (k key v : UInt64) : Same (news m k key v) (OdoDrive.Usb.Disk.news s k key v) n := by
  obtain ⟨rfl, r⟩ := h
  have h : Same m m.words n := ⟨rfl, r⟩
  unfold Disk.news OdoDrive.Usb.Disk.news
  dsimp only
  rw [ite_iff (or_congr_right (and_congr_right fun _ => out_iff m (word m 4)))]
  exact Same.ite Iff.rfl (fun _ => h) fun _ => h.ended ..

theorem Same.submit (h : Same m s n) (j f c : UInt64) : Same (submit m j f c) (OdoDrive.Usb.Disk.submit s j f c) n := by
  obtain ⟨rfl, r⟩ := h
  exact Same.ite Iff.rfl (fun _ => ⟨rfl, r⟩) fun _ => ⟨rfl, r⟩

theorem step_does (m : M) : Same (step m) (OdoDrive.Usb.Disk.step m.words) m.rounds := by
  unfold step OdoDrive.Usb.Disk.step
  dsimp only
  have h : Same (put (put (put (put (put (put m 24 0) 26 0) 27 0) 28 0) 30 0) 31 0) _ m.rounds :=
    (((((Same.put ⟨rfl, rfl⟩ ..).put ..).put ..).put ..).put ..).put ..
  generalize put (put (put (put (put (put m 24 0) 26 0) 27 0) 28 0) 30 0) 31 0 = m1 at h ⊢
  generalize OdoDrive.Usb.Disk.put _ OdoDrive.Usb.Disk.At.wrapped 0 = s1 at h ⊢
  have g : Same (if word m 40 = 0 then time m1 (word m 41) else if word m 40 = 1 then plug m1 (word m 41) (word m 42)
      else if word m 40 = 2 then gone m1 (word m 41) else if word m 40 = 3 then news m1 (word m 41) (word m 42) (word m 43)
      else if word m 40 = 4 then submit m1 (word m 41) (word m 42) (word m 43) else m1)
    (if m.words 40 = 0 then OdoDrive.Usb.Disk.time s1 (m.words 41) else if m.words 40 = 1 then OdoDrive.Usb.Disk.plug s1 (m.words 41) (m.words 42)
      else if m.words 40 = 2 then OdoDrive.Usb.Disk.gone s1 (m.words 41)
      else if m.words 40 = 3 then OdoDrive.Usb.Disk.news s1 (m.words 41) (m.words 42) (m.words 43)
      else if m.words 40 = 4 then OdoDrive.Usb.Disk.submit s1 (m.words 41) (m.words 42) (m.words 43) else s1) m.rounds :=
    Same.ite Iff.rfl (fun _ => h.time _) fun _ => Same.ite Iff.rfl (fun _ => h.plug ..) fun _ => Same.ite Iff.rfl (fun _ => h.gone _) fun _ =>
      Same.ite Iff.rfl (fun _ => h.news ..) fun _ => Same.ite Iff.rfl (fun _ => h.submit ..) fun _ => h
  refine ⟨?_, g.2⟩
  have e := g.1
  show OdoDrive.Usb.Disk.put _ 29 (OdoDrive.Usb.Disk.waits _) = _
  rw [e]

/-- The core of a disk beside its specification. Its input are the words of its memory, and so is its answer. -/
def disk : Core Unit Words Words where
  specification _ words := OdoDrive.Usb.Disk.step words
  running _ words := (step ⟨words, 0⟩).words
  rounds _ words := (step ⟨words, 0⟩).rounds
  budget _ := 0

/-- **The core answers what the specification says, without a loop,** whatever the words hold. -/
theorem disk_keeps : disk.Promise where
  equal _ words := (step_does ⟨words, 0⟩).1
  bounded _ words := Nat.le_of_eq (step_does ⟨words, 0⟩).2

end OdoDrive.Core.Usb.Disk
