-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Devices.Theorems.Bits

/-!
# Steps that leave the table as it is

Most of what the driver does changes one device's words and a few others, but not which devices there are, how they
hang together or which are gone. `Mild` says so, once for all of these steps.
-/

namespace OdoDrive.Usb.Devices

theorem place_toNat (i : UInt64) {f : UInt64} (hf : f.toNat < 24) : (place i f).toNat = 128 + 24 * (i.toNat % 32) + f.toNat := by
  unfold place
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]; omega

theorem place_nat {k : Nat} (hk : k < 32) {f : UInt64} (hf : f.toNat < 24) :
    (place k.toUInt64 f).toNat = 128 + 24 * k + f.toNat := by
  rw [place_toNat _ hf]
  have : k.toUInt64.toNat = k := by simp [Nat.toUInt64]; omega
  rw [this, Nat.mod_eq_of_lt hk]

/-- A word that no such step changes: the devices that are gone, the number of the last one, what is known from the
start, the places that wait, and every word of a device but those of device `i` from the fourth on. -/
def Fixed (i j : Nat) : Prop :=
  j ∈ [1, 8, 11, 12, 14, 16] ∨ (128 ≤ j ∧ j < 896) ∧ (j < 131 + 24 * i ∨ 152 + 24 * i ≤ j)

/-- What is left to do in a round is as before, or a new round begins. -/
def Round (s s' : Words) : Prop := (s' 2 = s 2 ∧ s' 3 = s 3) ∨ ((s' 2).toNat < 32 ∧ s' 3 = 32)

/-- The open work is as before, or over, or it is now for device `i`. -/
def Work (i : Nat) (s s' : Words) : Prop :=
  (s' 4 = s 4 ∧ s' 5 = s 5) ∨ s' 4 = 0 ∨ ((s' 5).toNat = i ∧ (s' 4 = 4 ∨ s (128 + 24 * i) ≠ 0))

/-- The step changed nothing of the table, and other words only as it may. -/
structure Mild (i : Nat) (s s' : Words) : Prop where
  /-- Which words are the same. -/
  same : ∀ j, Fixed i j → s' j = s j
  /-- The round. -/
  round : (s 2).toNat < 32 → Round s s'
  /-- The device that is being set up is the same, or there is none. -/
  cur : s' 6 = s 6 ∨ s' 6 = 0
  /-- The open work. -/
  work : Work i s s'
  /-- Who has a slot is a place, plus 1, or none. -/
  holds : ∀ k, k < 64 → s' (960 + k) = s (960 + k) ∨ (s' (960 + k)).toNat ≤ 32

variable {i : Nat} {s t u : Words}

theorem Mild.rfl : Mild i s s := ⟨fun _ _ => .refl _, fun _ => .inl ⟨.refl _, .refl _⟩, .inl (.refl _), .inl ⟨.refl _, .refl _⟩, fun _ _ => .inl (.refl _)⟩

theorem Mild.trans (h : Mild i s t) (g : Mild i t u) (hi : i < 32) : Mild i s u where
  same j hj := (g.same j hj).trans (h.same j hj)
  round h0 := by
    have r := h.round h0
    have h1 : (t 2).toNat < 32 := by
      rcases r with r | r
      · rw [r.1]; exact h0
      · exact r.1
    rcases g.round h1 with g | g
    · unfold Round; rw [g.1, g.2]; exact r
    · exact .inr g
  cur := by
    rcases g.cur with g | g
    · rw [g]; exact h.cur
    · exact .inr g
  work := by
    have e : t (128 + 24 * i) = s (128 + 24 * i) := h.same _ (.inr ⟨by omega, by omega⟩)
    rcases g.work with g | g | g
    · unfold Work; rw [g.1, g.2]; exact h.work
    · exact .inr (.inl g)
    · exact .inr (.inr (by rwa [e] at g))
  holds k hk := by
    rcases g.holds k hk with g | g
    · rw [g]; exact h.holds k hk
    · exact .inr g

/-- A word that such a step may change. -/
def Loose (j : Nat) : Prop := j ∈ [0, 7, 9, 10, 13, 15, 40, 41] ∨ (16 < j ∧ j < 128) ∨ (896 ≤ j ∧ j < 960) ∨ 1024 ≤ j

instance (j : Nat) : Decidable (Loose j) := inferInstanceAs (Decidable (_ ∨ _))

/-- Many loose words at once. -/
theorem Mild.loose (h : ∀ j, ¬ Loose j → t j = s j) : Mild i s t where
  same j hj := h j (by unfold Loose Fixed at *; simp only [List.mem_cons, List.not_mem_nil, or_false] at *; omega)
  round _ := .inl ⟨h 2 (by decide), h 3 (by decide)⟩
  cur := .inl (h 6 (by decide))
  work := .inl ⟨h 4 (by decide), h 5 (by decide)⟩
  holds k hk := .inl (h _ (by unfold Loose; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))

theorem Mild.put (h : Mild i s t) {a v : UInt64} (ha : Loose a.toNat) (hi : i < 32) : Mild i s (put t a v) := by
  refine h.trans (.loose fun j hj => ?_) hi
  unfold Devices.put; rw [ite_eq_right]; rintro rfl; exact hj ha

theorem Mild.give (h : Mild i s t) {q f v : UInt64} (hf : 3 ≤ f.toNat ∧ f.toNat < 24) (hq : q.toNat % 32 = i) : Mild i s (give t q f v) := by
  have hi : i < 32 := by omega
  have p := place_toNat q hf.2
  have o : ∀ j, j ≠ 128 + 24 * i + f.toNat → Devices.give t q f v j = t j := fun j hj => by
    unfold Devices.give Devices.put; rw [ite_eq_right]; rw [p, hq]; exact hj
  refine h.trans ⟨fun j hj => o j ?_, fun _ => .inl ⟨o _ (by omega), o _ (by omega)⟩, .inl (o _ (by omega)),
    .inl ⟨o _ (by omega), o _ (by omega)⟩, fun k _ => .inl (o _ (by omega))⟩ hi
  unfold Fixed at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega

theorem put_same (s : Words) (a v : UInt64) : Devices.put s a v a.toNat = v := by unfold Devices.put; rw [ite_eq_left (Eq.refl _)]

theorem put_other {s : Words} {a v : UInt64} {j : Nat} (h : j ≠ a.toNat) : Devices.put s a v j = s j := by
  unfold Devices.put; rw [ite_eq_right h]

theorem Mild.restart (h : Mild i s t) (hi : i < 32) : Mild i s (restart t) := by
  have o : ∀ j, j ≠ 3 → Devices.restart t j = t j := fun j hj => put_other hj
  refine h.trans ⟨fun j hj => o j ?_, fun h0 => .inr ⟨by rw [o 2 (by decide)]; exact h0, put_same _ _ _⟩, .inl (o _ (by decide)),
    .inl ⟨o _ (by decide), o _ (by decide)⟩, fun k _ => .inl (o _ (by omega))⟩ hi
  unfold Fixed at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega

/-- A new round that begins at a given place. -/
theorem Mild.turn (h : Mild i s t) (hi : i < 32) (q : UInt64) : Mild i s (Devices.restart (Devices.put t At.cursor (q % 32))) := by
  have o : ∀ j, j ≠ 3 → j ≠ 2 → Devices.restart (Devices.put t At.cursor (q % 32)) j = t j := fun j h3 h2 =>
    (put_other h3).trans (put_other h2)
  refine h.trans ⟨fun j hj => o j ?_ ?_, fun _ => .inr ⟨?_, put_same _ _ _⟩, .inl (o _ (by decide) (by decide)),
    .inl ⟨o _ (by decide) (by decide), o _ (by decide) (by decide)⟩, fun k _ => .inl (o _ (by omega) (by omega))⟩ hi
  · unfold Fixed at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  · unfold Fixed at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  · have e : Devices.restart (Devices.put t At.cursor (q % 32)) 2 = q % 32 := (put_other (by decide)).trans (put_same t At.cursor _)
    rw [e, UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)

theorem Mild.none_set (h : Mild i s t) (hi : i < 32) : Mild i s (Devices.put t At.cur 0) := by
  have o : ∀ j, j ≠ 6 → Devices.put t At.cur 0 j = t j := fun j hj => put_other hj
  refine h.trans ⟨fun j hj => o j ?_, fun _ => .inl ⟨o _ (by decide), o _ (by decide)⟩, .inr (put_same _ _ _),
    .inl ⟨o _ (by decide), o _ (by decide)⟩, fun k _ => .inl (o _ (by omega))⟩ hi
  unfold Fixed at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega

theorem Mild.idle (h : Mild i s t) (hi : i < 32) : Mild i s (Devices.put t At.busy 0) := by
  have o : ∀ j, j ≠ 4 → Devices.put t At.busy 0 j = t j := fun j hj => put_other hj
  refine h.trans ⟨fun j hj => o j ?_, fun _ => .inl ⟨o _ (by decide), o _ (by decide)⟩, .inl (o _ (by decide)),
    .inr (.inl (put_same _ _ _)), fun k _ => .inl (o _ (by omega))⟩ hi
  unfold Fixed at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega

theorem Mild.busied (h : Mild i s t) {w q : UInt64} (hi : i < 32) (hq : q.toNat = i) (hw : w = 4 ∨ s (128 + 24 * i) ≠ 0) :
    Mild i s (busied t w q) := by
  have o : ∀ j, j ≠ 4 → j ≠ 5 → Devices.busied t w q j = t j := fun j h4 h5 => (put_other h5).trans (put_other h4)
  have e4 : Devices.busied t w q 4 = w := (put_other (by decide)).trans (put_same t At.busy _)
  have e5 : Devices.busied t w q 5 = q := put_same _ At.who _
  refine h.trans ⟨fun j hj => o j ?_ ?_, fun _ => .inl ⟨o _ (by decide) (by decide), o _ (by decide) (by decide)⟩, .inl (o _ (by decide) (by decide)),
    .inr (.inr ⟨by rw [e5]; exact hq, ?_⟩), fun k _ => .inl (o _ (by omega) (by omega))⟩ hi
  · unfold Fixed at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  · unfold Fixed at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  · rw [e4, h.same _ (.inr ⟨by omega, by omega⟩)]; exact hw

theorem Mild.hold (h : Mild i s t) {k v : UInt64} (hi : i < 32) (hv : v.toNat ≤ 32) : Mild i s (Devices.hold t k v) := by
  have a : (960 + k % 64 : UInt64).toNat = 960 + k.toNat % 64 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat]; omega
  have o : ∀ j, j ≠ 960 + k.toNat % 64 → Devices.hold t k v j = t j := fun j hj => put_other (by rwa [a])
  have e : Devices.hold t k v (960 + k.toNat % 64) = v := by rw [← a]; exact put_same _ _ _
  refine h.trans ⟨fun j hj => o j ?_, fun _ => .inl ⟨o _ (by omega), o _ (by omega)⟩, .inl (o _ (by omega)),
    .inl ⟨o _ (by omega), o _ (by omega)⟩, fun n _ => ?_⟩ hi
  · unfold Fixed at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  · by_cases c : n = k.toNat % 64
    · subst c; rw [e]; exact .inr hv
    · exact .inl (o _ (by omega))

theorem Mild.tell (h : Mild i s t) (hi : i < 32) (q : UInt64) (typed : Bool) (acts : List Act) : Mild i s (Devices.tell t q typed acts) := by
  refine h.trans (.loose fun j hj => ?_) hi
  unfold Loose at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  unfold Devices.tell
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem Mild.calling (kind : UInt64) (call data : List Nat) : Mild i s (Devices.calling s kind call data) := by
  refine .loose fun j hj => ?_
  unfold Loose at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  unfold Devices.calling
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem place1_le (q : UInt64) : (q % 32 + 1).toNat ≤ 32 := by
  simp only [UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat]; omega

theorem Mild.ite {p : Prop} [Decidable p] {a b : Words} (h : p → Mild i s a) (g : ¬ p → Mild i s b) : Mild i s (if p then a else b) := by
  split
  · next c => exact h c
  · next c => exact g c

/-- Goes through the words that a step writes, one after the other. -/
macro "mild" : tactic => `(tactic| repeat' first
  | assumption
  | exact Mild.rfl
  | (refine Mild.put ?_ (by decide) (by omega))
  | (refine Mild.give ?_ (by decide) (by omega))
  | (refine Mild.turn ?_ (by omega) _)
  | (refine Mild.restart ?_ (by omega))
  | (refine Mild.none_set ?_ (by omega))
  | (refine Mild.idle ?_ (by omega))
  | (refine Mild.hold ?_ (by omega) (by first | exact place1_le _ | decide))
  | (refine Mild.tell ?_ (by omega) _ _ _)
  | (refine Mild.ite (fun _ => ?_) (fun _ => ?_)))

/-! ## Each of these steps -/

theorem Mild.order (h : Mild i s t) (hi : i < 32) (key w a b c d e : UInt64) : Mild i s (order t key w a b c d e) := by
  unfold Devices.order; mild

theorem Mild.control (h : Mild i s t) (hi : i < 32) (slot q : UInt64) : Mild i s (control t slot q) := h.order hi ..

theorem Mild.fetch (h : Mild i s t) (hi : i < 32) (slot q n : UInt64) : Mild i s (fetch t slot q n) := h.order hi ..

theorem Mild.command (h : Mild i s t) (hi : i < 32) (kind q : UInt64) (all : Bool) : Mild i s (command t kind q all) := by
  unfold Devices.command
  exact ((((((((h.order hi ..).put (by decide) hi).put (by decide) hi).put (by decide) hi).put (by decide) hi).put (by decide) hi).put (by decide) hi).put
    (by decide) hi)

theorem Mild.listen (h : Mild i s t) {q : UInt64} (hq : q.toNat % 32 = i) (lane : UInt64) : Mild i s (listen t q lane) := by
  unfold Devices.listen
  exact (h.order (by omega) ..).give (by split <;> decide) hq

theorem Mild.goes (h : Mild i s t) {q : UInt64} (hq : q.toNat % 32 = i) (stage wait : UInt64) : Mild i s (goes t q stage wait) := by
  unfold Devices.goes; mild

theorem Mild.ready (h : Mild i s t) {q : UInt64} (hq : q.toNat % 32 = i) : Mild i s (ready t q) := by
  unfold Devices.ready
  refine Mild.goes ?_ hq _ _
  mild

theorem Mild.leave (h : Mild i s t) {q : UInt64} (hq : q.toNat % 32 = i) : Mild i s (leave t q) := by
  unfold Devices.leave
  refine Mild.goes ?_ hq _ _
  mild

theorem Mild.quick (h : Mild i s t) {q : UInt64} (hq : q.toNat % 32 = i) (speed : UInt64) : Mild i s (quick t q speed) := by
  unfold Devices.quick
  exact ((h.give (by decide) hq).give (by decide) hq).give (by decide) hq

theorem Mild.perform (h : Mild i s t) {q : UInt64} (hq : q.toNat = i) (hi : i < 32) (h0 : s (128 + 24 * i) ≠ 0) : Mild i s (perform t q) := by
  unfold Devices.perform
  refine Mild.busied ?_ hi hq (.inr h0)
  repeat' first
    | with_reducible refine Mild.ite (fun _ => ?_) (fun _ => ?_)
    | with_reducible exact h.control hi ..
    | with_reducible exact h.fetch hi ..
    | with_reducible exact h.command hi ..
    | with_reducible exact h.order hi ..
    | with_reducible exact (h.command hi ..).order hi ..

theorem Mild.seen (h : Mild i s t) {q : UInt64} (hq : q.toNat % 32 = i) (port : UInt64) : Mild i s (seen t q port) := by
  unfold Devices.seen; mild

theorem Mild.soon (h : Mild i s t) (hi : i < 32) (x : UInt64) : Mild i s (soon t x) := by
  unfold Devices.soon; mild

theorem Mild.stay (h : Mild i s t) (hi : i < 32) : Mild i s (stay t) := by unfold Devices.stay; mild

theorem Mild.announce (h : Mild i s t) {q : UInt64} (hq : q.toNat % 32 = i) (what : UInt64) : Mild i s (announce t q what) := by
  unfold Devices.announce
  refine Mild.stay ?_ (by omega)
  mild

theorem Mild.report (h : Mild i s t) {q : UInt64} (hq : q.toNat % 32 = i) (lane moved : UInt64) : Mild i s (report t q lane moved) := by
  unfold Devices.report
  refine Mild.turn (Mild.give (Mild.give ?_ (by decide) hq) (f := if lane = 1 then Of.lane else Of.lane2) (by split <;> decide) hq) (by omega) _
  refine Mild.ite (fun _ => ?_) (fun _ => ?_)
  · refine (h.tell (by omega) q true _).give ?_ hq
    split <;> decide
  · refine (h.tell (by omega) q false _).give ?_ hq
    split <;> decide

end OdoDrive.Usb.Devices
