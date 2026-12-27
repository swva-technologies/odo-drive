-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Devices.Theorems.Mild

/-!
# What always holds for the table of devices

`Rules` is what every call keeps. The heart of it is `shape`: a device's word `above` has the places of all hubs above
it, and nothing else. So what is marked as gone, with everything behind it, is known at once, and nothing else is.
-/

namespace OdoDrive.Usb.Devices

/-- The number of the device at a place, or 0. -/
abbrev Id (s : Words) (k : Nat) : UInt64 := s (128 + 24 * k)
/-- The places of the device and of all hubs above it. -/
abbrev Ab (s : Words) (k : Nat) : UInt64 := s (129 + 24 * k)
/-- The place of its hub, plus 1, or 0. -/
abbrev Pa (s : Words) (k : Nat) : UInt64 := s (130 + 24 * k)

/-- The device, or a hub above it, is marked. -/
def Gone (s : Words) (k : Nat) : Prop := ∃ b, On (Ab s k) b ∧ On (s 1) b

/-- There is a device, and it is served. -/
def Live (s : Words) (k : Nat) : Prop := Id s k ≠ 0 ∧ ¬ Gone s k

/-- The place is in use, and no hub above it is marked. -/
def Firm (s : Words) (k : Nat) : Prop := (Id s k ≠ 0 ∨ On (s 16) k) ∧ ∀ b, b ≠ k → On (Ab s k) b → ¬ On (s 1) b

/-- A device hangs where its words say. -/
def Shape (s : Words) (k : Nat) : Prop :=
  (Pa s k = 0 ∧ ∀ b, On (Ab s k) b ↔ b = k) ∨
    ∃ p, p < 32 ∧ (Pa s k).toNat = p + 1 ∧ Id s p ≠ 0 ∧ p / (s 12).toNat = k / (s 12).toNat ∧ ¬ On (Ab s p) k ∧
      ∀ b, On (Ab s k) b ↔ On (Ab s p) b ∨ b = k

/-- Nothing is left to do at a place because of a mark. -/
def Clean (s : Words) (k : Nat) : Prop := Gone s k → Id s k = 0 ∧ (On (s 16) k → ∀ b, b ≠ k → On (Ab s k) b → ¬ On (s 1) b)

/-- What always holds. -/
structure Rules (perPort limit : Nat) (s : Words) : Prop where
  /-- What is known from the start. -/
  known : (s 11).toNat ≤ 32 ∧ (s 12).toNat = perPort ∧ (s 14).toNat = limit ∧ 1 ≤ perPort ∧ (s 11).toNat * perPort ≤ 32
  /-- There are 32 places. -/
  few : (s 1).toNat < 2 ^ 32 ∧ (s 2).toNat < 32
  /-- No two devices have the same number. -/
  differ : ∀ i, i < 32 → ∀ j, j < 32 → Id s i ≠ 0 → Id s i = Id s j → i = j
  /-- The last number is the highest. -/
  serial : ∀ i, i < 32 → Id s i ≤ s 8
  /-- Every device hangs where its words say, unless its hub is on its way out. -/
  shape : ∀ k, k < 32 → Firm s k → Shape s k
  /-- The places that this round has seen are clean. -/
  round : ∀ n, n < 32 → (s 3).toNat + n < 32 → Clean s (((s 2).toNat + 31 - n) % 32)
  /-- The device that is being set up is there. -/
  cur : s 6 ≠ 0 → (s 6).toNat ≤ 32 ∧ Id s ((s 6).toNat - 1) ≠ 0
  /-- So is the one that has open work. -/
  work : s 4 = 1 ∨ s 4 = 2 ∨ s 4 = 3 → (s 5).toNat < 32 ∧ Id s (s 5).toNat ≠ 0
  /-- Who has a slot is a place. -/
  holds : ∀ k, k < 64 → (s (960 + k)).toNat ≤ 32

variable {perPort limit i : Nat} {s t u : Words}

theorem of_eq (s : Words) (q : UInt64) {f : UInt64} (hf : f.toNat < 24) : of s q f = s (128 + 24 * (q.toNat % 32) + f.toNat) := by
  unfold of; rw [place_toNat q hf]

theorem of_id (q : UInt64) : of s q Of.id = Id s (q.toNat % 32) := of_eq s q (by decide)
theorem of_parent (q : UInt64) : of s q Of.parent = Pa s (q.toNat % 32) := by
  rw [of_eq s q (by decide)]; show s (128 + _ + 2) = s (130 + _); congr 1; omega
theorem of_above (q : UInt64) : of s q Of.above = Ab s (q.toNat % 32) := by
  rw [of_eq s q (by decide)]; show s (128 + _ + 1) = s (129 + _); congr 1; omega

theorem dying_iff (q : UInt64) : dying s q = true ↔ Gone s (q.toNat % 32) := by
  unfold dying Gone
  rw [decide_eq_true_eq, ne_zero_iff, of_above]
  exact ⟨fun ⟨k, h⟩ => ⟨k, on_and.mp h⟩, fun ⟨k, h⟩ => ⟨k, on_and.mpr h⟩⟩

theorem not_dying (q : UInt64) : dying s q = false ↔ ¬ Gone s (q.toNat % 32) := by
  rw [← dying_iff, Bool.not_eq_true]

theorem Live.firm {k : Nat} (h : Live s k) : Firm s k := ⟨.inl h.1, fun b _ o g => h.2 ⟨b, o, g⟩⟩

theorem Rules.on_gone (r : Rules perPort limit s) {b : Nat} (h : On (s 1) b) : b < 32 := on_lt r.few.1 h

/-- Every place in the word `above` of a device that is served has a device that is served, and that device's word
has no other places. -/
theorem Rules.chain (r : Rules perPort limit s) : ∀ n k, (Ab s k).toNat = n → k < 32 → Live s k → ∀ j, On (Ab s k) j →
    j < 32 ∧ Live s j ∧ (∀ b, On (Ab s j) b → On (Ab s k) b) ∧ On (Ab s j) j ∧ j / (s 12).toNat = k / (s 12).toNat := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro k hn hk l j hj
    rcases r.shape k hk l.firm with ⟨_, h⟩ | ⟨p, hp, _, h1, h2, h3, h4⟩
    · obtain rfl := (h j).mp hj
      exact ⟨hk, l, fun _ o => o, hj, rfl⟩
    · have own : On (Ab s k) k := (h4 k).mpr (.inr rfl)
      by_cases e : j = k
      · subst e; exact ⟨hk, l, fun _ o => o, own, rfl⟩
      · have lp : Live s p := ⟨h1, fun ⟨b, o, g⟩ => l.2 ⟨b, (h4 b).mpr (.inl o), g⟩⟩
        have less : (Ab s p).toNat < (Ab s k).toNat := by
          have e : Ab s p &&& Ab s k = Ab s p := on_ext fun b => on_and.trans ⟨(·.1), fun o => ⟨o, (h4 b).mpr (.inl o)⟩⟩
          have le : (Ab s p).toNat ≤ (Ab s k).toNat := by rw [← e, UInt64.toNat_and]; exact Nat.and_le_right
          refine Nat.lt_of_le_of_ne le fun same => h3 ?_
          rw [UInt64.toNat_inj.mp same]; exact own
        obtain ⟨a1, a2, a3, a4, a5⟩ := ih _ (hn ▸ less) p rfl hp lp j (((h4 j).mp hj).resolve_right e)
        exact ⟨a1, a2, fun b o => (h4 b).mpr (.inl (a3 b o)), a4, a5.trans h2⟩

theorem Rules.up (r : Rules perPort limit s) {k j : Nat} (hk : k < 32) (l : Live s k) (h : On (Ab s k) j) :
    j < 32 ∧ Live s j ∧ (∀ b, On (Ab s j) b → On (Ab s k) b) ∧ On (Ab s j) j ∧ j / (s 12).toNat = k / (s 12).toNat :=
  r.chain _ k rfl hk l j h

theorem Shape.own {k : Nat} (h : Shape s k) : On (Ab s k) k := by
  rcases h with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h⟩
  · exact (h k).mpr rfl
  · exact (h k).mpr (.inr rfl)

/-! ## Steps that keep the table -/

theorem Mild.word (m : Mild i s t) {k f : Nat} (hk : k < 32) (h : f < 3 ∨ k ≠ i) (hf : f < 24) : t (128 + 24 * k + f) = s (128 + 24 * k + f) :=
  m.same _ (.inr ⟨by omega, by omega⟩)

theorem Mild.id (m : Mild i s t) {k : Nat} (hk : k < 32) : Id t k = Id s k := m.word (f := 0) hk (.inl (by decide)) (by decide)
theorem Mild.ab (m : Mild i s t) {k : Nat} (hk : k < 32) : Ab t k = Ab s k := m.same _ (.inr ⟨by omega, by omega⟩)
theorem Mild.pa (m : Mild i s t) {k : Nat} (hk : k < 32) : Pa t k = Pa s k := m.same _ (.inr ⟨by omega, by omega⟩)
theorem Mild.at_ (m : Mild i s t) {j : Nat} (h : j ∈ [1, 8, 11, 12, 14, 16]) : t j = s j := m.same _ (.inl h)

/-- The words that the shape of the table is about are the same. -/
structure Same (s t : Words) : Prop where
  /-- The devices. -/
  id : ∀ k, k < 32 → Id t k = Id s k
  /-- The places above them. -/
  ab : ∀ k, k < 32 → Ab t k = Ab s k
  /-- Their hubs. -/
  pa : ∀ k, k < 32 → Pa t k = Pa s k
  /-- How many devices a port may have. -/
  per : t 12 = s 12
  /-- The places that wait. -/
  back : t 16 = s 16

theorem Mild.table (m : Mild i s t) : Same s t := ⟨fun _ => m.id, fun _ => m.ab, fun _ => m.pa, m.at_ (by decide), m.at_ (by decide)⟩

theorem Same.shape (e : Same s t) {k : Nat} (hk : k < 32) (h : Shape s k) : Shape t k := by
  unfold Shape
  rw [e.pa k hk, e.ab k hk, e.per]
  rcases h with h | ⟨p, hp, h1, h2, h3, h4, h5⟩
  · exact .inl h
  · exact .inr ⟨p, hp, h1, by rw [e.id p hp]; exact h2, h3, by rw [e.ab p hp]; exact h4, by rw [e.ab p hp]; exact h5⟩

theorem Mild.gone (m : Mild i s t) {k : Nat} (hk : k < 32) : Gone t k ↔ Gone s k := by
  unfold Gone; rw [m.ab hk, m.at_ (j := 1) (by decide)]

theorem Mild.live (m : Mild i s t) {k : Nat} (hk : k < 32) : Live t k ↔ Live s k := by unfold Live; rw [m.gone hk, m.id hk]

theorem Mild.clean (m : Mild i s t) {k : Nat} (hk : k < 32) (h : Clean s k) : Clean t k := by
  unfold Clean; rw [m.gone hk, m.id hk, m.ab hk, m.at_ (j := 1) (by decide), m.at_ (j := 16) (by decide)]; exact h

theorem Mild.rules (m : Mild i s t) (hi : i < 32) (r : Rules perPort limit s) : Rules perPort limit t where
  known := by rw [m.at_ (j := 11) (by decide), m.at_ (j := 12) (by decide), m.at_ (j := 14) (by decide)]; exact r.known
  few := ⟨by rw [m.at_ (j := 1) (by decide)]; exact r.few.1, by
    rcases m.round r.few.2 with h | h
    · rw [h.1]; exact r.few.2
    · exact h.1⟩
  differ a ha b hb := by rw [m.id ha, m.id hb]; exact r.differ a ha b hb
  serial a ha := by rw [m.id ha, m.at_ (j := 8) (by decide)]; exact r.serial a ha
  shape k hk h := m.table.shape hk (r.shape k hk (by
    unfold Firm at *; rwa [m.id hk, m.ab hk, m.at_ (j := 1) (by decide), m.at_ (j := 16) (by decide)] at h))
  round n hn h := by
    rcases m.round r.few.2 with e | e
    · rw [e.1]; rw [e.2] at h; exact m.clean (Nat.mod_lt _ (by decide)) (r.round n hn h)
    · rw [e.2] at h; simp only [UInt64.reduceToNat] at h; omega
  cur h := by
    rcases m.cur with e | e
    · rw [e] at h ⊢; have := r.cur h; exact ⟨this.1, by rw [m.id (by omega)]; exact this.2⟩
    · exact absurd e h
  work h := by
    rcases m.work with e | e | e
    · rw [e.1] at h; rw [e.2]; have := r.work h; exact ⟨this.1, by rw [m.id this.1]; exact this.2⟩
    · rw [e] at h; exact absurd h (by decide)
    · rw [e.1]
      refine ⟨hi, ?_⟩
      rw [m.id hi]
      rcases e.2 with g | g
      · rw [g] at h; exact absurd h (by decide)
      · exact g
  holds k hk := by
    rcases m.holds k hk with e | e
    · rw [e]; exact r.holds k hk
    · exact e

/-! ## Marks -/

/-- More places are marked, and a new round begins. -/
structure Marks (s t : Words) : Prop where
  /-- Everything else is the same, but which of them come back and at which ports a device waits. -/
  same : ∀ j, j ∉ [1, 3, 10, 15] → t j = s j
  /-- The marks. -/
  more : ∀ b, On (s 1) b → On (t 1) b
  /-- There are 32 places. -/
  few : (t 1).toNat < 2 ^ 32
  /-- The round. -/
  round : t 3 = 32

theorem Marks.at_ (m : Marks s t) {j : Nat} (h : 16 ≤ j) : t j = s j := m.same j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem Marks.table (m : Marks s t) : Same s t :=
  ⟨fun _ _ => m.at_ (by omega), fun _ _ => m.at_ (by omega), fun _ _ => m.at_ (by omega), m.same _ (by decide), m.at_ (by decide)⟩

theorem Marks.rules (m : Marks s t) (r : Rules perPort limit s) : Rules perPort limit t where
  known := by rw [m.same 11 (by decide), m.same 12 (by decide), m.same 14 (by decide)]; exact r.known
  few := ⟨m.few, by rw [m.same 2 (by decide)]; exact r.few.2⟩
  differ a ha b hb := by rw [m.table.id a ha, m.table.id b hb]; exact r.differ a ha b hb
  serial a ha := by rw [m.table.id a ha, m.same 8 (by decide)]; exact r.serial a ha
  shape k hk h := m.table.shape hk (r.shape k hk (by
    unfold Firm at *; rw [m.table.id k hk, m.table.ab k hk, m.table.back] at h
    exact ⟨h.1, fun b hb o g => h.2 b hb o (m.more b g)⟩))
  round n hn h := by rw [m.round] at h; simp only [UInt64.reduceToNat] at h; omega
  cur h := by rw [m.same 6 (by decide)] at h ⊢; have := r.cur h; exact ⟨this.1, by rw [m.table.id _ (by omega)]; exact this.2⟩
  work h := by
    rw [m.same 4 (by decide)] at h; rw [m.same 5 (by decide)]
    have := r.work h; exact ⟨this.1, by rw [m.table.id _ this.1]; exact this.2⟩
  holds k hk := by rw [m.at_ (by omega)]; exact r.holds k hk

theorem mark_few {g : UInt64} (h : g.toNat < 2 ^ 32) (q : UInt64) : (g ||| one q).toNat < 2 ^ 32 := by
  rw [UInt64.toNat_or, one_toNat]
  exact Nat.or_lt_two_pow h (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))

theorem lose_words (s : Words) (q : UInt64) : lose s q 1 = s 1 ||| one q ∧ lose s q 3 = 32 ∧ ∀ j, j ∉ [1, 3, 10] → lose s q j = s j := by
  have w : ∀ j, lose s q j = if j = 3 then 32 else if j = 10 then _ else if j = 1 then s 1 ||| one q else s j := fun _ => rfl
  refine ⟨w 1, w 3, fun j hj => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  rw [w, ite_eq_right hj.2.1, ite_eq_right hj.2.2, ite_eq_right hj.1]

theorem fail_words (s : Words) (q : UInt64) : fail s q 1 = s 1 ||| one q ∧ fail s q 3 = 32 ∧ ∀ j, j ∉ [1, 3, 10] → fail s q j = s j := by
  have w : ∀ j, fail s q j = if j = 3 then 32 else if j = 10 then _ else if j = 1 then s 1 ||| one q else s j := fun _ => rfl
  refine ⟨w 1, w 3, fun j hj => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  rw [w, ite_eq_right hj.2.1, ite_eq_right hj.2.2, ite_eq_right hj.1]

/-- A device is marked: that place, and no other. -/
def Marked (j : Nat) (s t : Words) : Prop := Marks s t ∧ ∀ b, On (t 1) b ↔ On (s 1) b ∨ b = j

theorem marked_of (q : UInt64) (hs : (s 1).toNat < 2 ^ 32) (h : t 1 = s 1 ||| one q ∧ t 3 = 32 ∧ ∀ j, j ∉ [1, 3, 10] → t j = s j) :
    Marked (q.toNat % 32) s t := by
  have o : ∀ b, On (t 1) b ↔ On (s 1) b ∨ b = q.toNat % 32 := fun b => by rw [h.1, on_or, on_one]
  refine ⟨⟨fun j hj => h.2.2 j ?_, fun b hb => (o b).mpr (.inl hb), by rw [h.1]; exact mark_few hs q, h.2.1⟩, o⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at *; omega

theorem lose_marked (r : Rules perPort limit s) (q : UInt64) : Marked (q.toNat % 32) s (lose s q) := marked_of q r.few.1 (lose_words s q)
theorem fail_marked (r : Rules perPort limit s) (q : UInt64) : Marked (q.toNat % 32) s (fail s q) := marked_of q r.few.1 (fail_words s q)

theorem Marked.live {j k : Nat} (m : Marked j s t) (hk : k < 32) : Live t k ↔ Live s k ∧ ¬ On (Ab s k) j := by
  unfold Live Gone
  rw [m.1.table.id k hk, m.1.table.ab k hk]
  constructor
  · intro ⟨h, g⟩
    exact ⟨⟨h, fun ⟨b, o, x⟩ => g ⟨b, o, (m.2 b).mpr (.inl x)⟩⟩, fun o => g ⟨j, o, (m.2 j).mpr (.inr rfl)⟩⟩
  · rintro ⟨⟨h, g⟩, n⟩
    refine ⟨h, fun ⟨b, o, x⟩ => ?_⟩
    rcases (m.2 b).mp x with x | rfl
    · exact g ⟨b, o, x⟩
    · exact n o

end OdoDrive.Usb.Devices
