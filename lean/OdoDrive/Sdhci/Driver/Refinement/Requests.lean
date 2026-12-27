-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Refinement.Loops

/-!
# The SD card driver's core: taking a request

`look` and `compare` decide what `OdoDrive.Sdhci.movable` says of the buffers of a request, and `lay` writes the
table `OdoDrive.Sdhci.table`.
-/

set_option linter.unusedSimpArgs false

namespace OdoDrive.Core.Sdhci

open OdoDrive.Core.Actions (Listed between_cons between_append between_congr between_length between_self)

open OdoDrive.Actions (encode Fits between)

open OdoDrive.Sdhci (Config State Phase Stage Answer Job stateIn configOf loanOf Shaped spans table descriptor)

variable {m : M} {s : State}

/-- One range of some. -/
def span (w : Nat → UInt64) (p i : Nat) : Span := ⟨(w (p + 2 * i)).toNat, (w (p + 2 * i + 1)).toNat⟩

theorem spans_eq (w : Nat → UInt64) (p n : Nat) : spans w p n = (List.range n).map (span w p) := rfl

/-- The length of some ranges together. -/
def total (w : Nat → UInt64) (n : Nat) : Nat := ((spans w 384 n).map (·.length)).sum

theorem total_succ (w : Nat → UInt64) (n : Nat) : total w (n + 1) = total w n + (span w 384 n).length := by
  simp [total, spans_eq, List.range_succ]

theorem plain_iff {start length line : UInt64} : plain start length line = true ↔
    1 ≤ length.toNat ∧ length.toNat ≤ 65536 ∧ start.toNat % 8 = 0 ∧ length.toNat % 8 = 0 ∧
      start.toNat % (match sharingOf line.toNat with | .same => 1 | .lines n => n) = 0 ∧
      length.toNat % (match sharingOf line.toNat with | .same => 1 | .lines n => n) = 0 ∧
      start.toNat % OdoDrive.Sdhci.stretch + length.toNat ≤ OdoDrive.Sdhci.stretch := by
  unfold plain sharingOf OdoDrive.Sdhci.stretch
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
    UInt64.toNat_mod, UInt64.reduceToNat]
  by_cases hl : line.toNat = 0
  · simp [hl, Nat.mod_one]; omega
  · simp [hl]; omega

/-- `look` compares one buffer with one range at a time, and that is what `usable` asks. -/
theorem usable_iff (w : Nat → UInt64) (b : Span) (start length : UInt64) (hb : b = ⟨start.toNat, length.toNat⟩) :
    OdoDrive.Sdhci.usable (configOf w) b = true ↔ plain start length (w 10) = true ∧
      ∃ k, k < (w 8).toNat ∧ inside start length (w (66 + 2 * k)) (w (66 + 2 * k + 1)) = true := by
  subst hb
  unfold OdoDrive.Sdhci.usable
  simp only [Bool.and_eq_true, decide_eq_true_eq, plain_iff, configOf, spans_eq, List.any_map, List.any_eq_true,
    List.mem_range, Function.comp, span, inside_iff]
  exact ⟨fun ⟨a, k, hk, b⟩ => ⟨of_decide_eq_true a, k, hk, of_decide_eq_true b⟩,
    fun ⟨a, k, hk, b⟩ => ⟨decide_eq_true a, k, hk, decide_eq_true b⟩⟩

theorem look_says (m : M) (n ranges bytes : UInt64) (h : n.toNat ≤ 128 ∧ ranges.toNat ≤ 15)
    (hr : m.words 8 = ranges) (hb : bytes ≠ 0) :
    Same Rest m (look m n ranges bytes h) ∧
      ((look m n ranges bytes h).words 44 = 1 ↔
        (∀ i, i < n.toNat → OdoDrive.Sdhci.usable (configOf m.words) (span m.words 384 i) = true) ∧
          total m.words n.toNat = bytes.toNat) ∧
      (look m n ranges bytes h).rounds ≤ m.rounds + n.toNat * ranges.toNat := by
  have hb' : bytes.toNat ≠ 0 := fun e => hb (UInt64.toNat_inj.mp e)
  unfold look
  simp only
  split
  · next h0 =>
    refine ⟨Same.rfl.set _ _ (by simp [Rest]), ?_, Nat.le_add_right _ _⟩
    simp only [Mem.words_set, UInt64.reduceToNat, ite_true]
    refine ⟨fun e => (by cases e), fun ⟨h1, h2⟩ => ?_⟩
    by_cases hn : n = 0
    · subst hn; exact absurd h2.symm hb'
    · have hr0 := h0.resolve_left hn
      have hn' : n.toNat ≠ 0 := fun e => hn (UInt64.toNat_inj.mp e)
      obtain ⟨-, k, hk, -⟩ := (usable_iff m.words _ _ _ rfl).mp (h1 0 (by omega))
      rw [hr, hr0] at hk; cases hk
  · next h0 =>
    have hn : n.toNat ≠ 0 := fun e => h0 (.inl (UInt64.toNat_inj.mp e))
    have hr0 : ranges.toNat ≠ 0 := fun e => h0 (.inr (UInt64.toNat_inj.mp e))
    have fuel : (n * ranges).toNat = n.toNat * ranges.toNat := toNat_mul_of_lt (by
      have := Nat.mul_le_mul h.1 h.2; omega)
    have key : ∀ i k, i < n.toNat → k < ranges.toNat → i * ranges.toNat + k + 1 ≤ n.toNat * ranges.toNat := by
      intro i k hi hk
      have := Nat.mul_le_mul_right ranges.toNat hi
      rw [Nat.succ_mul] at this; omega
    refine loop_rule
      (inv := fun left i k sum m' => Same Rest m m' ∧ m'.words 44 = 0 ∧ i.toNat < n.toNat ∧ k.toNat < ranges.toNat ∧
        n.toNat * ranges.toNat ≤ left.toNat + (i.toNat * ranges.toNat + k.toNat) ∧
        m'.rounds + left.toNat ≤ m.rounds + n.toNat * ranges.toNat ∧
        (∀ i', i' < i.toNat → OdoDrive.Sdhci.usable (configOf m.words) (span m.words 384 i') = true) ∧
        sum.toNat = total m.words i.toNat ∧ sum.toNat ≤ 65536 * i.toNat ∧
        ∀ k', k' < k.toNat → inside (m.words (384 + 2 * i.toNat)) (m.words (384 + 2 * i.toNat + 1))
          (m.words (66 + 2 * k')) (m.words (66 + 2 * k' + 1)) = false)
      (result := fun m' => Same Rest m m' ∧ (m'.words 44 = 1 ↔
        (∀ i, i < n.toNat → OdoDrive.Sdhci.usable (configOf m.words) (span m.words 384 i) = true) ∧
          total m.words n.toNat = bytes.toNat) ∧ m'.rounds ≤ m.rounds + n.toNat * ranges.toNat)
      ?_ ?_ _ _ _ _ _ _ ⟨Same.rfl.set _ _ (by simp [Rest]), by simp, by simp; omega, by simp; omega, by simp [fuel],
        by rw [fuel]; exact Nat.le_refl _, by simp, by simp [total, spans_eq], by simp, by simp⟩
    · rintro left i k sum m' hl known ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      have hl' : left.toNat ≠ 0 := fun e => hl (UInt64.toNat_inj.mp e)
      have hd : (left - 1).toNat = left.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
      have p := place_two (base := 384) (i := i) (by decide) (by omega)
      have q := place_two (base := 66) (i := k) (by decide) (by omega)
      simp only [UInt64.reduceToNat] at p q
      have ei := one_more h3
      have ek := one_more h4
      have w0 : ∀ j, j < 640 → j ≠ 44 → m'.tick.words j = m.words j := fun j a b => h1 j ⟨a, b⟩
      have s1 : Same Rest m m'.tick := h1
      have r1 : m'.tick.rounds = m'.rounds + 1 := rfl
      have z : m'.tick.words 44 = 0 := h2
      have g1 := w0 (384 + 2 * i.toNat) (by omega) (by omega)
      have g2 := w0 (384 + 2 * i.toNat + 1) (by omega) (by omega)
      have g3 := w0 (66 + 2 * k.toNat) (by omega) (by omega)
      have g4 := w0 (66 + 2 * k.toNat + 1) (by omega) (by omega)
      have g5 := w0 10 (by decide) (by decide)
      simp only [Mem.get_eq, p.1, p.2, q.1, q.2, UInt64.reduceToNat, g1, g2, g3, g4, g5]
      have use := usable_iff m.words (span m.words 384 i.toNat) _ _ rfl
      rw [hr] at use
      -- If this buffer cannot be used, the answer is no.
      have no : ¬ OdoDrive.Sdhci.usable (configOf m.words) (span m.words 384 i.toNat) = true →
          Same Rest m m'.tick ∧ (m'.tick.words 44 = 1 ↔
            (∀ i, i < n.toNat → OdoDrive.Sdhci.usable (configOf m.words) (span m.words 384 i) = true) ∧
              total m.words n.toNat = bytes.toNat) ∧ m'.tick.rounds ≤ m.rounds + n.toNat * ranges.toNat := by
        intro hu
        refine ⟨s1, ?_, by omega⟩
        rw [z]
        exact ⟨fun e => (by cases e), fun e => absurd (e.1 _ h3) hu⟩
      by_cases hp : plain (m.words (384 + 2 * i.toNat)) (m.words (384 + 2 * i.toNat + 1)) (m.words 10) = true
      · rw [ite_eq_left hp]
        have hlen := (plain_iff.mp hp).2.1
        by_cases hin : inside (m.words (384 + 2 * i.toNat)) (m.words (384 + 2 * i.toNat + 1))
            (m.words (66 + 2 * k.toNat)) (m.words (66 + 2 * k.toNat + 1)) = true
        · rw [ite_eq_left hin]
          have hu := use.mpr ⟨hp, k.toNat, h4, hin⟩
          have all : ∀ i', i' < i.toNat + 1 → OdoDrive.Sdhci.usable (configOf m.words) (span m.words 384 i') = true := by
            intro i' hi'
            by_cases e : i' = i.toNat
            · rw [e]; exact hu
            · exact h7 i' (by omega)
          have es : (sum + m.words (384 + 2 * i.toNat + 1)).toNat = total m.words (i.toNat + 1) := by
            rw [total_succ, UInt64.toNat_add, h8]
            show _ = total m.words i.toNat + (m.words (384 + 2 * i.toNat + 1)).toNat
            omega
          by_cases hlast : i + 1 < n
          · rw [dite_eq_left hlast]
            rw [UInt64.lt_iff_toNat_lt, ei] at hlast
            have := key i.toNat k.toNat h3 h4
            have t : (i.toNat + 1) * ranges.toNat = i.toNat * ranges.toNat + ranges.toNat := Nat.succ_mul _ _
            have hz : (0 : UInt64).toNat = 0 := rfl
            have a5 : n.toNat * ranges.toNat ≤
                (left - 1).toNat + ((i + 1).toNat * ranges.toNat + (0 : UInt64).toNat) := by rw [ei, hz, t]; omega
            have a6 : m'.tick.rounds + (left - 1).toNat ≤ m.rounds + n.toNat * ranges.toNat := by omega
            refine ⟨s1, z, by omega, by rw [hz]; omega, a5, a6, by rw [ei]; exact all,
              by rw [ei]; exact es, ?_, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
            rw [UInt64.toNat_add, ei]; omega
          · rw [dite_eq_right hlast]
            rw [UInt64.lt_iff_toNat_lt, ei] at hlast
            have en : n.toNat = i.toNat + 1 := by omega
            refine ⟨s1.set _ _ (by simp [Rest]), ?_, by show m'.rounds + 1 ≤ _; omega⟩
            simp only [Mem.words_set, UInt64.reduceToNat, ite_true]
            rw [en, ← es, UInt64.toNat_inj]
            by_cases hs : sum + m.words (384 + 2 * i.toNat + 1) = bytes
            · simp only [hs, ite_true, and_true, true_iff]; exact all
            · simp only [hs, ite_false]; exact ⟨fun e => (by cases e), fun e => e.2.elim⟩
        · rw [ite_eq_right hin]
          have hin' := Bool.eq_false_iff.mpr hin
          have before : ∀ k', k' < k.toNat + 1 → inside (m.words (384 + 2 * i.toNat)) (m.words (384 + 2 * i.toNat + 1))
              (m.words (66 + 2 * k')) (m.words (66 + 2 * k' + 1)) = false := by
            intro k' hk'
            by_cases e : k' = k.toNat
            · rw [e]; exact hin'
            · exact h10 k' (by omega)
          by_cases hlast : k + 1 < ranges
          · rw [dite_eq_left hlast]
            rw [UInt64.lt_iff_toNat_lt, ek] at hlast
            have a5 : n.toNat * ranges.toNat ≤
                (left - 1).toNat + (i.toNat * ranges.toNat + (k + 1).toNat) := by omega
            have a6 : m'.tick.rounds + (left - 1).toNat ≤ m.rounds + n.toNat * ranges.toNat := by omega
            exact ⟨s1, z, h3, by omega, a5, a6, h7, h8, h9, by rw [ek]; exact before⟩
          · rw [dite_eq_right hlast]
            rw [UInt64.lt_iff_toNat_lt, ek] at hlast
            refine no fun hu => ?_
            obtain ⟨-, k', hk', hin''⟩ := use.mp hu
            rw [before k' (by omega)] at hin''; cases hin''
      · rw [ite_eq_right hp]
        exact no fun hu => hp (use.mp hu).1
    · rintro i k sum m' - ⟨-, -, h3, h4, h5, -⟩
      have := key i.toNat k.toNat h3 h4
      simp at h5; omega

/-- What `compare` asks of two buffers is that they are apart. -/
theorem apart_iff {a b x y : UInt64} (hx : 1 ≤ x.toNat) (hy : 1 ≤ y.toNat) :
    (if a ≤ b then decide (x ≤ b - a) else decide (y ≤ a - b)) = true ↔
      Span.Apart ⟨b.toNat, y.toNat⟩ ⟨a.toNat, x.toNat⟩ := by
  unfold Span.Apart
  simp only
  split
  · next h =>
    have h' := UInt64.le_iff_toNat_le.mp h
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h]; omega
  · next h =>
    have h' : ¬ a.toNat ≤ b.toNat := fun e => h (UInt64.le_iff_toNat_le.mpr e)
    rw [decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega

/-- Each range with each one before it. -/
def Distinct (w : Nat → UInt64) (p n : Nat) : Prop :=
  ∀ i j, j < i → i < n → Span.Apart (span w p j) (span w p i)

theorem distinct_iff (w : Nat → UInt64) (p n : Nat) : (spans w p n).Pairwise Span.Apart ↔ Distinct w p n := by
  rw [spans_eq, List.pairwise_map, List.pairwise_iff_getElem]
  simp only [List.length_range, List.getElem_range]
  exact ⟨fun h i j h1 h2 => h j i (by omega) h2 h1, fun h i j _ h2 h1 => h j i h1 h2⟩

theorem compare_says (m : M) (n : UInt64) (h : n.toNat ≤ 128) (h1 : m.words 44 = 1)
    (hl : ∀ i, i < n.toNat → 1 ≤ (span m.words 384 i).length) :
    Same Rest m (compare m n h) ∧ ((compare m n h).words 44 = 1 ↔ Distinct m.words 384 n.toNat) ∧
      (compare m n h).rounds ≤ m.rounds + n.toNat * n.toNat := by
  unfold compare
  split
  · next hn =>
    have hn' : 1 < n.toNat := UInt64.lt_iff_toNat_lt.mp hn
    have fuel : (n * n).toNat = n.toNat * n.toNat := toNat_mul_of_lt (by have := Nat.mul_le_mul h h; omega)
    refine loop_rule
      (inv := fun left i j _ m' => Same Rest m m' ∧ m'.words 44 = 1 ∧ j.toNat < i.toNat ∧ i.toNat < n.toNat ∧
        n.toNat * n.toNat ≤ left.toNat + (i.toNat * n.toNat + j.toNat) ∧
        m'.rounds + left.toNat ≤ m.rounds + n.toNat * n.toNat ∧ Distinct m.words 384 i.toNat ∧
        ∀ j', j' < j.toNat → Span.Apart (span m.words 384 j') (span m.words 384 i.toNat))
      (result := fun m' => Same Rest m m' ∧ (m'.words 44 = 1 ↔ Distinct m.words 384 n.toNat) ∧
        m'.rounds ≤ m.rounds + n.toNat * n.toNat)
      ?_ ?_ _ _ _ _ _ _ ⟨Same.rfl, h1, by decide, hn', by rw [fuel]; omega, by rw [fuel]; exact Nat.le_refl _,
        fun i j a b => by simp at b; omega, by simp⟩
    · rintro left i j x m' h0 known ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
      have hl' : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have hd : (left - 1).toNat = left.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
      have p := place_two (base := 384) (i := i) (by decide) (by omega)
      have q := place_two (base := 384) (i := j) (by decide) (by omega)
      simp only [UInt64.reduceToNat] at p q
      have ei := one_more a4
      have ej := one_more a3
      have s1 : Same Rest m m'.tick := a1
      have r1 : m'.tick.rounds = m'.rounds + 1 := rfl
      have g1 := s1 (384 + 2 * i.toNat) ⟨by omega, by omega⟩
      have g2 := s1 (384 + 2 * i.toNat + 1) ⟨by omega, by omega⟩
      have g3 := s1 (384 + 2 * j.toNat) ⟨by omega, by omega⟩
      have g4 := s1 (384 + 2 * j.toNat + 1) ⟨by omega, by omega⟩
      simp only [Mem.get_eq, p.1, p.2, q.1, q.2, UInt64.reduceToNat, g1, g2, g3, g4]
      have ap := apart_iff (a := m.words (384 + 2 * i.toNat)) (b := m.words (384 + 2 * j.toNat))
        (hl i.toNat a4) (hl j.toNat (by omega))
      generalize (if m.words (384 + 2 * i.toNat) ≤ m.words (384 + 2 * j.toNat) then
        decide (m.words (384 + 2 * i.toNat + 1) ≤ m.words (384 + 2 * j.toNat) - m.words (384 + 2 * i.toNat))
        else decide (m.words (384 + 2 * j.toNat + 1) ≤ m.words (384 + 2 * i.toNat) - m.words (384 + 2 * j.toNat)))
        = fine at ap ⊢
      by_cases hp : fine = true
      · rw [ite_eq_left hp]
        have here : Span.Apart (span m.words 384 j.toNat) (span m.words 384 i.toNat) := ap.mp hp
        have before : ∀ j', j' < j.toNat + 1 → Span.Apart (span m.words 384 j') (span m.words 384 i.toNat) := by
          intro j' hj'
          by_cases e : j' = j.toNat
          · rw [e]; exact here
          · exact a8 j' (by omega)
        by_cases hj : j + 1 < i
        · rw [dite_eq_left hj]
          rw [UInt64.lt_iff_toNat_lt, ej] at hj
          have b5 : n.toNat * n.toNat ≤ (left - 1).toNat + (i.toNat * n.toNat + (j + 1).toNat) := by omega
          have b6 : m'.tick.rounds + (left - 1).toNat ≤ m.rounds + n.toNat * n.toNat := by omega
          exact ⟨s1, a2, by omega, a4, b5, b6, a7, by rw [ej]; exact before⟩
        · rw [dite_eq_right hj]
          rw [UInt64.lt_iff_toNat_lt, ej] at hj
          have all : Distinct m.words 384 (i.toNat + 1) := by
            intro i' j' h1 h2
            by_cases e : i' = i.toNat
            · subst e; exact before j' (by omega)
            · exact a7 i' j' h1 (by omega)
          by_cases hi : i + 1 < n
          · rw [dite_eq_left hi]
            rw [UInt64.lt_iff_toNat_lt, ei] at hi
            have t : (i.toNat + 1) * n.toNat = i.toNat * n.toNat + n.toNat := Nat.succ_mul _ _
            have hz : (0 : UInt64).toNat = 0 := rfl
            have b5 : n.toNat * n.toNat ≤ (left - 1).toNat + ((i + 1).toNat * n.toNat + (0 : UInt64).toNat) := by
              rw [ei, hz, t]; omega
            have b6 : m'.tick.rounds + (left - 1).toNat ≤ m.rounds + n.toNat * n.toNat := by omega
            exact ⟨s1, a2, by rw [hz]; omega, by omega, b5, b6, by rw [ei]; exact all,
              fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
          · rw [dite_eq_right hi]
            rw [UInt64.lt_iff_toNat_lt, ei] at hi
            have en : n.toNat = i.toNat + 1 := by omega
            exact ⟨s1, ⟨fun _ => by rw [en]; exact all, fun _ => a2⟩, by omega⟩
      · rw [ite_eq_right hp]
        refine ⟨s1.set _ _ (by simp [Rest]), ?_, by show m'.rounds + 1 ≤ _; omega⟩
        simp only [Mem.words_set, UInt64.reduceToNat, ite_true]
        exact ⟨fun e => (by cases e), fun e => absurd (ap.mpr (e _ _ a3 a4)) hp⟩
    · rintro i j x m' - ⟨-, -, a3, a4, a5, -⟩
      have := Nat.mul_le_mul_right n.toNat (show i.toNat + 1 ≤ n.toNat from a4)
      rw [Nat.succ_mul] at this
      simp at a5; omega
  · next hn =>
    refine ⟨Same.rfl, ⟨fun _ i j a b => ?_, fun _ => h1⟩, Nat.le_add_right _ _⟩
    rw [UInt64.lt_iff_toNat_lt] at hn
    simp at hn; omega

/-! ## The table -/

/-- The first descriptors of a table with `n`. -/
def entries (wide : Bool) (w : Nat → UInt64) (n k : Nat) : List Nat :=
  (List.range k).flatMap fun i => descriptor wide (i + 1 == n) (span w 384 i)

theorem entries_succ (wide : Bool) (w : Nat → UInt64) (n k : Nat) :
    entries wide w n (k + 1) = entries wide w n k ++ descriptor wide (k + 1 == n) (span w 384 k) := by
  simp [entries, List.range_succ]

theorem table_from (wide : Bool) (f : Nat → Span) (a n : Nat) :
    table wide ((List.range' a n).map f) =
      (List.range' a n).flatMap fun i => descriptor wide (i + 1 == a + n) (f i) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, table, List.flatMap_cons, ih]
    congr 1
    · congr 1
      cases n <;> simp [List.range'_succ]
    · rw [show a + 1 + n = a + (n + 1) by omega]

theorem entries_all (wide : Bool) (w : Nat → UInt64) (n : Nat) :
    entries wide w n n = table wide (spans w 384 n) := by
  have := table_from wide (span w 384) 0 n
  rw [spans_eq, List.range_eq_range', this, Nat.zero_add, entries, List.range_eq_range']

theorem descriptor_small (wide last : Bool) (w : Nat → UInt64) (i : Nat) :
    ∀ x ∈ descriptor wide last (span w 384 i), x < 2 ^ 32 := by
  have := (w (384 + 2 * i)).toNat_lt
  unfold descriptor span
  cases wide <;> cases last <;> simp <;> omega

/-- What `lay` leaves alone. -/
def Kept (j : Nat) : Prop := j < 128 ∨ 384 ≤ j ∧ j < 640

theorem lay_does (m : M) (n long : UInt64) (h : n.toNat ≤ 128) :
    Same Kept m (lay m n long h) ∧ (∀ j, j < 2 * n.toNat → (lay m n long h).words (128 + j) = m.words (384 + j)) ∧
      between (lay m n long h).words 643 (643 + (if long = 1 then 3 else 2) * n.toNat) =
        table (long = 1) (spans m.words 384 n.toNat) ∧
      (lay m n long h).rounds ≤ m.rounds + n.toNat := by
  rw [← entries_all]
  unfold lay
  split
  · next h0 =>
    subst h0
    exact ⟨Same.rfl, by simp, by simp [between, entries], Nat.le_refl _⟩
  · next h0 =>
    have hn : n.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    refine loop_rule
      (inv := fun left i place _ m' => Same Kept m m' ∧
        (∀ j, j < 2 * i.toNat → m'.words (128 + j) = m.words (384 + j)) ∧
        left.toNat = n.toNat - i.toNat ∧ i.toNat < n.toNat ∧
        place.toNat = 643 + (if long = 1 then 3 else 2) * i.toNat ∧
        between m'.words 643 place.toNat = entries (long = 1) m.words n.toNat i.toNat ∧
        m'.rounds + left.toNat = m.rounds + n.toNat)
      (result := fun m' => Same Kept m m' ∧ (∀ j, j < 2 * n.toNat → m'.words (128 + j) = m.words (384 + j)) ∧
        between m'.words 643 (643 + (if long = 1 then 3 else 2) * n.toNat) =
          entries (long = 1) m.words n.toNat n.toNat ∧ m'.rounds ≤ m.rounds + n.toNat)
      ?_ ?_ _ _ _ _ _ _ ⟨Same.rfl, by simp, by simp, by simp; omega, by simp, by simp [between, entries], rfl⟩
    · rintro left i place x m' hl known ⟨a1, a2, a3, a4, a5, a6, a7⟩
      have hd : (left - 1).toNat = left.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
      have p := place_two (base := 384) (i := i) (by decide) (by omega)
      have q := place_two (base := 128) (i := i) (by decide) (by omega)
      simp only [UInt64.reduceToNat] at p q
      have ei := one_more a4
      have hw : (if long = 1 then 3 else 2) * i.toNat ≤ 3 * i.toNat := by split <;> omega
      have e1 : (place + 1).toNat = place.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
      have e2 : (place + 2).toNat = place.toNat + 2 := toNat_add_of_le (z := 1432) (by simp; omega)
      have e3 : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 1432) (by simp; omega)
      have g1 : m'.tick.words (384 + 2 * i.toNat) = m.words (384 + 2 * i.toNat) := a1 _ (by unfold Kept; omega)
      have g2 : m'.tick.words (384 + 2 * i.toNat + 1) = m.words (384 + 2 * i.toNat + 1) :=
        a1 _ (by unfold Kept; omega)
      simp only [Mem.get_eq, p.1, p.2, UInt64.reduceToNat, g1, g2]
      obtain ⟨w0, hw0⟩ : ∃ w0, w0 = (if i + 1 < n then (0x21 : UInt64) else 0x23) +
          65536 * (m.words (384 + 2 * i.toNat + 1) % 65536) := ⟨_, rfl⟩
      have v0 : w0.toNat = (if (i.toNat + 1 == n.toNat) = true then 0x23 else 0x21) +
          65536 * ((m.words (384 + 2 * i.toNat + 1)).toNat % 65536) := by
        rw [hw0]
        have t : i + 1 < n ↔ ¬ (i.toNat + 1 == n.toNat) = true := by
          rw [UInt64.lt_iff_toNat_lt, ei]; simp; omega
        by_cases c : i + 1 < n
        · rw [ite_eq_left c, ite_eq_right (t.mp c), UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod]; simp; omega
        · rw [ite_eq_right c, ite_eq_left (Decidable.not_not.mp (mt t.mpr c)), UInt64.toNat_add, UInt64.toNat_mul,
            UInt64.toNat_mod]; simp; omega
      rw [← hw0]
      by_cases hlong : long = 1
      · simp only [hlong, ite_true, decide_true] at a5 a6 ⊢
        obtain ⟨m2, hm2⟩ : ∃ m2, m2 = ((((m'.tick.set (128 + (i + i)) (m.words (384 + 2 * i.toNat)) (by simp; omega)).set
          (128 + (i + i) + 1) (m.words (384 + 2 * i.toNat + 1)) (by simp; omega)).set place w0 (by simp; omega)).set
          (place + 1) (m.words (384 + 2 * i.toNat) % 4294967296) (by rw [e1]; simp; omega)).set (place + 2)
          (m.words (384 + 2 * i.toNat) / 4294967296) (by rw [e2]; simp; omega) := ⟨_, rfl⟩
        rw [← hm2]
        have wo : ∀ j, m2.words j = if j = place.toNat + 2 then m.words (384 + 2 * i.toNat) / 4294967296 else
            if j = place.toNat + 1 then m.words (384 + 2 * i.toNat) % 4294967296 else
            if j = place.toNat then w0 else if j = 128 + 2 * i.toNat + 1 then m.words (384 + 2 * i.toNat + 1) else
            if j = 128 + 2 * i.toNat then m.words (384 + 2 * i.toNat) else m'.words j := by
          intro j; rw [hm2]; simp only [Mem.words_set, e1, e2, q.1, q.2]; rfl
        have r2 : m2.rounds = m'.rounds + 1 := by rw [hm2]; rfl
        have s2 : Same Kept m m2 := fun j hj => by
          rw [wo, ite_eq_right (by unfold Kept at hj; omega), ite_eq_right (by unfold Kept at hj; omega),
            ite_eq_right (by unfold Kept at hj; omega), ite_eq_right (by unfold Kept at hj; omega),
            ite_eq_right (by unfold Kept at hj; omega)]
          exact a1 j hj
        have l2 : ∀ j, j < 2 * (i.toNat + 1) → m2.words (128 + j) = m.words (384 + j) := by
          intro j hj
          rw [wo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          by_cases c1 : j = 2 * i.toNat + 1
          · subst c1; rw [ite_eq_left (by omega)]; rfl
          · rw [ite_eq_right (by omega)]
            by_cases c2 : j = 2 * i.toNat
            · subst c2; rw [ite_eq_left (by omega)]
            · rw [ite_eq_right (by omega)]; exact a2 j (by omega)
        have t2 : between m2.words 643 (place.toNat + 3) = entries true m.words n.toNat (i.toNat + 1) := by
          rw [between_append _ (k := place.toNat) (by omega) (by omega), entries_succ, ← a6,
            between_congr (w := m'.words) (fun j _ _ => by
              rw [wo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega)]),
            between_cons (i := place.toNat) (by omega), between_cons (i := place.toNat + 1) (by omega),
            between_cons (i := place.toNat + 1 + 1) (by omega), between_self, wo, wo, wo, ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
            ite_eq_left (by omega), v0]
          simp [descriptor, span, UInt64.toNat_mod, UInt64.toNat_div]
        clear hm2 hw0
        by_cases hlast : i + 1 < n
        · rw [dite_eq_left hlast]
          rw [UInt64.lt_iff_toNat_lt, ei] at hlast
          exact ⟨s2, by rw [ei]; exact l2, by omega, by omega, by omega, by rw [ei, e3]; exact t2, by omega⟩
        · rw [dite_eq_right hlast]
          rw [UInt64.lt_iff_toNat_lt, ei] at hlast
          have en : n.toNat = i.toNat + 1 := by omega
          refine ⟨s2, by rw [en]; exact l2, ?_, by omega⟩
          rw [show 643 + 3 * n.toNat = place.toNat + 3 by omega, t2, ← en]
      · simp only [hlong, ite_false, decide_false] at a5 a6 ⊢
        obtain ⟨m2, hm2⟩ : ∃ m2, m2 = (((m'.tick.set (128 + (i + i)) (m.words (384 + 2 * i.toNat)) (by simp; omega)).set
          (128 + (i + i) + 1) (m.words (384 + 2 * i.toNat + 1)) (by simp; omega)).set place w0 (by simp; omega)).set
          (place + 1) (m.words (384 + 2 * i.toNat) % 4294967296) (by rw [e1]; simp; omega) := ⟨_, rfl⟩
        rw [← hm2]
        have wo : ∀ j, m2.words j =
            if j = place.toNat + 1 then m.words (384 + 2 * i.toNat) % 4294967296 else
            if j = place.toNat then w0 else if j = 128 + 2 * i.toNat + 1 then m.words (384 + 2 * i.toNat + 1) else
            if j = 128 + 2 * i.toNat then m.words (384 + 2 * i.toNat) else m'.words j := by
          intro j; rw [hm2]; simp only [Mem.words_set, e1, q.1, q.2]; rfl
        have r2 : m2.rounds = m'.rounds + 1 := by rw [hm2]; rfl
        have s2 : Same Kept m m2 := fun j hj => by
          rw [wo, ite_eq_right (by unfold Kept at hj; omega), ite_eq_right (by unfold Kept at hj; omega),
            ite_eq_right (by unfold Kept at hj; omega), ite_eq_right (by unfold Kept at hj; omega)]
          exact a1 j hj
        have l2 : ∀ j, j < 2 * (i.toNat + 1) → m2.words (128 + j) = m.words (384 + j) := by
          intro j hj
          rw [wo, ite_eq_right (by omega), ite_eq_right (by omega)]
          by_cases c1 : j = 2 * i.toNat + 1
          · subst c1; rw [ite_eq_left (by omega)]; rfl
          · rw [ite_eq_right (by omega)]
            by_cases c2 : j = 2 * i.toNat
            · subst c2; rw [ite_eq_left (by omega)]
            · rw [ite_eq_right (by omega)]; exact a2 j (by omega)
        have t2 : between m2.words 643 (place.toNat + 2) = entries false m.words n.toNat (i.toNat + 1) := by
          rw [between_append _ (k := place.toNat) (by omega) (by omega), entries_succ, ← a6,
            between_congr (w := m'.words) (fun j _ _ => by
              rw [wo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]),
            between_cons (i := place.toNat) (by omega), between_cons (i := place.toNat + 1) (by omega),
            between_self, wo, wo, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), v0]
          simp [descriptor, span, UInt64.toNat_mod]
        clear hm2 hw0
        by_cases hlast : i + 1 < n
        · rw [dite_eq_left hlast]
          rw [UInt64.lt_iff_toNat_lt, ei] at hlast
          exact ⟨s2, by rw [ei]; exact l2, by omega, by omega, by omega, by rw [ei, e2]; exact t2, by omega⟩
        · rw [dite_eq_right hlast]
          rw [UInt64.lt_iff_toNat_lt, ei] at hlast
          have en : n.toNat = i.toNat + 1 := by omega
          refine ⟨s2, by rw [en]; exact l2, ?_, by omega⟩
          rw [show 643 + 2 * n.toNat = place.toNat + 2 by omega, t2, ← en]
    · rintro i place x m' - ⟨-, -, a3, a4, -⟩
      simp at a3; omega

/-! ## The command -/

/-- The words that `orders` leaves alone. -/
def Below (j : Nat) : Prop := 2 ≤ j ∧ j < 640

theorem orders_do {m : M} {e : UInt64} {l : List Action} (d : Draft m e.toNat l) (kind first count table : UInt64)
    (h : e.toNat ≤ 1411) (h1 : first.toNat < 2 ^ 32) (h2 : count.toNat < 2 ^ 32) :
    Same Below m (orders m e kind first count table h) ∧
      Listed (orders m e kind first count table h) (l ++ [.write 0x58 (table.toNat % 2 ^ 32),
        .write 0x5c (table.toNat / 2 ^ 32), .write 0x06 count.toNat, .write 0x08 first.toNat,
        .write 0x0c (if kind = 1 then 0x37 else 0x27), .write 0x0e (if kind = 1 then 0x123a else 0x193a)]) ∧
      (orders m e kind first count table h).rounds = m.rounds := by
  have hl := d.place.1
  have ht := table.toNat_lt
  have k : ∀ n : UInt64, n.toNat ≤ 18 → (e + n).toNat = e.toNat + n.toNat := fun n hn =>
    toNat_add_of_le (z := 1432) (by simp; omega)
  have k3 := k 3 (by decide); have k6 := k 6 (by decide); have k9 := k 9 (by decide)
  have k12 := k 12 (by decide); have k15 := k 15 (by decide); have k18 := k 18 (by decide)
  simp only [UInt64.reduceToNat] at k3 k6 k9 k12 k15 k18
  have v1 : (table % 4294967296).toNat = table.toNat % 2 ^ 32 := UInt64.toNat_mod ..
  have v2 : (table / 4294967296).toNat = table.toNat / 2 ^ 32 := UInt64.toNat_div ..
  have v5 : (if kind = 1 then (0x37 : UInt64) else 0x27).toNat = if kind = 1 then 0x37 else 0x27 := by split <;> rfl
  have v6 : (if kind = 1 then (0x123a : UInt64) else 0x193a).toNat = if kind = 1 then 0x123a else 0x193a := by
    split <;> rfl
  have d1 := d.w 0x58 (table % 4294967296) (e + 3) (by omega) k3 (by decide) (by omega)
  have d2 := d1.w 0x5c (table / 4294967296) (e + 6) (by omega) (by omega) (by decide) (by omega)
  have d3 := d2.w 0x06 count (e + 9) (by omega) (by omega) (by decide) h2
  have d4 := d3.w 0x08 first (e + 12) (by omega) (by omega) (by decide) h1
  have d5 := d4.w 0x0c (if kind = 1 then 0x37 else 0x27) (e + 15) (by omega) (by omega) (by decide)
    (by rw [v5]; split <;> decide)
  have d6 := d5.w 0x0e (if kind = 1 then 0x123a else 0x193a) (e + 18) (by omega) (by omega) (by decide)
    (by rw [v6]; split <;> decide)
  rw [v1, v2, v5, v6] at d6
  unfold orders
  refine ⟨?_, lists d6 (by simp), rfl⟩
  repeat' first
    | exact Same.rfl
    | refine Same.finish ?_ _ (by simp [Below]) (by simp [Below])
    | refine Same.put ?_ _ _ _ _ (by intro j hj; simp only [Below] at hj; first | omega | (simp; omega))

/-- The table goes into the list as one action. -/
theorem table_drafted {m : M} {n long table : UInt64} (h : n.toNat ≤ 128) (hn : 1 ≤ n.toNat) {w : Nat → UInt64}
    (b : between m.words 643 (643 + (if long = 1 then 3 else 2) * n.toNat) =
      OdoDrive.Sdhci.table (long = 1) (spans w 384 n.toNat)) :
    Draft (put m 640 (3 + 4294967296 * tableWords long n) table 0 (by decide)) (643 + tableWords long n).toNat
      [.store table.toNat (OdoDrive.Sdhci.table (long = 1) (spans w 384 n.toNat)) 0] := by
  obtain ⟨t1, -, t3, t4, -⟩ := tableWords_toNat (long := long) h
  have len : (OdoDrive.Sdhci.table (long = 1) (spans w 384 n.toNat)).length = (tableWords long n).toNat := by
    rw [← b, between_length, t1]; omega
  have w' := put_words m 640 (3 + 4294967296 * tableWords long n) table 0 (by decide)
  have wt : (3 + 4294967296 * tableWords long n).toNat = 3 + 2 ^ 32 * (tableWords long n).toNat :=
    word_toNat (by decide) (by omega)
  have pos : 1 ≤ (tableWords long n).toNat := by rw [t1]; split <;> omega
  refine ⟨by rw [t3]; omega, ?_, ?_⟩
  · rw [between_cons (by omega), between_cons (by omega), between_cons (by omega),
      between_congr (w := m.words) (fun j h1 _ => by
        rw [w', ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]),
      t3, t1, b, w', w', w']
    simp only [UInt64.reduceToNat, List.flatMap_cons, List.flatMap_nil, List.append_nil, encode, len]
    simp [OdoDrive.Actions.first, wt]
  · intro a ha
    rw [List.mem_singleton.mp ha]
    refine ⟨table.toNat_lt, by rw [len]; omega, by rw [len]; omega, ?_⟩
    rw [← entries_all]
    intro x hx
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hx
    exact descriptor_small _ _ _ _ x hi

/-- What the request is that `move` takes. -/
def jobOf (m : M) (kind first count n : UInt64) : Job :=
  if kind = 1 then .read first.toNat count.toNat (spans m.words 384 n.toNat)
  else .write first.toNat count.toNat (spans m.words 384 n.toNat)

theorem move_does (h : Shows m s) {kind first count n : UInt64} (hn : n.toNat ≤ 128) (hn1 : 1 ≤ n.toNat)
    (hk : kind = 1 ∨ kind = 2) (h1 : first.toNat < 2 ^ 32) (h2 : count.toNat ≤ 65535)
    (hs : s.next < OdoDrive.Sdhci.never) (job : Job) :
    Does m (move m kind first count n hn)
      ({ s with next := s.next + 1, loan := some (jobOf m kind first count n)
                due := OdoDrive.Sdhci.later s.now (configOf m.words).limit
                wake := OdoDrive.Sdhci.later s.now (configOf m.words).limit, phase := .moving },
        OdoDrive.Sdhci.move (configOf m.words) first.toNat count.toNat (if kind = 1 then 0x37 else 0x27)
          (if kind = 1 then 0x123a else 0x193a) (spans m.words 384 n.toNat), [.accepted s.next job]) job 256 := by
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = noted m kind first count n := ⟨_, rfl⟩
  have w1 : ∀ j, 37 ≤ j → j < 41 ∨ 43 ≤ j → m1.words j = m.words j := by
    intro j a b
    rw [hm1]; unfold noted phase take news
    simp only [Mem.words_set, UInt64.reduceToNat]
    repeat rw [ite_eq_right (by omega)]
  have f1 : Same Fixed m m1 := by rw [hm1]; unfold noted phase take news; same
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = lay m1 n (m.words 12) hn := ⟨_, rfl⟩
  obtain ⟨l1, l2, l3, l4⟩ := lay_does m1 n (m.words 12) hn
  rw [← hm2] at l1 l2 l3 l4
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = put m2 640 (3 + 4294967296 * tableWords (m.words 12) n) (m.words 64) 0
    (by decide) := ⟨_, rfl⟩
  have low : ∀ j, j < 640 → m3.words j = m2.words j := fun j hj => by rw [hm3, put_low (by simpa using hj)]
  have k3 : ∀ j, Kept j → m3.words j = m1.words j := fun j hj => (low j (by unfold Kept at hj; omega)).trans (l1 j hj)
  have sp1 : spans m1.words 384 n.toNat = spans m.words 384 n.toNat := spans_congr fun j _ _ => w1 j (by omega) (by omega)
  rw [sp1] at l3
  have lent : spans m3.words 128 n.toNat = spans m.words 384 n.toNat := by
    rw [spans_eq, spans_eq]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    unfold span
    rw [low _ (by omega), low _ (by omega), Nat.add_assoc, l2 _ (by omega), l2 _ (by omega), w1 _ (by omega) (by omega),
      w1 _ (by omega) (by omega)]
    rfl
  have f3 : Same Fixed m m3 := fun j hj =>
    (k3 j (by unfold Fixed at hj; unfold Kept; omega)).trans (f1 j hj)
  have d3 := table_drafted (table := m.words 64) hn hn1 l3
  rw [← hm3] at d3
  have r3 : m3.rounds ≤ m.rounds + 128 := by
    have : m1.rounds = m.rounds := by rw [hm1]; rfl
    have : m3.rounds = m2.rounds := by rw [hm3]; rfl
    omega
  have next1 : (m.words 23 + 1).toNat = s.next + 1 := by
    rw [UInt64.toNat_add, h.next]; unfold OdoDrive.Sdhci.never at hs; simp; omega
  have s3 : Shows m3 { s with
      next := s.next + 1, loan := some (jobOf m kind first count n)
      due := OdoDrive.Sdhci.later s.now (configOf m.words).limit
      wake := OdoDrive.Sdhci.later s.now (configOf m.words).limit, phase := .moving } := by
    have k : ∀ j, j < 128 → m3.words j = m1.words j := fun j hj => k3 j (.inl hj)
    have w33 : m3.words 33 = kind := by rw [k _ (by decide), hm1]; simp [noted, phase, take, news]
    have w34 : m3.words 34 = first := by rw [k _ (by decide), hm1]; simp [noted, phase, take, news]
    have w35 : m3.words 35 = count := by rw [k _ (by decide), hm1]; simp [noted, phase, take, news]
    have w36 : m3.words 36 = n := by rw [k _ (by decide), hm1]; simp [noted, phase, take, news]
    refine shows_of h f3 (by rw [w35]; exact h2) (by rw [w36]; exact hn) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    case refine_19 =>
      unfold loanOf jobOf
      rw [w33, w34, w35, w36]
      rcases hk with e | e <;> subst e <;> simp [lent]
    all_goals
      rw [k _ (by decide), hm1]
      first
        | rfl
        | simp [noted, phase, take, news, h.now, h.rest, h.seen, h.identity, h.number, h.address, h.csdLow, h.csdHigh,
            h.written, h.fetched, h.quick, h.speed, h.level, h.strikes, next1, configOf]
  have n3 : OdoDrive.Sdhci.newsOf m3.words job = [.accepted s.next job] := by
    unfold OdoDrive.Sdhci.newsOf
    rw [k3 41 (.inl (by decide)), k3 42 (.inl (by decide)), hm1]
    simp [noted, phase, take, news, h.next]
  have cached := cached_iff m
  obtain ⟨t1, -, t3, t4, t5⟩ := tableWords_toNat (long := m.words 12) hn
  have ends : ∀ {m4 : M} {l : List Action} {e : UInt64} (he : e.toNat ≤ 1411), Draft m4 e.toNat l → Same Low m3 m4 →
      m4.rounds ≤ m3.rounds + 128 →
      .store (configOf m.words).memory.grant.rings.start (OdoDrive.Sdhci.table (configOf m.words).wide
        (spans m.words 384 n.toNat)) 0 :: OdoDrive.Sdhci.care (configOf m.words) .clean (spans m.words 384 n.toNat) = l →
      Does m (orders m4 e kind first count (m.words 64) he)
      ({ s with next := s.next + 1, loan := some (jobOf m kind first count n)
                due := OdoDrive.Sdhci.later s.now (configOf m.words).limit
                wake := OdoDrive.Sdhci.later s.now (configOf m.words).limit, phase := .moving },
        OdoDrive.Sdhci.move (configOf m.words) first.toNat count.toNat (if kind = 1 then 0x37 else 0x27)
          (if kind = 1 then 0x123a else 0x193a) (spans m.words 384 n.toNat), [.accepted s.next job]) job 256 := by
    intro m4 l e he d a r hl
    obtain ⟨o1, o2, o3⟩ := orders_do d kind first count (m.words 64) he h1 (by omega)
    have all : ∀ j, 2 ≤ j → j < 640 → (orders m4 e kind first count (m.words 64) he).words j = m3.words j :=
      fun j a1 a2 => (o1 j ⟨a1, a2⟩).trans (a j a2)
    refine ⟨f3.trans fun j hj => all j (by unfold Fixed at hj; omega) (by unfold Fixed at hj; omega),
      s3.through (fun j hj => all j (by unfold Fixed at hj; omega) (by unfold Fixed at hj; omega))
        (fun j hj => all j (by unfold Own at hj; omega) (by unfold Own at hj; omega)), ?_, ?_, ?_⟩
    · subst hl; exact o2
    · rw [← n3]
      exact news_congr fun j hj => all j (by unfold Told at hj; omega) (by unfold Told at hj; omega)
    · rw [o3]; omega
  subst hm3; subst hm2; subst hm1
  unfold move
  simp only
  split
  · next h10 =>
    have h10 : m.words 10 = 0 := h10
    refine ends _ d3 Same.rfl (Nat.le_add_right _ _) ?_
    unfold OdoDrive.Sdhci.care
    rw [ite_eq_right (fun e => cached.mp e h10)]
    rfl
  · next h10 =>
    have h10 : m.words 10 ≠ 0 := h10
    obtain ⟨c1, c2, c3, -⟩ := care_list (put (lay (noted m kind first count n) n (m.words 12) hn) 640
      (3 + 4294967296 * tableWords (m.words 12) n) (m.words 64) 0 (by decide)) 6 n (643 + tableWords (m.words 12) n) ⟨hn, by omega⟩ .clean
      (fun a b => ⟨rfl, a.toNat_lt, b.toNat_lt⟩) d3
    refine ends _ (c2.move (by rw [t3]; exact t5.symm)) c1 (Nat.le_trans c3 (Nat.add_le_add_left hn _)) ?_
    unfold OdoDrive.Sdhci.care careList
    rw [ite_eq_left (cached.mpr h10), lent]
    rfl

/-! ## Whether a request is taken -/

theorem ready_iff (h : Shows m s) : m.words 18 = 15 ↔ s.phase = .ready := by
  rw [h.phase]
  cases s.phase with
  | sent stage => cases stage <;> decide
  | _ => decide

/-- What `capacity` computes, of any words. -/
theorem capacity_csd (m : M) : (capacity m).toNat =
    (OdoDrive.Sdhci.blocks (2 ^ 40 * (m.words 28).toNat + 2 ^ 104 * (m.words 29).toNat)).getD 0 ∧
    (capacity m).toNat ≤ 2 ^ 32 := by
  have l := (m.words 28).toNat_lt
  have u := (m.words 29).toNat_lt
  unfold capacity OdoDrive.Sdhci.blocks bits
  show (if m.words 29 / 4194304 % 4 = 1 then (m.words 28 / 256 % 4194304 + 1) * 1024 else 0).toNat = _ ∧
    (if m.words 29 / 4194304 % 4 = 1 then (m.words 28 / 256 % 4194304 + 1) * 1024 else 0).toNat ≤ _
  have e : m.words 29 / 4194304 % 4 = 1 ↔
      (2 ^ 40 * (m.words 28).toNat + 2 ^ 104 * (m.words 29).toNat) / 2 ^ 126 % 2 ^ 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; simp only [UInt64.reduceToNat]; omega
  by_cases q : m.words 29 / 4194304 % 4 = 1
  · rw [ite_eq_left q, ite_eq_left (e.mp q), Option.getD_some, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_mod,
      UInt64.toNat_div]
    simp only [UInt64.reduceToNat]; omega
  · rw [ite_eq_right q, ite_eq_right (mt e.mpr q)]; exact ⟨rfl, by decide⟩

theorem capacity_eq (h : Shows m s) : (capacity m).toNat = (OdoDrive.Sdhci.blocks s.csd).getD 0 ∧
    (capacity m).toNat ≤ 2 ^ 32 := by
  have c : s.csd = 2 ^ 40 * (m.words 28).toNat + 2 ^ 104 * (m.words 29).toNat := by
    rw [h.csdLow, h.csdHigh]; rfl
  rw [c]; exact capacity_csd m

/-- A step after one that left the state as it is. -/
theorem Does.later {m0 m' : M} {answer : Answer} {job : Job} {a b n : Nat} (d : Does m m' answer job b)
    (f : Same Fixed m0 m) (r : m.rounds ≤ m0.rounds + a) (hn : a + b ≤ n) : Does m0 m' answer job n :=
  ⟨f.trans d.fixed, d.shows, d.listed, d.news, by have := d.rounds; omega⟩

theorem refuse_does (h : Shows m s) (job : Job) : Does m (refuse m) (s, [], [.refused job]) job 0 := by
  unfold refuse
  exact Goes.after (quiet_goes (h.through (by same) (by same))) (by same) (Nat.le_refl _) (by simp [OdoDrive.Sdhci.newsOf])

/-- The request in some words. -/
def asked (w : Nat → UInt64) (kind first count n : UInt64) : Job :=
  if kind = 3 then .flush else if kind = 1 then .read first.toNat count.toNat (spans w 384 n.toNat)
  else .write first.toNat count.toNat (spans w 384 n.toNat)

theorem flush_does (h : Shows m s) (hs : s.next < OdoDrive.Sdhci.never) :
    Does m (issue (take m 3) 640 43 1 (address m) 0x0d1a (by decide))
      (let s' := { s with next := s.next + 1, loan := some .flush
                          due := OdoDrive.Sdhci.later s.now (configOf m.words).limit
                          wake := OdoDrive.Sdhci.later s.now (configOf m.words).limit }
       ((OdoDrive.Sdhci.issue s' .status []).1, (OdoDrive.Sdhci.issue s' .status []).2.1, [.accepted s.next .flush]))
      .flush 0 := by
  have next1 : (m.words 23 + 1).toNat = s.next + 1 := by
    rw [UInt64.toNat_add, h.next]; unfold OdoDrive.Sdhci.never at hs; simp; omega
  have a := address_eq h
  have f : Same Fixed m (take m 3) := by unfold take news; same
  have t : Shows (take m 3) { s with
      next := s.next + 1, loan := some .flush
      due := OdoDrive.Sdhci.later s.now (configOf m.words).limit
      wake := OdoDrive.Sdhci.later s.now (configOf m.words).limit } := by
    unfold take news
    refine shows_of h (by same) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | (simp [h.few, h.lent, h.phase, h.now, h.rest, h.seen, h.identity, h.number, h.address, h.csdLow, h.csdHigh,
          h.written, h.fetched, h.quick, h.speed, h.level, h.strikes, next1, configOf]; done)
      | simp [loanOf]
  have d : Draft (take m 3) (640 : UInt64).toNat [] := draft_nil _
  have g := issue_goes (stage := 43) (signal := 1) (argument := address m) (command := 0x0d1a) t d
    (by decide) (to := .status) rfl (by decide) a.2 (by decide)
  rw [a.1] at g
  exact g.after f (Nat.le_refl _) (by simp [OdoDrive.Sdhci.newsOf, take, news, h.next])

theorem submit_does (h : Shows m s) {kind first count n now : UInt64}
    (hk : kind = 1 ∨ kind = 2 ∨ kind = 3) (h8 : (m.get 8 (by decide)).toNat ≤ 15)
    (h13 : (m.get 13 (by decide)).toNat ≤ 128) :
    Does m (submit m (m.words 18) kind first count n now h8 h13)
      (OdoDrive.Sdhci.call (configOf m.words) s (.ask now.toNat (asked m.words kind first count n)))
      (asked m.words kind first count n) 18560 := by
  obtain ⟨job, hj⟩ : ∃ job, job = asked m.words kind first count n := ⟨_, rfl⟩
  rw [← hj]
  unfold submit
  simp only [ready_iff h]
  by_cases hp : s.phase = .ready
  case neg =>
    have no : OdoDrive.Sdhci.call (configOf m.words) s (.ask now.toNat job) = (s, [], [.refused job]) := by
      have t : OdoDrive.Sdhci.taken (configOf m.words) s job = false := by
        unfold OdoDrive.Sdhci.taken; split <;> simp [hp]
      unfold OdoDrive.Sdhci.call OdoDrive.Sdhci.step
      simp only [hp, ite_false]
      unfold OdoDrive.Sdhci.submit
      rw [t]; rfl
    rw [ite_eq_right hp, no]
    exact (refuse_does h job).later (a := 0) Same.rfl (Nat.le_refl _) (by decide)
  obtain ⟨s1, hs1⟩ : ∃ s1 : State, s1 = { s with now := max now.toNat s.now } := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = if m.get 19 (by decide) < now then m.set 19 now (by decide) else m := ⟨_, rfl⟩
  have go : OdoDrive.Sdhci.call (configOf m.words) s (.ask now.toNat job) =
      OdoDrive.Sdhci.submit (configOf m.words) s1 job := by
    unfold OdoDrive.Sdhci.call
    simp only
    rw [ite_eq_left hp, hs1]; rfl
  rw [ite_eq_left hp, ← hm1, go]
  unfold wanted
  simp only
  unfold OdoDrive.Sdhci.submit
  have t1 : m.get 19 (by decide) < now ↔ s.now < now.toNat := by
    rw [UInt64.lt_iff_toNat_lt]; exact iff_of_eq (congrArg (· < now.toNat) h.now)
  have w1 : ∀ j, j ≠ 19 → m1.words j = m.words j := by
    intro j hj; rw [hm1]; split
    · simp [hj]
    · rfl
  have r1 : m1.rounds = m.rounds := by rw [hm1]; split <;> rfl
  have f1 : Same Fixed m m1 := fun j hj => w1 j (by unfold Fixed at hj; omega)
  have sh1 : Shows m1 s1 := by
    rw [hm1, hs1]
    split
    · next c =>
      have c := t1.mp c
      have e : max now.toNat s.now = now.toNat := by omega
      rw [e]; state h
    · next c =>
      have c := mt t1.mpr c
      have e : max now.toNat s.now = s.now := by omega
      rw [e]; exact h
  have c1 : configOf m1.words = configOf m.words := config_congr h.shaped f1
  have p1 : s1.phase = .ready := by rw [hs1]; exact hp
  have x1 : spans m1.words 384 n.toNat = spans m.words 384 n.toNat := spans_congr fun j _ _ => w1 j (by omega)
  have never1 : m1.get 23 (by decide) = never ↔ ¬ s1.next < OdoDrive.Sdhci.never := by
    have := (m1.words 23).toNat_lt
    rw [← sh1.next, ← UInt64.toNat_inj]
    show (m1.words 23).toNat = _ ↔ _
    unfold OdoDrive.Sdhci.never never; simp; omega
  clear hm1 hs1
  have no : ∀ {x : Answer}, OdoDrive.Sdhci.taken (configOf m.words) s1 job = false → Does m (refuse m1)
      (if OdoDrive.Sdhci.taken (configOf m.words) s1 job = true then x else (s1, [], [.refused job])) job 18560 := by
    intro x e
    rw [e]
    exact (refuse_does sh1 job).later (a := 0) f1 (Nat.le_of_eq r1) (by decide)
  by_cases hs : s1.next < OdoDrive.Sdhci.never
  case neg =>
    rw [ite_eq_left (never1.mpr hs)]
    exact no (by unfold OdoDrive.Sdhci.taken; split <;> simp [hs])
  rw [ite_eq_right (mt never1.mp (not_not_intro hs))]
  by_cases h3 : kind = 3
  · rw [ite_eq_left h3]
    have ej : job = .flush := by rw [hj]; unfold asked; rw [ite_eq_left h3]
    subst ej
    have yes : OdoDrive.Sdhci.taken (configOf m.words) s1 .flush = true := by simp [OdoDrive.Sdhci.taken, p1, hs]
    rw [ite_eq_left yes, ← c1]
    exact (flush_does sh1 hs).later (a := 0) f1 (Nat.le_of_eq r1) (by decide)
  rw [ite_eq_right h3]
  have hk : kind = 1 ∨ kind = 2 := by rcases hk with a | a | a <;> simp_all
  have ej : job = jobOf m1 kind first count n := by rw [hj]; unfold asked jobOf; rw [ite_eq_right h3, x1]
  obtain ⟨cap, cap'⟩ := capacity_eq sh1
  have cap1 : OdoDrive.Sdhci.capacityOf s1 = (capacity m1).toNat := by
    rw [cap]; simp [OdoDrive.Sdhci.capacityOf, OdoDrive.Sdhci.ready, p1]
  have tk : OdoDrive.Sdhci.taken (configOf m.words) s1 job =
      OdoDrive.Sdhci.movable (configOf m1.words) s1 first.toNat count.toNat (spans m1.words 384 n.toNat) := by
    rw [ej, c1]; unfold jobOf
    split <;> simp [OdoDrive.Sdhci.taken, p1, hs]
  have len : (spans m1.words 384 n.toNat).length = n.toNat := by simp [spans_eq]
  have ent : (configOf m1.words).entries = (m.get 13 (by decide)).toNat := by rw [c1]; rfl
  have cond : (1 ≤ count ∧ count ≤ 65535 ∧ count ≤ capacity m1 ∧ first ≤ capacity m1 - count ∧
      n ≤ m.get 13 (by decide)) ↔ (1 ≤ count.toNat ∧ count.toNat ≤ 65535 ∧
        first.toNat + count.toNat ≤ OdoDrive.Sdhci.capacityOf s1 ∧
        (spans m1.words 384 n.toNat).length ≤ (configOf m1.words).entries) := by
    rw [len, ent, cap1]
    simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]
    constructor
    · rintro ⟨a1, a2, a3, a4, a5⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr a3)] at a4
      exact ⟨a1, a2, by omega, a5⟩
    · rintro ⟨a1, a2, a3, a5⟩
      have a3' : count.toNat ≤ (capacity m1).toNat := by omega
      refine ⟨a1, a2, a3', ?_, a5⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr a3')]; omega
  by_cases hc : 1 ≤ count ∧ count ≤ 65535 ∧ count ≤ capacity m1 ∧ first ≤ capacity m1 - count ∧
      n ≤ m.get 13 (by decide)
  case neg =>
    rw [dite_eq_right hc]
    refine no ?_
    rw [tk]; unfold OdoDrive.Sdhci.movable
    rw [decide_eq_false (mt cond.mpr hc)]; rfl
  rw [dite_eq_left hc]
  have hc' := cond.mp hc
  rw [len] at hc'
  have hn : n.toNat ≤ 128 := Nat.le_trans (UInt64.le_iff_toNat_le.mp hc.2.2.2.2) h13
  have bytes : (512 * count).toNat = 512 * count.toNat := toNat_mul_of_lt (by simp; omega)
  have hb : 512 * count ≠ 0 := fun e => by
    have := congrArg UInt64.toNat e; rw [bytes] at this; simp at this; omega
  obtain ⟨k1, k2, k3⟩ := look_says m1 n (m.get 8 (by decide)) (512 * count) ⟨hn, h8⟩
    (w1 8 (by decide)) hb
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = look m1 n (m.get 8 (by decide)) (512 * count) ⟨hn, h8⟩ := ⟨_, rfl⟩
  rw [← hm2] at k1 k2 k3 ⊢
  clear hm2
  have r2 : m2.rounds ≤ m1.rounds + 1920 := by have := Nat.mul_le_mul hn h8; omega
  have fixed : ∀ {m' : M}, Same Rest m1 m' → Same Fixed m1 m' := fun q => q.less fun j hj => by
    unfold Rest; unfold Fixed at hj; omega
  have own : ∀ {m' : M}, Same Rest m1 m' → Shows m' s1 := fun q => sh1.through (fixed q) (q.less fun j hj => by
    unfold Rest; unfold Own at hj; omega)
  have mov : OdoDrive.Sdhci.taken (configOf m.words) s1 job = true ↔ m2.words 44 = 1 ∧ Distinct m1.words 384 n.toNat := by
    rw [tk, k2, ← distinct_iff, bytes]
    unfold OdoDrive.Sdhci.movable OdoDrive.Sdhci.together total
    rw [decide_eq_true (cond.mp hc)]
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    rw [show (∀ x ∈ spans m1.words 384 n.toNat, OdoDrive.Sdhci.usable (configOf m1.words) x = true) ↔
      ∀ i, i < n.toNat → OdoDrive.Sdhci.usable (configOf m1.words) (span m1.words 384 i) = true by
        rw [spans_eq]; simp]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, c⟩, b⟩
    · rintro ⟨⟨a, c⟩, b⟩; exact ⟨⟨a, b⟩, c⟩
  have no2 : ∀ {m' : M} {x : Answer}, Same Rest m1 m' → m'.rounds ≤ m1.rounds + 18304 →
      OdoDrive.Sdhci.taken (configOf m.words) s1 job = false → Does m (refuse m')
      (if OdoDrive.Sdhci.taken (configOf m.words) s1 job = true then x else (s1, [], [.refused job])) job 18560 := by
    intro m' x q r e
    rw [e]
    exact (refuse_does (own q) job).later (f1.trans (fixed q)) (a := 18304) (by omega) (by decide)
  by_cases y : m2.words 44 = 1
  case neg =>
    rw [ite_eq_right (show ¬ m2.get 44 (by decide) = 1 from y)]
    exact no2 k1 (by omega) (Bool.eq_false_iff.mpr fun e => y (mov.mp e).1)
  rw [ite_eq_left (show m2.get 44 (by decide) = 1 from y)]
  have x2 : ∀ i, i < n.toNat → span m2.words 384 i = span m1.words 384 i := fun i hi => by
    unfold span; rw [k1 _ (by unfold Rest; omega), k1 _ (by unfold Rest; omega)]
  have ones : ∀ i, i < n.toNat → 1 ≤ (span m2.words 384 i).length := by
    intro i hi
    rw [x2 i hi]
    exact (plain_iff.mp ((usable_iff m1.words _ _ _ rfl).mp ((k2.mp y).1 i hi)).1).1
  obtain ⟨q1, q2, q3⟩ := compare_says m2 n hn y ones
  obtain ⟨m3, hm3⟩ : ∃ m3, m3 = compare m2 n hn := ⟨_, rfl⟩
  rw [← hm3] at q1 q2 q3 ⊢
  clear hm3
  have k13 : Same Rest m1 m3 := k1.trans q1
  have r3 : m3.rounds ≤ m1.rounds + 18304 := by have := Nat.mul_le_mul hn hn; omega
  have x3 : spans m3.words 384 n.toNat = spans m1.words 384 n.toNat :=
    spans_congr fun j _ _ => k13 j (by unfold Rest; omega)
  have dis : Distinct m2.words 384 n.toNat ↔ Distinct m1.words 384 n.toNat := by
    rw [← distinct_iff, ← distinct_iff, spans_congr fun j _ _ => k1 j (by unfold Rest; omega)]
  rw [dis] at q2
  by_cases z : m3.words 44 = 1
  case neg =>
    rw [ite_eq_right (show ¬ m3.get 44 (by decide) = 1 from z)]
    exact no2 k13 r3 (Bool.eq_false_iff.mpr fun e => z (q2.mpr (mov.mp e).2))
  rw [ite_eq_left (show m3.get 44 (by decide) = 1 from z), ite_eq_left (mov.mpr ⟨y, q2.mp z⟩)]
  have pos : 1 ≤ n.toNat := by
    refine Nat.pos_of_ne_zero fun e => ?_
    have := (k2.mp y).2
    rw [e, bytes] at this; simp [total, spans_eq] at this; omega
  have mv := move_does (own k13) (kind := kind) (first := first) (count := count) (n := n) hn pos hk (by omega) hc'.2.1 hs job
  have c3 : configOf m3.words = configOf m.words := (config_congr sh1.shaped (fixed k13)).trans c1
  have j3 : jobOf m3 kind first count n = job := by rw [ej]; unfold jobOf; rw [x3]
  rw [c3, j3, x3] at mv
  refine Does.later (a := 18304) (b := 256) ?_ (f1.trans (fixed k13)) (by omega) (by decide)
  rw [ej] at mv ⊢
  unfold jobOf at mv ⊢
  rcases hk with e | e <;> subst e <;> exact mv

end OdoDrive.Core.Sdhci
