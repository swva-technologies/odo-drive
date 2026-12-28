-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Refinement.Requests
import OdoDrive.Sdhci.Judge.Impl
import OdoDrive.Sdhci.Judge.Spec

/-!
# The SD card driver's core: the judge

The judge that runs answers what `OdoDrive.Sdhci.judged` says, on any content of the memory.
-/

set_option linter.unusedSimpArgs false

namespace OdoDrive.Core.Sdhci

open OdoDrive.Sdhci (Config State Refusal configOf stateIn holds phaseOf Shaped judged spans refusalOf)

variable {m : M}

/-! ## The ranges -/

theorem reached_iff {start length top : UInt64} {n : Nat} (h : top.toNat + 1 = n) :
    reached start length top = true ↔ start.toNat + length.toNat ≤ n := by
  unfold reached
  have one : ∀ x : UInt64, x ≠ 0 → (x - 1).toNat = x.toNat - 1 ∧ x.toNat ≠ 0 := fun x hx => by
    have : x.toNat ≠ 0 := fun e => hx (UInt64.toNat_inj.mp e)
    exact ⟨by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl, this⟩
  by_cases hl : length = 0
  · rw [ite_eq_left hl, hl]
    by_cases hs : start = 0
    · subst hs; simp
    · obtain ⟨e, e'⟩ := one start hs
      simp only [Bool.or_eq_true, decide_eq_true_eq, hs, false_or, UInt64.le_iff_toNat_le, e]
      simp; omega
  · obtain ⟨e, e'⟩ := one length hl
    rw [ite_eq_right hl]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, e]
    constructor
    · rintro ⟨a, b⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e] at b; omega
    · intro a
      refine ⟨by omega, ?_⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), e]; omega

theorem apart_says (a x b y : UInt64) :
    apart a x b y = true ↔ Span.Apart ⟨b.toNat, y.toNat⟩ ⟨a.toNat, x.toNat⟩ := by
  unfold apart Span.Apart
  simp only
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hx, hy]
  rw [ite_eq_right hx, ite_eq_right hy]
  have hx' : x.toNat ≠ 0 := fun e => hx (UInt64.toNat_inj.mp e)
  have hy' : y.toNat ≠ 0 := fun e => hy (UInt64.toNat_inj.mp e)
  exact apart_iff (by omega) (by omega)

theorem whole_iff (start length line : UInt64) :
    whole start length line = true ↔ (sharingOf line.toNat).Whole ⟨start.toNat, length.toNat⟩ := by
  unfold whole sharingOf
  by_cases h : line = 0
  · simp [h, Sharing.Whole]
  · have h' : line.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
    rw [ite_eq_right h, ite_eq_right h']
    simp only [Sharing.Whole, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj,
      UInt64.toNat_mod, UInt64.reduceToNat, and_assoc]

/-- The last address that some bits can say. -/
theorem top_eq (b : UInt64) (h : 32 ≤ b.toNat ∧ b.toNat ≤ 64) : (never >>> (64 - b)).toNat + 1 = 2 ^ b.toNat := by
  have e : (64 - b).toNat = 64 - b.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h.2)
  have all : ∀ k, k ≤ 32 → (2 ^ 64 - 1) >>> (k % 64) + 1 = 2 ^ (64 - k) := by decide
  rw [UInt64.toNat_shiftRight, e]
  have := all (64 - b.toNat) (by omega)
  rw [show 64 - (64 - b.toNat) = b.toNat by omega] at this
  exact this

/-- What one range has to be. The first is the one for the table. -/
def Fine (w : Nat → UInt64) (i : Nat) : Prop :=
  (span w 64 i).start + (span w 64 i).length ≤ 2 ^ (w 11).toNat ∧
    (sharingOf (if i = 0 then w 9 else w 10).toNat).Whole (span w 64 i)

theorem spans_first (w : Nat → UInt64) (n : Nat) : spans w 64 (n + 1) = span w 64 0 :: spans w 66 n := by
  rw [spans_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  rw [spans_eq]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, span]
  rw [show 64 + 2 * (i + 1) = 66 + 2 * i by omega]

theorem sound_iff (w : Nat → UInt64) : OdoDrive.Sdhci.sound (configOf w).memory = true ↔
    (32 ≤ (w 11).toNat ∧ (w 11).toNat ≤ 64) ∧ (∀ i, i < (w 8).toNat + 1 → Fine w i) ∧
      Distinct w 64 ((w 8).toNat + 1) := by
  have l : (configOf w).memory.grant.rings :: (configOf w).memory.grant.buffers = spans w 64 ((w 8).toNat + 1) :=
    (spans_first w _).symm
  have b : (configOf w).memory.grant.buffers = spans w 66 (w 8).toNat := rfl
  have r : (configOf w).memory.grant.rings = span w 64 0 := rfl
  unfold OdoDrive.Sdhci.sound
  rw [l, ← distinct_iff, b, r]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  have e1 : (∀ x ∈ spans w 64 ((w 8).toNat + 1), x.start + x.length ≤ 2 ^ (configOf w).memory.addressBits) ↔
      ∀ i, i < (w 8).toNat + 1 → (span w 64 i).start + (span w 64 i).length ≤ 2 ^ (w 11).toNat := by
    rw [spans_eq]; simp [configOf]
  have e2 : (∀ x ∈ spans w 66 (w 8).toNat, (configOf w).memory.buffers.Whole x) ↔
      ∀ i, i < (w 8).toNat → (sharingOf (w 10).toNat).Whole (span w 64 (i + 1)) := by
    rw [spans_eq]; simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    rw [show span w 66 i = span w 64 (i + 1) by unfold span; rw [show 64 + 2 * (i + 1) = 66 + 2 * i by omega]]
    exact Iff.rfl
  rw [e1, e2]
  constructor
  · rintro ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩
    refine ⟨a1, fun i hi => ⟨a2 i hi, ?_⟩, a3⟩
    cases i with
    | zero => exact a4
    | succ i => exact a5 i (by omega)
  · rintro ⟨a1, a2, a3⟩
    exact ⟨⟨⟨⟨a1, fun i hi => (a2 i hi).1⟩, a3⟩, (a2 0 (by omega)).2⟩, fun i hi => (a2 (i + 1) (by omega)).2⟩

theorem sound_says (m : M) (n top : UInt64) (h : 0 < n.toNat ∧ n.toNat ≤ 16)
    (ht : top.toNat + 1 = 2 ^ (m.words 11).toNat) :
    Same Rest m (sound m n top h) ∧
      ((sound m n top h).words 44 = 1 ↔ (∀ i, i < n.toNat → Fine m.words i) ∧ Distinct m.words 64 n.toNat) ∧
      (sound m n top h).rounds ≤ m.rounds + n.toNat * n.toNat := by
  unfold sound
  have fuel : (n * n).toNat = n.toNat * n.toNat := toNat_mul_of_lt (by have := Nat.mul_le_mul h.2 h.2; omega)
  refine loop_rule
    (inv := fun left i j _ m' => Same Rest m m' ∧ m'.words 44 = 0 ∧ j.toNat ≤ i.toNat ∧ i.toNat < n.toNat ∧
      n.toNat * n.toNat ≤ left.toNat + (i.toNat * n.toNat + j.toNat) ∧
      m'.rounds + left.toNat ≤ m.rounds + n.toNat * n.toNat ∧ (∀ i', i' < i.toNat → Fine m.words i') ∧
      Distinct m.words 64 i.toNat ∧
      ∀ j', j' < j.toNat → Span.Apart (span m.words 64 j') (span m.words 64 i.toNat))
    (result := fun m' => Same Rest m m' ∧
      (m'.words 44 = 1 ↔ (∀ i, i < n.toNat → Fine m.words i) ∧ Distinct m.words 64 n.toNat) ∧
      m'.rounds ≤ m.rounds + n.toNat * n.toNat)
    ?_ ?_ _ _ _ _ _ _ ⟨Same.rfl.set _ _ (by simp [Rest]), by simp, by simp, h.1, by rw [fuel]; omega,
      by rw [fuel]; exact Nat.le_refl _, by simp, fun i j a b => by simp at b, by simp⟩
  · rintro left i j x m' h0 known ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    have hl' : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have hd : (left - 1).toNat = left.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
    have p := place_two (base := 64) (i := i) (by decide) (by omega)
    have q := place_two (base := 64) (i := j) (by decide) (by omega)
    simp only [UInt64.reduceToNat] at p q
    have ei := one_more a4
    have s1 : Same Rest m m'.tick := a1
    have r1 : m'.tick.rounds = m'.rounds + 1 := rfl
    have z : m'.tick.words 44 = 0 := a2
    have g1 := s1 (64 + 2 * i.toNat) ⟨by omega, by omega⟩
    have g2 := s1 (64 + 2 * i.toNat + 1) ⟨by omega, by omega⟩
    have g3 := s1 (64 + 2 * j.toNat) ⟨by omega, by omega⟩
    have g4 := s1 (64 + 2 * j.toNat + 1) ⟨by omega, by omega⟩
    have g5 := s1 9 ⟨by omega, by omega⟩
    have g6 := s1 10 ⟨by omega, by omega⟩
    simp only [Mem.get_eq, p.1, p.2, q.1, q.2, UInt64.reduceToNat, g1, g2, g3, g4, g5, g6]
    have no : ¬ ((∀ i, i < n.toNat → Fine m.words i) ∧ Distinct m.words 64 n.toNat) →
        Same Rest m m'.tick ∧ (m'.tick.words 44 = 1 ↔ (∀ i, i < n.toNat → Fine m.words i) ∧
          Distinct m.words 64 n.toNat) ∧ m'.tick.rounds ≤ m.rounds + n.toNat * n.toNat := by
      intro hn
      refine ⟨s1, ?_, by omega⟩
      rw [z]
      exact ⟨fun e => (by cases e), fun e => absurd e hn⟩
    by_cases hij : j < i
    · rw [dite_eq_left hij]
      have hij := UInt64.lt_iff_toNat_lt.mp hij
      have ej := one_more hij
      have ap := apart_says (m.words (64 + 2 * i.toNat)) (m.words (64 + 2 * i.toNat + 1)) (m.words (64 + 2 * j.toNat))
        (m.words (64 + 2 * j.toNat + 1))
      by_cases hp : apart (m.words (64 + 2 * i.toNat)) (m.words (64 + 2 * i.toNat + 1)) (m.words (64 + 2 * j.toNat))
        (m.words (64 + 2 * j.toNat + 1)) = true
      · rw [ite_eq_left hp]
        have b5 : n.toNat * n.toNat ≤ (left - 1).toNat + (i.toNat * n.toNat + (j + 1).toNat) := by omega
        have b6 : m'.tick.rounds + (left - 1).toNat ≤ m.rounds + n.toNat * n.toNat := by omega
        refine ⟨s1, z, by omega, a4, b5, b6, a7, a8, fun j' hj' => ?_⟩
        by_cases e : j' = j.toNat
        · rw [e]; exact ap.mp hp
        · exact a9 j' (by omega)
      · rw [ite_eq_right hp]
        exact no fun e => hp (ap.mpr (e.2 _ _ hij a4))
    · rw [dite_eq_right hij]
      have hij := mt UInt64.lt_iff_toNat_lt.mpr hij
      have hz : i = 0 ↔ i.toNat = 0 := UInt64.toNat_inj.symm
      have fine : (reached (m.words (64 + 2 * i.toNat)) (m.words (64 + 2 * i.toNat + 1)) top &&
          whole (m.words (64 + 2 * i.toNat)) (m.words (64 + 2 * i.toNat + 1))
            (if i = 0 then m.words 9 else m.words 10)) = true ↔ Fine m.words i.toNat := by
        rw [Bool.and_eq_true, reached_iff ht, whole_iff]
        simp only [hz]
        exact Iff.rfl
      by_cases hf : Fine m.words i.toNat
      · rw [ite_eq_left (fine.mpr hf)]
        have b7 : ∀ i', i' < i.toNat + 1 → Fine m.words i' := fun i' hi' => by
          by_cases e : i' = i.toNat
          · rw [e]; exact hf
          · exact a7 i' (by omega)
        have b8 : Distinct m.words 64 (i.toNat + 1) := by
          intro i' j' h1 h2
          by_cases e : i' = i.toNat
          · subst e; exact a9 j' (by omega)
          · exact a8 i' j' h1 (by omega)
        by_cases hn : i + 1 < n
        · rw [dite_eq_left hn]
          rw [UInt64.lt_iff_toNat_lt, ei] at hn
          have t : (i.toNat + 1) * n.toNat = i.toNat * n.toNat + n.toNat := Nat.succ_mul _ _
          have hz : (0 : UInt64).toNat = 0 := rfl
          have b5 : n.toNat * n.toNat ≤ (left - 1).toNat + ((i + 1).toNat * n.toNat + (0 : UInt64).toNat) := by
            rw [ei, hz, t]; omega
          have b6 : m'.tick.rounds + (left - 1).toNat ≤ m.rounds + n.toNat * n.toNat := by omega
          exact ⟨s1, z, by rw [hz]; omega, by omega, b5, b6, by rw [ei]; exact b7, by rw [ei]; exact b8,
            fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
        · rw [dite_eq_right hn]
          rw [UInt64.lt_iff_toNat_lt, ei] at hn
          have en : n.toNat = i.toNat + 1 := by omega
          refine ⟨s1.set _ _ (by simp [Rest]), ?_, by show m'.rounds + 1 ≤ _; omega⟩
          rw [en]
          exact ⟨fun _ => ⟨b7, b8⟩, fun _ => by simp⟩
      · rw [ite_eq_right (mt fine.mp hf)]
        exact no fun e => hf (e.1 _ a4)
  · rintro i j x m' - ⟨-, -, a3, a4, a5, -⟩
    have := Nat.mul_le_mul_right n.toNat (show i.toNat + 1 ≤ n.toNat from a4)
    rw [Nat.succ_mul] at this
    simp at a5; omega

/-! ## The answer -/

/-- What the Rust part reads after the judge. -/
def verdict (m : M) : Option (Except Refusal (Config × State)) :=
  if m.words 51 = 0 then (holds m.words).map .ok else (refusalOf (m.words 51).toNat).map .error

/-- The judge as a core. Its input is what the memory holds. -/
def judging : Core Unit (Nat → UInt64) (Option (Except Refusal (Config × State))) where
  specification _ words := some (judged words)
  running _ words := verdict (judge ⟨words, 0⟩)
  rounds _ words := (judge ⟨words, 0⟩).rounds
  budget _ := 256

theorem accept_does {wide entries clock fast low top : UInt64} (h : (m.words 8).toNat ≤ 15 ∧ (m.words 17).toNat ≤ 8)
    (he : entries.toNat ≤ 128) (hc : clock.toNat ≤ 800) :
    verdict (accept m wide entries clock fast low top) = some (.ok (let c := { configOf m.words with
      wide := wide = 1, entries := entries.toNat, clock := clock.toNat, fast := fast = 1, low := low = 1, top := top = 1 }
      (c, OdoDrive.Sdhci.start c))) := by
  obtain ⟨m1, hm⟩ : ∃ m1, m1 = accept m wide entries clock fast low top := ⟨_, rfl⟩
  rw [← hm]
  have w : ∀ j, 8 ≤ j → j < 12 ∨ j = 14 ∨ j = 17 ∨ j = 54 ∨ 64 ≤ j → m1.words j = m.words j := by
    intro j a b
    rw [hm]; unfold accept fresh
    simp only [Mem.words_set, UInt64.reduceToNat]
    repeat rw [ite_eq_right (by omega)]
  have v : m1.words 51 = 0 ∧ m1.words 12 = wide ∧ m1.words 13 = entries ∧ m1.words 15 = clock ∧ m1.words 16 = fast ∧
      m1.words 18 = 0 ∧ m1.words 19 = 0 ∧ m1.words 20 = 0 ∧ m1.words 21 = 0 ∧ m1.words 22 = 10000 ∧ m1.words 23 = 0 ∧
      m1.words 24 = 0 ∧ m1.words 25 = 0 ∧ m1.words 26 = 0 ∧ m1.words 27 = 0 ∧ m1.words 28 = 0 ∧ m1.words 29 = 0 ∧
      m1.words 30 = 0 ∧ m1.words 31 = 0 ∧ m1.words 32 = 0 ∧ m1.words 33 = 0 ∧ m1.words 35 = 0 ∧ m1.words 36 = 0 ∧
      m1.words 37 = 0 ∧ m1.words 38 = 0 ∧ m1.words 39 = 0 ∧ m1.words 47 = low ∧ m1.words 55 = top := by
    rw [hm]; unfold accept fresh; simp
  obtain ⟨v51, v12, v13, v15, v16, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v35,
    v36, v37, v38, v39, v47, v55⟩ := v
  unfold verdict holds
  have sh : Shaped m1.words := by
    unfold Shaped
    rw [w 8 (by decide) (by decide), w 17 (by decide) (by decide), v13, v15, v35, v36]
    exact ⟨h.1, he, hc, h.2, by decide, by decide⟩
  rw [ite_eq_left v51, ite_eq_left sh, v18]
  have c : configOf m1.words = { configOf m.words with
      wide := wide = 1, entries := entries.toNat, clock := clock.toNat, fast := fast = 1, low := low = 1, top := top = 1 } := by
    unfold configOf
    rw [w 8 (by decide) (by decide), w 9 (by decide) (by decide), w 10 (by decide) (by decide),
      w 11 (by decide) (by decide), v12, v13, w 14 (by decide) (by decide), v15, v16, w 17 (by decide) (by decide), v47, w 54 (by decide) (by decide), v55,
      w 64 (by decide) (by decide), w 65 (by decide) (by decide),
      spans_congr (w := m.words) fun j _ _ => w j (by omega) (by omega)]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [w _ (by omega) (by omega)]
  have st : stateIn m1.words .off = OdoDrive.Sdhci.start (configOf m1.words) := by
    unfold stateIn OdoDrive.Sdhci.start OdoDrive.Sdhci.loanOf
    rw [v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v37, v38, v39]
    rfl
  show some (Except.ok (configOf m1.words, stateIn m1.words .off)) = _
  rw [st, c]

/-- **The judge that runs keeps the promises of a core.** -/
theorem judging_keeps : judging.Promise := by
  have both : ∀ words : Nat → UInt64,
      verdict (judge ⟨words, 0⟩) = some (judged words) ∧ (judge ⟨words, 0⟩).rounds ≤ 256 := by
    intro words
    obtain ⟨m, hm⟩ : ∃ m : M, m = ⟨words, 0⟩ := ⟨_, rfl⟩
    have hw : m.words = words := by rw [hm]
    have hr : m.rounds = 0 := by rw [hm]
    rw [← hm, ← hw]
    have over : ∀ {m' : M} (k : UInt64) (r : Refusal), refusalOf k.toNat = some r → k ≠ 0 → m'.rounds ≤ 256 →
        judged m.words = .error r →
        verdict (m'.set 51 k (by decide)) = some (judged m.words) ∧ (m'.set 51 k (by decide)).rounds ≤ 256 := by
      intro m' k r h1 h2 h3 h4
      refine ⟨?_, h3⟩
      unfold verdict
      rw [show (m'.set 51 k (by decide)).words 51 = k by simp, ite_eq_right h2, h1, h4]; rfl
    obtain ⟨clock, hclock⟩ : ∃ clock, clock = if m.get 50 (by decide) = 0 then m.get 48 (by decide) / 256 % 256
        else m.get 50 (by decide) := ⟨_, rfl⟩
    have wish : m.words 50 = 0 ↔ (m.words 50).toNat = 0 := UInt64.toNat_inj.symm
    have ck : clock.toNat = if (m.words 50).toNat = 0 then bits (m.words 48).toNat 8 8 else (m.words 50).toNat := by
      rw [hclock]
      by_cases c : m.words 50 = 0
      · rw [ite_eq_left (show m.get 50 (by decide) = 0 from c), ite_eq_left (wish.mp c), UInt64.toNat_mod, UInt64.toNat_div]; rfl
      · rw [ite_eq_right (show ¬ m.get 50 (by decide) = 0 from c), ite_eq_right (mt wish.mpr c)]; rfl
    have wide : 32 < m.words 11 ↔ 32 < (m.words 11).toNat := UInt64.lt_iff_toNat_lt
    have lb : (configOf m.words).memory.grant.buffers.length = (m.words 8).toNat := by simp [configOf, spans_eq]
    have lw : (configOf m.words).board.length = (m.words 17).toNat := by simp [configOf]
    unfold judge
    simp only
    rw [← hclock]
    unfold judged OdoDrive.Sdhci.judge at over ⊢
    simp only [ite_true, show (0xfc : Nat) = 0x40 ↔ False by decide, show (0xfc : Nat) = 0x44 ↔ False by decide,
      show (0x44 : Nat) = 0x40 ↔ False by decide, ite_false, ← ck] at over ⊢
    have c1 : (15 < m.words 8 ∨ 8 < m.words 17) ↔ (15 < (configOf m.words).memory.grant.buffers.length ∨
        8 < (configOf m.words).board.length) := by
      rw [lb, lw, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt]; exact Iff.rfl
    by_cases q1 : 15 < m.words 8 ∨ 8 < m.words 17
    · rw [dite_eq_left (show 15 < m.get 8 (by decide) ∨ 8 < m.get 17 (by decide) from q1)]
      exact over 1 .many rfl (by decide) (by omega) (by rw [ite_eq_left (c1.mp q1)]; rfl)
    rw [dite_eq_right (show ¬ (15 < m.get 8 (by decide) ∨ 8 < m.get 17 (by decide)) from q1)]
    rw [ite_eq_right (mt c1.mpr q1)] at over ⊢
    have c2 : m.words 49 / 65536 % 256 < 2 ↔ bits (m.words 49).toNat 16 8 < 2 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_mod, UInt64.toNat_div]; unfold bits; simp
    by_cases q2 : m.words 49 / 65536 % 256 < 2
    · rw [ite_eq_left (show m.get 49 (by decide) / 65536 % 256 < 2 from q2)]
      exact over 2 .version rfl (by decide) (by omega) (by rw [ite_eq_left (c2.mp q2)]; rfl)
    rw [ite_eq_right (show ¬ m.get 49 (by decide) / 65536 % 256 < 2 from q2)]
    rw [ite_eq_right (mt c2.mpr q2)] at over ⊢
    have c3 : set (m.get 48 (by decide)) 0x80000 = bit (m.words 48).toNat 19 := set_eq 19 rfl
    have c4 : set (m.get 48 (by decide)) 0x1000000 = bit (m.words 48).toNat 24 := set_eq 24 rfl
    have c6 : set (m.get 48 (by decide)) 0x10000000 = bit (m.words 48).toNat 28 := set_eq 28 rfl
    have c9 : set (m.get 48 (by decide)) 0x200000 = bit (m.words 48).toNat 21 := set_eq 21 rfl
    rw [c3, c4, c6, c9]
    by_cases q3 : bit (m.words 48).toNat 19 = true
    case neg =>
      rw [ite_eq_left q3]
      exact over 3 .descriptors rfl (by decide) (by omega) (by rw [ite_eq_left q3]; rfl)
    rw [ite_eq_right (not_not_intro q3)] at over ⊢
    rw [ite_eq_right (not_not_intro q3)]
    by_cases q4 : bit (m.words 48).toNat 24 = true
    case neg =>
      rw [ite_eq_left q4]
      exact over 4 .voltage rfl (by decide) (by omega) (by rw [ite_eq_left q4]; rfl)
    rw [ite_eq_right (not_not_intro q4)] at over ⊢
    rw [ite_eq_right (not_not_intro q4)]
    have c5 : (1 ≤ clock ∧ clock ≤ 800) ↔ (1 ≤ clock.toNat ∧ clock.toNat ≤ 800) := by
      rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; exact Iff.rfl
    by_cases q5 : 1 ≤ clock ∧ clock ≤ 800
    case neg =>
      rw [ite_eq_left q5]
      exact over 5 .clock rfl (by decide) (by omega) (by rw [ite_eq_left (mt c5.mpr q5)]; rfl)
    rw [ite_eq_right (not_not_intro q5)]
    rw [ite_eq_right (not_not_intro (c5.mp q5))] at over ⊢
    have ab : (configOf m.words).memory.addressBits = (m.words 11).toNat := rfl
    rw [ab] at over ⊢
    have rc : (configOf m.words).reach = (m.words 54).toNat := rfl
    rw [rc] at over ⊢
    have c7 : (m.get 54 (by decide) < m.get 11 (by decide) ∨ 32 < m.get 11 (by decide) ∧ ¬ bit (m.words 48).toNat 28 = true) ↔
        ((m.words 54).toNat < (m.words 11).toNat ∨ decide (32 < (m.words 11).toNat) = true ∧ ¬ bit (m.words 48).toNat 28 = true) :=
      or_congr UInt64.lt_iff_toNat_lt (and_congr (wide.trans decide_eq_true_iff.symm) Iff.rfl)
    by_cases q6 : m.get 54 (by decide) < m.get 11 (by decide) ∨ 32 < m.get 11 (by decide) ∧ ¬ bit (m.words 48).toNat 28 = true
    · rw [ite_eq_left q6]
      exact over 6 .reach rfl (by decide) (by omega) (by rw [ite_eq_left (c7.mp q6)]; rfl)
    rw [ite_eq_right q6]
    rw [ite_eq_right (mt c7.mpr q6)] at over ⊢
    have sd := sound_iff m.words
    have c8 : (32 ≤ m.get 11 (by decide) ∧ m.get 11 (by decide) ≤ 64) ↔
        (32 ≤ (m.words 11).toNat ∧ (m.words 11).toNat ≤ 64) := by
      rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le]; exact Iff.rfl
    by_cases q7 : 32 ≤ m.get 11 (by decide) ∧ m.get 11 (by decide) ≤ 64
    case neg =>
      rw [ite_eq_left q7]
      exact over 7 .memory rfl (by decide) (by omega)
        (by rw [ite_eq_left (fun e => q7 (c8.mpr (sd.mp e).1))]; rfl)
    rw [ite_eq_right (not_not_intro q7)]
    have q1' : (m.words 8).toNat ≤ 15 ∧ (m.words 17).toNat ≤ 8 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt] at q1; simp at q1; exact q1
    have hn : (m.get 8 (by decide) + 1).toNat = (m.words 8).toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
    have h16 : 0 < (m.get 8 (by decide) + 1).toNat ∧ (m.get 8 (by decide) + 1).toNat ≤ 16 := by omega
    obtain ⟨s1, s2, s3⟩ := sound_says m (m.get 8 (by decide) + 1) (never >>> (64 - m.get 11 (by decide))) h16
      (top_eq _ (c8.mp q7))
    obtain ⟨m1, hm1⟩ : ∃ m1, m1 = sound m (m.get 8 (by decide) + 1) (never >>> (64 - m.get 11 (by decide))) h16 :=
      ⟨_, rfl⟩
    rw [← hm1] at s1 s2 s3 ⊢
    clear hm1
    rw [hn] at s2 s3
    have r1 : m1.rounds ≤ 256 := by
      have := Nat.mul_le_mul (show (m.words 8).toNat + 1 ≤ 16 by omega) (show (m.words 8).toNat + 1 ≤ 16 by omega)
      omega
    by_cases q8 : m1.words 44 = 1
    case neg =>
      rw [ite_eq_right (show ¬ m1.get 44 (by decide) = 1 from q8)]
      exact over 7 .memory rfl (by decide) r1
        (by rw [ite_eq_left (fun e => q8 (s2.mpr (sd.mp e).2))]; rfl)
    rw [ite_eq_left (show m1.get 44 (by decide) = 1 from q8)]
    have ok := sd.mpr ⟨c8.mp q7, s2.mp q8⟩
    rw [ite_eq_right (not_not_intro ok)] at over ⊢
    have w65 : m1.get 65 (by decide) = m.words 65 := s1 65 (by simp [Rest])
    have w64 : m1.get 64 (by decide) = m.words 64 := s1 64 (by simp [Rest])
    rw [w65, w64]
    have same_config : configOf m1.words = configOf m.words := by
      unfold configOf
      rw [s1 8 (by simp [Rest]), s1 9 (by simp [Rest]), s1 10 (by simp [Rest]), s1 11 (by simp [Rest]),
        s1 12 (by simp [Rest]), s1 13 (by simp [Rest]), s1 14 (by simp [Rest]), s1 15 (by simp [Rest]),
        s1 16 (by simp [Rest]), s1 17 (by simp [Rest]), s1 47 (by simp [Rest]), s1 54 (by simp [Rest]), s1 55 (by simp [Rest]), s1 64 (by simp [Rest]), s1 65 (by simp [Rest]),
        spans_congr (w := m.words) fun j _ _ => s1 j (by unfold Rest; omega)]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      rw [s1 _ (by unfold Rest; omega)]
    obtain ⟨entries, he⟩ : ∃ entries : UInt64, entries = if m.words 65 / (if 32 < m.get 11 (by decide) then 12 else 8) < 128
        then m.words 65 / (if 32 < m.get 11 (by decide) then 12 else 8) else 128 := ⟨_, rfl⟩
    have ev : entries.toNat = min ((configOf m.words).memory.grant.rings.length /
        if decide (32 < (m.words 11).toNat) = true then 12 else 8) OdoDrive.Sdhci.most := by
      have e1 : (m.words 65 / (if 32 < m.get 11 (by decide) then 12 else 8)).toNat = (m.words 65).toNat /
          if decide (32 < (m.words 11).toNat) = true then 12 else 8 := by
        rw [UInt64.toNat_div]
        simp only [decide_eq_true_eq, ← wide]
        by_cases c : 32 < m.words 11
        · rw [ite_eq_left (show 32 < m.get 11 (by decide) from c), ite_eq_left c]; rfl
        · rw [ite_eq_right (show ¬ 32 < m.get 11 (by decide) from c), ite_eq_right c]; rfl
      show _ = min ((m.words 65).toNat / _) 128
      rw [he, ← e1]
      generalize m.words 65 / (if 32 < m.get 11 (by decide) then 12 else 8) = x
      split
      · next c => rw [UInt64.lt_iff_toNat_lt] at c; simp only [UInt64.reduceToNat] at c; omega
      · next c => rw [UInt64.lt_iff_toNat_lt] at c; simp only [UInt64.reduceToNat] at c ⊢; omega
    rw [← he]
    rw [← ev] at over ⊢
    have c10 : (entries = 0 ∨ m.words 64 % (if 32 < m.get 11 (by decide) then 8 else 4) ≠ 0) ↔
        (entries.toNat = 0 ∨ (configOf m.words).memory.grant.rings.start %
          (if decide (32 < (m.words 11).toNat) = true then 8 else 4) ≠ 0) := by
      refine or_congr UInt64.toNat_inj.symm (not_congr ?_)
      rw [← UInt64.toNat_inj, UInt64.toNat_mod]
      simp only [decide_eq_true_eq, ← wide]
      by_cases c : 32 < m.words 11
      · rw [ite_eq_left (show 32 < m.get 11 (by decide) from c), ite_eq_left c]; exact Iff.rfl
      · rw [ite_eq_right (show ¬ 32 < m.get 11 (by decide) from c), ite_eq_right c]; exact Iff.rfl
    by_cases q9 : entries = 0 ∨ m.words 64 % (if 32 < m.get 11 (by decide) then 8 else 4) ≠ 0
    · rw [ite_eq_left q9]
      exact over 8 .table rfl (by decide) r1 (by rw [ite_eq_left (c10.mp q9)]; rfl)
    rw [ite_eq_right q9]
    rw [ite_eq_right (mt c10.mpr q9)]
    refine ⟨?_, r1⟩
    rw [accept_does (by rw [s1 8 (by simp [Rest]), s1 17 (by simp [Rest])]; exact q1')
      (by rw [ev]; exact Nat.min_le_right _ _) (c5.mp q5).2, same_config]
    have b1 : decide ((if 32 < m.get 11 (by decide) then (1 : UInt64) else 0) = 1) = decide (32 < (m.words 11).toNat) := by
      by_cases c : 32 < m.words 11
      · rw [ite_eq_left (show 32 < m.get 11 (by decide) from c), decide_eq_true (wide.mp c)]; rfl
      · rw [ite_eq_right (show ¬ 32 < m.get 11 (by decide) from c), decide_eq_false (mt wide.mpr c)]; rfl
    have b2 : decide ((if bit (m.words 48).toNat 21 = true then (1 : UInt64) else 0) = 1) = bit (m.words 48).toNat 21 := by
      cases bit (m.words 48).toNat 21 <;> rfl
    have b3 : decide ((if m.get 53 (by decide) = 1 ∧ (set (m.get 52 (by decide)) 1 = true ∨
        set (m.get 52 (by decide)) 2 = true) then (1 : UInt64) else 0) = 1) =
        (decide (m.words 53 = 1) && (bit (m.words 52).toNat 0 || bit (m.words 52).toNat 1)) := by
      rw [show set (m.get 52 (by decide)) 1 = bit (m.words 52).toNat 0 from set_eq 0 rfl,
        show set (m.get 52 (by decide)) 2 = bit (m.words 52).toNat 1 from set_eq 1 rfl]
      show decide ((if m.words 53 = 1 ∧ _ then (1 : UInt64) else 0) = 1) = _
      by_cases c : m.words 53 = 1 <;> cases bit (m.words 52).toNat 0 <;> cases bit (m.words 52).toNat 1 <;> simp [c]
    have b4 : decide ((if set (m.get 52 (by decide)) 2 = true then (1 : UInt64) else 0) = 1) =
        bit (m.words 52).toNat 1 := by
      rw [show set (m.get 52 (by decide)) 2 = bit (m.words 52).toNat 1 from set_eq 1 rfl]
      cases bit (m.words 52).toNat 1 <;> rfl
    simp only [b1, b2, b3, b4]
    rfl
  exact ⟨fun _ w => (both w).1, fun _ w => (both w).2⟩

end OdoDrive.Core.Sdhci
