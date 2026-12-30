-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Refinement
import OdoDrive.Smmu.Driver.Refinement.Keeps
import OdoDrive.Smmu.Judge.Impl
import OdoDrive.Smmu.Judge.Spec

/-!
# The judge of an SMMU: the core answers what the specification says

On any content of the memory. What it accepts has the shape that the driver's core asks for, so the first call has an
answer.
-/

namespace OdoDrive.Core.Smmu

open OdoDrive.Smmu (Config State Slot Refusal configOf stateOf slotOf judged Shaped memoryOf registersOf)

variable {m : M}

/-! ## The places of the devices -/

theorem clean_does (m : M) : (∀ j, ¬ (128 ≤ j ∧ j < 264) → (clean m).words j = m.words j) ∧
    (∀ j, 128 ≤ j → j < 264 → (clean m).words j = 0) ∧ (clean m).rounds = m.rounds + 136 := by
  unfold clean
  refine loop_rule
    (inv := fun left _ _ _ m' => left.toNat ≤ 136 ∧ (∀ j, ¬ (128 ≤ j ∧ j < 264) → m'.words j = m.words j) ∧
      (∀ j, 128 + left.toNat ≤ j → j < 264 → m'.words j = 0) ∧ m'.rounds + left.toNat = m.rounds + 136)
    (result := fun r : M => (∀ j, ¬ (128 ≤ j ∧ j < 264) → r.words j = m.words j) ∧ (∀ j, 128 ≤ j → j < 264 → r.words j = 0) ∧
      r.rounds = m.rounds + 136) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left i last d m' h0 kn ⟨i1, i2, i3, i4⟩
    obtain ⟨hl, e2⟩ := less h0
    have e : (127 + left).toNat = 127 + left.toNat := toNat_add_of_le (z := 264) (by simp; omega)
    refine ⟨by omega, fun j hj => ?_, fun j h1 h2 => ?_, by show m'.rounds + 1 + _ = _; omega⟩
    · rw [Mem.words_set, e, ite_eq_right (by omega)]; exact i2 j hj
    · rw [Mem.words_set, e]
      by_cases c : j = 127 + left.toNat
      · rw [ite_eq_left c]
      · rw [ite_eq_right c]; exact i3 j (by omega) h2
  · intro i last d m' kn ⟨i1, i2, i3, i4⟩
    exact ⟨i2, fun j h1 h2 => i3 j (by simpa using h1) h2, by simpa using i4⟩
  · exact ⟨by decide, fun _ _ => rfl, fun j h1 h2 => absurd h1 (by simp; omega), rfl⟩

/-! ## The questions -/

theorem set_eq {v p : UInt64} (n : Nat) (h : p.toNat = 2 ^ n) : set v p = bit v.toNat n := by
  unfold set bit
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h]
  congr 1
  rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; rfl

/-- A field of a word. -/
theorem bits_toNat {v a b : UInt64} (low count : Nat) (ha : a.toNat = 2 ^ low) (hb : b.toNat = 2 ^ count) :
    (v / a % b).toNat = bits v.toNat low count := by
  unfold bits; rw [UInt64.toNat_mod, UInt64.toNat_div, ha, hb]

theorem able_iff (can has long : UInt64) : able can has long = true ↔ OdoDrive.Smmu.Able can.toNat has.toNat long.toNat := by
  unfold able OdoDrive.Smmu.Able
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, UInt64.le_iff_toNat_le, ne_eq, set_eq (v := can) (p := 1) 0 rfl, set_eq (v := can) (p := 8) 3 rfl,
    set_eq (v := long) (p := 16) 4 rfl, bits_toNat (v := can) (a := 2097152) (b := 4) 21 2 rfl rfl, bits_toNat (v := can) (a := 16777216) (b := 4) 24 2 rfl rfl,
    bits_toNat (v := has) (a := 2097152) (b := 32) 21 5 rfl rfl, bits_toNat (v := has) (a := 536870912) (b := 4) 29 2 rfl rfl, UInt64.reduceToNat, and_assoc]

theorem shut_iff (m : M) : shut m = true ↔ OdoDrive.Smmu.Shut (registersOf m.words) := by
  unfold shut
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, Mem.get_eq, UInt64.reduceToNat,
    bits_toNat (v := m.words 69) (a := 1048576) (b := 4096) 20 12 rfl rfl]
  exact .rfl

theorem reachOf_toNat {n : UInt64} {N : Nat} (h : n.toNat = N) : (reachOf n).toNat = OdoDrive.Smmu.reachOf N := by
  unfold reachOf OdoDrive.Smmu.reachOf
  to_nat [h]
  exact pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl rfl))))

theorem sound_iff (m : M) : sound m = true ↔ OdoDrive.Grant.sound (memoryOf m.words) ⟨(m.words 20).toNat, (m.words 21).toNat⟩ := by
  unfold sound
  rw [Grant.sound_iff]
  rfl

theorem roomy_iff (m : M) (b : (m.words 12).toNat ≤ 43) (d : (m.words 15).toNat ≤ 20) (v : (m.words 16).toNat ≤ 16) (s : (m.words 8).toNat ≤ 2 ^ 43) :
    roomy m = true ↔ (64 * 2 ^ (m.words 15).toNat + 4096 * ((2 ^ ((m.words 12).toNat - 39) + 8) * (m.words 16).toNat + 1) ≤ (m.words 9).toNat ∧
      (m.words 8).toNat % (64 * 2 ^ (m.words 15).toNat) = 0 ∧ ((m.words 8).toNat + 64 * 2 ^ (m.words 15).toNat) % (4096 * 2 ^ ((m.words 12).toNat - 39)) = 0) := by
  have r : (roots m).toNat = 2 ^ ((m.words 12).toNat - 39) := roots_toNat b
  have r2 : 2 ^ ((m.words 12).toNat - 39) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  have p : 2 ^ (m.words 15).toNat ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) d
  have t : ((64 : UInt64) <<< m.words 15).toNat = 64 * 2 ^ (m.words 15).toNat := shifted (lit 64) rfl (by omega) (by show 64 * _ < _; omega)
  have q : (2 ^ ((m.words 12).toNat - 39) + 8) * (m.words 16).toNat ≤ 24 * 16 := Nat.mul_le_mul (by omega) v
  unfold roomy
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, UInt64.le_iff_toNat_le, UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_mul, Mem.get_eq, UInt64.reduceToNat, t, r]
  generalize 2 ^ ((m.words 12).toNat - 39) = R at r2 q ⊢
  generalize 2 ^ (m.words 15).toNat = D at p ⊢
  rw [Nat.mod_eq_of_lt (a := R + 8) (by omega), Nat.mod_eq_of_lt (a := (R + 8) * (m.words 16).toNat) (by omega), Nat.mod_eq_of_lt (a := (R + 8) * (m.words 16).toNat + 1) (by omega),
    Nat.mod_eq_of_lt (a := 4096 * ((R + 8) * (m.words 16).toNat + 1)) (by omega), Nat.mod_eq_of_lt (a := 64 * D + _) (by omega),
    Nat.mod_eq_of_lt (a := (m.words 8).toNat + 64 * D) (by omega), Nat.mod_eq_of_lt (a := 4096 * R) (by omega)]

/-! ## The start -/

theorem prepared_words (m : M) (a b : UInt64) (j : Nat) : (prepared m a b).words j = if j = 57 then 0 else if 30 ≤ j ∧ j ≤ 38 then 0
    else if j = 14 then b else if j = 13 then a else m.words j := by
  simp only [prepared, Mem.words_set, UInt64.reduceToNat]
  by_cases c0 : 30 ≤ j ∧ j ≤ 38
  · rw [ite_eq_right (show ¬ j = 57 by omega), ite_eq_right (show ¬ j = 57 by omega), ite_eq_left c0]
    have : j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 := by omega
    rcases this with e | e | e | e | e | e | e | e | e <;> subst e <;> rfl
  · rw [ite_eq_right c0]
    rw [ite_eq_right (show ¬ j = 38 by omega), ite_eq_right (show ¬ j = 37 by omega), ite_eq_right (show ¬ j = 36 by omega),
      ite_eq_right (show ¬ j = 35 by omega), ite_eq_right (show ¬ j = 34 by omega), ite_eq_right (show ¬ j = 33 by omega), ite_eq_right (show ¬ j = 32 by omega),
      ite_eq_right (show ¬ j = 31 by omega), ite_eq_right (show ¬ j = 30 by omega)]

/-- What the judge leaves for an answer. -/
def Leaves (m' : M) : Except Refusal (Config × State) → Prop
  | .error r => (m'.words 57).toNat = r.number
  | .ok (c, s) => m'.words 57 = 0 ∧ configOf m'.words = c ∧ stateOf m'.words = s ∧ Shaped m'.words

theorem because_leaves (m1 : M) (r : Refusal) {n : UInt64} (h : n.toNat = r.number) : Leaves (because m1 n) (.error r) := h

/-- The SMMU can be served. -/
theorem start_ends {reach ats : UInt64} {R : Nat} {A : Bool} (hr : reach.toNat = R) (ha : decide (ats.toNat = 1) = A) (sh : (configOf m.words).Shaped) :
    Leaves (clean (prepared m reach ats)) ((.ok
        { memory := memoryOf m.words, chip := ⟨R, A, (m.words 15).toNat, 2, false⟩, depth := (m.words 15).toNat, devices := (m.words 16).toNat, cached := decide ((m.words 17).toNat = 1),
          limit := (m.words 18).toNat } : Except Refusal Config).map fun c => (c, OdoDrive.Smmu.start c)) ∧
      (clean (prepared m reach ats)).rounds ≤ m.rounds + 136 := by
  subst hr ha
  obtain ⟨c1, c2, c3⟩ := clean_does (prepared m reach ats)
  have pw := prepared_words m reach ats
  have r : (prepared m reach ats).rounds = m.rounds := rfl
  rw [r] at c3
  generalize prepared m reach ats = p at c1 c2 c3 pw ⊢
  generalize clean p = m' at c1 c2 c3 ⊢
  have at_ : ∀ j, j < 128 → m'.words j = _ := fun j hj => (c1 j (by omega)).trans (pw j)
  have keep : ∀ j, j < 13 ∨ 15 ≤ j ∧ j < 30 → m'.words j = m.words j := fun j hj => by
    rw [at_ j (by omega)]
    repeat rw [ite_eq_right (by omega)]
  have z : ∀ j, 30 ≤ j → j ≤ 38 → m'.words j = 0 := fun j h1 h2 => by
    rw [at_ j (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
  have w13 : m'.words 13 = reach := at_ 13 (by decide)
  have w14 : m'.words 14 = ats := at_ 14 (by decide)
  have cf : configOf m'.words =
      { memory := memoryOf m.words, chip := ⟨reach.toNat, decide (ats.toNat = 1), (m.words 15).toNat, 2, false⟩, depth := (m.words 15).toNat, devices := (m.words 16).toNat,
        cached := decide ((m.words 17).toNat = 1), limit := (m.words 18).toNat } := by
    unfold configOf memoryOf
    rw [keep 8 (by omega), keep 9 (by omega), keep 10 (by omega), keep 11 (by omega), keep 12 (by omega), w13, w14, keep 15 (by omega),
      keep 16 (by omega), keep 17 (by omega), keep 18 (by omega), keep 20 (by omega), keep 21 (by omega)]
  have st : stateOf m'.words = OdoDrive.Smmu.start (configOf m'.words) := by
    have sl : (stateOf m'.words).slots = fun _ => Slot.empty := by
      funext key
      show (if key < 17 then _ else _) = _
      split
      · next h =>
        unfold slotOf
        rw [c2 _ (by omega) (by omega), c2 _ (by omega) (by omega), c2 _ (by omega) (by omega), c2 _ (by omega) (by omega), c2 _ (by omega) (by omega),
          c2 _ (by omega) (by omega), c2 _ (by omega) (by omega)]
        rfl
      · rfl
    unfold stateOf at sl ⊢
    simp only at sl
    rw [sl, z 30 (by decide) (by decide), z 31 (by decide) (by decide), z 32 (by decide) (by decide), z 33 (by decide) (by decide),
      z 34 (by decide) (by decide), z 35 (by decide) (by decide), z 36 (by decide) (by decide), z 37 (by decide) (by decide),
      z 38 (by decide) (by decide)]
    rfl
  refine ⟨⟨at_ 57 (by decide), cf, by rw [st, cf], ?_, ?_⟩, Nat.le_of_eq c3⟩
  · rw [cf]; exact sh
  · rw [st]
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by show 0 < _; decide, fun x => by cases x⟩

/-! ## The judge -/

/-- Both refuse, or both go on. -/
theorem refuses {b p : Prop} [Decidable b] [Decidable p] {y : M} {r : Refusal} {rest : Except Refusal Config} {k : UInt64} {top : Nat}
    (hc : b ↔ p) (hk : k.toNat = r.number) (ht : m.rounds ≤ top)
    (hy : ¬ p → Leaves y (rest.map fun c => (c, OdoDrive.Smmu.start c)) ∧ y.rounds ≤ top) :
    Leaves (if b then because m k else y) ((if p then .error r else rest : Except Refusal Config).map fun c => (c, OdoDrive.Smmu.start c)) ∧
      (if b then because m k else y).rounds ≤ top := by
  by_cases h : p
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]; exact ⟨because_leaves _ r hk, ht⟩
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h]; exact hy h

theorem not_iff {b : Bool} {p : Prop} (h : b = true ↔ p) : b = false ↔ ¬ p := by rw [← h]; simp

theorem judge_does (m : M) : Leaves (judge m) (judged m.words) ∧ (judge m).rounds ≤ m.rounds + 136 := by
  have re : (reachOf (m.words 66 % 8)).toNat = OdoDrive.Smmu.reachOf (bits (m.words 66).toNat 0 3) := reachOf_toNat (bits_mod 3 rfl)
  have at_ : decide ((m.words 64 / 1024 % 2).toNat = 1) = bit (m.words 64).toNat 10 := by
    rw [← set_eq (v := m.words 64) (p := 1024) 10 rfl]; unfold set; simp only [eq_iff]; rfl
  have top : m.rounds ≤ m.rounds + 136 := Nat.le_add_right _ _
  unfold judge judged OdoDrive.Smmu.judge
  -- What it can do.
  refine refuses (not_iff (able_iff (m.words 64) (m.words 65) (m.words 66))) rfl top fun _ => ?_
  -- The streams.
  refine refuses (not_iff (p := (6 ≤ (m.words 15).toNat ∧ (m.words 15).toNat ≤ 20) ∧ (m.words 15).toNat ≤ bits (m.words 65).toNat 0 6) ?_) rfl top fun h2 => ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat, bits_mod (v := m.words 65) (b := 64) 6 rfl, and_assoc]
  have h2 := Decidable.not_not.mp h2
  -- The devices.
  refine refuses (not_iff (p := 1 ≤ (m.words 16).toNat ∧ (m.words 16).toNat ≤ 16) ?_) rfl top fun h3 => ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat]
  have h3 := Decidable.not_not.mp h3
  -- The caches.
  refine refuses (p := decide ((m.words 17).toNat = 1) = true ∧ ¬ bit (m.words 64).toNat 4 = true) ?_ rfl top fun _ => ?_
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, eq_iff, Bool.not_eq_true', Bool.not_eq_true]
    show _ ∧ set (m.words 64) 16 = false ↔ _
    rw [set_eq (v := m.words 64) (p := 16) 4 rfl]; exact .rfl
  -- The addresses.
  refine refuses (not_iff (p := (m.words 12).toNat ≤ 43 ∧ (m.words 12).toNat ≤ OdoDrive.Smmu.reachOf (bits (m.words 66).toNat 0 3)) ?_) rfl top fun h5 => ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat, re]
  have h5 : (m.words 12).toNat ≤ 43 ∧ (m.words 12).toNat ≤ OdoDrive.Smmu.reachOf (bits (m.words 66).toNat 0 3) := Decidable.not_not.mp h5
  -- Whether it is shut.
  refine refuses (not_iff (shut_iff m)) rfl top fun _ => ?_
  -- The memory.
  refine refuses (not_iff (sound_iff m)) rfl top fun h7 => ?_
  have h7 := Decidable.not_not.mp h7
  have rf : OdoDrive.Grant.roof (m.words 12).toNat ≤ 2 ^ 43 := by
    unfold OdoDrive.Grant.roof; rw [ite_eq_right (by omega)]; exact Nat.pow_le_pow_right (by decide) h5.1
  obtain ⟨⟨g1, -⟩, g2, g3, -⟩ := h7
  have g1 : 32 ≤ (m.words 12).toNat := g1
  have g2 : (m.words 8).toNat + (m.words 9).toNat ≤ OdoDrive.Grant.roof (m.words 12).toNat := g2
  have g3 : (m.words 20).toNat + (m.words 21).toNat ≤ OdoDrive.Grant.roof (m.words 12).toNat := g3
  -- The room.
  refine refuses (not_iff (roomy_iff m h5.1 h2.1.2 h3.2 (by omega))) rfl top fun h8 => ?_
  have h8 := Decidable.not_not.mp h8
  have b1 : (m.words 8).toNat ≤ 2 ^ 43 := by omega
  have b2 : (m.words 20).toNat ≤ 2 ^ 43 := by omega
  have b3 : (m.words 21).toNat ≤ 2 ^ 43 := by omega
  refine start_ends re at_ ⟨⟨b1, ?_⟩, ⟨g1, h5.1⟩, h2.1, h3, b2, b3⟩
  have d6 : 6 ≤ (m.words 15).toNat := h2.1.1
  have e : 64 * 2 ^ (m.words 15).toNat = 4096 * 2 ^ ((m.words 15).toNat - 6) := by
    rw [show (4096 : Nat) = 64 * 2 ^ 6 from rfl, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
  have x : (m.words 8).toNat % (64 * 2 ^ (m.words 15).toNat) = 0 := h8.2.1
  rw [e] at x
  show (m.words 8).toNat % 4096 = 0
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨_, rfl⟩ (Nat.dvd_of_mod_eq_zero x))

/-- What the memory says after the judge. -/
def verdict (m : M) : Except Refusal (Config × State) :=
  if m.words 57 = 0 then .ok (configOf m.words, stateOf m.words)
  else .error ((OdoDrive.Smmu.refusalOf (m.words 57).toNat).getD .room)

/-- The judge, as a core. Its input is the whole memory, with anything in it. -/
def judger : Core Unit (Nat → UInt64) (Except Refusal (Config × State)) where
  specification _ words := judged words
  running _ words := verdict (judge ⟨words, 0⟩)
  rounds _ words := (judge ⟨words, 0⟩).rounds
  budget _ := 136

/-- **The judge keeps the promises of a core:** on any content of the memory. -/
theorem judger_keeps : judger.Promise where
  equal _ words := by
    have d := (judge_does ⟨words, 0⟩).1
    show verdict (judge ⟨words, 0⟩) = judged words
    revert d
    show Leaves _ (judged words) → _
    cases judged words with
    | error r =>
      intro d
      have n0 : (judge ⟨words, 0⟩).words 57 ≠ 0 := fun e => by
        have d : ((judge ⟨words, 0⟩).words 57).toNat = r.number := d
        rw [e] at d; cases r <;> cases d
      unfold verdict
      rw [ite_eq_right n0, show ((judge ⟨words, 0⟩).words 57).toNat = r.number from d]
      cases r <;> rfl
    | ok y =>
      intro d
      obtain ⟨d1, d2, d3, -⟩ := d
      unfold verdict
      rw [ite_eq_left d1, d2, d3]
  bounded _ words := by
    have := (judge_does ⟨words, 0⟩).2
    rwa [Nat.zero_add] at this

/-- **What the judge accepts is a driver's memory,** so the driver's core answers the first call. -/
theorem judged_shaped {words : Nat → UInt64} (h : (judge ⟨words, 0⟩).words 57 = 0) : Shaped (judge ⟨words, 0⟩).words := by
  have d := (judge_does ⟨words, 0⟩).1
  revert d
  show Leaves _ (judged words) → _
  cases judged words with
  | error r =>
    intro d
    have d : ((judge ⟨words, 0⟩).words 57).toNat = r.number := d
    rw [h] at d; cases r <;> cases d
  | ok y => exact fun d => d.2.2.2

end OdoDrive.Core.Smmu
