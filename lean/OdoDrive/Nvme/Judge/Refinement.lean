-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Refinement
import OdoDrive.Nvme.Driver.Refinement.Keeps
import OdoDrive.Nvme.Judge.Impl
import OdoDrive.Nvme.Judge.Spec

/-!
# The NVMe judge: the core answers what the specification says

On any content of the memory. What it accepts has the shape that the driver's core asks for, so the first call has an
answer.
-/

namespace OdoDrive.Core.Nvme

open OdoDrive.Nvme (Config State Slot Refusal configOf stateOf slotOf judged Shaped memoryOf)

variable {m : M}

/-! ## The places of the queue -/

theorem clean_does (m : M) : (∀ j, ¬ (128 ≤ j ∧ j < 640) → (clean m).words j = m.words j) ∧
    (∀ j, 128 ≤ j → j < 640 → (clean m).words j = 0) ∧ (clean m).rounds = m.rounds + 512 := by
  unfold clean
  refine loop_rule
    (inv := fun left _ _ _ m' => left.toNat ≤ 512 ∧ (∀ j, ¬ (128 ≤ j ∧ j < 640) → m'.words j = m.words j) ∧
      (∀ j, 128 + left.toNat ≤ j → j < 640 → m'.words j = 0) ∧ m'.rounds + left.toNat = m.rounds + 512)
    (result := fun r : M => (∀ j, ¬ (128 ≤ j ∧ j < 640) → r.words j = m.words j) ∧ (∀ j, 128 ≤ j → j < 640 → r.words j = 0) ∧
      r.rounds = m.rounds + 512) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left i last d m' h0 kn ⟨i1, i2, i3, i4⟩
    obtain ⟨hl, e2⟩ := less h0
    have e : (127 + left).toNat = 127 + left.toNat := toNat_add_of_le (z := 640) (by simp; omega)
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

theorem deep_iff (depth first : UInt64) : deep depth first = true ↔
    (depth.toNat % 16 = 0 ∧ (16 ≤ depth.toNat ∧ depth.toNat ≤ 64) ∧ depth.toNat ≤ bits first.toNat 0 16 + 1) := by
  have e : (first % 65536 + 1).toNat = bits first.toNat 0 16 + 1 := by
    have b := bits0_toNat (v := first) (b := 65536) 16 rfl
    have := bits_lt first.toNat 0 16
    rw [UInt64.toNat_add, b]; simp only [UInt64.reduceToNat]; omega
  unfold deep
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, UInt64.le_iff_toNat_le, UInt64.toNat_mod, UInt64.reduceToNat, e, and_assoc]

theorem sound_iff (m : M) : sound m = true ↔ (OdoDrive.Grant.sound (memoryOf m.words) ⟨(m.words 20).toNat, (m.words 21).toNat⟩ ∧
    (m.words 8).toNat ≤ 2 ^ 64 - 2 ^ 29 ∧ (m.words 20).toNat ≤ 2 ^ 64 - 2 ^ 29) := by
  unfold sound
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, Grant.sound_iff]
  rfl

theorem roomy_iff (m : M) {pages : UInt64} (h : pages.toNat ≤ 65536) : roomy m pages = true ↔
    (4096 * (6 + (pages.toNat + 255) / 256) ≤ (m.words 9).toNat ∧ (m.words 8).toNat % 4096 = 0 ∧ (m.words 20).toNat % 4096 = 0 ∧ 1 ≤ pages.toNat) := by
  have e : (4096 * (6 + (pages + 255) / 256)).toNat = 4096 * (6 + (pages.toNat + 255) / 256) := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.reduceToNat]; omega
  unfold roomy
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, UInt64.le_iff_toNat_le, UInt64.toNat_mod, Mem.get_eq, UInt64.reduceToNat, e]

/-! ## The start -/

theorem prepared_words (m : M) (a b c : UInt64) (j : Nat) : (prepared m a b c).words j = if j = 57 then 0 else if 30 ≤ j ∧ j ≤ 43 then 0
    else if j = 18 then c else if j = 17 then b else if j = 14 then a else m.words j := by
  simp only [prepared, Mem.words_set, UInt64.reduceToNat]
  by_cases c0 : 30 ≤ j ∧ j ≤ 43
  · rw [ite_eq_right (show ¬ j = 57 by omega), ite_eq_right (show ¬ j = 57 by omega), ite_eq_left c0]
    have : j = 30 ∨ j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 := by omega
    rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> rfl
  · rw [ite_eq_right c0]
    rw [ite_eq_right (show ¬ j = 43 by omega), ite_eq_right (show ¬ j = 42 by omega), ite_eq_right (show ¬ j = 41 by omega),
      ite_eq_right (show ¬ j = 40 by omega), ite_eq_right (show ¬ j = 39 by omega), ite_eq_right (show ¬ j = 38 by omega),
      ite_eq_right (show ¬ j = 37 by omega), ite_eq_right (show ¬ j = 36 by omega), ite_eq_right (show ¬ j = 35 by omega),
      ite_eq_right (show ¬ j = 34 by omega), ite_eq_right (show ¬ j = 33 by omega), ite_eq_right (show ¬ j = 32 by omega),
      ite_eq_right (show ¬ j = 31 by omega), ite_eq_right (show ¬ j = 30 by omega)]

/-- What the judge leaves for an answer. -/
def Leaves (m' : M) : Except Refusal (Config × State) → Prop
  | .error r => (m'.words 57).toNat = r.number
  | .ok (c, s) => m'.words 57 = 0 ∧ configOf m'.words = c ∧ stateOf m'.words = s ∧ Shaped m'.words

theorem because_leaves (m1 : M) (r : Refusal) {n : UInt64} (h : n.toNat = r.number) : Leaves (because m1 n) (.error r) := h

/-- The controller can be served. -/
theorem accept_ends {stride pages patience : UInt64} {T P W : Nat} (ht : stride.toNat = T) (hp : pages.toNat = P) (hw : patience.toNat = W)
    (bT : T < 16) (bP : P ≤ 65536) (d : 16 ≤ (m.words 16).toNat ∧ (m.words 16).toNat ≤ 64) (sh : (m.words 15).toNat ≤ 12)
    (r8 : (m.words 8).toNat ≤ 2 ^ 64 - 2 ^ 29) (r20 : (m.words 20).toNat ≤ 2 ^ 64 - 2 ^ 29) :
    Leaves (clean (prepared m stride pages patience)) ((.ok
        { memory := memoryOf m.words, chip := ⟨(m.words 13).toNat, T, (m.words 15).toNat⟩, depth := (m.words 16).toNat, pages := P, patience := W,
          limit := (m.words 19).toNat } : Except Refusal Config).map fun c => (c, OdoDrive.Nvme.start c)) ∧
      (clean (prepared m stride pages patience)).rounds ≤ m.rounds + 512 := by
  subst ht hp hw
  obtain ⟨c1, c2, c3⟩ := clean_does (prepared m stride pages patience)
  have pw := prepared_words m stride pages patience
  have r : (prepared m stride pages patience).rounds = m.rounds := rfl
  rw [r] at c3
  generalize prepared m stride pages patience = p at c1 c2 c3 pw ⊢
  generalize clean p = m' at c1 c2 c3 ⊢
  have at_ : ∀ j, j < 128 → m'.words j = _ := fun j hj => (c1 j (by omega)).trans (pw j)
  have keep : ∀ j, j < 14 ∨ j = 15 ∨ j = 16 ∨ 19 ≤ j ∧ j < 30 → m'.words j = m.words j := fun j hj => by
    rw [at_ j (by omega)]
    repeat rw [ite_eq_right (by omega)]
  have z : ∀ j, 30 ≤ j → j ≤ 43 → m'.words j = 0 := fun j h1 h2 => by
    rw [at_ j (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
  have w14 : m'.words 14 = stride := at_ 14 (by decide)
  have w17 : m'.words 17 = pages := at_ 17 (by decide)
  have w18 : m'.words 18 = patience := at_ 18 (by decide)
  refine ⟨⟨at_ 57 (by decide), ?_, ?_, ?_⟩, Nat.le_of_eq c3⟩
  · unfold configOf memoryOf
    rw [keep 8 (by omega), keep 9 (by omega), keep 10 (by omega), keep 11 (by omega), keep 12 (by omega), keep 13 (by omega), w14, keep 15 (by omega),
      keep 16 (by omega), w17, w18, keep 19 (by omega), keep 20 (by omega), keep 21 (by omega)]
  · have sl : (stateOf m'.words).slots = fun _ => Slot.empty := by
      funext key
      show (if key < 64 then _ else _) = _
      split
      · next h =>
        unfold slotOf
        rw [c2 _ (by omega) (by omega), c2 _ (by omega) (by omega), c2 _ (by omega) (by omega), c2 _ (by omega) (by omega), c2 _ (by omega) (by omega)]
        rfl
      · rfl
    unfold stateOf at sl ⊢
    simp only at sl
    rw [sl, z 30 (by decide) (by decide), z 31 (by decide) (by decide), z 32 (by decide) (by decide), z 33 (by decide) (by decide),
      z 34 (by decide) (by decide), z 35 (by decide) (by decide), z 36 (by decide) (by decide), z 37 (by decide) (by decide),
      z 38 (by decide) (by decide), z 39 (by decide) (by decide), z 40 (by decide) (by decide), z 41 (by decide) (by decide),
      z 42 (by decide) (by decide), z 43 (by decide) (by decide)]
    rfl
  · unfold Shaped
    dsimp only
    rw [keep 8 (by omega), w14, keep 15 (by omega), keep 16 (by omega), w17, keep 20 (by omega), z 30 (by decide) (by decide), z 31 (by decide) (by decide),
      z 35 (by decide) (by decide), z 36 (by decide) (by decide), z 38 (by decide) (by decide), z 39 (by decide) (by decide), z 42 (by decide) (by decide)]
    refine ⟨⟨r8, r20, bT, sh, ⟨by omega, d.2⟩, bP⟩, by decide, fun _ => by decide, ?_, by decide, ?_, by decide, by decide⟩
    · show 0 < _; omega
    · show 0 < _; omega

/-! ## The judge -/

/-- Both refuse, or both go on. -/
theorem refuses {b p : Prop} [Decidable b] [Decidable p] {y : M} {r : Refusal} {rest : Except Refusal Config} {k : UInt64} {top : Nat}
    (hc : b ↔ p) (hk : k.toNat = r.number) (ht : m.rounds ≤ top)
    (hy : ¬ p → Leaves y (rest.map fun c => (c, OdoDrive.Nvme.start c)) ∧ y.rounds ≤ top) :
    Leaves (if b then because m k else y) ((if p then .error r else rest : Except Refusal Config).map fun c => (c, OdoDrive.Nvme.start c)) ∧
      (if b then because m k else y).rounds ≤ top := by
  by_cases h : p
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]; exact ⟨because_leaves _ r hk, ht⟩
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h]; exact hy h

theorem not_iff {b : Bool} {p : Prop} (h : b = true ↔ p) : b = false ↔ ¬ p := by rw [← h]; simp

theorem judge_does (m : M) : Leaves (judge m) (judged m.words) ∧ (judge m).rounds ≤ m.rounds + 512 := by
  have pg : (least 65536 (m.words 21 / 4096)).toNat = min 65536 ((m.words 21).toNat / 4096) :=
    least_toNat (lit 65536) (by rw [UInt64.toNat_div]; rfl)
  have pa : ((m.words 64 / 16777216 % 256 + 1) * 500000).toNat = (bits (m.words 64).toNat 24 8 + 1) * 500000 := by
    have b := bits_toNat (v := m.words 64) (a := 16777216) (b := 256) 24 8 rfl rfl
    have := bits_lt (m.words 64).toNat 24 8
    rw [UInt64.toNat_mul, UInt64.toNat_add, b]; simp only [UInt64.reduceToNat]; omega
  have st : (m.words 65 % 16).toNat = bits (m.words 65).toNat 0 4 := bits0_toNat 4 rfl
  have top : m.rounds ≤ m.rounds + 512 := Nat.le_add_right _ _
  unfold judge judged OdoDrive.Nvme.judge
  -- The commands.
  refine refuses (not_iff ?_) rfl top fun _ => ?_
  · show (set (m.words 65) 32 && decide (m.words 65 / 65536 % 16 = 0)) = true ↔ bit (m.words 65).toNat 5 = true ∧ bits (m.words 65).toNat 16 4 = 0
    rw [Bool.and_eq_true, decide_eq_true_eq, set_eq (v := m.words 65) (p := 32) 5 rfl, eq_iff, bits_toNat (v := m.words 65) (a := 65536) (b := 16) 16 4 rfl rfl]
    rfl
  -- The queues.
  refine refuses (not_iff (deep_iff (m.words 16) (m.words 64))) rfl top fun h2 => ?_
  have h2 := Decidable.not_not.mp h2
  -- The blocks.
  refine refuses (not_iff (p := 9 ≤ (m.words 15).toNat ∧ (m.words 15).toNat ≤ 12) ?_) rfl top fun h3 => ?_
  · simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]; rfl
  have h3 := Decidable.not_not.mp h3
  -- The addresses.
  refine refuses (show m.words 13 < m.words 12 ↔ ¬ (m.words 12).toNat ≤ (m.words 13).toNat by rw [UInt64.lt_iff_toNat_lt]; omega) rfl top fun _ => ?_
  -- The memory.
  refine refuses (not_iff (sound_iff m)) rfl top fun h5 => ?_
  have h5 := Decidable.not_not.mp h5
  -- The room.
  have c6 := roomy_iff m (pages := least 65536 (m.words 21 / 4096)) (by rw [pg]; exact Nat.min_le_left _ _)
  rw [pg] at c6
  refine refuses (not_iff c6) rfl top fun _ => ?_
  exact accept_ends st pg pa (bits_lt _ _ _) (Nat.min_le_left _ _) h2.2.1 h3.2 h5.2.1 h5.2.2

/-- What the memory says after the judge. -/
def verdict (m : M) : Except Refusal (Config × State) :=
  if m.words 57 = 0 then .ok (configOf m.words, stateOf m.words)
  else .error ((OdoDrive.Nvme.refusalOf (m.words 57).toNat).getD .room)

/-- The judge, as a core. Its input is the whole memory, with anything in it. -/
def judger : Core Unit (Nat → UInt64) (Except Refusal (Config × State)) where
  specification _ words := judged words
  running _ words := verdict (judge ⟨words, 0⟩)
  rounds _ words := (judge ⟨words, 0⟩).rounds
  budget _ := 512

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

end OdoDrive.Core.Nvme
