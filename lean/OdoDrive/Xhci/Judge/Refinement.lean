-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Refinement
import OdoDrive.Xhci.Judge.Impl
import OdoDrive.Xhci.Judge.Spec
import OdoDrive.Xhci.Driver.Refinement.Keeps

/-!
# The xHCI judge: the core answers what the specification says

On any content of the memory. What it accepts has the shape that the driver's core asks for, so the first call has an
answer.
-/

namespace OdoDrive.Core.Xhci

open OdoDrive.Xhci (Config State Lane Refusal configOf stateOf laneOf judged Shaped)

variable {m : M}

/-! ## The ports -/

theorem range_map_drop (f : Nat → Nat) (n i : Nat) (h : i < n) :
    ((List.range n).map f).drop i = f i :: ((List.range n).map f).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]; simp

/-- The ports in some words. -/
abbrev portsOf (w : Nat → UInt64) : List Nat := (List.range (w 15).toNat).map fun i => (w (96 + i)).toNat % 256

theorem rising_does (m : M) {top : UInt64} (h : (m.get 15 (by decide)).toNat ≤ 32) :
    ((rising m (m.get 15 (by decide)) top h).words 56 = if OdoDrive.Xhci.rising top.toNat 0 (portsOf m.words) then 1 else 0) ∧
      (∀ j, j ≠ 56 → (rising m (m.get 15 (by decide)) top h).words j = m.words j) ∧
      (rising m (m.get 15 (by decide)) top h).rounds ≤ m.rounds + 32 := by
  have h15 : (m.words 15).toNat ≤ 32 := h
  unfold rising
  refine loop_rule
    (inv := fun left i last _ m' => m'.words = m.words ∧ left.toNat + i.toNat = (m.words 15).toNat ∧ m'.rounds + left.toNat = m.rounds + (m.words 15).toNat ∧
      OdoDrive.Xhci.rising top.toNat 0 (portsOf m.words) = OdoDrive.Xhci.rising top.toNat last.toNat ((portsOf m.words).drop i.toNat))
    (result := fun r : M => (r.words 56 = if OdoDrive.Xhci.rising top.toNat 0 (portsOf m.words) then 1 else 0) ∧
      (∀ j, j ≠ 56 → r.words j = m.words j) ∧ r.rounds ≤ m.rounds + 32) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left i last d m' h0 kn ⟨i1, i2, i3, i4⟩
    have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have e : (96 + i).toNat = 96 + i.toNat := toNat_add_of_le (z := 880) (by simp; omega)
    have e1 : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 880) (by simp; omega)
    have e2 : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
    rw [range_map_drop _ _ _ (show i.toNat < (m.words 15).toNat by omega)] at i4
    have pv : (m'.tick.get (96 + i) (by rw [e]; simp; omega) % 256).toNat = (m.words (96 + i.toNat)).toNat % 256 := by
      rw [UInt64.toNat_mod, Mem.get_eq, e]; show (m'.words _).toNat % 256 = _; rw [i1]
    dsimp only
    generalize m'.tick.get (96 + i) (by rw [e]; simp; omega) % 256 = p at pv ⊢
    simp only [OdoDrive.Xhci.rising, ← pv] at i4
    by_cases c : last < p ∧ p ≤ top
    · rw [ite_eq_left c]
      have c' : last.toNat < p.toNat ∧ p.toNat ≤ top.toNat := ⟨UInt64.lt_iff_toNat_lt.mp c.1, UInt64.le_iff_toNat_le.mp c.2⟩
      refine ⟨i1, by omega, by show m'.rounds + 1 + _ = _; omega, ?_⟩
      rw [i4, e1, decide_eq_true c', Bool.true_and]
    · rw [ite_eq_right c]
      have c' : ¬ (last.toNat < p.toNat ∧ p.toNat ≤ top.toNat) := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at c; exact c
      rw [decide_eq_false c', Bool.false_and] at i4
      refine ⟨by rw [i4]; rfl, fun j hj => ?_, by show m'.rounds + 1 ≤ _; omega⟩
      rw [Mem.words_set, show m'.tick.words = m.words from i1]; exact ite_eq_right hj
  · intro i last d m' kn ⟨i1, i2, i3, i4⟩
    rw [show ((0 : UInt64).toNat) = 0 from rfl] at i2 i3
    rw [List.drop_eq_nil_of_le (by simp; omega)] at i4
    refine ⟨by rw [i4]; rfl, fun j hj => ?_, by show m'.rounds ≤ _; omega⟩
    rw [Mem.words_set, i1]; exact ite_eq_right hj
  · exact ⟨rfl, by simp, by simp, by simp⟩

/-! ## The lanes -/

theorem fresh_words (m : M) (key : UInt64) (h : key.toNat < 132) (j : Nat) :
    (fresh m key).words j = if 128 + 5 * key.toNat ≤ j ∧ j < 133 + 5 * key.toNat then (if j = 129 + 5 * key.toNat then 1 else 0) else m.words j := by
  unfold fresh
  rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr h)]
  simp only [give, Mem.words_set, lane_word _ (show (0 : UInt64).toNat < 5 by decide), lane_word _ (show (1 : UInt64).toNat < 5 by decide),
    lane_word _ (show (2 : UInt64).toNat < 5 by decide), lane_word _ (show (3 : UInt64).toNat < 5 by decide),
    lane_word _ (show (4 : UInt64).toNat < 5 by decide), lane_toNat h, UInt64.reduceToNat]
  repeat' split
  all_goals first | rfl | omega

theorem clean_does (m : M) : (∀ j, ¬ (128 ≤ j ∧ j < 788) → (clean m).words j = m.words j) ∧
    (∀ key, key < 132 → laneOf (clean m).words key = .fresh) ∧ (clean m).rounds = m.rounds + 132 := by
  unfold clean
  refine loop_rule
    (inv := fun left _ _ _ m' => left.toNat ≤ 132 ∧ (∀ j, ¬ (128 ≤ j ∧ j < 788) → m'.words j = m.words j) ∧
      (∀ key, left.toNat ≤ key → key < 132 → laneOf m'.words key = .fresh) ∧ m'.rounds + left.toNat = m.rounds + 132)
    (result := fun r : M => (∀ j, ¬ (128 ≤ j ∧ j < 788) → r.words j = m.words j) ∧ (∀ key, key < 132 → laneOf r.words key = .fresh) ∧
      r.rounds = m.rounds + 132) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left i last d m' h0 kn ⟨i1, i2, i3, i4⟩
    have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have e2 : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
    have fw := fresh_words m'.tick (left - 1) (by omega)
    rw [e2] at fw
    have r : (fresh m'.tick (left - 1)).rounds = m'.rounds + 1 := by
      unfold fresh; split <;> rfl
    refine ⟨by omega, fun j hj => ?_, fun key h1 h2 => ?_, by rw [r]; omega⟩
    · rw [fw, ite_eq_right (by omega)]; exact i2 j hj
    · by_cases ek : key = left.toNat - 1
      · subst ek
        unfold laneOf Lane.fresh
        simp only [fw]
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
        rfl
      · rw [lane_congr (v := m'.words) fun j h3 h4 => by rw [fw, ite_eq_right (by omega)]; rfl]
        exact i3 key (by omega) h2
  · intro i last d m' kn ⟨i1, i2, i3, i4⟩
    exact ⟨i2, fun key h => i3 key (Nat.zero_le _) h, by simpa using i4⟩
  · exact ⟨by decide, fun _ _ => rfl, fun key h1 h2 => absurd h1 (by simp; omega), rfl⟩

/-! ## The questions -/

theorem one_iff {v : UInt64} : one v = true ↔ ∃ n < 16, v.toNat = 2 ^ n := by
  unfold one
  simp only [Bool.or_eq_true, decide_eq_true_eq, eq_iff, UInt64.reduceToNat]
  constructor
  · rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h)
    all_goals first
      | exact ⟨0, by decide, h⟩
      | exact ⟨1, by decide, h⟩
      | exact ⟨2, by decide, h⟩
      | exact ⟨3, by decide, h⟩
      | exact ⟨4, by decide, h⟩
      | exact ⟨5, by decide, h⟩
      | exact ⟨6, by decide, h⟩
      | exact ⟨7, by decide, h⟩
      | exact ⟨8, by decide, h⟩
      | exact ⟨9, by decide, h⟩
      | exact ⟨10, by decide, h⟩
      | exact ⟨11, by decide, h⟩
      | exact ⟨12, by decide, h⟩
      | exact ⟨13, by decide, h⟩
      | exact ⟨14, by decide, h⟩
      | exact ⟨15, by decide, h⟩
  · rintro ⟨n, hn, h⟩
    rw [h]
    have : ∀ n < 16, 2 ^ n = 1 ∨ 2 ^ n = 2 ∨ 2 ^ n = 4 ∨ 2 ^ n = 8 ∨ 2 ^ n = 16 ∨ 2 ^ n = 32 ∨ 2 ^ n = 64 ∨ 2 ^ n = 128 ∨ 2 ^ n = 256 ∨
      2 ^ n = 512 ∨ 2 ^ n = 1024 ∨ 2 ^ n = 2048 ∨ 2 ^ n = 4096 ∨ 2 ^ n = 8192 ∨ 2 ^ n = 16384 ∨ 2 ^ n = 32768 := by decide
    exact this n hn

theorem sound_iff (m : M) : sound m = true ↔
    OdoDrive.Grant.sound (OdoDrive.Xhci.memoryOf m.words) ⟨(m.words 21).toNat, (m.words 22).toNat⟩ := Grant.sound_iff _ _ _ _ _ _ _

/-! ## The start -/

/-- What a memory has to hold so that it can be accepted, beside what the judge writes. -/
structure Ready (m : M) (slots page pads size : UInt64) : Prop where
  /-- The slots. -/
  few : slots.toNat ≤ 32
  /-- The ports. -/
  count : (m.words 15).toNat ≤ 32
  /-- The size of a context. -/
  two : size.toNat = 32 ∨ size.toNat = 64
  /-- That of a page. -/
  step : page.toNat ≤ 2 ^ 27 ∧ page.toNat % 64 = 0
  /-- How many pages. -/
  spare : pads.toNat ≤ 128
  /-- Where the memory for rings begins. -/
  start : (m.words 8).toNat % 64 = 0
  /-- That memory has an end. -/
  over : (m.words 8).toNat + page.toNat * pads.toNat ≤ 2 ^ 64 - 2 ^ 18
  /-- So have the buffers. -/
  data : (m.words 21).toNat ≤ 2 ^ 64 - 2 ^ 18
  /-- The large ones too. -/
  wide : m.words 55 ≠ 0 → (m.words 21).toNat + 65536 * slots.toNat ≤ 2 ^ 64 - 2 ^ 18

theorem accept_does {slots page pads size : UInt64} (r : Ready m slots page pads size) :
    (accept m slots page pads size).words 57 = 0 ∧ Shaped (accept m slots page pads size).words ∧
      configOf (accept m slots page pads size).words =
        { memory := OdoDrive.Xhci.memoryOf m.words, chip := OdoDrive.Xhci.chipOf m.words, wide := decide (32 < (m.words 12).toNat), slots := slots.toNat,
          ports := portsOf m.words, perPort := (m.words 16).toNat, context := size.toNat, page := page.toNat,
          scratchpads := pads.toNat, limit := (m.words 20).toNat, large := m.words 55 ≠ 0 } ∧
      stateOf (accept m slots page pads size).words = OdoDrive.Xhci.start (configOf (accept m slots page pads size).words) ∧
      (accept m slots page pads size).rounds = m.rounds + 132 := by
  have pp : (page * pads).toNat = page.toNat * pads.toNat := by
    have := Nat.mul_le_mul r.step.1 r.spare
    rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)
  have bg : (m.words 8 + page * pads).toNat = (m.words 8).toNat + page.toNat * pads.toNat := by
    have := r.over
    rw [UInt64.toNat_add, pp]; exact Nat.mod_eq_of_lt (by omega)
  have al : (page.toNat * pads.toNat) % 64 = 0 := by rw [Nat.mul_mod, r.step.2, Nat.zero_mul]
  unfold accept
  obtain ⟨b, hb⟩ : ∃ b : M, b = prepared m slots page pads size := ⟨_, rfl⟩
  rw [← hb]
  obtain ⟨c1, c2, c3⟩ := clean_does b
  have low : ∀ j, j < 128 → j ≠ 57 → ((clean b).set 57 0 (by decide)).words j = b.words j := fun j h1 h2 => by
    rw [Mem.words_set]; exact (ite_eq_right h2).trans (c1 j (by omega))
  have keep : ∀ j, (8 ≤ j ∧ j ≤ 12 ∨ 15 ≤ j ∧ j ≤ 16 ∨ 20 ≤ j ∧ j ≤ 22 ∨ 53 ≤ j) → b.words j = m.words j := fun j hj => by
    rw [hb]
    simp only [prepared, shapeless, Mem.words_set, UInt64.reduceToNat]
    repeat rw [ite_eq_right (by omega)]
  have cf : configOf ((clean b).set 57 0 (by decide)).words =
        { memory := OdoDrive.Xhci.memoryOf m.words, chip := OdoDrive.Xhci.chipOf m.words, wide := decide (32 < (m.words 12).toNat), slots := slots.toNat,
          ports := portsOf m.words, perPort := (m.words 16).toNat, context := size.toNat, page := page.toNat,
          scratchpads := pads.toNat, limit := (m.words 20).toNat, large := m.words 55 ≠ 0 } := by
    unfold configOf OdoDrive.Xhci.memoryOf OdoDrive.Xhci.chipOf
    rw [low 23 (by decide) (by decide), low 18 (by decide) (by decide), low 19 (by decide) (by decide), low 9 (by decide) (by decide),
      low 21 (by decide) (by decide), low 22 (by decide) (by decide), low 12 (by decide) (by decide), low 10 (by decide) (by decide),
      low 11 (by decide) (by decide), low 13 (by decide) (by decide), low 14 (by decide) (by decide), low 15 (by decide) (by decide),
      low 16 (by decide) (by decide), low 17 (by decide) (by decide), low 20 (by decide) (by decide), keep 9 (by omega), keep 21 (by omega),
      keep 22 (by omega), keep 12 (by omega), keep 10 (by omega), keep 11 (by omega), keep 15 (by omega), keep 16 (by omega), keep 20 (by omega),
      low 53 (by decide) (by decide), low 54 (by decide) (by decide), keep 53 (by omega), keep 54 (by omega),
      low 55 (by decide) (by decide), keep 55 (by omega)]
    have w23 : b.words 23 = m.words 8 + page * pads := by rw [hb]; rfl
    have w18 : b.words 18 = page := by rw [hb]; rfl
    have w19 : b.words 19 = pads := by rw [hb]; rfl
    have w14 : b.words 14 = slots := by rw [hb]; rfl
    have w17 : b.words 17 = size := by rw [hb]; rfl
    have w13 : b.words 13 = if 32 < m.words 12 then 1 else 0 := by rw [hb]; rfl
    have wd : decide (b.words 13 = 1) = decide (32 < (m.words 12).toNat) := by
      rw [w13]
      have : (32 < m.words 12) ↔ 32 < (m.words 12).toNat := UInt64.lt_iff_toNat_lt
      by_cases c : 32 < m.words 12
      · rw [ite_eq_left c, decide_eq_true (this.mp c)]; rfl
      · rw [ite_eq_right c, decide_eq_false (fun d => c (this.mpr d))]; rfl
    have pt : ((List.range (m.words 15).toNat).map fun i => (((clean b).set 57 0 (by decide)).words (96 + i)).toNat % 256) = portsOf m.words := by
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      have := r.count
      rw [low _ (by omega) (by omega), keep _ (by omega)]
    rw [pt, wd, w23, w18, w19, w14, w17, bg, Nat.add_sub_cancel]
  refine ⟨rfl, ?_, cf, ?_, c3.trans (by rw [hb]; rfl)⟩
  · unfold Shaped
    have g := r.over
    have w : ∀ j, j < 128 → j ≠ 57 → ∀ {v}, b.words j = v → ((clean b).set 57 0 (by decide)).words j = v := fun j h1 h2 _ hv => (low j h1 h2).trans hv
    rw [w 14 (by decide) (by decide) (v := slots) (by rw [hb]; rfl), w 15 (by decide) (by decide) (keep 15 (by omega)),
      w 17 (by decide) (by decide) (v := size) (by rw [hb]; rfl), w 18 (by decide) (by decide) (v := page) (by rw [hb]; rfl),
      w 19 (by decide) (by decide) (v := pads) (by rw [hb]; rfl), w 23 (by decide) (by decide) (v := m.words 8 + page * pads) (by rw [hb]; rfl),
      w 21 (by decide) (by decide) (keep 21 (by omega)), w 55 (by decide) (by decide) (keep 55 (by omega)), w 30 (by decide) (by decide) (v := 0) (by rw [hb]; rfl),
      w 31 (by decide) (by decide) (v := 0) (by rw [hb]; rfl), w 38 (by decide) (by decide) (v := 0) (by rw [hb]; rfl),
      w 41 (by decide) (by decide) (v := 0) (by rw [hb]; rfl), w 49 (by decide) (by decide) (v := 0) (by rw [hb]; rfl), bg]
    have := r.start
    exact ⟨r.few, r.count, r.two, r.step.1, r.spare, Nat.le_add_left _ _, by omega, g, r.data, r.wide, by decide, by decide, by decide, by decide, by decide⟩
  · have ln : (stateOf ((clean b).set 57 0 (by decide)).words).lanes = fun _ => Lane.fresh := by
      funext key
      show (if key < 132 then _ else _) = _
      split
      · next h => rw [lane_congr (v := (clean b).words) fun j h1 h2 => by rw [Mem.words_set]; exact ite_eq_right (by show j ≠ 57; omega)]; exact c2 key h
      · rfl
    unfold stateOf at ln ⊢
    simp only at ln
    rw [ln]
    rw [low 24 (by decide) (by decide), low 25 (by decide) (by decide), low 26 (by decide) (by decide), low 27 (by decide) (by decide),
      low 28 (by decide) (by decide), low 29 (by decide) (by decide), low 30 (by decide) (by decide), low 31 (by decide) (by decide),
      low 32 (by decide) (by decide), low 33 (by decide) (by decide), low 34 (by decide) (by decide), low 35 (by decide) (by decide),
      low 36 (by decide) (by decide), low 37 (by decide) (by decide), low 38 (by decide) (by decide), low 39 (by decide) (by decide),
      low 40 (by decide) (by decide), low 41 (by decide) (by decide), low 42 (by decide) (by decide), low 43 (by decide) (by decide),
      low 44 (by decide) (by decide), low 45 (by decide) (by decide), low 46 (by decide) (by decide), low 47 (by decide) (by decide),
      low 48 (by decide) (by decide), low 49 (by decide) (by decide), low 50 (by decide) (by decide), low 51 (by decide) (by decide),
      low 52 (by decide) (by decide), hb]
    have z : OdoDrive.Xhci.endpointOf 0 0 0 = ⟨0, 0, 0, 0, 0⟩ := rfl
    rw [show (prepared m slots page pads size).words 38 = 0 from rfl, show (prepared m slots page pads size).words 39 = 0 from rfl,
      show (prepared m slots page pads size).words 40 = 0 from rfl, show (prepared m slots page pads size).words 41 = 0 from rfl,
      show (prepared m slots page pads size).words 42 = 0 from rfl, show (prepared m slots page pads size).words 43 = 0 from rfl, z]
    rfl

/-! ## The judge -/

/-- What the judge leaves for an answer. -/
def Leaves (m' : M) : Except Refusal (Config × State) → Prop
  | .error r => (m'.words 57).toNat = r.number
  | .ok (c, s) => m'.words 57 = 0 ∧ configOf m'.words = c ∧ stateOf m'.words = s ∧ Shaped m'.words

theorem because_leaves (m1 : M) (r : Refusal) {n : UInt64} (h : n.toNat = r.number) : Leaves (because m1 n) (.error r) := h

theorem judge_does (m : M) : Leaves (judge m) (judged m.words) ∧ (judge m).rounds ≤ m.rounds + 164 := by
  unfold judge judged OdoDrive.Xhci.judge
  dsimp only
  have ln : (OdoDrive.Xhci.wishesOf m.words).ports.length = (m.words 15).toNat := by simp [OdoDrive.Xhci.wishesOf]
  have r1 : OdoDrive.Xhci.registersOf m.words OdoDrive.Xhci.structural1 = (m.words 72).toNat := rfl
  have r2 : OdoDrive.Xhci.registersOf m.words OdoDrive.Xhci.structural2 = (m.words 73).toNat := rfl
  have r3 : OdoDrive.Xhci.registersOf m.words OdoDrive.Xhci.capabilities1 = (m.words 74).toNat := rfl
  have r4 : OdoDrive.Xhci.registersOf m.words OdoDrive.Xhci.pageSize = (m.words 75).toNat := rfl
  have pr : (OdoDrive.Xhci.wishesOf m.words).perPort = (m.words 16).toNat := rfl
  have po : (OdoDrive.Xhci.wishesOf m.words).ports = portsOf m.words := rfl
  rw [ln, r1, r2, r3, r4, pr, po]
  by_cases c0 : m.get 15 (by decide) = 0 ∨ 32 < m.get 15 (by decide)
  · rw [dite_eq_left c0]
    have c0' : (m.words 15).toNat = 0 ∨ 32 < (m.words 15).toNat := c0.imp (fun e => by
      have : m.words 15 = 0 := e
      rw [this]; rfl) UInt64.lt_iff_toNat_lt.mp
    rw [ite_eq_left (c0'.imp_right .inl)]
    exact ⟨because_leaves _ .ports rfl, Nat.le_add_right _ _⟩
  rw [dite_eq_right c0]
  have n0 : (m.words 15).toNat ≠ 0 := fun e => c0 (.inl (UInt64.toNat_inj.mp e))
  have n32 : (m.words 15).toNat ≤ 32 := by
    have := mt Or.inr c0; rw [UInt64.lt_iff_toNat_lt] at this; simpa using this
  have tp : (m.get 72 (by decide) / 16777216 % 256).toNat = bits (m.words 72).toNat 24 8 := by
    rw [UInt64.toNat_mod, UInt64.toNat_div]; rfl
  obtain ⟨g1, g2, g3⟩ := rising_does m (top := m.get 72 (by decide) / 16777216 % 256) (by exact n32)
  rw [tp] at g1
  generalize rising m (m.get 15 (by decide)) (m.get 72 (by decide) / 16777216 % 256) (by exact n32) = m1 at g1 g2 g3 ⊢
  have rd : ∀ n, (because m1 n).rounds ≤ m.rounds + 164 := fun n => Nat.le_trans g3 (by omega)
  by_cases c1 : OdoDrive.Xhci.rising (bits (m.words 72).toNat 24 8) 0 (portsOf m.words) = true
  rotate_left
  · rw [ite_eq_right c1] at g1
    rw [ite_eq_left (show m1.get 56 (by decide) = 0 from g1), ite_eq_left (.inr (.inr (by simpa using c1)))]
    exact ⟨because_leaves _ .ports rfl, rd _⟩
  rw [ite_eq_left c1] at g1
  rw [ite_eq_right (show ¬ m1.get 56 (by decide) = 0 by intro e; have := g1.symm.trans e; cases this),
    ite_eq_right (show ¬ ((m.words 15).toNat = 0 ∨ 32 < (m.words 15).toNat ∨ _ = false) by simp [n0, c1]; omega)]
  -- The devices.
  have h0 : (m.get 72 (by decide) % 256).toNat = bits (m.words 72).toNat 0 8 := by
    rw [UInt64.toNat_mod]; unfold bits; simp
  have dv : (m.get 16 (by decide) = 0 ∨ 32 < m.get 16 (by decide) ∨ 32 < m.get 15 (by decide) * m.get 16 (by decide) ∨
      m.get 72 (by decide) % 256 < m.get 15 (by decide) * m.get 16 (by decide)) ↔
      ((m.words 15).toNat * (m.words 16).toNat = 0 ∨ 32 < (m.words 15).toNat * (m.words 16).toNat ∨
        bits (m.words 72).toNat 0 8 < (m.words 15).toNat * (m.words 16).toNat) := by
    rw [eq_iff, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, h0, UInt64.toNat_mul]
    show ((m.words 16).toNat = 0 ∨ 32 < (m.words 16).toNat ∨ 32 < (m.words 15).toNat * (m.words 16).toNat % 2 ^ 64 ∨
      _ < (m.words 15).toNat * (m.words 16).toNat % 2 ^ 64) ↔ _
    by_cases big : 32 < (m.words 16).toNat
    · have : 1 * (m.words 16).toNat ≤ (m.words 15).toNat * (m.words 16).toNat := Nat.mul_le_mul_right _ (by omega)
      exact ⟨fun _ => .inr (.inl (by omega)), fun _ => .inr (.inl big)⟩
    · have : (m.words 15).toNat * (m.words 16).toNat ≤ 32 * 32 := Nat.mul_le_mul n32 (by omega)
      rw [Nat.mod_eq_of_lt (by omega), Nat.mul_eq_zero]
      simp [n0, big]
  by_cases c2 : (m.words 15).toNat * (m.words 16).toNat = 0 ∨ 32 < (m.words 15).toNat * (m.words 16).toNat ∨
        bits (m.words 72).toNat 0 8 < (m.words 15).toNat * (m.words 16).toNat
  · have w16 : m1.words 16 = m.words 16 := g2 16 (by decide)
    rw [ite_eq_left (dv.mpr c2), ite_eq_left c2]
    exact ⟨because_leaves _ .devices rfl, rd _⟩
  rw [ite_eq_right (fun x => c2 (dv.mp x)), ite_eq_right c2]
  have sl : (m.get 15 (by decide) * m.get 16 (by decide)).toNat = (m.words 15).toNat * (m.words 16).toNat := by
    rw [UInt64.toNat_mul]
    show (m.words 15).toNat * (m.words 16).toNat % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  -- The size of a page.
  by_cases c3 : ∃ n < 16, (m.words 75).toNat = 2 ^ n
  rotate_left
  · rw [ite_eq_left (show one (m.get 75 (by decide)) = false by simpa using fun x => c3 (one_iff.mp x)), ite_eq_left c3]
    exact ⟨because_leaves _ .page rfl, rd _⟩
  rw [ite_eq_right (show ¬ one (m.get 75 (by decide)) = false by rw [show one (m.get 75 (by decide)) = true from one_iff.mpr c3]; decide), ite_eq_right (not_not_intro c3)]
  have pg : (4096 * m.get 75 (by decide)).toNat = 4096 * (m.words 75).toNat ∧ (m.words 75).toNat ≤ 2 ^ 15 := by
    obtain ⟨n, hn, e⟩ := c3
    have : 2 ^ n ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← e] at this
    rw [UInt64.toNat_mul]
    show 4096 * (m.words 75).toNat % 2 ^ 64 = _ ∧ _
    omega
  -- The reach.
  have w12 : m1.get 12 (by decide) = m.words 12 := g2 12 (by decide)
  have b0 : set (m.get 74 (by decide)) 1 = bit (m.words 74).toNat 0 := set_eq 0 rfl
  have b2 : set (m.get 74 (by decide)) 4 = bit (m.words 74).toNat 2 := set_eq 2 rfl
  have ab : (OdoDrive.Xhci.memoryOf m.words).addressBits = (m.words 12).toNat := rfl
  have w53 : m1.get 53 (by decide) = m.words 53 := g2 53 (by decide)
  have w54 : m1.get 54 (by decide) = m.words 54 := g2 54 (by decide)
  have ch : (OdoDrive.Xhci.wishesOf m.words).chip = ⟨(m.words 53).toNat, m.words 54 ≠ 0⟩ := rfl
  rw [w12, w53, w54, b0, b2, ab, ch]
  have gt : 32 < m.words 12 ↔ 32 < (m.words 12).toNat := UInt64.lt_iff_toNat_lt
  have rc : (m.words 53 < m.words 12 ∨ 32 < m.words 12 ∧ (m.words 54 ≠ 0 ∨ bit (m.words 74).toNat 0 = false)) ↔
      ((m.words 53).toNat < (m.words 12).toNat ∨ 32 < (m.words 12).toNat ∧ (decide (m.words 54 ≠ 0) = true ∨ ¬ bit (m.words 74).toNat 0 = true)) := by
    rw [UInt64.lt_iff_toNat_lt, gt, decide_eq_true_iff, Bool.not_eq_true]
  dsimp only
  by_cases c4 : (m.words 53).toNat < (m.words 12).toNat ∨ 32 < (m.words 12).toNat ∧ (decide (m.words 54 ≠ 0) = true ∨ ¬ bit (m.words 74).toNat 0 = true)
  · rw [ite_eq_left (rc.mpr c4), ite_eq_left c4]
    exact ⟨because_leaves _ .reach rfl, rd _⟩
  rw [ite_eq_right (mt rc.mp c4), ite_eq_right c4]
  -- The scratchpads.
  have pd : (32 * (m.get 73 (by decide) / 2097152 % 32) + m.get 73 (by decide) / 134217728 % 32).toNat =
      32 * bits (m.words 73).toNat 21 5 + bits (m.words 73).toNat 27 5 := by
    unfold bits
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat, Mem.get_eq]
    have a : (m.words 73).toNat / 2097152 % 32 < 32 := Nat.mod_lt _ (by decide)
    have b : (m.words 73).toNat / 134217728 % 32 < 32 := Nat.mod_lt _ (by decide)
    show _ = 32 * ((m.words 73).toNat / 2097152 % 32) + (m.words 73).toNat / 134217728 % 32
    generalize (m.words 73).toNat / 2097152 % 32 = x at a ⊢
    generalize (m.words 73).toNat / 134217728 % 32 = y at b ⊢
    omega
  by_cases c5 : 128 < 32 * bits (m.words 73).toNat 21 5 + bits (m.words 73).toNat 27 5
  · rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, pd]; exact c5), ite_eq_left c5]
    exact ⟨because_leaves _ .scratchpads rfl, rd _⟩
  rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, pd]; exact c5), ite_eq_right c5]
  -- The memory.
  have mm : OdoDrive.Xhci.memoryOf m1.words = OdoDrive.Xhci.memoryOf m.words := by
    unfold OdoDrive.Xhci.memoryOf
    rw [g2 8 (by decide), g2 9 (by decide), g2 21 (by decide), g2 22 (by decide), g2 12 (by decide), g2 10 (by decide), g2 11 (by decide)]
  have sd := sound_iff m1
  rw [mm, g2 21 (by decide), g2 22 (by decide)] at sd
  have gb : (OdoDrive.Xhci.memoryOf m.words).grant.buffers = [⟨(m.words 21).toNat, (m.words 22).toNat⟩] := rfl
  rw [gb]
  dsimp only
  by_cases c6 : OdoDrive.Grant.sound (OdoDrive.Xhci.memoryOf m.words) ⟨(m.words 21).toNat, (m.words 22).toNat⟩
  rotate_left
  · rw [ite_eq_left (show sound m1 = false by simpa using fun x => c6 (sd.mp x)), ite_eq_left c6]
    exact ⟨because_leaves _ .memory rfl, rd _⟩
  rw [ite_eq_right (show ¬ sound m1 = false by rw [sd.mpr c6]; decide), ite_eq_right (not_not_intro c6)]
  -- The room.
  have w9 : m1.get 9 (by decide) = m.words 9 := g2 9 (by decide)
  have w8 : m1.get 8 (by decide) = m.words 8 := g2 8 (by decide)
  have w22 : m1.get 22 (by decide) = m.words 22 := g2 22 (by decide)
  have w21 : m1.get 21 (by decide) = m.words 21 := g2 21 (by decide)
  have w55 : m1.get 55 (by decide) = m.words 55 := g2 55 (by decide)
  have gl : (OdoDrive.Xhci.memoryOf m.words).grant.rings.length = (m.words 9).toNat := rfl
  have gs : (OdoDrive.Xhci.memoryOf m.words).grant.rings.start = (m.words 8).toNat := rfl
  rw [w9, w8, w22, w21, w55, gl, gs]
  have pp : 4096 * (m.words 75).toNat * (32 * bits (m.words 73).toNat 21 5 + bits (m.words 73).toNat 27 5) ≤ 4096 * 2 ^ 15 * 128 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ pg.2) (by omega)
  have need : (4096 * m.get 75 (by decide) * (32 * (m.get 73 (by decide) / 2097152 % 32) + m.get 73 (by decide) / 134217728 % 32) +
      (m.get 15 (by decide) * m.get 16 (by decide) + 1) * 6144).toNat =
      4096 * (m.words 75).toNat * (32 * bits (m.words 73).toNat 21 5 + bits (m.words 73).toNat 27 5) +
        ((m.words 15).toNat * (m.words 16).toNat + 1) * 6144 := by
    rw [UInt64.toNat_add, UInt64.toNat_mul (4096 * m.get 75 (by decide)), pg.1, pd, UInt64.toNat_mul, UInt64.toNat_add, sl]
    simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (a := _ * _) (by omega)]; omega
  have need2 : ((m.get 15 (by decide) * m.get 16 (by decide) + 1) * 1024).toNat = ((m.words 15).toNat * (m.words 16).toNat + 1) * 1024 := by
    rw [UInt64.toNat_mul, UInt64.toNat_add, sl]; simp only [UInt64.reduceToNat]; omega
  have need3 : ((m.get 15 (by decide) * m.get 16 (by decide) + 1) * 65536).toNat = ((m.words 15).toNat * (m.words 16).toNat + 1) * 65536 := by
    rw [UInt64.toNat_mul, UInt64.toNat_add, sl]; simp only [UInt64.reduceToNat]; omega
  have lg : (OdoDrive.Xhci.wishesOf m.words).large = true ↔ m.words 55 ≠ 0 := decide_eq_true_iff
  have cond : (m.words 9 < 4096 * m.get 75 (by decide) * (32 * (m.get 73 (by decide) / 2097152 % 32) + m.get 73 (by decide) / 134217728 % 32) +
      (m.get 15 (by decide) * m.get 16 (by decide) + 1) * 6144 ∨ m.words 8 % (4096 * m.get 75 (by decide)) ≠ 0 ∨
      m.words 22 < (m.get 15 (by decide) * m.get 16 (by decide) + 1) * 1024 ∨ m.words 21 % 1024 ≠ 0 ∨
      m.words 55 ≠ 0 ∧ (m.words 22 < (m.get 15 (by decide) * m.get 16 (by decide) + 1) * 65536 ∨ m.words 21 % 65536 ≠ 0)) ↔
      ((m.words 9).toNat < 4096 * (m.words 75).toNat * (32 * bits (m.words 73).toNat 21 5 + bits (m.words 73).toNat 27 5) +
        ((m.words 15).toNat * (m.words 16).toNat + 1) * 6144 ∨ (m.words 8).toNat % (4096 * (m.words 75).toNat) ≠ 0 ∨
        (m.words 22).toNat < ((m.words 15).toNat * (m.words 16).toNat + 1) * 1024 ∨ (m.words 21).toNat % 1024 ≠ 0 ∨
        (OdoDrive.Xhci.wishesOf m.words).large = true ∧ ((m.words 22).toNat < ((m.words 15).toNat * (m.words 16).toNat + 1) * 65536 ∨ (m.words 21).toNat % 65536 ≠ 0)) := by
    rw [lg, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt, need, need2, need3]
    simp only [ne_eq, eq_iff, UInt64.toNat_mod, pg.1, UInt64.reduceToNat]
  by_cases c7 : ((m.words 9).toNat < 4096 * (m.words 75).toNat * (32 * bits (m.words 73).toNat 21 5 + bits (m.words 73).toNat 27 5) +
        ((m.words 15).toNat * (m.words 16).toNat + 1) * 6144 ∨ (m.words 8).toNat % (4096 * (m.words 75).toNat) ≠ 0 ∨
        (m.words 22).toNat < ((m.words 15).toNat * (m.words 16).toNat + 1) * 1024 ∨ (m.words 21).toNat % 1024 ≠ 0 ∨
        (OdoDrive.Xhci.wishesOf m.words).large = true ∧ ((m.words 22).toNat < ((m.words 15).toNat * (m.words 16).toNat + 1) * 65536 ∨ (m.words 21).toNat % 65536 ≠ 0))
  · rw [ite_eq_left (cond.mpr c7), ite_eq_left c7]
    exact ⟨because_leaves _ .room rfl, rd _⟩
  rw [ite_eq_right (fun x => c7 (cond.mp x)), ite_eq_right c7]
  obtain ⟨sb, s1, s2, -⟩ := c6
  have rf := (Grant.roof_toNat (m.words 12) sb).2
  have s1' : (m.words 8).toNat + (m.words 9).toNat ≤ OdoDrive.Grant.roof (m.words 12).toNat := s1
  have s2' : (m.words 21).toNat + (m.words 22).toNat ≤ OdoDrive.Grant.roof (m.words 12).toNat := s2
  have st : (m.words 8).toNat % 64 = 0 := by
    have a : (m.words 8).toNat % (4096 * (m.words 75).toNat) = 0 := by omega
    have b := Nat.dvd_of_mod_eq_zero a
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans ⟨64 * (m.words 75).toNat, by omega⟩ b)
  have sz : (if bit (m.words 74).toNat 2 = true then (64 : UInt64) else 32).toNat = if bit (m.words 74).toNat 2 = true then 64 else 32 :=
    pick_toNat rfl rfl
  have ready : Ready m1 (m.get 15 (by decide) * m.get 16 (by decide)) (4096 * m.get 75 (by decide))
      (32 * (m.get 73 (by decide) / 2097152 % 32) + m.get 73 (by decide) / 134217728 % 32) (if bit (m.words 74).toNat 2 = true then 64 else 32) := {
    few := by rw [sl]; omega
    count := by rw [g2 15 (by decide)]; exact n32
    two := by rw [sz]; split <;> simp
    step := by rw [pg.1]; omega
    spare := by rw [pd]; omega
    start := by rw [g2 8 (by decide)]; exact st
    over := by rw [g2 8 (by decide), pg.1, pd]; omega
    data := by rw [g2 21 (by decide)]; omega
    wide := fun h => by
      rw [g2 55 (by decide)] at h
      have h := lg.mpr h
      rw [g2 21 (by decide), sl]
      simp only [h, true_and] at c7
      omega }
  obtain ⟨a1, a2, a3, a4, a5⟩ := accept_does ready
  refine ⟨⟨a1, ?_, ?_, a2⟩, by rw [a5]; omega⟩
  · rw [a3, mm, sl, pg.1, pd, sz, g2 12 (by decide), g2 16 (by decide), g2 20 (by decide), g2 55 (by decide)]
    have pt : portsOf m1.words = portsOf m.words := by
      unfold portsOf
      rw [g2 15 (by decide)]
      exact List.map_congr_left fun i hi => by rw [g2 _ (by omega)]
    have cw : OdoDrive.Xhci.chipOf m1.words = OdoDrive.Xhci.chipOf m.words := by
      unfold OdoDrive.Xhci.chipOf; rw [g2 53 (by decide), g2 54 (by decide)]
    rw [pt, cw]; rfl
  · rw [a4]; rfl

/-- What the memory says after the judge. -/
def verdict (m : M) : Except Refusal (Config × State) :=
  if m.words 57 = 0 then .ok (configOf m.words, stateOf m.words)
  else .error ((OdoDrive.Xhci.refusalOf (m.words 57).toNat).getD .room)

/-- The judge, as a core. Its input is the whole memory, with anything in it. -/
def judger : Core Unit (Nat → UInt64) (Except Refusal (Config × State)) where
  specification _ words := judged words
  running _ words := verdict (judge ⟨words, 0⟩)
  rounds _ words := (judge ⟨words, 0⟩).rounds
  budget _ := 164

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

end OdoDrive.Core.Xhci
