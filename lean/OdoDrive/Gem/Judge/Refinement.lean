-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Refinement.Keeps
import OdoDrive.Gem.Judge.Impl
import OdoDrive.Gem.Judge.Spec
import OdoDrive.Grant.Refinement

/-!
# The GEM judge: the core answers what the specification says

On any content of the memory. What it accepts has the shape that the driver's core asks for, so the first call has an
answer.
-/

namespace OdoDrive.Core.Gem

open OdoDrive.Gem (Config State Slot Refusal configOf stateOf slotOf judged Shaped memoryOf fixesOf Divides OneBlock)

variable {m : M}

/-! ## The requests and the marks -/

theorem clean_does (m : M) : (∀ j, ¬ (160 ≤ j ∧ j < 3232) → (clean m).words j = m.words j) ∧
    (∀ j, 160 ≤ j → j < 3232 → (clean m).words j = 0) ∧ (clean m).rounds = m.rounds + 3072 := by
  unfold clean
  refine loop_rule
    (inv := fun left _ _ _ m' => left.toNat ≤ 3072 ∧ (∀ j, ¬ (160 ≤ j ∧ j < 3232) → m'.words j = m.words j) ∧
      (∀ j, 160 + left.toNat ≤ j → j < 3232 → m'.words j = 0) ∧ m'.rounds + left.toNat = m.rounds + 3072)
    (result := fun r : M => (∀ j, ¬ (160 ≤ j ∧ j < 3232) → r.words j = m.words j) ∧ (∀ j, 160 ≤ j → j < 3232 → r.words j = 0) ∧
      r.rounds = m.rounds + 3072) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left i last d m' h0 kn ⟨i1, i2, i3, i4⟩
    have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have e : (159 + left).toNat = 159 + left.toNat := toNat_add_of_le (z := 3232) (by simp; omega)
    have e2 : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
    refine ⟨by omega, fun j hj => ?_, fun j h1 h2 => ?_, by show m'.rounds + 1 + _ = _; omega⟩
    · rw [Mem.words_set, e, ite_eq_right (by omega)]; exact i2 j hj
    · rw [Mem.words_set, e]
      by_cases c : j = 159 + left.toNat
      · rw [ite_eq_left c]
      · rw [ite_eq_right c]; exact i3 j (by omega) h2
  · intro i last d m' kn ⟨i1, i2, i3, i4⟩
    exact ⟨i2, fun j h1 h2 => i3 j (by simpa using h1) h2, by simpa using i4⟩
  · exact ⟨by decide, fun _ _ => rfl, fun j h1 h2 => absurd h1 (by simp; omega), rfl⟩

/-! ## The questions -/

theorem queuesOf_toNat (says : UInt64) : (queuesOf says).toNat = OdoDrive.Gem.queuesOf says.toNat := by
  unfold queuesOf OdoDrive.Gem.queuesOf
  have b : (says / 2 % 32768).toNat = bits says.toNat 1 15 := by
    unfold bits; simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat]
  dsimp only
  generalize says / 2 % 32768 = x at b ⊢
  to_nat [b]
  exact pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl rfl)))))))

theorem dividerOf_toNat (clock : UInt64) : (dividerOf clock).toNat = OdoDrive.Gem.dividerOf clock.toNat := by
  unfold dividerOf OdoDrive.Gem.dividerOf
  to_nat []
  exact pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl rfl))))))

theorem far4_toNat {n : UInt64} (h : n.toNat < 16) : (far4 n).toNat = (if n.toNat = 0 then 0 else 2 ^ n.toNat) ∧
    (if n.toNat = 0 then 0 else 2 ^ n.toNat) ≤ 2 ^ 15 := by
  unfold far4
  have p : 2 ^ n.toNat ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  to_nat []
  refine ⟨pick_toNat rfl ?_, by split <;> omega⟩
  rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show n.toNat < 64 by omega), Nat.shiftLeft_eq, UInt64.toNat_one, Nat.one_mul]
  exact Nat.mod_eq_of_lt (by omega)

theorem divides_iff (line size : UInt64) : divides line size = true ↔ Divides (sharingOf line.toNat) size.toNat := by
  unfold divides sharingOf
  by_cases h : line = 0
  · simp [h, Divides]
  · have h' : line.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
    rw [ite_eq_right h, ite_eq_right h']
    simp only [Divides, decide_eq_true_eq, eq_iff, UInt64.toNat_mod, UInt64.reduceToNat]

theorem oneBlock_iff (start length : UInt64) : oneBlock start length = true ↔ OneBlock ⟨start.toNat, length.toNat⟩ := by
  unfold oneBlock OneBlock
  rw [Grant.under_iff, UInt64.toNat_mod]; rfl

theorem fine_iff (m : M) {i : UInt64} (h : i.toNat < 4) : fine m i h = true ↔ (i.toNat < (m.words 22).toNat →
    (m.words (73 + 4 * i.toNat)).toNat < 2 ^ 16 ∧ (m.words (74 + 4 * i.toNat)).toNat < 2 ^ 16 ∧ (m.words (75 + 4 * i.toNat)).toNat < 2 ^ 16) := by
  have e : ∀ n : UInt64, n.toNat < 4 → (72 + 4 * i + n).toNat = 72 + 4 * i.toNat + n.toNat := fun n hn => by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have e1 := e 1 (by decide)
  have e2 := e 2 (by decide)
  have e3 := e 3 (by decide)
  simp only [UInt64.reduceToNat] at e1 e2 e3
  unfold fine
  by_cases c : i < m.get 22 (by decide)
  · rw [ite_eq_left c]
    have c' : i.toNat < (m.words 22).toNat := UInt64.lt_iff_toNat_lt.mp c
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, Mem.get_eq, e1, e2, e3, UInt64.reduceToNat, c', true_implies,
      show 72 + 4 * i.toNat + 1 = 73 + 4 * i.toNat by omega, show 72 + 4 * i.toNat + 2 = 74 + 4 * i.toNat by omega,
      show 72 + 4 * i.toNat + 3 = 75 + 4 * i.toNat by omega, Nat.reducePow]
  · rw [ite_eq_right c]
    have c' : ¬ i.toNat < (m.words 22).toNat := mt UInt64.lt_iff_toNat_lt.mpr c
    simp [c']

theorem sizes_iff (m : M) : sizes m = true ↔ ((1 ≤ (m.words 23).toNat ∧ (m.words 23).toNat ≤ 256) ∧
    (1 ≤ (m.words 24).toNat ∧ (m.words 24).toNat ≤ 256) ∧ (m.words 25).toNat % 64 = 0 ∧ 1536 ≤ (m.words 25).toNat ∧ (m.words 25).toNat ≤ 16320) := by
  unfold sizes
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, eq_iff, UInt64.toNat_mod, Mem.get_eq, UInt64.reduceToNat, and_assoc]

theorem board_iff (m : M) : board m = true ↔ ((m.words 19).toNat < 2 ^ 32 ∧ (m.words 20).toNat < 32 ∧
    (1 ≤ (m.words 21).toNat ∧ (m.words 21).toNat ≤ 560) ∧ (fixesOf m.words).length ≤ 4 ∧ ∀ f ∈ fixesOf m.words, f.Fits) := by
  unfold board
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, fine_iff, Mem.get_eq, UInt64.reduceToNat, and_assoc,
    Nat.reducePow]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [show (fixesOf m.words).length = (m.words 22).toNat by simp [fixesOf]]
  refine and_congr_right fun c => ?_
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    rw [List.mem_range] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨Nat.mod_lt _ (by decide), h0 hi⟩
    · exact ⟨Nat.mod_lt _ (by decide), h1 hi⟩
    · exact ⟨Nat.mod_lt _ (by decide), h2 hi⟩
    · exact ⟨Nat.mod_lt _ (by decide), h3 hi⟩
  · intro h
    have g := fun i (hi : i < (m.words 22).toNat) => (h _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)).2
    exact ⟨fun hi => g 0 hi, fun hi => g 1 hi, fun hi => g 2 hi, fun hi => g 3 hi⟩

theorem sound_iff (m : M) (entry : UInt64) : sound m entry = true ↔
    (OdoDrive.Grant.sound (memoryOf m.words) ⟨(m.words 28).toNat, (m.words 29).toNat⟩ ∧ (m.words 28).toNat ≤ 2 ^ 64 - 2 ^ 25 ∧
      Divides (memoryOf m.words).rings entry.toNat ∧ Divides (memoryOf m.words).buffers (m.words 25).toNat) := by
  unfold sound
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, Grant.sound_iff, divides_iff]
  rfl

theorem roomy_iff (m : M) {entry ahead : UInt64} (h1 : entry.toNat ≤ 16) (h2 : ahead.toNat ≤ 2 ^ 15) (hs : sizes m = true) :
    roomy m entry ahead = true ↔ (((m.words 23).toNat + (m.words 24).toNat + 2 + ahead.toNat) * entry.toNat ≤ (m.words 9).toNat ∧
      (m.words 8).toNat % entry.toNat = 0 ∧ OneBlock ⟨(m.words 8).toNat, (m.words 9).toNat⟩ ∧ (m.words 28).toNat % 64 = 0 ∧
      OneBlock ⟨(m.words 28).toNat, (m.words 29).toNat⟩ ∧ (m.words 25).toNat ≤ (m.words 29).toNat) := by
  have hs := (sizes_iff m).mp hs
  have need : ((m.words 23 + m.words 24 + 2 + ahead) * entry).toNat = ((m.words 23).toNat + (m.words 24).toNat + 2 + ahead.toNat) * entry.toNat := by
    have e : (m.words 23 + m.words 24 + 2 + ahead).toNat = (m.words 23).toNat + (m.words 24).toNat + 2 + ahead.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have := Nat.mul_le_mul (show (m.words 23).toNat + (m.words 24).toNat + 2 + ahead.toNat ≤ 2 ^ 16 by omega) h1
    rw [UInt64.toNat_mul, e]; exact Nat.mod_eq_of_lt (by omega)
  unfold roomy
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, eq_iff, UInt64.toNat_mod, Mem.get_eq, UInt64.reduceToNat, need, oneBlock_iff]

/-! ## The start -/

theorem prepared_words (m : M) (a b c d e f g h : UInt64) (j : Nat) :
    (prepared m a b c d e f g h).words j = if j = 57 then 0 else if 31 ≤ j ∧ j ≤ 46 then 0 else if j = 30 then 5 else if j = 26 then h
      else if j = 21 then g else if j = 18 then f else if j = 17 then e else if j = 16 then d else if j = 15 then c else if j = 14 then b
      else if j = 13 then a else m.words j := by
  simp only [prepared, Mem.words_set, UInt64.reduceToNat]
  by_cases c0 : 31 ≤ j ∧ j ≤ 46
  · rw [ite_eq_right (show ¬ j = 57 by omega), ite_eq_right (show ¬ j = 57 by omega), ite_eq_left c0]
    have : j = 31 ∨ j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨ j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨
      j = 46 := by omega
    rcases this with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> rfl
  · rw [ite_eq_right c0]
    iterate 1 rw [ite_eq_right (show ¬ j = 46 by omega), ite_eq_right (show ¬ j = 45 by omega), ite_eq_right (show ¬ j = 44 by omega),
      ite_eq_right (show ¬ j = 43 by omega), ite_eq_right (show ¬ j = 42 by omega), ite_eq_right (show ¬ j = 41 by omega),
      ite_eq_right (show ¬ j = 40 by omega), ite_eq_right (show ¬ j = 39 by omega), ite_eq_right (show ¬ j = 38 by omega),
      ite_eq_right (show ¬ j = 37 by omega), ite_eq_right (show ¬ j = 36 by omega), ite_eq_right (show ¬ j = 35 by omega),
      ite_eq_right (show ¬ j = 34 by omega), ite_eq_right (show ¬ j = 33 by omega), ite_eq_right (show ¬ j = 32 by omega),
      ite_eq_right (show ¬ j = 31 by omega)]

theorem accept_does (m : M) (wide queues ahead clears bus pins divider shares : UInt64) (n22 : (m.words 22).toNat ≤ 4) :
    (clean (prepared m wide queues ahead clears bus pins divider shares)).words 57 = 0 ∧
      configOf (clean (prepared m wide queues ahead clears bus pins divider shares)).words =
        { memory := memoryOf m.words, wide := wide = 1, queues := queues.toNat, ahead := ahead.toNat, clears := clears = 1, bus := bus.toNat,
          hasPins := pins = 1, pins := (m.words 19).toNat, chip := (m.words 20).toNat, divider := divider.toNat, fixes := fixesOf m.words,
          receives := (m.words 23).toNat, sends := (m.words 24).toNat, buffer := (m.words 25).toNat, shares := shares.toNat,
          limit := (m.words 27).toNat } ∧
      stateOf (clean (prepared m wide queues ahead clears bus pins divider shares)).words =
        OdoDrive.Gem.start (configOf (clean (prepared m wide queues ahead clears bus pins divider shares)).words) ∧
      (clean (prepared m wide queues ahead clears bus pins divider shares)).rounds = m.rounds + 3072 := by
  obtain ⟨c1, c2, c3⟩ := clean_does (prepared m wide queues ahead clears bus pins divider shares)
  have pw := prepared_words m wide queues ahead clears bus pins divider shares
  have r : (prepared m wide queues ahead clears bus pins divider shares).rounds = m.rounds := rfl
  rw [r] at c3
  generalize prepared m wide queues ahead clears bus pins divider shares = p at c1 c2 c3 pw ⊢
  generalize clean p = m' at c1 c2 c3 ⊢
  have at_ : ∀ j, j < 160 → m'.words j = _ := fun j hj => (c1 j (by omega)).trans (pw j)
  refine ⟨at_ 57 (by decide), ?_, ?_, c3⟩
  · have keep : ∀ j, j < 13 ∨ j = 19 ∨ j = 20 ∨ 22 ≤ j ∧ j < 26 ∨ 27 ≤ j ∧ j < 30 ∨ 58 ≤ j ∧ j < 160 → m'.words j = m.words j := fun j hj => by
      rw [at_ j (by omega)]
      repeat rw [ite_eq_right (by omega)]
    have fx : ((List.range (m'.words 22).toNat).map fun i => (⟨(m'.words (72 + 4 * i)).toNat % 32, (m'.words (73 + 4 * i)).toNat,
        (m'.words (74 + 4 * i)).toNat, (m'.words (75 + 4 * i)).toNat⟩ : OdoDrive.Gem.Fix)) = fixesOf m.words := by
      unfold fixesOf
      rw [keep 22 (by omega)]
      refine List.map_congr_left fun i hi => ?_
      rw [List.mem_range] at hi
      rw [keep (72 + 4 * i) (by omega), keep (73 + 4 * i) (by omega), keep (74 + 4 * i) (by omega), keep (75 + 4 * i) (by omega)]
    unfold configOf memoryOf
    rw [fx, keep 8 (by omega), keep 9 (by omega), keep 28 (by omega), keep 29 (by omega), keep 12 (by omega), keep 10 (by omega), keep 11 (by omega),
      keep 19 (by omega), keep 20 (by omega), keep 23 (by omega), keep 24 (by omega), keep 25 (by omega), keep 27 (by omega),
      show m'.words 13 = wide from at_ 13 (by decide), show m'.words 14 = queues from at_ 14 (by decide),
      show m'.words 15 = ahead from at_ 15 (by decide), show m'.words 16 = clears from at_ 16 (by decide),
      show m'.words 17 = bus from at_ 17 (by decide), show m'.words 18 = pins from at_ 18 (by decide),
      show m'.words 21 = divider from at_ 21 (by decide), show m'.words 26 = shares from at_ 26 (by decide)]
  · have sl : (stateOf m'.words).slots = fun _ => Slot.empty := by
      funext key
      show (if key < 512 then _ else _) = _
      split
      · next h =>
        unfold slotOf
        rw [c2 _ (by omega) (by omega), c2 _ (by omega) (by omega), c2 _ (by omega) (by omega), c2 _ (by omega) (by omega)]; rfl
      · rfl
    have mk : (stateOf m'.words).marks = fun _ => 0 := by
      funext k
      show (if k < 1024 then _ else _) = _
      split
      · next h => rw [c2 _ (by omega) (by omega)]; rfl
      · rfl
    have z : ∀ j, 31 ≤ j → j ≤ 46 → m'.words j = 0 := fun j h1 h2 => by
      rw [at_ j (by omega), ite_eq_right (by omega), ite_eq_left ⟨h1, h2⟩]
    unfold stateOf at sl mk ⊢
    simp only at sl mk
    rw [sl, mk, show m'.words 30 = 5 from at_ 30 (by decide), z 31 (by decide) (by decide), z 32 (by decide) (by decide), z 33 (by decide) (by decide),
      z 34 (by decide) (by decide), z 35 (by decide) (by decide), z 36 (by decide) (by decide), z 37 (by decide) (by decide),
      z 38 (by decide) (by decide), z 39 (by decide) (by decide), z 40 (by decide) (by decide), z 41 (by decide) (by decide),
      z 42 (by decide) (by decide), z 43 (by decide) (by decide), z 44 (by decide) (by decide), z 45 (by decide) (by decide),
      z 46 (by decide) (by decide)]
    rfl

/-! ## The judge -/

/-- What the judge leaves for an answer. -/
def Leaves (m' : M) : Except Refusal (Config × State) → Prop
  | .error r => (m'.words 57).toNat = r.number
  | .ok (c, s) => m'.words 57 = 0 ∧ configOf m'.words = c ∧ stateOf m'.words = s ∧ Shaped m'.words

theorem because_leaves (m1 : M) (r : Refusal) {n : UInt64} (h : n.toNat = r.number) : Leaves (because m1 n) (.error r) := h

theorem shaped_of {w : Nat → UInt64} {c : Config} (h : configOf w = c) (hs : stateOf w = OdoDrive.Gem.start (configOf w))
    (r8 : c.memory.grant.rings.start ≤ 2 ^ 64 - 2 ^ 18) (r28 : c.data ≤ 2 ^ 64 - 2 ^ 25) (q : c.queues ≤ 8) (p : c.pins < 2 ^ 32) (a : c.chip < 32)
    (d : c.divider < 8) (n22 : c.fixes.length ≤ 4) (z : (1 ≤ c.receives ∧ c.receives ≤ 256) ∧ (1 ≤ c.sends ∧ c.sends ≤ 256) ∧ c.buffer % 64 = 0 ∧
      1536 ≤ c.buffer ∧ c.buffer ≤ 16320) (b : c.bus ≤ 2) (k : c.shares ≤ 1024) (al : c.data % 64 = 0) : Shaped w := by
  subst h
  have l : (configOf w).fixes.length = (w 22).toNat := by simp [configOf]
  rw [l] at n22
  have t : (w 36).toNat = 0 := congrArg State.talk hs
  have s0 : (w 41).toNat = 0 := congrArg State.serial hs
  have s1 : (w 43).toNat = 0 := congrArg State.receive hs
  have s2 : (w 44).toNat = 0 := congrArg State.receiving hs
  have s3 : (w 45).toNat = 0 := congrArg State.send hs
  have s4 : (w 46).toNat = 0 := congrArg State.sending hs
  obtain ⟨z1, z2, z3, z4, z5⟩ := z
  unfold Shaped
  dsimp only
  rw [t, s0, s1, s2, s3, s4]
  exact ⟨⟨r8, r28, q, b, p, a, d, n22, z1.2, z2.2, ⟨Nat.le_trans (by decide) z4, z5⟩, k, z3, al⟩, by decide, Nat.zero_le _, z1.1, Nat.zero_le _, z2.1, Nat.zero_le _⟩

/-- What has to be known of a configuration so that the driver can begin with it. -/
structure Fine (m : M) (queues bus divider shares : Nat) : Prop where
  /-- The sizes. -/
  sizes : sizes m = true
  /-- The rings have room behind their start. -/
  start : (m.words 8).toNat ≤ 2 ^ 64 - 2 ^ 18
  /-- So have the buffers. -/
  data : (m.words 28).toNat ≤ 2 ^ 64 - 2 ^ 25
  /-- The queues. -/
  queues : queues ≤ 8
  /-- The pins. -/
  pins : (m.words 19).toNat < 2 ^ 32
  /-- The link chip. -/
  chip : (m.words 20).toNat < 32
  /-- Its clock. -/
  divider : divider < 8
  /-- The way to memory. -/
  bus : bus ≤ 2
  /-- The shares. -/
  shares : shares ≤ 1024
  /-- Where they begin. -/
  whole : (m.words 28).toNat % 64 = 0

/-- The controller can be served. -/
theorem accept_ends {wide queues ahead clears bus pins divider shares : UInt64} {W C P : Bool} {Q A B D S : Nat} (n22 : (m.words 22).toNat ≤ 4)
    (hw : decide (wide = 1) = W) (hq : queues.toNat = Q) (ha : ahead.toNat = A) (hc : decide (clears = 1) = C) (hb : bus.toNat = B)
    (hp : decide (pins = 1) = P) (hd : divider.toNat = D) (hs : shares.toNat = S) (f : Fine m Q B D S) :
    Leaves (clean (prepared m wide queues ahead clears bus pins divider shares)) ((.ok
        { memory := memoryOf m.words, wide := W, queues := Q, ahead := A, clears := C, bus := B, hasPins := P, pins := (m.words 19).toNat,
          chip := (m.words 20).toNat, divider := D, fixes := fixesOf m.words, receives := (m.words 23).toNat, sends := (m.words 24).toNat,
          buffer := (m.words 25).toNat, shares := S, limit := (m.words 27).toNat } : Except Refusal Config).map fun c => (c, OdoDrive.Gem.start c)) ∧
      (clean (prepared m wide queues ahead clears bus pins divider shares)).rounds ≤ m.rounds + 3072 := by
  obtain ⟨d1, d2, d3, d4⟩ := accept_does m wide queues ahead clears bus pins divider shares n22
  rw [hw, hq, ha, hc, hb, hp, hd, hs] at d2
  exact ⟨⟨d1, d2, d3.trans (congrArg _ d2), shaped_of d2 d3 f.start f.data f.queues f.pins f.chip f.divider (by simpa [fixesOf] using n22)
    ((sizes_iff m).mp f.sizes) f.bus f.shares f.whole⟩, Nat.le_of_eq d4⟩

/-- Both refuse, or both go on. -/
theorem refuses {b p : Prop} [Decidable b] [Decidable p] {y : M} {r : Refusal} {rest : Except Refusal Config} {k : UInt64} {top : Nat}
    (hc : b ↔ p) (hk : k.toNat = r.number) (ht : m.rounds ≤ top)
    (hy : ¬ p → Leaves y (rest.map fun c => (c, OdoDrive.Gem.start c)) ∧ y.rounds ≤ top) :
    Leaves (if b then because m k else y) ((if p then .error r else rest : Except Refusal Config).map fun c => (c, OdoDrive.Gem.start c)) ∧
      (if b then because m k else y).rounds ≤ top := by
  by_cases h : p
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]; exact ⟨because_leaves _ r hk, ht⟩
  · rw [ite_eq_right (mt hc.mp h), ite_eq_right h]; exact hy h

theorem not_iff {b : Bool} {p : Prop} (h : b = true ↔ p) : b = false ↔ ¬ p := by rw [← h]; simp

theorem judge_does (m : M) : Leaves (judge m) (judged m.words) ∧ (judge m).rounds ≤ m.rounds + 3072 := by
  have qt := queuesOf_toNat (m.words 64)
  have b1 : (m.words 66 / 256 % 16).toNat = bits (m.words 66).toNat 8 4 := by
    unfold bits; simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat]
  have b2 : (m.words 66 / 4096 % 16).toNat = bits (m.words 66).toNat 12 4 := by
    unfold bits; simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat]
  have l1 : bits (m.words 66).toNat 8 4 < 16 := Nat.mod_lt _ (by decide)
  have l2 : bits (m.words 66).toNat 12 4 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨f1, f1'⟩ := far4_toNat (b1 ▸ l1)
  obtain ⟨f2, f2'⟩ := far4_toNat (b2 ▸ l2)
  rw [b1] at f1 f1'
  rw [b2] at f2 f2'
  have ah : (if far4 (m.words 66 / 256 % 16) ≤ far4 (m.words 66 / 4096 % 16) then far4 (m.words 66 / 4096 % 16) else far4 (m.words 66 / 256 % 16)).toNat =
      max (OdoDrive.Gem.ahead (m.words 66).toNat true) (OdoDrive.Gem.ahead (m.words 66).toNat false) ∧
      max (OdoDrive.Gem.ahead (m.words 66).toNat true) (OdoDrive.Gem.ahead (m.words 66).toNat false) ≤ 2 ^ 15 := by
    have g1 : OdoDrive.Gem.ahead (m.words 66).toNat true = (far4 (m.words 66 / 256 % 16)).toNat := by rw [f1]; rfl
    have g2 : OdoDrive.Gem.ahead (m.words 66).toNat false = (far4 (m.words 66 / 4096 % 16)).toNat := by rw [f2]; rfl
    rw [g1, g2]
    split
    · next h => rw [UInt64.le_iff_toNat_le] at h; omega
    · next h => rw [UInt64.le_iff_toNat_le] at h; omega
  have w32 : (32 < m.words 12) ↔ 32 < (m.words 12).toNat := UInt64.lt_iff_toNat_lt
  unfold judge judged OdoDrive.Gem.judge
  have top : m.rounds ≤ m.rounds + 3072 := Nat.le_add_right _ _
  -- The queues.
  refine refuses (show queuesOf (m.words 64) = 0 ↔ OdoDrive.Gem.queuesOf (m.words 64).toNat = 0 by rw [eq_iff, qt]; rfl) rfl top fun _ => ?_
  -- The reach.
  refine refuses (show ((if 32 < m.words 12 then (1 : UInt64) else 0) = 1 ∧ set (m.words 64) 8388608 = false) ↔
      (decide (32 < (m.words 12).toNat) = true ∧ ¬ bit (m.words 64).toNat 23 = true) by
    refine and_congr ?_ (by rw [set_eq (v := m.words 64) (p := 8388608) 23 rfl]; simp)
    simp only [decide_eq_true_eq, ← w32]
    by_cases c : 32 < m.words 12
    · simp [c]
    · simp [c]) rfl top fun _ => ?_
  -- The sizes.
  refine refuses (not_iff (sizes_iff m)) rfl top fun h3 => ?_
  have h3 : sizes m = true := by simpa using mt (not_iff (sizes_iff m)).mp h3
  -- The board.
  refine refuses (not_iff (board_iff m)) rfl top fun h4 => ?_
  have ob := (board_iff m).mp (by simpa using mt (not_iff (board_iff m)).mp h4)
  have n22 : (m.words 22).toNat ≤ 4 := by have := ob.2.2.2.1; simpa [fixesOf] using this
  -- The memory.
  have en : (if 32 < m.words 12 then (16 : UInt64) else 8).toNat = if decide (32 < (m.words 12).toNat) = true then 16 else 8 := by
    simp only [decide_eq_true_eq, w32]; exact pick_toNat rfl rfl
  have en16 : (if 32 < m.words 12 then (16 : UInt64) else 8).toNat ≤ 16 := by split <;> decide
  have c5 := sound_iff m (if 32 < m.words 12 then (16 : UInt64) else 8)
  rw [en] at c5
  refine refuses (not_iff c5) rfl top fun h5 => ?_
  have h5 := c5.mp (by simpa using mt (not_iff c5).mp h5)
  -- The room.
  have c6 := roomy_iff m en16 (ah.1 ▸ ah.2) h3
  rw [en, ah.1] at c6
  refine refuses (not_iff c6) rfl top fun h6 => ?_
  have h6 := c6.mp (by simpa using mt (not_iff c6).mp h6)
  refine accept_ends n22 ?_ qt ah.1 ?_ ?_ ?_ (dividerOf_toNat _) ?_ ⟨h3, ?_, h5.2.1, ?_, ob.1, ob.2.1, ?_, ?_, Nat.min_le_left _ _, h6.2.2.2.1⟩
  · show decide ((if 32 < m.words 12 then (1 : UInt64) else 0) = 1) = decide (32 < (m.words 12).toNat)
    simp only [← w32]
    by_cases c : 32 < m.words 12
    · simp [c]
    · simp [c]
  · exact set_eq (v := m.words 65) (p := 8388608) 23 rfl
  · have wd : (m.words 65 / 33554432 % 8).toNat = bits (m.words 65).toNat 25 3 := by
      unfold bits; simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat]
    show (if m.words 65 / 33554432 % 8 = 4 then (2 : UInt64) else if m.words 65 / 33554432 % 8 = 2 then 1 else 0).toNat =
      if bits (m.words 65).toNat 25 3 = 4 then 2 else if bits (m.words 65).toNat 25 3 = 2 then 1 else 0
    to_nat [wd]; exact pick_toNat rfl (pick_toNat rfl rfl)
  · exact set_eq (v := m.words 65) (p := 512) 9 rfl
  · show (if 1024 ≤ m.words 29 / m.words 25 then 1024 else m.words 29 / m.words 25).toNat = min 1024 ((m.words 29).toNat / (m.words 25).toNat)
    to_nat [UInt64.toNat_div]
    rw [pick_toNat (p := 1024 ≤ (m.words 29).toNat / (m.words 25).toNat) (A := 1024) rfl (UInt64.toNat_div _ _)]
    split <;> omega
  · have g := h5.1
    have top := (Grant.roof_toNat (m.words 12) g.1).2
    have g2 : (m.words 8).toNat + (m.words 9).toNat ≤ _ := g.2.1
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) g2) top
  · unfold OdoDrive.Gem.queuesOf; dsimp only; repeat' split
    all_goals decide
  · unfold OdoDrive.Gem.dividerOf; repeat' split
    all_goals decide
  · repeat' split
    all_goals decide

/-- What the memory says after the judge. -/
def verdict (m : M) : Except Refusal (Config × State) :=
  if m.words 57 = 0 then .ok (configOf m.words, stateOf m.words)
  else .error ((OdoDrive.Gem.refusalOf (m.words 57).toNat).getD .room)

/-- The judge, as a core. Its input is the whole memory, with anything in it. -/
def judger : Core Unit (Nat → UInt64) (Except Refusal (Config × State)) where
  specification _ words := judged words
  running _ words := verdict (judge ⟨words, 0⟩)
  rounds _ words := (judge ⟨words, 0⟩).rounds
  budget _ := 3072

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

end OdoDrive.Core.Gem
