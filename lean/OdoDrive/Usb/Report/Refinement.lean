-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Refinement
import OdoDrive.Usb.Report.Impl
import OdoDrive.Usb.Report.Spec

/-!
# The core reads reports as the specification says
-/

namespace OdoDrive.Core.Usb

open OdoDrive.Usb (Act byteOf lowBits others keyChanges buttonChanges)

/-- Some words after acts were written into them. -/
def said (s : Nat → UInt64) (acts : List Act) : Nat → UInt64 := fun j =>
  if j = 32 then acts.length.toUInt64
  else if 1024 ≤ j then ((acts[j - 1024]?).map Act.word).getD (s j) else s j

theorem said_nil {s : Nat → UInt64} (h : s 32 = 0) : said s [] = s := by
  funext j; unfold said
  by_cases e : j = 32
  · rw [ite_eq_left e, e, h]; rfl
  · rw [ite_eq_right e]; simp

/-- One more act. -/
theorem said_more (s : Nat → UInt64) (acts : List Act) (a : Act) (j : Nat) :
    (if j = 32 then (acts.length + 1).toUInt64 else if j = 1024 + acts.length then a.word else said s acts j) =
      said s (acts ++ [a]) j := by
  unfold said
  by_cases e : j = 32
  · simp [e]
  · simp only [ite_eq_right e]
    by_cases f : j = 1024 + acts.length
    · subst f; simp
    · rw [ite_eq_right f]
      by_cases g : 1024 ≤ j
      · rw [ite_eq_left g, ite_eq_left g]
        congr 2
        by_cases l : j - 1024 < acts.length
        · rw [List.getElem?_append_left l]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
      · rw [ite_eq_right g, ite_eq_right g]

/-- What a loop has written when it is on its way: the acts, and not yet their number. -/
def Way (s : Nat → UInt64) (acts : List Act) (count : UInt64) (m : M) : Prop :=
  count.toNat = acts.length ∧ ∀ j, j ≠ 32 → m.words j = said s acts j

theorem Way.done {s : Nat → UInt64} {acts : List Act} {count : UInt64} {m : M} (h : Way s acts count m) :
    (m.set 32 count (by decide)).words = said s acts := by
  funext j
  show (if j = 32 then count else m.words j) = _
  split
  · next e => subst e; unfold said; rw [ite_eq_left rfl, ← h.1]; simp
  · next e => exact h.2 j e

theorem Way.more {s : Nat → UInt64} {acts : List Act} {count v : UInt64} {m : M} {a : Act} (h : Way s acts count m)
    (room : count.toNat < 32) (hv : v = a.word) (p : (1024 + count).toNat < (1056 : UInt64).toNat) :
    Way s (acts ++ [a]) (count + 1) (m.set (1024 + count) v p) := by
  have e1 : (count + 1).toNat = count.toNat + 1 := toNat_add_of_le (z := 1056) (by simp; omega)
  have e2 : (1024 + count).toNat = 1024 + count.toNat := toNat_add_of_le (z := 1056) (by simp; omega)
  refine ⟨by rw [e1, h.1]; simp, fun j hj => ?_⟩
  rw [← said_more, ite_eq_right hj]
  show (if j = _ then v else m.words j) = _
  rw [e2, h.1, hv, h.2 j hj]

theorem Way.start {s : Nat → UInt64} {acts : List Act} {m : M} (h : m.words = said s acts) (few : acts.length ≤ 32) :
    Way s acts (m.get 32 (by decide)) m := by
  refine ⟨?_, fun j _ => by rw [h]⟩
  show (m.words 32).toNat = _
  rw [h]; unfold said; rw [ite_eq_left rfl]; simp; omega

theorem lowBits_succ (a b n : Nat) :
    lowBits a b (n + 1) = lowBits a b n ++ if bit a n && !bit b n then [n] else [] := by
  unfold lowBits
  rw [List.range_succ, List.filter_append]; simp [List.filter_cons]

theorem lowBits_length (a b n : Nat) : (lowBits a b n).length ≤ n :=
  Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem bitsGone_does {m : M} {n a b code : UInt64} {s : Nat → UInt64} {acts : List Act} (act : Nat → Act)
    (h : m.words = said s acts) (few : acts.length ≤ 18) (hn : n.toNat ≤ 8)
    (codes : ∀ i < 8, code + i.toUInt64 = (act i).word) :
    (bitsGone m n a b code).words = said s (acts ++ (lowBits a.toNat b.toNat n.toNat).map act) ∧
      (bitsGone m n a b code).rounds = m.rounds + n.toNat := by
  have w := Way.start h (by omega)
  have c : m.get 32 (by decide) ≤ 18 ∧ n ≤ 8 := by
    rw [UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, w.1]; exact ⟨few, hn⟩
  unfold bitsGone
  dsimp only
  rw [dite_eq_left c]
  refine loop_rule (size := 1056) (known := Room)
    (inv := fun left a' b' count m' => left.toNat ≤ n.toNat ∧ a'.toNat = a.toNat / 2 ^ (n.toNat - left.toNat) ∧
      b'.toNat = b.toNat / 2 ^ (n.toNat - left.toNat) ∧
      Way s (acts ++ (lowBits a.toNat b.toNat (n.toNat - left.toNat)).map act) count m' ∧
      m'.rounds + left.toNat = m.rounds + n.toNat)
    (result := fun m' : M => m'.words = said s (acts ++ (lowBits a.toNat b.toNat n.toNat).map act) ∧
      m'.rounds = m.rounds + n.toNat)
    ?_ ?_ n a b _ m _ ?_
  · intro left a' b' count m' h0 known ⟨i1, i2, i3, i4, i5⟩
    have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have l1 := room_less h0
    have k1 : n.toNat - (left - 1).toNat = (n.toNat - left.toNat) + 1 := by omega
    have da : (a' / 2).toNat = a.toNat / 2 ^ (n.toNat - left.toNat + 1) := by
      rw [UInt64.toNat_div, i2, Nat.div_div_eq_div_mul]; rfl
    have db : (b' / 2).toNat = b.toNat / 2 ^ (n.toNat - left.toNat + 1) := by
      rw [UInt64.toNat_div, i3, Nat.div_div_eq_div_mul]; rfl
    have ba : a' % 2 = 1 ↔ bit a.toNat (n.toNat - left.toNat) = true := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, i2]; simp [bit, Nat.testBit_eq_decide_div_mod_eq]
    have bb : b' % 2 = 0 ↔ bit b.toNat (n.toNat - left.toNat) = false := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, i3]; simp [bit, Nat.testBit_eq_decide_div_mod_eq]
    have known : count.toNat + left.toNat ≤ 32 := known
    by_cases t : a' % 2 = 1 ∧ b' % 2 = 0
    · rw [ite_eq_left t]
      have e : (n - left).toNat = n.toNat - left.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr i1)
      refine ⟨by omega, by rw [k1]; exact da, by rw [k1]; exact db, ?_, ?_⟩
      · rw [k1, lowBits_succ, ba.mp t.1, bb.mp t.2]
        simp only [Bool.not_false, Bool.and_self, ite_true, List.map_append, List.map_cons, List.map_nil]
        rw [← List.append_assoc]
        refine Way.more (m := m'.tick) i4 (by omega) ?_ _
        rw [← codes _ (by omega), ← e]; simp
      · show m'.rounds + 1 + _ = _; omega
    · rw [ite_eq_right t]
      refine ⟨by omega, by rw [k1]; exact da, by rw [k1]; exact db, ?_, ?_⟩
      · rw [k1, lowBits_succ, ite_eq_right, List.append_nil]
        · exact i4
        · rw [ba, bb] at t; simpa using t
      · show m'.rounds + 1 + _ = _; omega
  · intro a' b' count m' _ ⟨_, _, _, i4, i5⟩
    exact ⟨i4.done, by simpa using i5⟩
  · refine ⟨Nat.le_refl _, by simp, by simp, ?_, rfl⟩
    simpa [lowBits] using w

theorem others_succ (a b : UInt64) (n : Nat) : others a b (n + 1) = others a b n ++
    if (a.toNat / 256 ^ n % 256).toUInt8 ≠ 0 && !((List.range 6).map fun i => (b.toNat / 256 ^ i % 256).toUInt8).contains
      (a.toNat / 256 ^ n % 256).toUInt8 then [(a.toNat / 256 ^ n % 256).toUInt8] else [] := by
  unfold others
  rw [List.range_succ (n := n), List.map_append, List.filter_append]
  generalize (List.range 6).map (fun i => (b.toNat / 256 ^ i % 256).toUInt8) = l
  simp [List.filter_cons]

theorem others_length (a b : UInt64) (n : Nat) : (others a b n).length ≤ n :=
  Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem small_byte {x y : Nat} (hx : x < 256) (hy : y < 256) : x.toUInt8 = y.toUInt8 ↔ x = y := by
  rw [← UInt8.toNat_inj]; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega

theorem among_iff {b k : UInt64} {x : Nat} (e : k.toNat = x) (hx : x < 256) :
    among b k = ((List.range 6).map fun i => (b.toNat / 256 ^ i % 256).toUInt8).contains x.toUInt8 := by
  have t : ∀ d : UInt64, ∀ n : Nat, d.toNat = b.toNat / 256 ^ n % 256 →
      decide (d = k) = (x.toUInt8 == (b.toNat / 256 ^ n % 256).toUInt8) := by
    intro d n hd
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, small_byte hx (Nat.mod_lt _ (by decide)), ← UInt64.toNat_inj, hd, e]
    exact eq_comm
  unfold among
  rw [t (b % 256) 0 (by simp), t (b / 256 % 256) 1 (by simp), t (b / 65536 % 256) 2 (by simp),
    t (b / 16777216 % 256) 3 (by simp), t (b / 4294967296 % 256) 4 (by simp), t (b / 1099511627776 % 256) 5 (by simp)]
  have bd : ∀ x y : UInt8, (x == y) = decide (x = y) := fun x y => by rw [Bool.eq_iff_iff]; simp
  simp [List.range_succ, bd]

theorem keysGone_does {m : M} {a b code : UInt64} {s : Nat → UInt64} {acts : List Act} (act : UInt8 → Act)
    (h : m.words = said s acts) (few : acts.length ≤ 26)
    (codes : ∀ k : UInt8, code + k.toUInt64 = (act k).word) :
    (keysGone m a b code).words = said s (acts ++ (others a b 6).map act) ∧
      (keysGone m a b code).rounds = m.rounds + 6 := by
  have w := Way.start h (by omega)
  have c : m.get 32 (by decide) ≤ 26 := by rw [UInt64.le_iff_toNat_le, w.1]; exact few
  unfold keysGone
  dsimp only
  rw [dite_eq_left c]
  refine loop_rule (size := 1056) (known := Room)
    (inv := fun left a' b' count m' => left.toNat ≤ 6 ∧ a'.toNat = a.toNat / 256 ^ (6 - left.toNat) ∧ b' = b ∧
      Way s (acts ++ (others a b (6 - left.toNat)).map act) count m' ∧ m'.rounds + left.toNat = m.rounds + 6)
    (result := fun m' : M => m'.words = said s (acts ++ (others a b 6).map act) ∧ m'.rounds = m.rounds + 6)
    ?_ ?_ 6 a b _ m _ ?_
  · intro left a' b' count m' h0 known ⟨i1, i2, i3, i4, i5⟩
    subst i3
    have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have l1 := room_less h0
    have k1 : 6 - (left - 1).toNat = (6 - left.toNat) + 1 := by omega
    have da : (a' / 256).toNat = a.toNat / 256 ^ (6 - left.toNat + 1) := by
      rw [UInt64.toNat_div, i2, Nat.div_div_eq_div_mul]; rfl
    have e : (a' % 256).toNat = a.toNat / 256 ^ (6 - left.toNat) % 256 := by rw [UInt64.toNat_mod, i2]; rfl
    have lt : a.toNat / 256 ^ (6 - left.toNat) % 256 < 256 := Nat.mod_lt _ (by decide)
    have known : count.toNat + left.toNat ≤ 32 := known
    have cond : (a' % 256 ≠ 0 ∧ among b' (a' % 256) = false) ↔
        ((a.toNat / 256 ^ (6 - left.toNat) % 256).toUInt8 ≠ 0 && !((List.range 6).map fun i => (b'.toNat / 256 ^ i % 256).toUInt8).contains
      (a.toNat / 256 ^ (6 - left.toNat) % 256).toUInt8) = true := by
      rw [among_iff e lt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff, ne_eq, ne_eq, ← UInt64.toNat_inj, e]
      have := small_byte lt (y := 0) (by decide)
      rw [show ((0 : UInt8)) = (0 : Nat).toUInt8 from rfl, this]; rfl
    by_cases t : a' % 256 ≠ 0 ∧ among b' (a' % 256) = false
    · rw [ite_eq_left t]
      refine ⟨by omega, by rw [k1]; exact da, rfl, ?_, ?_⟩
      · rw [k1, others_succ, ite_eq_left (cond.mp t), List.map_append, ← List.append_assoc]
        refine Way.more (m := m'.tick) i4 (by omega) ?_ _
        rw [← codes]
        congr 1
        rw [← UInt64.toNat_inj, e, UInt8.toNat_toUInt64]
        simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
      · show m'.rounds + 1 + _ = _; omega
    · rw [ite_eq_right t]
      refine ⟨by omega, by rw [k1]; exact da, rfl, ?_, ?_⟩
      · rw [k1, others_succ, ite_eq_right (fun x => t (cond.mpr x)), List.append_nil]; exact i4
      · show m'.rounds + 1 + _ = _; omega
  · intro a' b' count m' _ ⟨_, _, _, i4, i5⟩
    exact ⟨i4.done, by simpa using i5⟩
  · refine ⟨Nat.le_refl _, by simp, rfl, ?_, rfl⟩
    simpa [others] using w

/-- The acts of a keyboard are written after those that are there. -/
theorem keyActs_does {m : M} {held now : UInt64} {s : Nat → UInt64} (h : m.words = said s []) :
    (keyActs m held now).words = said s (keyChanges held now) ∧ (keyActs m held now).rounds = m.rounds + 28 := by
  unfold keyActs
  dsimp only
  have b := fun a b => lowBits_length a b 8
  have o := fun a b => others_length a b 6
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have c1 : ∀ i < 8, (480 : UInt64) + i.toUInt64 = (Act.up (224 + i.toUInt8)).word := by decide
  have c2 : ∀ i < 8, (736 : UInt64) + i.toUInt64 = (Act.down (224 + i.toUInt8)).word := by decide
  obtain ⟨h1, r1⟩ := bitsGone_does (n := 8) (a := held % 256) (b := now % 256) (code := 480) (fun i => .up (224 + i.toUInt8)) h
    (by simp) (by decide) c1
  obtain ⟨h2, r2⟩ := keysGone_does (a := held / 65536) (b := now / 65536) (code := 256) .up h1
    (by have := b (held % 256).toNat (now % 256).toNat; rw [e8]; simp only [List.length_append, List.length_map, List.length_nil]; omega) (fun _ => rfl)
  obtain ⟨h3, r3⟩ := bitsGone_does (n := 8) (a := now % 256) (b := held % 256) (code := 736) (fun i => .down (224 + i.toUInt8)) h2
    (by have := b (held % 256).toNat (now % 256).toNat; have := o (held / 65536) (now / 65536); rw [e8]; simp only [List.length_append, List.length_map, List.length_nil]; omega)
    (by decide) c2
  obtain ⟨h4, r4⟩ := keysGone_does (a := now / 65536) (b := held / 65536) (code := 512) .down h3
    (by
      have := b (held % 256).toNat (now % 256).toNat; have := o (held / 65536) (now / 65536)
      have := b (now % 256).toNat (held % 256).toNat; rw [e8]; simp only [List.length_append, List.length_map, List.length_nil]; omega) (fun _ => rfl)
  refine ⟨h4.trans ?_, by rw [r4, r3, r2, r1, e8]⟩
  rw [e8]; simp only [List.nil_append, List.append_assoc]; rfl

/-- So are those of a mouse. -/
theorem buttonActs_does {m : M} {held now : UInt64} {s : Nat → UInt64} (h : m.words = said s []) :
    (buttonActs m held now).words = said s (buttonChanges held now) ∧ (buttonActs m held now).rounds = m.rounds + 6 := by
  unfold buttonActs
  have b := fun a b => lowBits_length a b 3
  have e3 : (3 : UInt64).toNat = 3 := rfl
  have c1 : ∀ i < 8, (257 : UInt64) + i.toUInt64 = (Act.up (1 + i.toUInt8)).word := by decide
  have c2 : ∀ i < 8, (513 : UInt64) + i.toUInt64 = (Act.down (1 + i.toUInt8)).word := by decide
  obtain ⟨h1, r1⟩ := bitsGone_does (n := 3) (a := held) (b := now) (code := 257) (fun i => .up (1 + i.toUInt8)) h
    (by simp) (by decide) c1
  obtain ⟨h2, r2⟩ := bitsGone_does (n := 3) (a := now) (b := held) (code := 513) (fun i => .down (1 + i.toUInt8)) h1
    (by have := b held.toNat now.toNat; rw [e3]; simp only [List.length_append, List.length_map, List.length_nil]; omega) (by decide) c2
  refine ⟨h2.trans ?_, by rw [r2, r1, e3]⟩
  rw [e3]; rfl

theorem move_word (r : UInt64) :
    65536 + r / 256 % 65536 = (Act.move (OdoDrive.Usb.byteOf r 1).toInt8.toInt (OdoDrive.Usb.byteOf r 2).toInt8.toInt).word := by
  show _ = 65536 + (Int8.ofInt _).toUInt8.toUInt64 + 256 * (Int8.ofInt _).toUInt8.toUInt64
  rw [Int8.ofInt_toInt, Int8.ofInt_toInt, UInt8.toUInt8_toInt8, UInt8.toUInt8_toInt8, ← UInt64.toNat_inj]
  unfold OdoDrive.Usb.byteOf
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat, UInt8.toNat_toUInt64,
    Nat.toUInt8, UInt8.toNat_ofNat', Nat.reduceMul, Nat.reducePow]
  have := r.toNat_lt
  omega

/-- And its move comes last. -/
theorem moveAct_does {m : M} {r : UInt64} {s : Nat → UInt64} {acts : List Act} (h : m.words = said s acts) (few : acts.length < 32) :
    (moveAct m r).words = said s (acts ++ OdoDrive.Usb.moveWord r) ∧ (moveAct m r).rounds = m.rounds := by
  have w := Way.start h (by omega)
  unfold moveAct OdoDrive.Usb.moveWord
  dsimp only
  split
  · exact ⟨by rw [List.append_nil]; exact h, rfl⟩
  · have c : m.get 32 (by decide) < 32 := by rw [UInt64.lt_iff_toNat_lt, w.1]; exact few
    rw [dite_eq_left c]
    refine ⟨(w.more (by rw [w.1]; exact few) ?_ _).done, rfl⟩
    exact move_word r

/-- What the core keeps of a keyboard's report is what the specification says. -/
theorem pressed_eq (r : UInt64) : pressed r = OdoDrive.Usb.pressed r := by
  have b : ∀ (d : UInt64) (i : Nat), d.toNat = r.toNat / 2 ^ (8 * i) % 256 → d = (byteOf r i).toUInt64 := by
    intro d i h
    rw [← UInt64.toNat_inj, h, UInt8.toNat_toUInt64]; unfold byteOf
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have rl := r.toNat_lt
  have o : ∀ k : UInt8, own k.toUInt64 = decide (4 ≤ k ∧ (k < 224 ∨ 231 < k)) := by decide
  have ne : ∀ x y : UInt8, (x.toUInt64 != y.toUInt64) = decide (y ≠ x) := by
    intro x y
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff, ne_eq, ne_eq, ← UInt64.toNat_inj, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64,
      UInt8.toNat_inj]
    exact not_congr eq_comm
  have p : ∀ (i : Nat) (c : Bool), (c = true ↔ (4 ≤ byteOf r (i + 2) ∧ (byteOf r (i + 2) < 224 ∨ 231 < byteOf r (i + 2))) ∧
      ∀ j < i, byteOf r (j + 2) ≠ byteOf r (i + 2)) →
      (if c then (byteOf r (i + 2)).toUInt64 else 0) = (OdoDrive.Usb.kept r i).toUInt64 := by
    intro i c h
    unfold OdoDrive.Usb.kept
    dsimp only
    by_cases x : c = true
    · rw [ite_eq_left x, ite_eq_left (h.mp x)]
    · rw [ite_eq_right x, ite_eq_right (fun y => x (h.mpr y))]; rfl
  unfold pressed
  dsimp only
  rw [b (r / 65536 % 256) 2 (by simp), b (r / 16777216 % 256) 3 (by simp), b (r / 4294967296 % 256) 4 (by simp),
    b (r / 1099511627776 % 256) 5 (by simp), b (r / 281474976710656 % 256) 6 (by simp),
    b (r / 72057594037927936) 7 (by simp only [UInt64.toNat_div, UInt64.reduceToNat]; omega)]
  simp only [o, ne]
  rw [p 0 _ (by simp), p 1 _ (by simp [Nat.lt_succ_iff]), p 2 _ ?_, p 3 _ ?_, p 4 _ ?_, p 5 _ ?_]
  · have K : ∀ i, (OdoDrive.Usb.kept r i).toNat < 256 := fun i => (OdoDrive.Usb.kept r i).toNat_lt
    have k0 := K 0
    have k1 := K 1
    have k2 := K 2
    have k3 := K 3
    have k4 := K 4
    have k5 := K 5
    rw [← UInt64.toNat_inj]
    unfold OdoDrive.Usb.pressed
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat, UInt8.toNat_toUInt64, Nat.toUInt64,
      UInt64.toNat_ofNat', Nat.reducePow]
    omega
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.forall_lt_succ_right]
    constructor <;> intro h <;> simp_all

/-- The core sees when a keyboard cannot tell. -/
theorem unsure_iff (r : UInt64) : unsure r = true ↔ OdoDrive.Usb.Unsure r := by
  have b : ∀ (d : UInt64) (i : Nat), d.toNat = r.toNat / 2 ^ (8 * i) % 256 → d = (byteOf r i).toUInt64 := by
    intro d i h
    rw [← UInt64.toNat_inj, h, UInt8.toNat_toUInt64]; unfold byteOf
    simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega
  have rl := r.toNat_lt
  have o : ∀ k : UInt8, lost k.toUInt64 = decide (1 ≤ k ∧ k ≤ 3) := by decide
  unfold unsure OdoDrive.Usb.Unsure
  rw [b (r / 65536 % 256) 2 (by simp), b (r / 16777216 % 256) 3 (by simp), b (r / 4294967296 % 256) 4 (by simp),
    b (r / 1099511627776 % 256) 5 (by simp), b (r / 281474976710656 % 256) 6 (by simp),
    b (r / 72057594037927936) 7 (by simp only [UInt64.toNat_div, UInt64.reduceToNat]; omega)]
  simp only [o, Nat.exists_lt_succ_right, Bool.or_eq_true, decide_eq_true_eq]
  constructor <;> intro h <;> simp_all [or_assoc]

end OdoDrive.Core.Usb
