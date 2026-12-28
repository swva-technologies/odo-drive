-- SPDX-License-Identifier: MIT
import OdoDrive.Pl011.Driver.Refinement
import OdoDrive.Pl011.Judge.Impl
import OdoDrive.Pl011.Judge.Spec

/-!
# The judge of a serial port: the core does what the specification says

No number can get too large, because the clock has 32 bits and the divisor is checked before it is used.
-/

namespace OdoDrive.Core.Pl011

open OdoDrive.Core.Plain
open OdoDrive.Pl011 (Config State Refusal configOf stateOf judged verdictOf wishesOf describedOf IsPl011 depthOf divisorOf settleOf refillOf)

theorem identity_toNat (w : Nat → UInt64) :
    (if w 82 = 1 then w 83 else w 84 % 256 + 256 * (w 85 % 256) + 65536 * (w 86 % 256) + 16777216 * (w 87 % 256)).toNat =
      (wishesOf w).identified (describedOf w) := by
  unfold OdoDrive.Pl011.Wishes.identified wishesOf
  by_cases c : w 82 = 1
  · simp only [ite_eq_left c, Option.getD_some]
  · simp only [ite_eq_right c, Option.getD_none]
    show _ = OdoDrive.Pl011.identityOf (describedOf w OdoDrive.Pl011.identity) (describedOf w (OdoDrive.Pl011.identity + 4)) (describedOf w (OdoDrive.Pl011.identity + 8))
      (describedOf w (OdoDrive.Pl011.identity + 12))
    unfold OdoDrive.Pl011.identityOf bits
    simp only [describedOf, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]
    simp only [OdoDrive.Pl011.identity, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false]
    omega

/-- The memory after the judge says this. -/
def Says (m : M) (a : Except Refusal (Config × State)) : Prop := verdictOf m.words = a

theorem begin_says (m : M) {a b c d e : UInt64} {A B C D E : Nat} (ha : a.toNat = A) (hb : b.toNat = B) (hc : c.toNat = C) (hd : d.toNat = D) (he : e.toNat = E) :
    Says (begin_ m a b c d e) (.ok (⟨A, B / 64, B % 64, C, D, E⟩, OdoDrive.Pl011.start ⟨A, B / 64, B % 64, C, D, E⟩)) := by
  subst ha hb hc hd he
  rfl

theorem divisor_toNat {c s : UInt64} (hc : c.toNat < 2 ^ 32) : ((8 * c / s + 1) / 2).toNat = divisorOf c.toNat s.toNat := by
  unfold divisorOf
  have q := Nat.div_le_self (8 * c.toNat) s.toNat
  have e : (8 * c / s).toNat = 8 * c.toNat / s.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  generalize 8 * c.toNat / s.toNat = x at q e ⊢
  rw [UInt64.toNat_div, sum_toNat e (show (1 : UInt64).toNat = 1 from rfl) (by omega)]; rfl

theorem settle_toNat (c old : UInt64) : (192000000 * (old % 65536 + 1) / c + 1).toNat = settleOf c.toNat (bits old.toNat 0 16) ∧
    settleOf c.toNat (bits old.toNat 0 16) ≤ 192000000 * 65536 + 1 := by
  unfold settleOf
  have o : (old % 65536).toNat = bits old.toNat 0 16 := by unfold bits; rw [UInt64.toNat_mod, Nat.pow_zero, Nat.div_one]; rfl
  have o16 : bits old.toNat 0 16 < 65536 := by unfold bits; exact Nat.mod_lt _ (by decide)
  generalize bits old.toNat 0 16 = b at o o16 ⊢
  have q := Nat.div_le_self (192000000 * (b + 1)) c.toNat
  have e : (192000000 * (old % 65536 + 1) / c).toNat = 192000000 * (b + 1) / c.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_mul, sum_toNat o (show (1 : UInt64).toNat = 1 from rfl) (by omega)]
    simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  generalize 192000000 * (b + 1) / c.toNat = x at q e ⊢
  exact ⟨sum_toNat e (show (1 : UInt64).toNat = 1 from rfl) (by omega), by omega⟩

theorem drain_toNat {d s : UInt64} {D S : Nat} (hd : d.toNat = D) (hs : s.toNat = S) (h1 : D ≤ 32) (h2 : S ≤ 192000000 * 65536 + 1) :
    ((d + 1) * s).toNat = (D + 1) * S := by
  have b : (D + 1) * S ≤ 33 * (192000000 * 65536 + 1) := Nat.mul_le_mul (by omega) h2
  rw [UInt64.toNat_mul, sum_toNat hd (show (1 : UInt64).toNat = 1 from rfl) (by omega), hs]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt b (by decide))

theorem refill_toNat {d v c : UInt64} {D V : Nat} (hd : d.toNat = D) (hv : v.toNat = V) (h1 : D ≤ 32) (h2 : V ≤ 64 * 65535) :
    ((d + 1) * 2500000 * v / c + 1).toNat = refillOf c.toNat V (D + 1) := by
  unfold refillOf
  have b : (D + 1) * 2500000 * V ≤ 33 * 2500000 * (64 * 65535) := Nat.mul_le_mul (by omega) h2
  have q := Nat.div_le_self ((D + 1) * 2500000 * V) c.toNat
  have e : ((d + 1) * 2500000 * v / c).toNat = (D + 1) * 2500000 * V / c.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_mul, UInt64.toNat_mul, sum_toNat hd (show (1 : UInt64).toNat = 1 from rfl) (by omega), hv]
    simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (a := (D + 1) * 2500000) (by omega), Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt b (by decide))]
  have t := Nat.le_trans q b
  generalize (D + 1) * 2500000 * V / c.toNat = x at t e ⊢
  exact sum_toNat e (show (1 : UInt64).toNat = 1 from rfl) (by omega)

theorem judge_says (m : M) : Says (judge m) (judged m.words) := by
  have id := identity_toNat m.words
  unfold judge judged OdoDrive.Pl011.judge
  dsimp only
  generalize e : (if m.get 82 (by decide) = 1 then m.get 83 (by decide) else m.get 84 (by decide) % 256 + 256 * (m.get 85 (by decide) % 256) +
    65536 * (m.get 86 (by decide) % 256) + 16777216 * (m.get 87 (by decide) % 256)) = i
  have id : i.toNat = (wishesOf m.words).identified (describedOf m.words) := by rw [← e]; exact id
  rw [← id]
  have c1 : i % 1048576 ≠ 0x41011 ↔ ¬ IsPl011 i.toNat := by
    unfold IsPl011 bits; rw [ne_eq, eq_iff, UInt64.toNat_mod]; simp only [UInt64.reduceToNat, Nat.pow_zero, Nat.div_one]
  by_cases p1 : ¬ IsPl011 i.toNat
  · rw [ite_eq_left (c1.mpr p1), ite_eq_left p1]; rfl
  rw [ite_eq_right (mt c1.mp p1), ite_eq_right p1]
  have k1 : (wishesOf m.words).clock = (m.words 80).toNat := rfl
  have k2 : (wishesOf m.words).speed = (m.words 81).toNat := rfl
  have k3 : describedOf m.words OdoDrive.Pl011.whole = (m.words 88).toNat := rfl
  rw [k1, k2, k3]
  have c2 : (decide (m.words 80 = 0) || (decide (4294967296 ≤ m.words 80) || decide (m.words 81 = 0))) = true ↔
      (m.words 80).toNat = 0 ∨ 2 ^ 32 ≤ (m.words 80).toNat ∨ (m.words 81).toNat = 0 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    to_nat []
  show Says (if (decide (m.words 80 = 0) || (decide (4294967296 ≤ m.words 80) || decide (m.words 81 = 0))) = true then _ else _) _
  by_cases p2 : (m.words 80).toNat = 0 ∨ 2 ^ 32 ≤ (m.words 80).toNat ∨ (m.words 81).toNat = 0
  · rw [ite_eq_left (c2.mpr p2), ite_eq_left (by omega)]; rfl
  rw [ite_eq_right (mt c2.mp p2)]
  have dv := divisor_toNat (c := m.words 80) (s := m.words 81) (by omega)
  have c3 : (decide ((8 * m.words 80 / m.words 81 + 1) / 2 < 64) || decide (4194240 < (8 * m.words 80 / m.words 81 + 1) / 2)) = true ↔
      divisorOf (m.words 80).toNat (m.words 81).toNat < 64 ∨ 64 * 65535 < divisorOf (m.words 80).toNat (m.words 81).toNat := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    to_nat [dv]
  show Says (if (decide ((8 * m.words 80 / m.words 81 + 1) / 2 < 64) || decide (4194240 < (8 * m.words 80 / m.words 81 + 1) / 2)) = true then _ else _) _
  by_cases p3 : divisorOf (m.words 80).toNat (m.words 81).toNat < 64 ∨ 64 * 65535 < divisorOf (m.words 80).toNat (m.words 81).toNat
  · rw [ite_eq_left (c3.mpr p3), ite_eq_left (by omega)]; rfl
  have p4 : ¬ ((m.words 80).toNat = 0 ∨ 2 ^ 32 ≤ (m.words 80).toNat ∨ (m.words 81).toNat = 0 ∨ divisorOf (m.words 80).toNat (m.words 81).toNat < 64 ∨
      64 * 65535 < divisorOf (m.words 80).toNat (m.words 81).toNat) := by omega
  rw [ite_eq_right (mt c3.mp p3), ite_eq_right p4]
  have dp : (if 3 ≤ i / 1048576 % 16 then (32 : UInt64) else 16).toNat = depthOf i.toNat := by
    unfold depthOf bits
    to_nat [UInt64.toNat_mod, UInt64.toNat_div]
    exact pick_toNat rfl rfl
  have d32 : depthOf i.toNat ≤ 32 := by unfold depthOf; split <;> decide
  obtain ⟨st, sb⟩ := settle_toNat (m.words 80) (m.words 88)
  exact begin_says m dp dv (drain_toNat dp st d32 sb) st (refill_toNat dp dv d32 (by omega))

theorem judge_rounds (m : M) : (judge m).rounds = m.rounds := by
  unfold judge
  dsimp only
  repeat' split
  all_goals rfl

/-- The judge, as a core. Its input is the whole memory, with anything in it. -/
noncomputable def judger : Core Unit (Nat → UInt64) (Except Refusal (Config × State)) where
  specification _ words := judged words
  running _ words := verdictOf (judge ⟨words, 0⟩).words
  rounds _ words := (judge ⟨words, 0⟩).rounds
  budget _ := 0

/-- **The judge keeps the promises of a core:** on any content of the memory. -/
theorem judger_keeps : judger.Promise where
  equal _ words := judge_says ⟨words, 0⟩
  bounded _ words := Nat.le_of_eq (judge_rounds ⟨words, 0⟩)

/-- What the judge accepts is a driver's memory, so the core answers the first call. -/
theorem judged_fits {w : Nat → UInt64} {c : Config} {s : State} (h : judged w = .ok (c, s)) {now : Nat} (hn : now < 2 ^ 63) {offer : OdoDrive.Pl011.Offer} :
    OdoDrive.Pl011.Fits c s (.call now offer) := by
  unfold judged OdoDrive.Pl011.judge at h
  dsimp only at h
  by_cases p1 : ¬ IsPl011 ((wishesOf w).identified (describedOf w))
  · rw [ite_eq_left p1] at h; cases h
  rw [ite_eq_right p1] at h
  split at h
  · cases h
  next p2 =>
  cases h
  generalize divisorOf _ _ = d at p2 ⊢
  have d32 : depthOf ((wishesOf w).identified (describedOf w)) ≤ 32 := by unfold depthOf; split <;> decide
  generalize depthOf _ = D at d32 ⊢
  have o16 : bits (describedOf w OdoDrive.Pl011.whole) 0 16 < 65536 := by unfold bits; exact Nat.mod_lt _ (by decide)
  generalize bits _ 0 16 = o at o16 ⊢
  have st : settleOf (wishesOf w).clock o ≤ 192000000 * 65536 + 1 := by
    unfold settleOf
    have := Nat.div_le_self (192000000 * (o + 1)) (wishesOf w).clock
    omega
  have b : (D + 1) * settleOf (wishesOf w).clock o ≤ 33 * (192000000 * 65536 + 1) := Nat.mul_le_mul (by omega) st
  have r : refillOf (wishesOf w).clock d (D + 1) ≤ 33 * 2500000 * (64 * 65535) + 1 := by
    unfold refillOf
    have b : (D + 1) * 2500000 * d ≤ 33 * 2500000 * (64 * 65535) := Nat.mul_le_mul (by omega) (by omega)
    have := Nat.div_le_self ((D + 1) * 2500000 * d) (wishesOf w).clock
    omega
  refine ⟨d32, by show d / 64 < _; omega, by show d % 64 < _; omega, ?_, ?_, ?_, by show 0 < _; decide, by show 0 ≤ _; decide, hn⟩
  · show (D + 1) * _ < _; omega
  · show settleOf _ _ < _; omega
  · show refillOf _ _ _ < _; omega

end OdoDrive.Core.Pl011
