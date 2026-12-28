-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Disk.Theorems.Bytes

/-!
# The disk understands each command as the one that was meant
-/

namespace OdoDrive.Usb.Disk

open Storage

variable {s : Words}

/-- The words by their numbers. -/
theorem gets (s : Words) : get s At.now = s 0 ∧ get s At.id = s 1 ∧ get s At.slot = s 2 ∧ get s At.stage = s 3 ∧ get s At.command = s 4 ∧ get s At.part = s 5 ∧ get s At.rest = s 6 ∧ get s At.due = s 7 ∧ get s At.tag = s 8 ∧ get s At.cause = s 9 ∧ get s At.want = s 10 ∧ get s At.moved = s 11 ∧ get s At.size = s 12 ∧ get s At.blocks = s 13 ∧ get s At.ready = s 14 ∧ get s At.job = s 15 ∧ get s At.first = s 16 ∧ get s At.count = s 17 ∧ get s At.held = s 20 ∧ get s At.limit = s 22 ∧ get s At.data = s 23 ∧ get s At.news = s 24 ∧ get s At.detail = s 25 ∧ get s At.again = s 26 ∧ get s At.verdict = s 27 ∧ get s At.taken = s 28 ∧ get s At.wake = s 29 ∧ get s At.some = s 30 ∧ get s At.wrapped = s 31 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the command asks for whose number is in the word 4. -/
def taskAt (s : Words) : Task :=
  if s 4 = 1 then .identify 36 else if s 4 = 2 then .test else if s 4 = 3 then .sense 18 else if s 4 = 4 then .size
  else if s 4 = 5 then .wideSize 32
  else if s 15 = 3 then .flush else if s 15 = 2 then .write (s 16).toNat (s 17).toNat else .read (s 16).toNat (s 17).toNat

/-- The command at work. -/
def atWork (s : Words) : Command := ⟨(s 8).toNat, (s 10).toNat, !decide (Out s (s 4)), taskAt s⟩

/-- What a command needs so that it can be sent. -/
def Ready (s : Words) : Prop :=
  (s 4 = 1 ∨ s 4 = 2 ∨ s 4 = 3 ∨ s 4 = 4 ∨ s 4 = 5 ∨ s 4 = 6 ∧ (s 15 = 3 ∨ (s 15 = 1 ∨ s 15 = 2) ∧ (s 17).toNat < 65536)) ∧ (wanted s (s 4)).toNat < 4294967296

theorem word_a (t : UInt64) : (0x43425355 + 4294967296 * (t % 4294967296) : UInt64).toNat = 0x43425355 + 4294967296 * (t.toNat % 4294967296) := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]; omega

theorem word_b {w o : UInt64} (b : Bool) (hw : w.toNat < 4294967296) (ho : o.toNat / 256 ≤ 16) :
    (w + (if b then 0 else 549755813888) + 281474976710656 * (o / 256) + 72057594037927936 * (o % 256) : UInt64).toNat =
      w.toNat + (if !b then 549755813888 else 0) + 281474976710656 * (o.toNat / 256) + 72057594037927936 * (o.toNat % 256) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat] <;> omega

/-- The words of a command as numbers. -/
theorem start_words (s : Words) (hw : (wanted s (s 4)).toNat < 4294967296) (ho : (opening s (s 4)).toNat / 256 ≤ 16) :
    (start s 32).toNat = 0x43425355 + 4294967296 * (start s 8).toNat ∧ (start s 8).toNat < 4294967296 ∧
      (start s 33).toNat = (start s 10).toNat + (if !decide (Out s (s 4)) then 549755813888 else 0) + 281474976710656 * ((opening s (s 4)).toNat / 256) +
        72057594037927936 * ((opening s (s 4)).toNat % 256) ∧ (start s 10).toNat < 4294967296 := by
  refine ⟨?_, ?_, ?_, hw⟩
  · refine (word_a (s 8 + 1)).trans ?_
    show _ = 0x43425355 + 4294967296 * ((s 8 + 1) % 4294967296 : UInt64).toNat
    rw [UInt64.toNat_mod]; rfl
  · show ((s 8 + 1) % 4294967296 : UInt64).toNat < _
    rw [UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
  · refine Eq.trans ?_ (word_b (decide (Out s (s 4))) hw ho)
    show (wanted s (s 4) + (if Out s (s 4) then 0 else 549755813888) + _ + _ : UInt64).toNat = _
    by_cases o : Out s (s 4) <;> simp only [gets, o]
    · simp only [↓reduceIte, decide_true]; rfl
    · simp only [↓reduceIte, decide_false]; rfl

/-- The command that goes out is the one that is remembered. -/
theorem start_reads (r : Ready s) : commandOf (bytesOf (start s)) = some (atWork (start s)) := by
  obtain ⟨h4, hw⟩ := r
  -- One kind of command, with what its bytes say.
  have one : ∀ n op : Nat, ∀ t, (opening s (s 4)).toNat = 256 * n + op → op < 256 →
      (n = 6 ∧ (start s 34).toNat < 1099511627776 ∧ (start s 35).toNat = 0 ∨ n = 10 ∧ (start s 35).toNat = 0 ∨ n = 16) → taskAt s = t →
      (∀ a b, b / 72057594037927936 % 256 = op → taskOf (((spread a b (start s 34).toNat (start s 35).toNat).drop 15).take n) = t) →
      commandOf (bytesOf (start s)) = some (atWork (start s)) := by
    intro n op t ho op_lt hn ht read
    obtain ⟨w1, w2, w3, w4⟩ := start_words s hw (by omega)
    rw [show (opening s (s 4)).toNat / 256 = n by omega, show (opening s (s 4)).toNat % 256 = op by omega] at w3
    rw [bytesOf_eq, command_read w1 w2 w3 w4 hn, read _ _ (by rw [w3]; split <;> omega), ← ht]
    rfl
  rcases h4 with h | h | h | h | h | ⟨h, j⟩
  · exact one 6 0x12 (.identify 36) (by rw [h]; rfl) (by decide) (.inl ⟨rfl, by show (middle s (s 4)).toNat < _; rw [h, show middle s 1 = 603979776 from rfl]; decide, by show (closing s (s 4)).toNat = 0; rw [h]; simp [closing]⟩)
      (by unfold taskAt; rw [h]; rfl) fun a b hb => plain_read hb (by
        show taskOf (((spread 0 _ (middle s (s 4)).toNat (closing s (s 4)).toNat).drop 15).take 6) = _
        rw [h, show closing s 1 = 0 by simp [closing], show middle s 1 = 603979776 from rfl]; decide)
  · exact one 6 0 .test (by rw [h]; rfl) (by decide) (.inl ⟨rfl, by show (middle s (s 4)).toNat < _; rw [h, show middle s 2 = 0 by simp [middle]]; decide, by show (closing s (s 4)).toNat = 0; rw [h]; simp [closing]⟩)
      (by unfold taskAt; rw [h]; rfl) fun a b hb => plain_read hb (by
        show taskOf (((spread 0 _ (middle s (s 4)).toNat (closing s (s 4)).toNat).drop 15).take 6) = _
        rw [h, show closing s 2 = 0 by simp [closing], show middle s 2 = 0 by simp [middle]]; decide)
  · exact one 6 3 (.sense 18) (by rw [h]; rfl) (by decide) (.inl ⟨rfl, by show (middle s (s 4)).toNat < _; rw [h, show middle s 3 = 301989888 from rfl]; decide, by show (closing s (s 4)).toNat = 0; rw [h]; simp [closing]⟩)
      (by unfold taskAt; rw [h]; rfl) fun a b hb => plain_read hb (by
        show taskOf (((spread 0 _ (middle s (s 4)).toNat (closing s (s 4)).toNat).drop 15).take 6) = _
        rw [h, show closing s 3 = 0 by simp [closing], show middle s 3 = 301989888 from rfl]; decide)
  · exact one 10 0x25 .size (by rw [h]; rfl) (by decide) (.inr (.inl ⟨rfl, by show (closing s (s 4)).toNat = 0; rw [h]; simp [closing]⟩))
      (by unfold taskAt; rw [h]; rfl) fun a b hb => plain_read hb (by
        show taskOf (((spread 0 _ (middle s (s 4)).toNat (closing s (s 4)).toNat).drop 15).take 10) = _
        rw [h, show closing s 4 = 0 by simp [closing], show middle s 4 = 0 by simp [middle]]; decide)
  · exact one 16 0x9e (.wideSize 32) (by rw [h]; rfl) (by decide) (.inr (.inr rfl))
      (by unfold taskAt; rw [h]; rfl) fun a b hb => plain_read hb (by
        show taskOf (((spread 0 _ (middle s (s 4)).toNat (closing s (s 4)).toNat).drop 15).take 16) = _
        rw [h, show middle s 5 = 16 from rfl, show closing s 5 = 137438953472 from rfl]; decide)
  rcases j with j | ⟨j, few⟩
  · exact one 10 0x35 .flush (by rw [h]; simp [opening, gets, j]) (by decide)
      (.inr (.inl ⟨rfl, by show (closing s (s 4)).toNat = 0; rw [h]; simp [closing, gets, j]⟩))
      (by unfold taskAt; rw [h, j]; rfl) fun a b hb => plain_read hb (by
        show taskOf (((spread 0 _ (middle s (s 4)).toNat (closing s (s 4)).toNat).drop 15).take 10) = _
        rw [h, show closing s 6 = 0 by simp [closing, gets, j], show middle s 6 = 0 by simp [middle, gets, j]]; decide)
  · have j3 : s 15 ≠ 3 := by rcases j with j | j <;> rw [j] <;> decide
    have big1 := (s 16).toNat_lt
    have big2 := (s 17).toNat_lt
    by_cases long : 4294967296 ≤ s 16
    · have ln := UInt64.le_iff_toNat_le.mp long
      have hc : (start s 34).toNat = 256 * back ((s 16).toNat / 4294967296) + 1099511627776 * (back ((s 16).toNat % 4294967296) % 16777216) := by
        show (middle s (s 4)).toNat = _
        have e : middle s (s 4) = 256 * turn (s 16 / 4294967296) + 1099511627776 * (turn (s 16) % 16777216) := by
          rw [h]; simp [middle, gets, j3, Long, long]
        have b1 := back_lt ((s 16).toNat / 4294967296)
        have b2 : back ((s 16).toNat % 4294967296) = back (s 16).toNat := back_low _
        rw [e, b2]
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat, turn_nat]
        omega
      have hd : (start s 35).toNat = (s 16).toNat % 256 + 256 * back (s 17).toNat := by
        show (closing s (s 4)).toNat = _
        have e : closing s (s 4) = s 16 % 256 + 256 * turn (s 17) := by rw [h]; simp [closing, gets, j3, Long, long]
        have b1 := back_lt (s 17).toNat
        rw [e]
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat, turn_nat]
        omega
      rcases j with j | j
      · exact one 16 0x88 _ (by rw [h]; simp [opening, gets, j, Long, long]) (by decide) (.inr (.inr rfl)) (by simp [taskAt, h, j])
          fun a b hb => (sixteen_read hb hc hd big1 (by omega) (.inl rfl)).trans rfl
      · exact one 16 0x8a _ (by rw [h]; simp [opening, gets, j, Long, long]) (by decide) (.inr (.inr rfl)) (by simp [taskAt, h, j])
          fun a b hb => (sixteen_read hb hc hd big1 (by omega) (.inr rfl)).trans rfl
    · have ln : (s 16).toNat < 4294967296 := Nat.lt_of_not_le fun x => long (UInt64.le_iff_toNat_le.mpr x)
      have hc : (start s 34).toNat = 256 * back (s 16).toNat + 281474976710656 * ((s 17).toNat / 256 % 256) + 72057594037927936 * ((s 17).toNat % 256) := by
        show (middle s (s 4)).toNat = _
        have e : middle s (s 4) = 256 * turn (s 16) + 281474976710656 * (s 17 / 256 % 256) + 72057594037927936 * (s 17 % 256) := by
          rw [h]; simp [middle, gets, j3, Long, long]
        have b1 := back_lt (s 16).toNat
        rw [e]
        simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat, turn_nat]
        omega
      have hd : (start s 35).toNat = 0 := by
        show (closing s (s 4)).toNat = _
        rw [h]; simp [closing, gets, j3, Long, long]
      rcases j with j | j
      · exact one 10 0x28 _ (by rw [h]; simp [opening, gets, j, Long, long]) (by decide) (.inr (.inl ⟨rfl, hd⟩)) (by simp [taskAt, h, j])
          fun a b hb => (ten_read hb hd hc ln few (.inl rfl)).trans rfl
      · exact one 10 0x2a _ (by rw [h]; simp [opening, gets, j, Long, long]) (by decide) (.inr (.inl ⟨rfl, hd⟩)) (by simp [taskAt, h, j])
          fun a b hb => (ten_read hb hd hc ln few (.inr rfl)).trans rfl

/-! ## What a disk sends -/

theorem packed_nat (f : Nat → UInt8) (i : Nat) : (packed f i).toNat = (f (8 * i + 0)).toNat + 256 * (f (8 * i + 1)).toNat + 65536 * (f (8 * i + 2)).toNat +
    16777216 * (f (8 * i + 3)).toNat + 4294967296 * (f (8 * i + 4)).toNat + 1099511627776 * (f (8 * i + 5)).toNat + 281474976710656 * (f (8 * i + 6)).toNat +
    72057594037927936 * (f (8 * i + 7)).toNat := by
  have h := fun k => (f (8 * i + k)).toNat_lt
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  unfold packed
  dsimp only
  rw [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- The answer of a disk, in the two words that hold it. -/
theorem reply_read (f : Nat → UInt8) : replyOf ((List.range 13).map f) =
    if packed f 0 % 4294967296 = 0x53425355 then
      some ⟨(packed f 0 / 4294967296).toNat, (packed f 1 % 4294967296).toNat, (packed f 1 / 4294967296 % 256).toNat⟩ else none := by
  have h := fun k => (f k).toNat_lt
  have e0 := packed_nat f 0
  have e1 := packed_nat f 1
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceAdd] at e0 e1
  have b0 := h 0; have b1 := h 1; have b2 := h 2; have b3 := h 3; have b4 := h 4; have b5 := h 5; have b6 := h 6; have b7 := h 7
  have b8 := h 8; have b9 := h 9; have b10 := h 10; have b11 := h 11; have b12 := h 12; have b13 := h 13; have b14 := h 14; have b15 := h 15
  have q0 : (packed f 0 % 4294967296).toNat = little ((List.range 4).map f) := by
    rw [UInt64.toNat_mod, e0]
    show _ = (f 0).toNat + 256 * ((f 1).toNat + 256 * ((f 2).toNat + 256 * ((f 3).toNat + 256 * 0)))
    simp only [UInt64.reduceToNat]; omega
  have q1 : (packed f 0 / 4294967296).toNat = little ((List.range' 4 4).map f) := by
    rw [UInt64.toNat_div, e0]
    show _ = (f 4).toNat + 256 * ((f 5).toNat + 256 * ((f 6).toNat + 256 * ((f 7).toNat + 256 * 0)))
    simp only [UInt64.reduceToNat]; omega
  have q2 : (packed f 1 % 4294967296).toNat = little ((List.range' 8 4).map f) := by
    rw [UInt64.toNat_mod, e1]
    show _ = (f 8).toNat + 256 * ((f 9).toNat + 256 * ((f 10).toNat + 256 * ((f 11).toNat + 256 * 0)))
    simp only [UInt64.reduceToNat]; omega
  have q3 : (packed f 1 / 4294967296 % 256).toNat = (f 12).toNat := by
    rw [UInt64.toNat_mod, UInt64.toNat_div, e1]; simp only [UInt64.reduceToNat]; omega
  rw [q1, q2, q3]
  unfold replyOf
  by_cases c : packed f 0 % 4294967296 = 0x53425355
  · rw [ite_eq_left c, ite_eq_left ⟨rfl, q0.symm.trans (by rw [c]; rfl)⟩]; rfl
  · rw [ite_eq_right c, ite_eq_right fun ⟨_, h⟩ => c (UInt64.toNat_inj.mp (q0.trans h))]

/-- Four bytes that a disk sent, the highest first. -/
theorem turned (f : Nat → UInt8) (i : Nat) : (turn (packed f i % 4294967296)).toNat = big ((List.range' (8 * i) 4).map f) ∧
    (turn (packed f i / 4294967296)).toNat = big ((List.range' (8 * i + 4) 4).map f) := by
  have h := fun k => (f (8 * i + k)).toNat_lt
  have b0 := h 0; have b1 := h 1; have b2 := h 2; have b3 := h 3; have b4 := h 4; have b5 := h 5; have b6 := h 6; have b7 := h 7
  rw [turn_nat, turn_nat, UInt64.toNat_mod, UInt64.toNat_div, packed_nat]
  simp only [UInt64.reduceToNat]
  show _ = 256 * (256 * (256 * (256 * 0 + (f (8 * i + 0)).toNat) + (f (8 * i + 1)).toNat) + (f (8 * i + 2)).toNat) + (f (8 * i + 3)).toNat ∧
    _ = 256 * (256 * (256 * (256 * 0 + (f (8 * i + 4)).toNat) + (f (8 * i + 5)).toNat) + (f (8 * i + 6)).toNat) + (f (8 * i + 7)).toNat
  generalize (f (8 * i + 0)).toNat = x0 at *
  generalize (f (8 * i + 1)).toNat = x1 at *
  generalize (f (8 * i + 2)).toNat = x2 at *
  generalize (f (8 * i + 3)).toNat = x3 at *
  generalize (f (8 * i + 4)).toNat = x4 at *
  generalize (f (8 * i + 5)).toNat = x5 at *
  generalize (f (8 * i + 6)).toNat = x6 at *
  generalize (f (8 * i + 7)).toNat = x7 at *
  have m1 : (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 + 4294967296 * x4 + 1099511627776 * x5 + 281474976710656 * x6 + 72057594037927936 * x7) % 4294967296 =
    x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 := by omega
  have m2 : (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 + 4294967296 * x4 + 1099511627776 * x5 + 281474976710656 * x6 + 72057594037927936 * x7) / 4294967296 =
    x4 + 256 * x5 + 65536 * x6 + 16777216 * x7 := by omega
  have b : ∀ a b c d, a < 256 → b < 256 → c < 256 → d < 256 → back (a + 256 * b + 65536 * c + 16777216 * d) = 256 * (256 * (256 * (256 * 0 + a) + b) + c) + d := by
    intro a b c d ha hb hc hd; rw [digits ha hb hc hd]; omega
  rw [m1, m2, b _ _ _ _ b0 b1 b2 b3, b _ _ _ _ b4 b5 b6 b7]
  exact ⟨rfl, rfl⟩

end OdoDrive.Usb.Disk
