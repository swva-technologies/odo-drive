-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Disk.Theorems.Ended

/-!
# The beginning of a transfer
-/

namespace OdoDrive.Usb.Disk

open Storage

variable {limit : UInt64} {s t : Words} {p q : Past} {what : Told}

/-- What the caller's blocks have together. -/
theorem Link.bytes (k : Link limit s q) (j : s 15 = 1 ∨ s 15 = 2) :
    (s 17 * s 12).toNat = (s 17).toNat * (s 12).toNat ∧ (s 17).toNat * (s 12).toNat ≤ 65536 ∧ (s 17).toNat < 65536 := by
  have f := k.few j
  have z := k.sizes (k.job (by rcases j with j | j <;> simp [j])).1
  have m : 512 ≤ (s 12).toNat := by rcases z with z | z | z | z <;> simp [z]
  have := Nat.mul_le_mul_left (s 17).toNat m
  refine ⟨?_, f.2, by omega⟩
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by omega)

/-- Everything that is needed for a command is there. -/
theorem Rest.ready (h : Rest limit s q) (c : s 4 ≠ 0) : Ready s := by
  have k := h.link
  have c1 := (k.command h.one).1.resolve_left c
  have busy := (k.command h.one).2.1
  constructor
  · rcases c1 with x | x | x | x | x | x
    · exact .inl x
    · exact .inr (.inl x)
    · exact .inr (.inr (.inl x))
    · exact .inr (.inr (.inr (.inl x)))
    · exact .inr (.inr (.inr (.inr (.inl x))))
    · refine .inr (.inr (.inr (.inr (.inr ⟨x, ?_⟩))))
      rcases (k.job (busy x)).2.2.2.2 with j | j | j
      · exact .inr ⟨.inl j, (k.bytes (.inl j)).2.2⟩
      · exact .inr ⟨.inr j, (k.bytes (.inr j)).2.2⟩
      · exact .inl j
  · rcases c1 with x | x | x | x | x | x
    iterate 5 · rw [x]; simp [wanted]
    rw [x]
    show (if s 15 = 3 then (0 : UInt64) else s 17 * s 12).toNat < _
    rcases (k.job (busy x)).2.2.2.2 with j | j | j
    · rw [j, ite_eq_right (by decide), (k.bytes (.inl j)).1]; have := (k.bytes (.inl j)).2.1; omega
    · rw [j, ite_eq_right (by decide), (k.bytes (.inr j)).1]; have := (k.bytes (.inr j)).2.1; omega
    · rw [j]; exact (by decide : (0 : UInt64).toNat < 4294967296)

/-- The command is allowed. -/
theorem Rest.allowed (h : Rest limit s q) (c : s 4 ≠ 0) : q.Allows (atWork (start s)) := by
  have k := h.link
  have c1 := (k.command h.one).1.resolve_left c
  have busy := (k.command h.one).2.1
  have e : atWork (start s) = ⟨(start s 8).toNat, (wanted s (s 4)).toNat, !decide (s 4 = 6 ∧ s 15 = 2), taskAt s⟩ := rfl
  rw [e]
  unfold Past.Allows
  rcases c1 with x | x | x | x | x | x
  iterate 5 · simp [taskAt, wanted, x]
  have g := k.errand
  have z := k.size
  rw [ite_eq_right (k.job (busy x)).1] at z
  rcases (k.job (busy x)).2.2.2.2 with j | j | j
  · have b := (k.bytes (.inl j)).1
    rw [show errandAt s = some (.read (s 16) (s 17)) by simp [errandAt, j]] at g
    rw [show taskAt s = .read (s 16).toNat (s 17).toNat by simp [taskAt, x, j]]
    refine ⟨⟨_, g, rfl⟩, ⟨_, _, z, ?_⟩, by simp [x, j]⟩
    rw [x]
    show (if s 15 = 3 then (0 : UInt64) else s 17 * s 12).toNat = _
    rw [j, ite_eq_right (by decide), b]
  · have b := (k.bytes (.inr j)).1
    rw [show errandAt s = some (.write (s 16) (s 17)) by simp [errandAt, j]] at g
    rw [show taskAt s = .write (s 16).toNat (s 17).toNat by simp [taskAt, x, j]]
    refine ⟨⟨_, g, rfl⟩, ⟨_, _, z, ?_⟩, by simp [x, j]⟩
    rw [x]
    show (if s 15 = 3 then (0 : UInt64) else s 17 * s 12).toNat = _
    rw [j, ite_eq_right (by decide), b]
  · rw [show errandAt s = some .flush by simp [errandAt, j]] at g
    simp [taskAt, wanted, x, j, gets, g]

/-- Never is the end of all numbers. -/
theorem later_nat (a b : UInt64) : (later a b).toNat = min (a.toNat + b.toNat) 18446744073709551615 := by
  have h1 := a.toNat_lt
  have h2 := b.toNat_lt
  have e : (never - b).toNat = 18446744073709551615 - b.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show b.toNat ≤ 18446744073709551615 by omega))]; rfl
  unfold later
  split
  · next h => have := UInt64.lt_iff_toNat_lt.mp h; rw [show never.toNat = 18446744073709551615 from rfl]; omega
  · next h =>
    have : ¬ (never - b).toNat < a.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    rw [UInt64.toNat_add]; omega

/-- Handing over changes neither the bytes nor the command. -/
theorem hand_keeps (s : Words) : bytesOf (hand s) = bytesOf s ∧ atWork (hand s) = atWork s := by
  refine ⟨?_, rfl⟩
  have e : ∀ j, j ≠ 20 → j ≠ 30 → j ≠ 31 → hand s j = s j := by intro j h1 h2 h3; unfold hand; simp [put, ats, h1, h2, h3]
  rw [bytesOf_eq, bytesOf_eq, e 32 (by decide) (by decide) (by decide), e 33 (by decide) (by decide) (by decide), e 34 (by decide) (by decide) (by decide),
    e 35 (by decide) (by decide) (by decide)]

/-- What is said when a command begins. -/
theorem start_says (cl : Clear s) : says (hand (start s)) = ⟨some ⟨(s 2).toNat, true, 31, some (bytesOf (start s))⟩, none, false, false⟩ := by
  have a30 : hand (start s) 30 = 1 := rfl
  have a31 : hand (start s) 31 = 1 := rfl
  have a65 : hand (start s) 65 = s 2 := rfl
  have a66 : hand (start s) 66 = 1 := rfl
  have a69 : hand (start s) 69 = 31 := rfl
  have a24 : hand (start s) 24 = 0 := cl.1
  have a27 : hand (start s) 27 = 0 := cl.2.1
  have a28 : hand (start s) 28 = 0 := cl.2.2.1
  have b := (hand_keeps (start s)).1
  rw [says_eq, b]
  unfold tidingOf
  simp only [gets]
  rw [a30, a31, a65, a66, a69, a24, a27, a28]
  simp

/-- The words when a command has begun. -/
theorem Rest.started (h : Rest limit s q) (c : s 4 ≠ 0) (same : ∀ j, j < 24 → j ≠ 5 → j ≠ 7 → j ≠ 8 → j ≠ 10 → j ≠ 11 → j ≠ 20 → t j = s j) (t5 : t 5 = 1)
    (t7 : t 7 = later (s 0) (s 22)) (t10 : t 10 = wanted s (s 4)) (t11 : t 11 = 0) (t20 : t 20 = 0) :
    Link limit t { q with opened := some true, command := some (atWork t), since := q.now, over := 0, moved := 0, bytes := fun _ => 0 } := by
  have k := h.link
  have g := fun j a b c d e f i => same j a b c d e f i
  have g0 := g 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g1 := g 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2 := g 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g3 := g 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g4 := g 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g9 := g 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g12 := g 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g13 := g 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g14 := g 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g15 := g 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g16 := g 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g17 := g 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g22 := g 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have p3 := g3.trans h.one
  refine ⟨g22.trans k.bound, by rw [g0]; exact k.now, by rw [g3]; exact k.stage, by rw [g3]; exact k.good, by rw [g3, g1]; exact k.disk, by rw [g3, g2]; exact k.slot,
    by simp [t5, t20], by unfold errandAt; rw [g15, g16, g17]; exact k.errand, by rw [g15, g17, g12]; exact k.few, by rw [g14, g12, g13]; exact k.size,
    by rw [g14, g12]; exact k.sizes, by rw [g15, g14, g3, g4, g9]; exact k.job, ?_, by simp [p3], by simp [p3], by simp [t5],
    fun _ _ => ⟨rfl, ?_, Nat.le_refl _, ?_, by simp [t11], .inl ⟨t5, rfl⟩, fun x => absurd t20 x⟩⟩
  · rw [g3, g4, g15, g9]
    intro x
    have := k.command x
    exact ⟨this.1, this.2.1, fun y => absurd y c, this.2.2.2⟩
  · show (t 7).toNat = min (q.now + limit.toNat) _
    rw [t7, later_nat, k.now, k.bound]
  · rw [t10, g4]
    unfold wanted
    simp only [gets]
    rw [g15, g17, g12]

theorem start_low {j : Nat} (h : j < 24) (n5 : j ≠ 5) (n7 : j ≠ 7) (n8 : j ≠ 8) (n10 : j ≠ 10) (n11 : j ≠ 11) (n20 : j ≠ 20) : hand (start s) j = s j := by
  unfold hand start
  dsimp only
  simp only [put, ats, n20, n5, show j ≠ 30 by omega, show j ≠ 31 by omega, ↓reduceIte]
  rw [order_low h n20]
  simp [put, ats, n7, n8, n10, n11, show j ≠ 32 by omega, show j ≠ 33 by omega, show j ≠ 34 by omega, show j ≠ 35 by omega]

theorem start_words_low : hand (start s) 7 = later (s 0) (s 22) ∧ hand (start s) 10 = wanted s (s 4) ∧ hand (start s) 11 = 0 ∧ hand (start s) 20 = 0 ∧
    hand (start s) 5 = 1 := by
  unfold hand start order
  simp only [gets]
  simp [put, ats]

/-- A command begins. -/
theorem Rest.begins (h : Rest limit s q) (c : s 4 ≠ 0) : Goes limit q what (hand (start s)) := by
  have k := h.link
  have w := start_says h.clear
  have good : q.good = true := k.good.mpr (.inl h.one)
  have disk : q.disk ≠ none := by rw [k.disk, h.one]; simp
  have reads := start_reads (h.ready c)
  have allowed := h.allowed c
  have l : Link limit (hand (start s)) { q with opened := some true, command := some (atWork (start s)), since := q.now, over := 0, moved := 0, bytes := fun _ => 0 } := by
    obtain ⟨a, b, d, e, f⟩ := start_words_low (s := s)
    have := h.started c (fun j h1 h2 h3 h4 h5 h6 h7 => start_low h1 h2 h3 h4 h5 h6 h7) f a b d e
    rwa [(hand_keeps (start s)).2] at this
  have len : (bytesOf (start s)).length = 31 := by simp [bytesOf]
  generalize atWork (start s) = cmd at *
  generalize bytesOf (start s) = bytes at *
  generalize hand (start s) = t at *
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun hx => ?_⟩
  · rw [w]
    simpa [Past.say, reads] using l
  · rw [w] at hx; cases hx
    refine ⟨⟨h.opened, good, disk, (k.slot h.one).symm⟩, fun b hb => ?_, fun hb => ?_⟩
    · cases hb
      exact ⟨k.idle h.one h.part, rfl, len.symm, _, reads, allowed⟩
    · cases hb
  · rw [w] at hx; cases hx
  · rw [w] at hx; cases hx

/-- A transfer that was made before is handed over. -/
theorem hand_goes (k : Link limit s q) (cl : Clear s) (one : s 3 = 1) (h5 : s 5 ≠ 0) (h20 : s 20 ≠ 0) : Goes limit q what (hand s) := by
  have wk := k.work one h5
  obtain ⟨n1, t1, t2, t3⟩ := wk.held h20
  have ho : q.opened = none := by simp [k.opened, h20]
  have out : decide (s 66 = 1) = decide (Outward s) := by
    refine decide_eq_decide.mpr ?_
    rw [t2]; split
    · next h => exact ⟨fun _ => h, fun _ => rfl⟩
    · next h => exact ⟨fun x => absurd x (by decide), fun x => absurd x h⟩
  have w : says (hand s) = ⟨some ⟨(s 2).toNat, decide (Outward s), (s 69).toNat, none⟩, none, false, false⟩ := by
    rw [says_eq]; unfold tidingOf; simp only [gets]
    rw [show hand s 27 = 0 from cl.2.1, show hand s 28 = 0 from cl.2.2.1, show hand s 24 = 0 from cl.1, show hand s 65 = s 65 from rfl, show hand s 66 = s 66 from rfl,
      show hand s 69 = s 69 from rfl, show hand s 30 = 1 from rfl, show hand s 31 = if s 5 = 1 then 1 else 0 from rfl, ite_eq_right n1, t1, out]
    rfl
  have good : q.good = true := k.good.mpr (.inl one)
  have disk : q.disk ≠ none := by rw [k.disk, one]; simp
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun hx => ?_⟩
  · rw [w, show q.say what ⟨some ⟨(s 2).toNat, decide (Outward s), (s 69).toNat, none⟩, none, false, false⟩ = { q with opened := some (decide (Outward s)) } by simp [Past.say]]
    refine ⟨k.bound, k.now, k.stage, k.good, k.disk, k.slot, ?_, k.errand, k.few, k.size, k.sizes, k.job, k.command, k.empty,
      fun x => absurd (one.symm.trans x) (by decide), fun _ x => absurd x h5, fun _ _ => ?_⟩
    · show some (decide (Outward s)) = if s 5 = 0 ∨ (0 : UInt64) ≠ 0 then none else some (decide (Outward s))
      simp [h5]
    · exact ⟨wk.command, wk.due, wk.since, wk.want, wk.moved, wk.part, fun x => absurd rfl x⟩
  · rw [w] at hx; cases hx
    refine ⟨⟨ho, good, disk, (k.slot one).symm⟩, fun b hb => (by cases hb), fun _ => ⟨_, wk.command, ?_⟩⟩
    have z : (atWork s).length = (s 10).toNat := rfl
    rcases wk.part with ⟨x, _⟩ | ⟨x, y, o⟩ | ⟨x, y⟩
    · exact absurd x n1
    · refine .inl ⟨o, fun h => y (UInt64.toNat_inj.mp h), ?_, ?_⟩
      · show (s 69).toNat = _; rw [t3, ite_eq_left x]; rfl
      · show decide (s 5 = 1 ∨ s 5 = 2 ∧ s 4 = 6 ∧ s 15 = 2) = !!decide (s 4 = 6 ∧ s 15 = 2)
        simp [x]
    · refine .inr ⟨?_, ?_, ?_⟩
      · rw [z]
        rcases y with y | y
        · rw [y.1]; exact y.2
        · rw [ite_eq_right (show ¬ (s 10).toNat = 0 from fun h => y.1 (UInt64.toNat_inj.mp h))]; exact y.2.1
      · show (s 69).toNat = _; rw [t3, ite_eq_right (by rw [x]; decide)]; rfl
      · show decide (s 5 = 1 ∨ s 5 = 2 ∧ s 4 = 6 ∧ s 15 = 2) = false
        simp [x]
  · rw [w] at hx; cases hx
  · rw [w] at hx; cases hx

end OdoDrive.Usb.Disk
