-- SPDX-License-Identifier: MIT
import OdoDrive.Nvme.Driver.Refinement.Start

/-!
# The NVMe driver's core: requests, answers and time

What the caller asks for goes into the queue, and what the controller has done comes out of it. The two loops are here.
-/

namespace OdoDrive.Core.Nvme

open OdoDrive.Nvme (Config State Slot Answer Job configOf stateOf closed tickets many)

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat}

/-! ## Requests -/

theorem refuse_ends (h : Is w m s 96 [] n) : Ends w q (refuse m) (s, [], [.refused q]) :=
  (h.tell (k := 2) (lit 0) (lit 0)).quiet rfl

/-- The request gets the next place. -/
theorem take_ends (h : Is w m s e l n) (k : Known w) (hs : s.serial < many) {p kind start length second first last reads : UInt64}
    (he : p.toNat = e) (e99 : p.toNat ≤ 99) {b : Span} {R : Nat} (hb : start.toNat = b.start) (hl : length.toNat = b.length) (hR : reads.toNat = R)
    (hw : [(kind + 65536 * m.words 38).toNat, (1 : UInt64).toNat, (0 : UInt64).toNat, (0 : UInt64).toNat, (0 : UInt64).toNat, (0 : UInt64).toNat,
      (low start).toNat, (high start).toNat, (low second).toNat, (high second).toNat, (low first).toNat, (high first).toNat, last.toNat,
      (0 : UInt64).toNat, (0 : UInt64).toNat, (0 : UInt64).toNat] = (configOf w).words s.tail q)
    (fit : ∀ x ∈ (configOf w).words s.tail q, x < 2 ^ 32) :
    Ends w q (take m p kind start length second first last reads e99) (OdoDrive.Nvme.take (configOf w) s q b R l) := by
  have bt := h.bounded.tail
  have kd := k.depth
  have t := h.g_tail
  have T : s.tail < 64 := by omega
  have s1 : (m.words 42 + 1).toNat = s.serial + 1 := by
    unfold many at hs
    rw [UInt64.toNat_add, h.g_serial]; simp only [UInt64.reduceToNat]; omega
  have lm := later_now h (m.words 19)
  rw [h.c_limit] at lm
  have af := h.after k t bt
  have at_ : (m.words 8 + 8192 + 64 * m.words 38).toNat = (configOf w).queue + 64 * s.tail := by
    have := k.start
    unfold OdoDrive.Nvme.Config.queue
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h.c_start, t]; simp only [UInt64.reduceToNat]; omega
  have rb := h.bell k (lit 2) (by decide)
  have g := ((((h.p_mark t T s1).p_start t T hb).p_length t T hl).p_due t T lm).p_reads t T hR
  simp only [put_put, put_same] at g
  have p19 : (p + 19).toNat = e + 19 := by rw [UInt64.toNat_add, he]; simp only [UInt64.reduceToNat]; omega
  have p22 : (p + 22).toNat = e + 19 + 3 := by rw [UInt64.toNat_add, he]; simp only [UInt64.reduceToNat]; omega
  have g2 := (((((g.tail af.1 af.2).serial s1 (by unfold many at *; omega)).due (least_toNat h.g_due lm)).tell (k := 1) h.g_serial (lit 0)).store he (by omega)
    (hp := by omega) at_ hw fit).write p19 (by omega) (hp := by omega) rb.1 af.1 rb.2 (by omega)
  refine g2.finish p22 ?_
  rw [List.append_assoc]; rfl

theorem fits_iff (h : Is w m s e l n) (k : Known w) (first count start length : UInt64) :
    fits m first count start length = true ↔
      (1 ≤ count.toNat ∧ count.toNat ≤ 2048 ∧ length.toNat = count.toNat * 2 ^ (configOf w).chip.shift ∧ length.toNat ≤ s.most) ∧
        (count.toNat ≤ s.blocks ∧ first.toNat ≤ s.blocks - count.toNat) ∧
        ((configOf w).data ≤ start.toNat ∧ start.toNat % 512 = 0 ∧ length.toNat ≤ 4096 * (configOf w).pages ∧
          start.toNat - (configOf w).data ≤ 4096 * (configOf w).pages - length.toNat) := by
  have ks := k.shift
  have kp := k.pages
  have pw : 2 ^ (configOf w).chip.shift ≤ 2 ^ 12 := Nat.pow_le_pow_right (by decide) ks
  have size : (4096 * m.words 17).toNat = 4096 * (configOf w).pages := by
    rw [UInt64.toNat_mul, h.c_pages]; simp only [UInt64.reduceToNat]; omega
  unfold fits
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat, and_assoc, h.g_most, h.g_blocks,
    h.c_data, size, UInt64.toNat_mod]
  refine and_congr_right fun _ => and_congr_right fun c2 => ?_
  have sh : (count <<< m.words 15).toNat = count.toNat * 2 ^ (configOf w).chip.shift := by
    rw [UInt64.toNat_shiftLeft, h.c_shift, Nat.mod_eq_of_lt (show (configOf w).chip.shift < 64 by omega), Nat.shiftLeft_eq]
    have := Nat.mul_le_mul c2 pw
    omega
  rw [sh]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun c5 => ?_
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.g_blocks]; exact c5)), h.g_blocks]
  refine and_congr_right fun _ => and_congr_right fun c7 => and_congr_right fun _ => and_congr_right fun c9 => ?_
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.c_data]; exact c7)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [size]; exact c9)), h.c_data, size]

theorem second_toNat (h : Is w m s e l n) (k : Known w) {start length : UInt64} (c : (configOf w).data ≤ start.toNat)
    (c' : start.toNat - (configOf w).data ≤ 4096 * (configOf w).pages) :
    (second m start length).toNat = (configOf w).second ⟨start.toNat, length.toNat⟩ ∧ (configOf w).second ⟨start.toNat, length.toNat⟩ < 2 ^ 64 := by
  refine (fun x => ⟨x, x ▸ UInt64.toNat_lt _⟩) ?_
  have ks := k.start
  have kd := k.data
  have kp := k.pages
  have nx : ((start - m.words 20) / 4096 + 1).toNat = (start.toNat - (configOf w).data) / 4096 + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.c_data]; exact c)), h.c_data]
    simp only [UInt64.reduceToNat]; omega
  have hr : (4096 - start % 4096).toNat = OdoDrive.Nvme.upTo start.toNat := by
    unfold OdoDrive.Nvme.upTo
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_mod]; simp only [UInt64.reduceToNat]; omega)), UInt64.toNat_mod]; rfl
  have ub : OdoDrive.Nvme.upTo start.toNat ≤ 4096 := by unfold OdoDrive.Nvme.upTo; omega
  have h4 : (4096 - start % 4096 + 4096).toNat = OdoDrive.Nvme.upTo start.toNat + 4096 := by
    rw [UInt64.toNat_add, hr]; simp only [UInt64.reduceToNat]; omega
  unfold second OdoDrive.Nvme.Config.second OdoDrive.Nvme.Config.table
  dsimp only
  to_nat [hr, h4]
  refine pick_toNat rfl (pick_toNat ?_ ?_)
  · rw [UInt64.toNat_add, hr]; omega
  · simp only [UInt64.toNat_add _ (8 * _), UInt64.toNat_add _ (4096 * _), UInt64.toNat_add (m.words 8), UInt64.toNat_mul, UInt64.toNat_div _ 256,
      UInt64.toNat_mod _ 256, nx, h.c_start, UInt64.reduceToNat]
    omega

theorem meets_iff (a la b lb : UInt64) : meets a la b lb = true ↔ OdoDrive.Nvme.Meets a.toNat la.toNat b.toNat lb.toNat := by
  unfold meets OdoDrive.Nvme.Meets
  by_cases c : a ≤ b
  · rw [ite_eq_left c, ite_eq_left (UInt64.le_iff_toNat_le.mp c), decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ c]
  · have c' : ¬ a.toNat ≤ b.toNat := mt UInt64.le_iff_toNat_le.mpr c
    rw [ite_eq_right c, ite_eq_right c', decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]

/-- One round less. -/
theorem less {left : UInt64} (h0 : left ≠ 0) : left.toNat ≠ 0 ∧ (left - 1).toNat = left.toNat - 1 := by
  have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  exact ⟨hl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))⟩

/-- Reads and writes: a command that moves the buffer, if there is one. -/
theorem move_ends (h : Is w m s 96 [] n) (k : Known w) (hr : m.rounds = 0) (hs : s.serial < many) (hd : (m.words 16).toNat ≤ 64)
    {kind first count start length : UInt64} {R : Nat} (hR : (kind - 1).toNat = R) (bK : kind.toNat ≤ 2)
    (hq : (configOf w).words s.tail q = (configOf w).move kind.toNat s.tail first.toNat count.toNat ⟨start.toNat, length.toNat⟩) :
    Ends w q (move m kind first count start length hd)
      (if (configOf w).Takes s first.toNat count.toNat ⟨start.toNat, length.toNat⟩ then
        OdoDrive.Nvme.take (configOf w) s q ⟨start.toNat, length.toNat⟩ R [.clean ⟨start.toNat, length.toNat⟩] else (s, [], [.refused q])) := by
  have fi := fits_iff h k first count start length
  have kd := k.depth
  unfold move
  by_cases c : fits m first count start length = true
  rotate_left
  · rw [ite_eq_right c, ite_eq_right (fun x => c (fi.mpr ⟨x.1, x.2.1, x.2.2.1⟩))]
    exact refuse_ends h
  rw [ite_eq_left c]
  have f := fi.mp c
  refine loop_rule
    (inv := fun left _ _ _ m' => (m'.words = m.words ∧ m'.rounds + left.toNat ≤ 64) ∧ left.toNat ≤ (configOf w).depth ∧
      ∀ key, left.toNat ≤ key → key < (configOf w).depth → s.Taken key →
        ¬ OdoDrive.Nvme.Meets (s.slots key).start (s.slots key).length start.toNat length.toNat)
    (result := fun r => Ends w q r _) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left _ _ _ m' h0 known ⟨⟨i1, i2⟩, i3, i4⟩
    obtain ⟨hl, e1⟩ := less h0
    have g : Is w m'.tick s 96 [] n := h.same i1 (by show m'.rounds + 1 ≤ 64; omega)
    have b : left.toNat - 1 < 64 := by omega
    have tk := g.taken e1 b
    have mt_ := meets_iff (of m'.tick (left - 1) 1 (by decide)) (of m'.tick (left - 1) 2 (by decide)) start length
    rw [g.s_start e1 b, g.s_length e1 b] at mt_
    by_cases x : (taken m'.tick (left - 1) && meets (of m'.tick (left - 1) 1 (by decide)) (of m'.tick (left - 1) 2 (by decide)) start length) = true
    · rw [ite_eq_left x]
      rw [Bool.and_eq_true, tk, mt_] at x
      show Ends w q _ _
      rw [ite_eq_right (fun y => y.2.2.2 _ (by omega) x.1 x.2)]
      exact refuse_ends g
    · rw [ite_eq_right x]
      rw [Bool.and_eq_true, tk, mt_] at x
      refine ⟨⟨i1, by show m'.rounds + 1 + _ ≤ 64; omega⟩, by omega, fun key k1 k2 k3 => ?_⟩
      by_cases y : key = left.toNat - 1
      · subst y; exact fun z => x ⟨k3, z⟩
      · exact i4 key (by omega) k2 k3
  · intro _ _ _ m' _ ⟨⟨i1, i2⟩, i3, i4⟩
    have g : Is w m' s 96 [] n := h.same i1 (by simpa using i2)
    have fr : (configOf w).Takes s first.toNat count.toNat ⟨start.toNat, length.toNat⟩ := ⟨f.1, f.2.1, f.2.2, fun key k2 => i4 key (Nat.zero_le _) k2⟩
    rw [ite_eq_left fr]
    have se := second_toNat (length := length) g k f.2.2.1 (by have := f.2.2.2.2.2; omega)
    have g2 := g.clean (lit 96) (by decide) (hp := by decide) (t := ⟨start.toNat, length.toNat⟩) rfl rfl
    have bt := h.bounded.tail
    have c1 : (count - 1).toNat = count.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr f.1.1)
    have kk : (kind + 65536 * m'.words 38).toNat = kind.toNat + 2 ^ 16 * s.tail := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, g.g_tail]; simp only [UInt64.reduceToNat]; omega
    refine take_ends g2 k hs (lit 99) (by decide) rfl rfl hR ?_ ?_
    · rw [hq, show (care m' 96 6 start length (by decide)).words 38 = m'.words 38 from put_apart (.inl (by decide)), kk, c1]
      unfold OdoDrive.Nvme.Config.move
      simp only [low_toNat, high_toNat, se.1]
      rfl
    · rw [hq]
      unfold OdoDrive.Nvme.Config.move
      have c2 := f.1.2.1
      dsimp only
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨by omega, by decide, by decide, by decide, by decide, by decide, low_lt _, high_lt start.toNat_lt, low_lt _, high_lt se.2, low_lt _,
        high_lt first.toNat_lt, by omega, by decide, by decide, by decide⟩
  · refine ⟨⟨rfl, ?_⟩, ?_, fun key k1 k2 => ?_⟩
    · show m.rounds + (m.words 16).toNat ≤ 64; omega
    · show (m.words 16).toNat ≤ _; rw [h.c_depth]; exact Nat.le_refl _
    · have : (m.words 16).toNat ≤ key := k1
      rw [h.c_depth] at this; omega

/-- What the caller asks is what the call says. -/
def jobOf (what a b c d : UInt64) : Job :=
  if what = 5 then .flush else if what = 3 then .read a.toNat b.toNat ⟨c.toNat, d.toNat⟩ else .write a.toNat b.toNat ⟨c.toNat, d.toNat⟩

theorem submit_ends (h : Is w m s 96 [] n) (k : Known w) (hr : m.rounds = 0) (hd : (m.words 16).toNat ≤ 64) (what a b c d : UInt64) :
    Ends w (jobOf what a b c d) (submit m what a b c d hd) (OdoDrive.Nvme.submit (configOf w) s (jobOf what a b c d)) := by
  have bt := h.bounded.tail
  have kd := k.depth
  have af := h.after k h.g_tail bt
  have cond : (m.get 30 (by decide) ≠ 6 || (36028797018963968 ≤ m.get 42 (by decide) || (taken m (m.get 38 (by decide)) || taken m (after m (m.get 38 (by decide)))))) = true ↔
      (s.phase ≠ OdoDrive.Nvme.running ∨ many ≤ s.serial ∨ s.Taken s.tail ∨ s.Taken ((configOf w).after s.tail)) := by
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true]
    show _ ∨ _ ∨ taken m (m.words 38) = true ∨ taken m (after m (m.words 38)) = true ↔ _
    rw [h.taken h.g_tail (by omega), h.taken af.1 (by omega)]
    simp only [decide_eq_true_eq]
    to_nat [h.g_phase, h.g_serial]
  unfold submit OdoDrive.Nvme.submit
  dsimp only
  by_cases x : s.phase ≠ OdoDrive.Nvme.running ∨ many ≤ s.serial ∨ s.Taken s.tail ∨ s.Taken ((configOf w).after s.tail)
  · rw [ite_eq_left (show (_ : Bool) = true from cond.mpr x), ite_eq_left x]; exact refuse_ends h
  rw [ite_eq_right (show ¬ (_ : Bool) = true from mt cond.mp x), ite_eq_right x]
  have hs : s.serial < many := by omega
  unfold jobOf
  by_cases f : what = 5
  · simp only [ite_eq_left f]
    refine take_ends (b := ⟨0, 0⟩) h k hs (lit 96) (by decide) rfl rfl (lit 0) ?_ ?_
    · show _ = [2 ^ 16 * s.tail, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      have kk : (0 + 65536 * m.words 38).toNat = 2 ^ 16 * s.tail := by
        rw [UInt64.toNat_add, UInt64.toNat_mul, h.g_tail]; simp only [UInt64.reduceToNat]; omega
      rw [kk]; rfl
    · show ∀ x ∈ [2 ^ 16 * s.tail, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], x < 2 ^ 32
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      omega
  simp only [ite_eq_right f]
  by_cases t : what = 3
  · simp only [ite_eq_left t]
    exact move_ends h k hr hs hd (kind := 2) (lit 1) (by decide) rfl
  · simp only [ite_eq_right t]
    exact move_ends h k hr hs hd (kind := 1) (lit 0) (by decide) rfl

/-! ## Answers -/

theorem next_ends (h : Is w m s e l n) (k : Known w) {p : UInt64} (he : p.toNat = e) (e99 : p.toNat ≤ 99) :
    Ends w q (next m p e99) (s, l ++ [(configOf w).next s], tiding (configOf w) s q n) := by
  have ks := k.start
  have kd := k.depth
  have bh := h.bounded.head
  have at_ : (m.words 8 + 12288 + 16 * m.words 35).toNat = (configOf w).done + 16 * s.head := by
    unfold OdoDrive.Nvme.Config.done
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h.c_start, h.g_head]; simp only [UInt64.reduceToNat]; omega
  have p3 : (p + 3).toNat = e + 3 := by rw [UInt64.toNat_add, he]; simp only [UInt64.reduceToNat]; omega
  exact (h.load he (by omega) (hp := by omega) at_ (lit 4) (lit 3) (by decide) (by decide)).finish p3 rfl

theorem completed_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (a b : UInt64) :
    Ends w q (completed m a b) (OdoDrive.Nvme.completed (configOf w) s a.toNat b.toNat) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  have kd := k.depth
  have bh := h.bounded.head
  have bu := h.bounded.turn
  have ky : (b % 65536).toNat = bits b.toNat 0 16 := bits0_toNat 16 rfl
  unfold completed OdoDrive.Nvme.completed
  dsimp only
  generalize hkey : b % 65536 = key at ky ⊢
  generalize bits b.toNat 0 16 = K at ky ⊢
  have t1 : b / 65536 % 2 ≠ m.get 36 (by decide) ↔ bits b.toNat 16 1 ≠ s.turn := by
    to_nat [bits_toNat (v := b) (a := 65536) (b := 2) 16 1 rfl rfl, h.g_turn]
  by_cases c1 : bits b.toNat 16 1 ≠ s.turn
  · rw [ite_eq_left (t1.mpr c1), ite_eq_left c1]
    to_nat [h.g_owed]
    by_cases o : s.owed = 1
    · rw [ite_eq_left o, ite_eq_left o]
      have rb := h.bell k (lit 3) (by decide)
      exact ((h.owed (lit 0)).write (lit 96) (by decide) (hp := by decide) rb.1 h.g_head rb.2 (by omega)).finish (lit 99) rfl
    · rw [ite_eq_right o, ite_eq_right o]; exact h.quiet rfl
  rw [ite_eq_right (mt t1.mp c1), ite_eq_right c1]
  have t2 : (decide (a / 65536 % 65536 = 1) && (decide (key < m.get 16 (by decide)) && taken m key)) = true ↔
      bits a.toNat 16 16 = 1 ∧ K < (configOf w).depth ∧ s.Taken K := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    to_nat [bits_toNat (v := a) (a := 65536) (b := 65536) 16 16 rfl rfl, ky, h.c_depth]
    exact and_congr_right fun _ => and_congr_right fun y => h.taken ky (by omega)
  by_cases c2 : bits a.toNat 16 16 = 1 ∧ K < (configOf w).depth ∧ s.Taken K
  rotate_left
  · rw [ite_eq_right (mt t2.mp c2), ite_eq_right c2]; exact fail_ends h
  rw [ite_eq_left (t2.mpr c2), ite_eq_left c2]
  obtain ⟨-, K1, K2⟩ := c2
  have K64 : K < 64 := by omega
  have mk1 : (of m key 0 (by decide) - 1).toNat = (s.slots K).mark - 1 := by
    have := h.s_mark ky K64
    unfold State.Taken at K2
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega)), this]; rfl
  have af := h.after k h.g_head bh
  have h1 : (m.words 35 + 1).toNat = s.head + 1 := by rw [UInt64.toNat_add, h.g_head]; simp only [UInt64.reduceToNat]; omega
  have tu : (if m.words 35 + 1 = m.words 16 then 1 - m.words 36 else m.words 36).toNat =
      if s.head + 1 = (configOf w).depth then 1 - s.turn else s.turn := by
    to_nat [h1, h.c_depth]
    refine pick_toNat ?_ h.g_turn
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.g_turn]; exact bu)), h.g_turn]; rfl
  have g := (((h.p_mark ky K64 (lit 0)).head af.1 af.2).turn tu (by split <;> omega)).owed (lit 1)
  have nw : ∃ n', Is w (if b / 131072 % 2048 = 0 then tell (((give m key 0 0 (by decide)).set 35 (after m (m.words 35)) (by decide)).set 36
      (if m.words 35 + 1 = m.words 16 then 1 - m.words 36 else m.words 36) (by decide) |>.set 37 1 (by decide)) 6 (of m key 0 (by decide) - 1)
        (of m key 2 (by decide)) else tell (((give m key 0 0 (by decide)).set 35 (after m (m.words 35)) (by decide)).set 36
      (if m.words 35 + 1 = m.words 16 then 1 - m.words 36 else m.words 36) (by decide) |>.set 37 1 (by decide)) 5 (of m key 0 (by decide) - 1) 0)
        { s.put K { s.slots K with mark := 0 } with
          head := (configOf w).after s.head, turn := if s.head + 1 = (configOf w).depth then 1 - s.turn else s.turn, owed := 1 } 96 [] n' ∧
      ∀ s', tiding (configOf w) s' q n' = closed ((s.slots K).mark - 1) (if bits b.toNat 17 11 = 0 then some (s.slots K).length else none) := by
    have z : b / 131072 % 2048 = 0 ↔ bits b.toNat 17 11 = 0 := by to_nat [bits_toNat (v := b) (a := 131072) (b := 2048) 17 11 rfl rfl]
    by_cases c : bits b.toNat 17 11 = 0
    · rw [ite_eq_left (z.mpr c), ite_eq_left c]; exact ⟨_, g.tell (k := 6) mk1 (h.s_length ky K64), fun _ => rfl⟩
    · rw [ite_eq_right (mt z.mp c), ite_eq_right c]; exact ⟨_, g.tell (k := 5) mk1 (lit 0), fun _ => rfl⟩
  obtain ⟨n', g2, ti⟩ := nw
  rw [← ti _]
  have rd : of m key 4 (by decide) = 1 ↔ (s.slots K).reads = 1 := by to_nat [h.s_reads ky K64]
  by_cases r : (s.slots K).reads = 1
  · rw [ite_eq_left (rd.mpr r), ite_eq_left r]
    exact next_ends (g2.refresh (lit 96) (by decide) (hp := by decide) (t := ⟨(s.slots K).start, (s.slots K).length⟩) (h.s_start ky K64) (h.s_length ky K64)) k
      (lit 99) (by decide)
  · rw [ite_eq_right (mt rd.mp r), ite_eq_right r]
    exact next_ends g2 k (lit 96) (by decide)

theorem loaded_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (address first_ : UInt64) {count : UInt64} (bc : count.toNat ≤ 8) :
    Ends w q (loaded m address first_ count) (OdoDrive.Nvme.loaded (configOf w) s address.toNat (seen w count.toNat) first_.toNat) := by
  have ks := k.start
  have kd := k.depth
  have bh := h.bounded.head
  have f70 := h.fixed 70 (by unfold Fixed; omega)
  have f71 := h.fixed 71 (by unfold Fixed; omega)
  have at_ : (m.words 8 + 12288 + 16 * m.words 35).toNat = (configOf w).done + 16 * s.head := by
    unfold OdoDrive.Nvme.Config.done
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h.c_start, h.g_head]; simp only [UInt64.reduceToNat]; omega
  unfold loaded OdoDrive.Nvme.loaded
  dsimp only
  to_nat [h.g_phase, at_, place_toNat h k h.g_step, first_toNat h.g_step (configOf w), f70, f71]
  by_cases p6 : s.phase = 6
  · rw [ite_eq_left p6, ite_eq_left p6]
    by_cases c : address.toNat = (configOf w).done + 16 * s.head ∧ first_.toNat = 3
    rotate_left
    · rw [ite_eq_right c, ite_eq_right c]; exact fail_ends h
    rw [ite_eq_left c, ite_eq_left c]
    have cs : count.toNat = 0 ∨ count.toNat = 1 ∨ count.toNat = 2 ∨ count.toNat = 3 ∨ count.toNat = 4 ∨ count.toNat = 5 ∨ count.toNat = 6 ∨
      count.toNat = 7 ∨ count.toNat = 8 := by omega
    rcases cs with c | c | c | c | c | c | c | c | c <;> rw [c] <;> first | exact fail_ends h | exact completed_ends h hn k _ _
  rw [ite_eq_right p6, ite_eq_right p6]
  by_cases p5 : s.phase = 5
  · rw [ite_eq_left p5, ite_eq_left p5]
    by_cases c : address.toNat = ((configOf w).look s).1 ∧ first_.toNat = ((configOf w).look s).2.2
    · rw [ite_eq_left c, ite_eq_left c]; exact talked_ends h hn k p5 bc
    · rw [ite_eq_right c, ite_eq_right c]; exact fail_ends h
  rw [ite_eq_right p5, ite_eq_right p5]
  by_cases p34 : s.phase = 3 ∨ s.phase = 4
  · rw [ite_eq_left p34, ite_eq_left p34]; exact fail_ends h
  · rw [ite_eq_right p34, ite_eq_right p34]
    obtain ⟨_, _⟩ := n; cases hn
    exact h.quiet rfl

theorem heard_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (register v : UInt64) :
    Ends w q (heard m register v) (OdoDrive.Nvme.heard (configOf w) s register.toNat v.toNat) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  have b0 := set_eq (v := v) (p := 1) 0 rfl
  have b1 := set_eq (v := v) (p := 2) 1 rfl
  unfold heard OdoDrive.Nvme.heard
  dsimp only
  rw [b0, b1]
  to_nat [h.g_phase, h.g_step]
  by_cases r : ¬ register.toNat = 0x1c
  · rw [ite_eq_left r, ite_eq_left (show ¬ _ = OdoDrive.Nvme.status from r)]; exact h.quiet rfl
  rw [ite_eq_right r, ite_eq_right (show ¬ ¬ _ = OdoDrive.Nvme.status from r)]
  by_cases p1 : s.phase = 1
  · rw [ite_eq_left p1, ite_eq_left p1]
    by_cases c : bit v.toNat 0 = true
    · rw [ite_eq_left c, ite_eq_left c]; exact h.quiet rfl
    rw [ite_eq_right c, ite_eq_right c]
    have t : (if s.step = 0 then now m else later (now m) 100000).toNat = if s.step = 0 then s.now else OdoDrive.Nvme.later s.now 100000 :=
      pick_toNat h.g_now (later_now h 100000)
    exact ((((((h.tell (k := 4) h.g_since (lit 0)).far (lit 0) (by decide) (fun _ => by decide)).phase (lit 2) (fun x => by cases x)).rest t).since h.g_serial).quiet
      rfl)
  rw [ite_eq_right p1, ite_eq_right p1]
  by_cases p4 : s.phase = 4
  · rw [ite_eq_left p4, ite_eq_left p4]
    by_cases c : bit v.toNat 1 = true
    · rw [ite_eq_left c, ite_eq_left c]; exact fail_ends h
    rw [ite_eq_right c, ite_eq_right c]
    by_cases c' : bit v.toNat 0 = true
    · rw [ite_eq_left c', ite_eq_left c']; exact send_ends h rfl k (lit 0) (by decide) (lit 0) (by decide)
    · rw [ite_eq_right c', ite_eq_right c']; exact h.quiet rfl
  rw [ite_eq_right p4, ite_eq_right p4]
  by_cases p6 : s.phase = 6
  · rw [ite_eq_left p6, ite_eq_left p6]
    have t : (bit v.toNat 1 || !bit v.toNat 0) = true ↔ (bit v.toNat 1 = true ∨ ¬ bit v.toNat 0 = true) := by
      cases bit v.toNat 1 <;> cases bit v.toNat 0 <;> simp
    by_cases c : bit v.toNat 1 = true ∨ ¬ bit v.toNat 0 = true
    · rw [ite_eq_left (t.mpr c), ite_eq_left c]; exact fail_ends h
    · rw [ite_eq_right (mt t.mp c), ite_eq_right c]; exact next_ends h k (lit 96) (by decide)
  · rw [ite_eq_right p6, ite_eq_right p6]; exact h.quiet rfl

/-! ## Time -/

theorem watch_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) : Ends w q (watch m) (OdoDrive.Nvme.watch (configOf w) s) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  unfold watch OdoDrive.Nvme.watch
  dsimp only
  have c : m.get 33 (by decide) ≤ now m ↔ s.rest ≤ s.now := by unfold now; to_nat [h.g_rest, h.g_now]
  by_cases x : s.rest ≤ s.now
  · rw [ite_eq_left (c.mpr x), ite_eq_left x]; exact (h.rest (later_now h 1000000)).ask rfl
  · rw [ite_eq_right (mt c.mp x), ite_eq_right x]; exact next_ends h k (lit 96) (by decide)

theorem first_le (s : State) (n : Nat) : s.first n ≤ OdoDrive.Nvme.never := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => unfold State.first; split <;> omega

theorem first_succ (s : State) (n : Nat) : s.first (n + 1) = if s.Taken n then min (s.first n) (s.slots n).due else s.first n := rfl

theorem serve_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (hr : m.rounds = 0) (hd : (m.words 16).toNat ≤ 64) :
    Ends w q (serve m hd) (if s.due ≤ s.now then
      if s.first (configOf w).depth ≤ s.now then OdoDrive.Nvme.fail (configOf w) s
      else OdoDrive.Nvme.watch (configOf w) { s with due := s.first (configOf w).depth } else OdoDrive.Nvme.watch (configOf w) s) := by
  have kd := k.depth
  unfold serve
  have c : m.get 34 (by decide) ≤ now m ↔ s.due ≤ s.now := by unfold now; to_nat [h.g_due, h.g_now]
  by_cases x : s.due ≤ s.now
  rotate_left
  · rw [ite_eq_right (mt c.mp x), ite_eq_right x]; exact watch_ends h hn k
  rw [ite_eq_left (c.mpr x), ite_eq_left x]
  refine loop_rule
    (inv := fun left a _ _ m' => (m'.words = m.words ∧ m'.rounds + left.toNat ≤ 64) ∧ left.toNat ≤ (configOf w).depth ∧
      min a.toNat (s.first left.toNat) = s.first (configOf w).depth)
    (result := fun r => Ends w q r _) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left a _ _ m' h0 known ⟨⟨i1, i2⟩, i3, i4⟩
    obtain ⟨hl, e1⟩ := less h0
    have g : Is w m'.tick s 96 [] n := h.same i1 (by show m'.rounds + 1 ≤ 64; omega)
    have b : left.toNat - 1 < 64 := by omega
    have tk := g.taken e1 b
    refine ⟨⟨i1, by show m'.rounds + 1 + _ ≤ 64; omega⟩, by omega, ?_⟩
    rw [← i4, e1, show s.first left.toNat = s.first (left.toNat - 1 + 1) by congr 1; omega, first_succ]
    by_cases y : s.Taken (left.toNat - 1)
    · rw [ite_eq_left (tk.mpr y), ite_eq_left y, least_toNat rfl (g.s_due e1 b)]; omega
    · rw [ite_eq_right (mt tk.mp y), ite_eq_right y]
  · intro a _ _ m' _ ⟨⟨i1, i2⟩, i3, i4⟩
    have g : Is w m' s 96 [] n := h.same i1 (by simpa using i2)
    have af : a.toNat = s.first (configOf w).depth := by
      rw [← i4]
      show _ = min _ OdoDrive.Nvme.never
      have := a.toNat_lt
      unfold OdoDrive.Nvme.never; omega
    have c : a ≤ now m' ↔ s.first (configOf w).depth ≤ s.now := by unfold now; to_nat [af, g.g_now]
    by_cases x : s.first (configOf w).depth ≤ s.now
    · rw [ite_eq_left (c.mpr x), ite_eq_left x]; exact fail_ends g
    · rw [ite_eq_right (mt c.mp x), ite_eq_right x]; exact watch_ends (g.due af) hn k
  · refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
    · show m.rounds + (m.words 16).toNat ≤ 64; omega
    · show (m.words 16).toNat ≤ _; rw [h.c_depth]; exact Nat.le_refl _
    · show min OdoDrive.Nvme.never (s.first (m.words 16).toNat) = _
      rw [h.c_depth]; have := first_le s (configOf w).depth; omega

theorem fill_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (ph : s.phase = 0) (c : s.step < 64 * (configOf w).tables) :
    Ends w q (fill m (m.words 31)) ({ s with step := s.step + 1, rest := s.now },
      [.store ((configOf w).table + 64 * s.step) ((configOf w).chunk s.step) 0], []) := by
  obtain ⟨_, _⟩ := n; cases hn
  have ks := k.start
  have ka := k.data
  have kp := k.pages
  have t : (configOf w).tables ≤ 256 := by unfold OdoDrive.Nvme.Config.tables; omega
  have st := h.g_step
  have s1 : (m.words 31 + 1).toNat = s.step + 1 := by rw [UInt64.toNat_add, st]; simp only [UInt64.reduceToNat]; omega
  have at_ : (m.words 8 + 24576 + 64 * m.words 31).toNat = (configOf w).table + 64 * s.step := by
    unfold OdoDrive.Nvme.Config.table
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h.c_start, st]; simp only [UInt64.reduceToNat]; omega
  have a0 : (m.words 20 + 4096 * (256 * (m.words 31 / 64) + 8 * (m.words 31 % 64))).toNat =
      (configOf w).data + 4096 * (256 * (s.step / 64) + 8 * (s.step % 64)) := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, h.c_data, st, UInt64.reduceToNat]; omega
  have ls : ∀ j, j < 8 → (configOf w).listed (8 * s.step + j) = (configOf w).data + 4096 * (256 * (s.step / 64) + 8 * (s.step % 64)) + 4096 * j := by
    intro j hj; unfold OdoDrive.Nvme.Config.listed; omega
  have top : (configOf w).data + 4096 * (256 * (s.step / 64) + 8 * (s.step % 64)) + 28672 < 2 ^ 64 := by omega
  have l0 := ls 0 (by decide)
  unfold fill
  dsimp only [Mem.get_eq, UInt64.reduceToNat]
  generalize m.words 20 + 4096 * (256 * (m.words 31 / 64) + 8 * (m.words 31 % 64)) = a at a0 ⊢
  generalize (configOf w).data + 4096 * (256 * (s.step / 64) + 8 * (s.step % 64)) = A at a0 ls l0 top
  have ad : ∀ y : UInt64, y.toNat ≤ 28672 → (a + y).toNat = A + y.toNat := fun y hy => by rw [UInt64.toNat_add, a0]; omega
  have a1 := ad 4096 (by decide)
  have a2 := ad 8192 (by decide)
  have a3 := ad 12288 (by decide)
  have a4 := ad 16384 (by decide)
  have a5 := ad 20480 (by decide)
  have a6 := ad 24576 (by decide)
  have a7 := ad 28672 (by decide)
  simp only [UInt64.reduceToNat] at a1 a2 a3 a4 a5 a6 a7
  have ws : (configOf w).chunk s.step = [OdoDrive.Nvme.low A, OdoDrive.Nvme.high A, OdoDrive.Nvme.low (A + 4096), OdoDrive.Nvme.high (A + 4096),
      OdoDrive.Nvme.low (A + 8192), OdoDrive.Nvme.high (A + 8192), OdoDrive.Nvme.low (A + 12288), OdoDrive.Nvme.high (A + 12288),
      OdoDrive.Nvme.low (A + 16384), OdoDrive.Nvme.high (A + 16384), OdoDrive.Nvme.low (A + 20480), OdoDrive.Nvme.high (A + 20480),
      OdoDrive.Nvme.low (A + 24576), OdoDrive.Nvme.high (A + 24576), OdoDrive.Nvme.low (A + 28672), OdoDrive.Nvme.high (A + 28672)] := by
    unfold OdoDrive.Nvme.Config.chunk
    dsimp only
    rw [show 8 * s.step = 8 * s.step + 0 from rfl, l0, ls 1 (by decide), ls 2 (by decide), ls 3 (by decide), ls 4 (by decide), ls 5 (by decide),
      ls 6 (by decide), ls 7 (by decide)]
  refine (((h.far s1 (by omega) (fun x => by rw [ph] at x; cases x)).rest h.g_now).store (lit 96) (by decide) (hp := by decide) at_ ?_ ?_).finish (lit 115) rfl
  · rw [ws]; simp only [low_toNat, high_toNat, a0, a1, a2, a3, a4, a5, a6, a7]
  · rw [ws]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨low_lt _, high_lt ?_, low_lt _, high_lt ?_, low_lt _, high_lt ?_, low_lt _, high_lt ?_, low_lt _, high_lt ?_, low_lt _, high_lt ?_,
      low_lt _, high_lt ?_, low_lt _, high_lt ?_⟩ <;> omega

theorem clear_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (ph : s.phase = 3) (c : s.step < 4 + (configOf w).depth / 4) :
    Ends w q (clear m (m.words 31)) ({ s with step := s.step + 1, rest := s.now },
      [.store ((configOf w).cleared s.step) OdoDrive.Nvme.zeros 0], []) := by
  obtain ⟨_, _⟩ := n; cases hn
  have ks := k.start
  have kd := k.depth
  have st := h.g_step
  have s1 : (m.words 31 + 1).toNat = s.step + 1 := by rw [UInt64.toNat_add, st]; simp only [UInt64.reduceToNat]; omega
  have at_ : (if m.words 31 < 4 then m.words 8 + 4096 + 64 * m.words 31 else m.words 8 + 12288 + 64 * (m.words 31 - 4)).toNat =
      (configOf w).cleared s.step := by
    unfold OdoDrive.Nvme.Config.cleared OdoDrive.Nvme.Config.adminDone OdoDrive.Nvme.Config.done
    to_nat [st]
    by_cases x : s.step < 4
    · rw [ite_eq_left x, ite_eq_left x, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h.c_start, st]; simp only [UInt64.reduceToNat]; omega
    · rw [ite_eq_right x, ite_eq_right x, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul,
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [st]; simp only [UInt64.reduceToNat]; omega)), h.c_start, st]
      simp only [UInt64.reduceToNat]; omega
  exact (((h.far s1 (by omega) (fun x => by rw [ph] at x; cases x)).rest h.g_now).store (lit 96) (by decide) (hp := by decide) at_ rfl
    (by decide)).finish (lit 115) rfl

theorem passed_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (hr : m.rounds = 0) (hd : (m.words 16).toNat ≤ 64) :
    Ends w q (passed m hd) (OdoDrive.Nvme.passed (configOf w) s) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  have kp := k.pages
  have tb : (64 * ((m.words 17 + 255) / 256)).toNat = 64 * (configOf w).tables := by
    unfold OdoDrive.Nvme.Config.tables
    rw [UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_add, h.c_pages]; simp only [UInt64.reduceToNat]; omega
  have dq : (4 + m.words 16 / 4).toNat = 4 + (configOf w).depth / 4 := by
    rw [UInt64.toNat_add, UInt64.toNat_div, h.c_depth]; simp only [UInt64.reduceToNat]; have := k.depth; omega
  have du : m.get 34 (by decide) ≤ now m ↔ s.due ≤ s.now := by unfold now; to_nat [h.g_due, h.g_now]
  have re : m.get 33 (by decide) ≤ now m ↔ s.rest ≤ s.now := by unfold now; to_nat [h.g_rest, h.g_now]
  unfold passed OdoDrive.Nvme.passed
  dsimp only
  simp only [du, re]
  to_nat [h.g_phase, tb, dq, h.g_step]
  by_cases p6 : s.phase = 6
  · rw [ite_eq_left p6, ite_eq_left p6]; exact serve_ends h rfl k hr hd
  rw [ite_eq_right p6, ite_eq_right p6]
  by_cases p5 : s.phase = 5
  · rw [ite_eq_left p5, ite_eq_left p5]
    by_cases c : s.due ≤ s.now
    · rw [ite_eq_left c, ite_eq_left c]; exact fail_ends h
    · rw [ite_eq_right c, ite_eq_right c]
      have t : (later (now m) 1000).toNat = OdoDrive.Nvme.later s.now 1000 := later_now h 1000
      generalize OdoDrive.Nvme.later s.now 1000 = r at t ⊢
      exact looks_ends (h.rest t) rfl k (s := { s with rest := r }) h.g_step
  rw [ite_eq_right p5, ite_eq_right p5]
  by_cases p4 : s.phase = 4
  · rw [ite_eq_left p4, ite_eq_left p4]
    by_cases c : s.due ≤ s.now
    · rw [ite_eq_left c, ite_eq_left c]; exact fail_ends h
    · rw [ite_eq_right c, ite_eq_right c]; exact (h.rest (later_now h 1000)).ask rfl
  rw [ite_eq_right p4, ite_eq_right p4]
  by_cases p1 : s.phase = 1
  · rw [ite_eq_left p1, ite_eq_left p1]; exact (h.rest (later_now h 10000)).ask rfl
  rw [ite_eq_right p1, ite_eq_right p1]
  by_cases p0 : s.phase = 0
  · rw [ite_eq_left p0, ite_eq_left p0]
    by_cases c : s.step < 64 * (configOf w).tables
    · rw [ite_eq_left c, ite_eq_left c]; exact fill_ends h rfl k p0 c
    · rw [ite_eq_right c, ite_eq_right c]; exact halt_ends h (lit 0) (by decide)
  rw [ite_eq_right p0, ite_eq_right p0]
  by_cases p2 : s.phase = 2
  · rw [ite_eq_left p2, ite_eq_left p2]
    by_cases c : s.rest ≤ s.now
    · rw [ite_eq_left c, ite_eq_left c]
      exact (((h.far (lit 0) (by decide) (fun _ => by decide)).phase (lit 3) (fun x => by cases x)).rest h.g_now).quiet rfl
    · rw [ite_eq_right c, ite_eq_right c]; exact h.quiet rfl
  rw [ite_eq_right p2, ite_eq_right p2]
  by_cases p3 : s.phase = 3
  · rw [ite_eq_left p3, ite_eq_left p3]
    by_cases c : s.step < 4 + (configOf w).depth / 4
    · rw [ite_eq_left c, ite_eq_left c]; exact clear_ends h rfl k p3 c
    · rw [ite_eq_right c, ite_eq_right c]; exact enable_ends h rfl k
  · rw [ite_eq_right p3, ite_eq_right p3]; exact h.quiet rfl

theorem tick_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (hr : m.rounds = 0) (hd : (m.words 16).toNat ≤ 64) (late : UInt64) :
    Ends w q (tick m late hd) (OdoDrive.Nvme.tick (configOf w) s late.toNat) := by
  have mx : (if now m < late then late else now m).toNat = max late.toNat s.now := by
    have g := h.g_now
    unfold now
    simp only [UInt64.lt_iff_toNat_lt, Mem.get_eq, UInt64.reduceToNat, g]
    rw [pick_toNat (p := s.now < late.toNat) (lit late) g]
    split <;> omega
  exact passed_ends (h.clock mx) hn k hr hd

end OdoDrive.Core.Nvme
