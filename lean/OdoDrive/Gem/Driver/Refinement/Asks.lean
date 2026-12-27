-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Refinement.Start

/-!
# The GEM driver's core: requests and frames

What the caller asks for goes into a ring, and what the controller has done comes out of it.
-/

namespace OdoDrive.Core.Gem

open OdoDrive.Gem (Config State Slot Answer Job configOf stateOf closed most)

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat} {N : List (News Job)}

/-! ## Requests -/

theorem refuse_ends (h : Is w m s 96 [] n) : Ends w q (refuse m) (s, [], [.refused q]) :=
  (h.tell (k := 2) (lit 0) (lit 0)).quiet rfl

theorem lend_is (h : Is w m s e l n) (hs : s.serial < most) {key share length due : UInt64} {K X L D : Nat} (hK : key.toNat = K) (bK : K < 512)
    (hX : share.toNat = X) (bX : X < 1024) (hL : length.toNat = L) (hD : due.toNat = D) :
    Is w (lend m key share length due) (s.lend K X L D) e l (1, s.serial, 0) := by
  have s1 : (m.words 41 + 1).toNat = s.serial + 1 := by
    have := h.bounded.serial
    unfold most at *
    rw [UInt64.toNat_add, h.g_serial]; simp only [UInt64.reduceToNat]; omega
  have g := ((((h.p_ticket hK bK h.g_serial).p_share hK bK hX bX).p_length hK bK hL).p_due hK bK hD).mark hX bX s1
  have g2 := (g.serial s1 (by omega)).tell (k := 1) h.g_serial (lit 0)
  simp only [put_put, put_same] at g2
  exact g2

theorem shareOf_toNat (h : Is w m s e l n) {start : UInt64} (hd : (configOf w).data ≤ start.toNat) :
    ((start - m.words 28) / m.words 25).toNat = (configOf w).shareOf start.toNat := by
  unfold OdoDrive.Gem.Config.shareOf
  rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.c_data]; exact hd)), h.c_data, h.c_buffer]

theorem kick_ends (h : Is w m s (99 + if (configOf w).wide then 7 else 5) l n) (hn : tiding (configOf w) s q n = N) {v : UInt64} {V : Nat}
    (hv : v.toNat = V) (bV : V < 2 ^ 32) : Ends w q (kick m v) (s, l ++ [.write OdoDrive.Gem.control V], N) := by
  subst hn
  have cw := h.c_wide
  unfold kick
  simp only [eq_iff, Mem.get_eq, UInt64.reduceToNat, cw]
  by_cases wd : (configOf w).wide = true
  · simp only [ite_eq_left wd] at h ⊢
    exact (h.write (lit 106) (by decide) (hp := by decide) (lit 0) hv (by decide) bV).finish (lit 109) rfl
  · simp only [ite_eq_right wd] at h ⊢
    exact (h.write (lit 104) (by decide) (hp := by decide) (lit 0) hv (by decide) bV).finish (lit 107) rfl

theorem round_lt {a b size : Nat} (ha : a < size) (hb : b < size) : OdoDrive.Gem.round (a + b) size < size := by
  unfold OdoDrive.Gem.round; split <;> omega

/-- Both choose, by the same question. -/
theorem choose_ends {b : Bool} {p : Prop} [Decidable p] {x y : M} {a a' : Answer} (hb : b = true ↔ p) (h1 : p → Ends w q x a)
    (h2 : Ends w q y a') : Ends w q (if b = true then x else y) (if p then a else a') := by
  by_cases c : p
  · rw [ite_eq_left (hb.mpr c), ite_eq_left c]; exact h1 c
  · rw [ite_eq_right (mt hb.mp c), ite_eq_right c]; exact h2

theorem receives_ends (h : Is w m s 96 [] n) (k : Known w) (ph : ¬ (s.phase ≠ OdoDrive.Gem.running ∨ most ≤ s.serial)) (start length : UInt64) :
    Ends w (.receive ⟨start.toNat, length.toNat⟩) (receives m start length)
      (OdoDrive.Gem.submit (configOf w) s (.receive ⟨start.toNat, length.toNat⟩)) := by
  have cn := k.counts
  have cb := k.buffer
  have cs := k.shares
  unfold receives OdoDrive.Gem.submit
  dsimp only
  rw [ite_eq_right ph]
  show Ends w _ (if (decide (m.words 28 ≤ start) && (decide ((start - m.words 28) / m.words 25 < m.words 26) &&
    (decide (start = m.words 28 + m.words 25 * ((start - m.words 28) / m.words 25)) && (decide (length = m.words 25) &&
      (!lent m ((start - m.words 28) / m.words 25) && decide (m.words 44 < m.words 23)))))) = true then
    kick (store (care ((lend m (round (m.words 43 + m.words 44) (m.words 23)) ((start - m.words 28) / m.words 25) 0 0).set 44
      (m.words 44 + 1) (by decide)) 96 6 start length (by decide)) 99 (place m (round (m.words 43 + m.words 44) (m.words 23)))
      (low start + if round (m.words 43 + m.words 44) (m.words 23) + 1 = m.words 23 then 2 else 0) 0 (high start) 0 (by decide)) 0x1c
    else refuse m) _
  refine choose_ends ?_ (fun c => ?_) (refuse_ends h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases d : (configOf w).data ≤ start.toNat
    rotate_left
    · exact ⟨fun c => absurd (by rw [← h.c_data]; exact UInt64.le_iff_toNat_le.mp c.1) d, fun c => absurd c.1 d⟩
    have hk := shareOf_toNat h d
    generalize (start - m.words 28) / m.words 25 = kk at hk ⊢
    generalize (configOf w).shareOf start.toNat = K at hk ⊢
    by_cases sh : K < (configOf w).shares
    rotate_left
    · exact ⟨fun c => absurd (by rw [← h.c_shares, ← hk]; exact UInt64.lt_iff_toNat_lt.mp c.2.1) sh, fun c => absurd c.2.1 sh⟩
    have K1 : K < 1024 := by omega
    have sp := (share_toNat h k hk K1).1
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, eq_iff, sp, h.c_data, h.c_shares, h.c_buffer, h.c_receives, h.g_receiving, hk]
    rw [← h.lent hk K1]
    cases lent m kk <;> simp
  have hk := shareOf_toNat h c.1
  generalize (start - m.words 28) / m.words 25 = kk at hk ⊢
  generalize (configOf w).shareOf start.toNat = K at hk c ⊢
  have K1 : K < 1024 := by omega
  obtain ⟨-, -, c3, -, -, c6⟩ := c
  have b3 := h.bounded.receive
  have i1 : (round (m.words 43 + m.words 44) (m.words 23)).toNat = OdoDrive.Gem.round (s.receive + s.receiving) (configOf w).receives :=
    round_toNat (by rw [UInt64.toNat_add, h.g_receive, h.g_receiving]; omega) h.c_receives
  have i2 := round_lt b3.1 c6
  generalize round (m.words 43 + m.words 44) (m.words 23) = i at i1 ⊢
  generalize OdoDrive.Gem.round (s.receive + s.receiving) (configOf w).receives = I at i1 i2 ⊢
  have r1 : (m.words 44 + 1).toNat = s.receiving + 1 := by rw [UInt64.toNat_add, h.g_receiving]; simp only [UInt64.reduceToNat]; omega
  have n1 : (i + 1).toNat = I + 1 := by rw [UInt64.toNat_add, i1]; simp only [UInt64.reduceToNat]; omega
  have pl := (h.place k i1 (by omega)).1
  have al : OdoDrive.Gem.low start.toNat + 2 < 2 ^ 32 := by
    have h1 := k.data.2
    have h2 := cb.2.2
    have : start.toNat % 64 = 0 := by
      rw [c3, Nat.add_mod, Nat.mul_mod, h1, h2]; simp
    unfold OdoDrive.Gem.low; omega
  have a1 : (low start + if i + 1 = m.words 23 then 2 else 0).toNat = OdoDrive.Gem.low start.toNat + if I + 1 = (configOf w).receives then 2 else 0 := by
    have t : (if i + 1 = m.words 23 then (2 : UInt64) else 0).toNat = if I + 1 = (configOf w).receives then 2 else 0 := by
      to_nat [n1, h.c_receives]; exact pick_toNat rfl rfl
    rw [UInt64.toNat_add, t, low_toNat]; split <;> omega
  have g := ((((lend_is h (by omega) i1 (by omega) hk K1 (lit 0) (lit 0)).receiving r1 (by omega)).clean (lit 96) (by decide) (hp := by decide)
    (t := ⟨start.toNat, length.toNat⟩) rfl rfl).store (lit 99) (by decide) (hp := by decide) pl a1 (lit 0) (high_toNat start) (lit 0)
    ⟨⟨by split <;> omega, by decide, high_lt start.toNat_lt⟩, by decide⟩)
  exact kick_ends g rfl (lit 0x1c) (by decide)

theorem sends_ends (h : Is w m s 96 [] n) (k : Known w) (ph : ¬ (s.phase ≠ OdoDrive.Gem.running ∨ most ≤ s.serial)) (start length : UInt64) :
    Ends w (.send ⟨start.toNat, length.toNat⟩) (sends m start length)
      (OdoDrive.Gem.submit (configOf w) s (.send ⟨start.toNat, length.toNat⟩)) := by
  have cn := k.counts
  have cb := k.buffer
  have cs := k.shares
  unfold sends OdoDrive.Gem.submit
  dsimp only
  rw [ite_eq_right ph]
  show Ends w _ (if (decide (14 ≤ length) && (decide (length ≤ 1514) && (decide (m.words 28 ≤ start) &&
    (decide ((start - m.words 28) / m.words 25 < m.words 26) &&
      (decide (start + length ≤ m.words 28 + m.words 25 * ((start - m.words 28) / m.words 25) + m.words 25) &&
        (!lent m ((start - m.words 28) / m.words 25) && decide (m.words 46 < m.words 24))))))) = true then
    kick (store (care (rest ((lend m (256 + round (m.words 45 + m.words 46) (m.words 24)) ((start - m.words 28) / m.words 25) length
      (later (now m) (m.words 27))).set 46 (m.words 46 + 1) (by decide))
      (if m.words 33 ≤ later (now m) 1000 then m.words 33 else later (now m) 1000)) 96 6 (start / unit m * unit m)
      ((start % unit m + length + (unit m - 1)) / unit m * unit m) (by decide)) 99 (place m (m.words 23 + round (m.words 45 + m.words 46) (m.words 24)))
      (low start) (32768 + length + if round (m.words 45 + m.words 46) (m.words 24) + 1 = m.words 24 then 1073741824 else 0) (high start) 1
      (by decide)) 0x21c
    else refuse m) _
  refine choose_ends ?_ (fun c => ?_) (refuse_ends h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    by_cases d : (configOf w).data ≤ start.toNat
    rotate_left
    · exact ⟨fun c => absurd (by rw [← h.c_data]; exact UInt64.le_iff_toNat_le.mp c.2.2.1) d, fun c => absurd c.1 d⟩
    have hk := shareOf_toNat h d
    have up : start.toNat < (configOf w).data + (configOf w).buffer * (configOf w).shareOf start.toNat + (configOf w).buffer := by
      unfold OdoDrive.Gem.Config.shareOf
      have := Nat.lt_mul_div_succ (start.toNat - (configOf w).data) (show 0 < (configOf w).buffer by omega)
      rw [Nat.mul_succ] at this; omega
    generalize (start - m.words 28) / m.words 25 = kk at hk ⊢
    generalize (configOf w).shareOf start.toNat = K at hk up ⊢
    by_cases sh : K < (configOf w).shares
    rotate_left
    · exact ⟨fun c => absurd (by rw [← h.c_shares, ← hk]; exact UInt64.lt_iff_toNat_lt.mp c.2.2.2.1) sh, fun c => absurd c.2.1 sh⟩
    by_cases len : 14 ≤ length.toNat ∧ length.toNat ≤ 1514
    rotate_left
    · exact ⟨fun c => absurd ⟨UInt64.le_iff_toNat_le.mp c.1, UInt64.le_iff_toNat_le.mp c.2.1⟩ len, fun c => absurd ⟨c.2.2.2.1, c.2.2.2.2.1⟩ len⟩
    have K1 : K < 1024 := by omega
    obtain ⟨sp, sp'⟩ := share_toNat h k hk K1
    have sb : (m.words 28 + m.words 25 * kk + m.words 25).toNat = (configOf w).data + (configOf w).buffer * K + (configOf w).buffer := by
      rw [UInt64.toNat_add, sp, h.c_buffer]; omega
    -- The share lies far enough from the end of all addresses that this sum does not go round.
    have both : (start + length).toNat = start.toNat + length.toNat := by
      have := Nat.mul_le_mul cb.2.1 (show K ≤ 1023 by omega)
      have := k.data.1
      rw [UInt64.toNat_add]; omega
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, sb, both, h.c_data, h.c_shares, h.c_sends, h.g_sending, hk, UInt64.reduceToNat]
    rw [← h.lent hk K1]
    cases lent m kk <;> simp <;> omega
  have hk := shareOf_toNat h c.1
  generalize (start - m.words 28) / m.words 25 = kk at hk ⊢
  generalize (configOf w).shareOf start.toNat = K at hk c ⊢
  have K1 : K < 1024 := by omega
  obtain ⟨-, -, -, c4, c5, -, c6⟩ := c
  have b3 := h.bounded.send
  have i1 : (round (m.words 45 + m.words 46) (m.words 24)).toNat = OdoDrive.Gem.round (s.send + s.sending) (configOf w).sends :=
    round_toNat (by rw [UInt64.toNat_add, h.g_send, h.g_sending]; omega) h.c_sends
  have i2 := round_lt b3.1 c6
  generalize round (m.words 45 + m.words 46) (m.words 24) = i at i1 ⊢
  generalize OdoDrive.Gem.round (s.send + s.sending) (configOf w).sends = I at i1 i2 ⊢
  have r1 : (m.words 46 + 1).toNat = s.sending + 1 := by rw [UInt64.toNat_add, h.g_sending]; simp only [UInt64.reduceToNat]; omega
  have n1 : (i + 1).toNat = I + 1 := by rw [UInt64.toNat_add, i1]; simp only [UInt64.reduceToNat]; omega
  have ky : (256 + i).toNat = 256 + I := by rw [UInt64.toNat_add, i1]; simp only [UInt64.reduceToNat]; omega
  have pi : (m.words 23 + i).toNat = (configOf w).receives + I := by rw [UInt64.toNat_add, i1, h.c_receives]; omega
  have pl := (h.place k pi (by omega)).1
  have a1 : (32768 + length + if i + 1 = m.words 24 then 1073741824 else 0).toNat =
      0x8000 + length.toNat + if I + 1 = (configOf w).sends then 2 ^ 30 else 0 := by
    have t : (if i + 1 = m.words 24 then (1073741824 : UInt64) else 0).toNat = if I + 1 = (configOf w).sends then 2 ^ 30 else 0 := by
      to_nat [n1, h.c_sends]; exact pick_toNat rfl rfl
    rw [UInt64.toNat_add, t, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; split <;> omega
  have du : (later (now m) (m.words 27)).toNat = OdoDrive.Gem.later s.now (configOf w).limit := by rw [later_now h, h.c_limit]
  have re : (if m.words 33 ≤ later (now m) 1000 then m.words 33 else later (now m) 1000).toNat = min s.rest (OdoDrive.Gem.later s.now 1000) :=
    min_toNat h.g_rest (later_now h 1000)
  have := start.toNat_lt
  have cu := h.c_unit
  have some := OdoDrive.Gem.unitOf_some (configOf w).memory.buffers
  generalize unit m = u at cu ⊢
  generalize OdoDrive.Gem.unitOf (configOf w).memory.buffers = U at cu some ⊢
  have e : u = 64 ∨ u = 128 ∨ u = 256 := by
    simp only [UInt64.toNat_inj.symm, UInt64.reduceToNat]; omega
  have u1 : (start / u * u).toNat = (OdoDrive.Gem.units U ⟨start.toNat, length.toNat⟩).start := by
    unfold OdoDrive.Gem.units
    subst cu
    rcases e with e | e | e <;> subst e <;> simp only [UInt64.toNat_mul, UInt64.toNat_div, UInt64.reduceToNat] <;> omega
  have u2 : ((start % u + length + (u - 1)) / u * u).toNat = (OdoDrive.Gem.units U ⟨start.toNat, length.toNat⟩).length := by
    unfold OdoDrive.Gem.units
    subst cu
    rcases e with e | e | e <;> subst e <;>
      simp only [UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat, UInt64.reduceSub] <;> omega
  have g := (((((lend_is h (length := length) (by omega) ky (by omega) hk K1 rfl du).sending r1 (by omega)).rest re).clean (lit 96) (by decide) (hp := by decide)
    (t := OdoDrive.Gem.units U ⟨start.toNat, length.toNat⟩) u1 u2).store (lit 99) (by decide) (hp := by decide) pl (low_toNat start) a1
    (high_toNat start) (lit 1) ⟨⟨low_lt _, by split <;> omega, high_lt start.toNat_lt⟩, by decide⟩)
  exact kick_ends g rfl (lit 0x21c) (by decide)

/-! ## Frames -/

theorem rests_none (s : State) : (OdoDrive.Gem.rests s).after [] [] = OdoDrive.Gem.rests s := rfl

theorem nextReceive_none (c : Config) (s : State) : (OdoDrive.Gem.nextReceive c s).after [] [] = OdoDrive.Gem.nextReceive c s := by
  unfold OdoDrive.Gem.nextReceive; split <;> rfl

theorem nextSend_none (c : Config) (s : State) : (OdoDrive.Gem.nextSend c s).after [] [] = OdoDrive.Gem.nextSend c s := by
  unfold OdoDrive.Gem.nextSend; split
  · exact nextReceive_none c s
  · rfl

theorem rests_ends (h : Is w m s e l n) (hn : ∀ s, tiding (configOf w) s q n = N) {p : UInt64} (hp : p.toNat ≤ 99) (he : p.toNat = e) :
    Ends w q (rests m p hp) ((OdoDrive.Gem.rests s).after l N) := by
  subst he
  have h3 : (p + 3).toNat = p.toNat + 3 := toNat_add_of_le (z := 3232) (by simp; omega)
  have h6 : (p + 6).toNat = p.toNat + 3 + 3 := (toNat_add_of_le (z := 3232) (by simp; omega)).trans rfl
  have g := settled_is h
  unfold rests OdoDrive.Gem.rests OdoDrive.Gem.Answer.after
  dsimp only
  have gs : ((settled m).words 46).toNat = s.sending := g.g_sending
  have gl : ((settled m).words 34).toNat = s.look := g.g_look
  have gn : ((now (settled m))).toNat = s.now := g.g_now
  to_nat [gs, gl, gn, decide_eq_true_eq]
  by_cases z : s.sending = 0
  · simp only [ite_eq_left z]
    by_cases t : s.look ≤ s.now
    · simp only [ite_eq_left t]
      exact (g.read rfl (by omega) (hp := by omega) (lit 8) (by decide)).finish h3 (by rw [hn]; rfl)
    · simp only [ite_eq_right t]
      exact g.finish rfl (by rw [hn]; simp)
  · simp only [ite_eq_right z]
    have g2 := g.write rfl (by omega) (hp := by omega) (lit 0) (lit 0x21c) (by decide) (by decide)
    by_cases t : s.look ≤ s.now
    · simp only [ite_eq_left t]
      exact (g2.read h3 (by omega) (hp := by omega) (lit 8) (by decide)).finish h6 (by rw [hn, List.append_assoc]; rfl)
    · simp only [ite_eq_right t]
      exact g2.finish h3 (by rw [hn]; rfl)

theorem nextReceive_ends (h : Is w m s e l n) (k : Known w) (hn : ∀ s, tiding (configOf w) s q n = N) {p : UInt64} (hp : p.toNat ≤ 99)
    (he : p.toNat = e) : Ends w q (nextReceive m p hp) ((OdoDrive.Gem.nextReceive (configOf w) s).after l N) := by
  subst he
  have h3 : (p + 3).toNat = p.toNat + 3 := toNat_add_of_le (z := 3232) (by simp; omega)
  have b := h.bounded.receive
  have cn := k.counts
  unfold nextReceive OdoDrive.Gem.nextReceive
  to_nat [h.g_receiving]
  by_cases z : s.receiving = 0
  · simp only [ite_eq_left z]; exact rests_ends h hn hp rfl
  · simp only [ite_eq_right z]
    exact (h.load rfl (by omega) (hp := by omega) (h.place k h.g_receive (by omega)).1 (lit 0) (by decide)).finish h3 (by rw [hn]; rfl)

theorem nextSend_ends (h : Is w m s e l n) (k : Known w) (hn : ∀ s, tiding (configOf w) s q n = N) {p : UInt64} (hp : p.toNat ≤ 99)
    (he : p.toNat = e) : Ends w q (nextSend m p hp) ((OdoDrive.Gem.nextSend (configOf w) s).after l N) := by
  subst he
  have h3 : (p + 3).toNat = p.toNat + 3 := toNat_add_of_le (z := 3232) (by simp; omega)
  have b := h.bounded.send
  have cn := k.counts
  unfold nextSend OdoDrive.Gem.nextSend
  to_nat [h.g_sending]
  by_cases z : s.sending = 0
  · simp only [ite_eq_left z]; exact nextReceive_ends h k hn hp rfl
  · simp only [ite_eq_right z]
    have i : (m.words 23 + m.words 45).toNat = (configOf w).receives + s.send := by rw [UInt64.toNat_add, h.c_receives, h.g_send]; omega
    exact (h.load rfl (by omega) (hp := by omega) (h.place k i (by omega)).1 (lit 1) (by decide)).finish h3 (by rw [hn]; rfl)

theorem bits_toNat (b : UInt64) : (b / 67108864 % 16).toNat = bits b.toNat 26 4 := by
  unfold bits; simp only [UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat]

theorem Is.either {b : Bool} {x y : M} {n' : Nat × Nat × Nat} (h1 : Is w x s e l n) (h2 : Is w y s e l n') :
    Is w (if b = true then x else y) s e l (if b = true then n else n') := by
  cases b
  · exact h2
  · exact h1

theorem loaded_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (k : Known w) (address first a b : UInt64) :
    Ends w q (loaded m address first a b) (OdoDrive.Gem.loaded (configOf w) s address.toNat [a.toNat, b.toNat] first.toNat) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  have no : ∀ s : State, tiding (configOf w) s q (0, n2) = [] := fun _ => rfl
  have bs := h.bounded.send
  have br := h.bounded.receive
  have cn := k.counts
  have cb := k.buffer
  have i1 : (m.words 23 + m.words 45).toNat = (configOf w).receives + s.send := by rw [UInt64.toNat_add, h.c_receives, h.g_send]; omega
  have p1 := (h.place k i1 (by omega)).1
  have p2 := (h.place k h.g_receive (by omega)).1
  unfold loaded OdoDrive.Gem.loaded
  to_nat [h.g_phase, h.g_sending, h.g_receiving, p1, p2, set_eq (v := b) (p := 2147483648) 31 rfl, set_eq (v := a) (p := 1) 0 rfl, bits_toNat]
  by_cases ph : ¬ s.phase = 4
  · simp only [ite_eq_left ph]; exact h.quiet rfl
  simp only [ite_eq_right ph]
  by_cases c1 : first.toNat = 1 ∧ ¬ s.sending = 0 ∧ address.toNat = (configOf w).place ((configOf w).receives + s.send)
  · simp only [ite_eq_left c1]
    by_cases o : ¬ bit b.toNat 31 = true
    · simp only [ite_eq_left o]; rw [← nextReceive_none]; exact nextReceive_ends h k no (by decide) (lit 96)
    simp only [ite_eq_right o]
    by_cases f : ¬ bits b.toNat 26 4 = 0
    · simp only [ite_eq_left f]; exact fail_ends h
    simp only [ite_eq_right f]
    have ky : (256 + m.words 45).toNat = 256 + s.send := by rw [UInt64.toNat_add, h.g_send]; simp only [UInt64.reduceToNat]; omega
    have sm : 256 + s.send < 512 := by omega
    have sh : (of m (256 + m.words 45) 1 (by decide) % 1024).toNat = (s.slots (256 + s.send)).share := by
      rw [UInt64.toNat_mod]; exact h.s_share ky sm
    have s1 : (s.slots (256 + s.send)).share < 1024 := by rw [← sh, UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
    have nx : (round (m.words 45 + 1) (m.words 24)).toNat = OdoDrive.Gem.round (s.send + 1) (configOf w).sends :=
      round_toNat (by rw [UInt64.toNat_add, h.g_send]; simp only [UInt64.reduceToNat]; omega) h.c_sends
    have nl : OdoDrive.Gem.round (s.send + 1) (configOf w).sends < (configOf w).sends := by unfold OdoDrive.Gem.round; split <;> omega
    have ls : (m.words 46 - 1).toNat = s.sending - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.g_sending]; simp only [UInt64.reduceToNat]; omega)), h.g_sending]; rfl
    have g := (((h.mark sh s1 (lit 0)).send nx nl).sending ls (by omega)).tell (k := 6) (h.s_ticket ky sm) (h.s_length ky sm)
    exact nextSend_ends g k (fun _ => rfl) (by decide) (lit 96)
  simp only [ite_eq_right c1]
  by_cases c2 : first.toNat = 0 ∧ ¬ s.receiving = 0 ∧ address.toNat = (configOf w).place s.receive
  rotate_left
  · simp only [ite_eq_right c2]; exact h.quiet rfl
  simp only [ite_eq_left c2]
  by_cases o : ¬ bit a.toNat 0 = true
  · simp only [ite_eq_left o]; rw [← rests_none]; exact rests_ends h no (by decide) (lit 96)
  simp only [ite_eq_right o]
  have sm : s.receive < 512 := by omega
  have sh : (of m (m.words 43) 1 (by decide) % 1024).toNat = (s.slots s.receive).share := by
    rw [UInt64.toNat_mod]; exact h.s_share h.g_receive sm
  have s1 : (s.slots s.receive).share < 1024 := by rw [← sh, UInt64.toNat_mod]; exact Nat.mod_lt _ (by decide)
  have nx : (round (m.words 43 + 1) (m.words 23)).toNat = OdoDrive.Gem.round (s.receive + 1) (configOf w).receives :=
    round_toNat (by rw [UInt64.toNat_add, h.g_receive]; simp only [UInt64.reduceToNat]; omega) h.c_receives
  have nl : OdoDrive.Gem.round (s.receive + 1) (configOf w).receives < (configOf w).receives := by unfold OdoDrive.Gem.round; split <;> omega
  have ls : (m.words 44 - 1).toNat = s.receiving - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.g_receiving]; simp only [UInt64.reduceToNat]; omega)), h.g_receiving]; rfl
  have g := ((h.mark sh s1 (lit 0)).receive nx nl).receiving ls (by omega)
  have st := (share_toNat h k sh s1).1
  have tk := h.s_ticket h.g_receive sm
  have cl : OdoDrive.Gem.claim b.toNat = ⟨set b 16384 && set b 32768, (b % 8192).toNat⟩ := by
    unfold OdoDrive.Gem.claim bits
    rw [set_eq (v := b) (p := 16384) 14 rfl, set_eq (v := b) (p := 32768) 15 rfl, UInt64.toNat_mod]; simp
  have ac := Ethernet.fits_eq (set b 16384 && set b 32768) (b % 8192) (m.words 25)
  rw [h.c_buffer, ← cl] at ac
  rw [ac]
  have t := (Is.either (b := Ethernet.fits (set b 16384 && set b 32768) (b % 8192) (m.words 25)) (g.tell (k := 6) (b := b % 8192) tk rfl)
    (g.tell (k := 5) tk (lit 0))).refresh (lit 96) (by decide) (hp := by decide) (t := (configOf w).share (s.slots s.receive).share) st h.c_buffer
  exact nextReceive_ends (N := closed (s.slots s.receive).ticket
      (if Ethernet.fits (set b 16384 && set b 32768) (b % 8192) (m.words 25) = true then some (b % 8192).toNat else none)) t k
    (fun _ => by split <;> rfl) (by decide) (lit 99)

end OdoDrive.Core.Gem
