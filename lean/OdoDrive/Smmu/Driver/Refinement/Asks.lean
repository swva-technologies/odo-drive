-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Refinement.Tables

/-!
# The core of an SMMU's driver: requests, answers and time

Each function of the core ends with the answer of the function of the specification that has the same name. The loop over the places is here.
-/

namespace OdoDrive.Core.Smmu

open OdoDrive.Smmu (Config State Slot Answer Job configOf stateOf tickets many)

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat}

theorem later_now (h : Is w m s e l n) (x : UInt64) : (later (now m) x).toNat = OdoDrive.Smmu.later s.now x.toNat := by
  rw [later_toNat]; unfold now; rw [Mem.get_eq]; exact congrArg (OdoDrive.Smmu.later · x.toNat) h.g_now

theorem bits_mod {v b : UInt64} (count : Nat) (hb : b.toNat = 2 ^ count) : (v % b).toNat = bits v.toNat 0 count := by
  unfold bits; rw [UInt64.toNat_mod, hb, Nat.pow_zero, Nat.div_one]

/-! ## Small steps -/

theorem stop_ends (h : Is w m s 96 [] n) (hs : s.Shaped) {p : UInt64} {F : Nat} (hf : p.toNat = F) (nd : F ≠ 5) {news : List (News Job)}
    (hn : tiding (configOf w) s q n = news) : Ends w q (stop m p) (OdoDrive.Smmu.stop s F news) :=
  (((((h.phase hf).rest (later_now h 1000)).due (lit never)).write (lit 96) (by decide) (hp := by decide) (lit 0x20)
    (lit 0) (by decide) (by decide)).read (lit 99) (by decide) (hp := by decide) (lit 0x24) (by decide)).finish (lit 102)
    ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun x => absurd x nd⟩ (by rw [← hn]; rfl)

theorem fail_ends (h : Is w m s 96 [] n) (hs : s.Shaped) : Ends w q (fail m) (OdoDrive.Smmu.fail (configOf w) s) :=
  stop_ends (h.tell (k := 3) h.g_since (lit 0)) hs (lit 9) (by decide) rfl

theorem resume_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (hs : s.Shaped) : Ends w q (resume m) (OdoDrive.Smmu.resume (configOf w) s) := by
  obtain ⟨_, _⟩ := n; cases hn
  have lm := later_now h (m.words 18)
  rw [h.c_limit] at lm
  have qu := h.queue
  exact ((((((((h.phase (lit 10)).bell (lit 0)).rest (later_now h 10)).due lm).write (lit 96) (by decide) (hp := by decide) (lit 0x98) (lit 0) (by decide)
    (by decide)).write (lit 99) (by decide) (hp := by decide) (lit 0x9c) (lit 0) (by decide) (by decide)).write (lit 102) (by decide) (hp := by decide)
    (lit 0x20) qu.1 (by decide) (by omega)).finish (lit 105)) ⟨hs.1, Nat.zero_le _, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun x => by cases x⟩ rfl

theorem flushed_ends (h : Is w m s e l n) (hs : s.Shaped) {p f : UInt64} (hp : p.toNat = e) (le : p.toNat ≤ 124) {F : Nat} (hf : f.toNat = F) (nd : F ≠ 5)
    {a : Answer} (ha : ({ s with phase := F, bell := 4 - s.bell, rest := OdoDrive.Smmu.later s.now 10, due := OdoDrive.Smmu.later s.now (configOf w).limit },
      l ++ [.write OdoDrive.Smmu.ordersEnd (4 - s.bell)], tiding (configOf w) s q n) = a) : Ends w q (flushed m p f le) a := by
  have b := hs.2.1
  have be : (4 - m.words 35).toNat = 4 - s.bell := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.g_bell]; exact b)), h.g_bell]; rfl
  have lm := later_now h (m.words 18)
  rw [h.c_limit] at lm
  have p3 : (p + 3).toNat = e + 3 := by rw [UInt64.toNat_add, hp]; simp only [UInt64.reduceToNat]; omega
  have g := ((((h.phase hf).bell be).rest (later_now h 10)).due lm)
  by_cases top : e + 3 ≤ 128
  rotate_left
  · omega
  exact (g.write hp top (hp := by omega) (lit 0x98) be (by decide) (by omega)).finish p3
    ⟨hs.1, by show 4 - s.bell ≤ 4; omega, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun x => absurd x nd⟩ ha

theorem begin_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (hs : s.Shaped) (k : (configOf w).Shaped) :
    Ends w q (begin_ m) (OdoDrive.Smmu.begin_ (configOf w) s) := by
  obtain ⟨_, _⟩ := n; cases hn
  have lm := later_now h (m.words 18)
  rw [h.c_limit] at lm
  obtain ⟨o1, o2⟩ := h.below k h.c_devices k.2.2.2.1.2
  have o3 : (configOf w).below (configOf w).devices % 4096 = 0 := by
    have k1 := k.1.2
    have d := k.2.2.1.1
    have : 2 ^ (configOf w).depth = 64 * 2 ^ ((configOf w).depth - 6) := by
      rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add]; congr 1; omega
    unfold Config.below; rw [this]; omega
  have lo : (low (below m (m.words 16)) + 2).toNat = OdoDrive.Smmu.low (configOf w).orders + 2 ∧ OdoDrive.Smmu.low (configOf w).orders + 2 < 2 ^ 32 := by
    have e : (low (below m (m.words 16))).toNat = OdoDrive.Smmu.low (configOf w).orders := by rw [low_toNat, o1]; rfl
    have b : OdoDrive.Smmu.low (configOf w).orders + 2 < 2 ^ 32 := by
      unfold OdoDrive.Smmu.low Config.orders; omega
    refine ⟨?_, b⟩
    rw [UInt64.toNat_add, e]; simp only [UInt64.reduceToNat]; omega
  have hi : (high (below m (m.words 16))).toNat = OdoDrive.Smmu.high (configOf w).orders ∧ OdoDrive.Smmu.high (configOf w).orders < 2 ^ 32 := by
    have e : (high (below m (m.words 16))).toNat = OdoDrive.Smmu.high (configOf w).orders := by rw [high_toNat, o1]; rfl
    exact ⟨e, high_lt (by unfold Config.orders; omega)⟩
  have tl : (low (m.words 8)).toNat = OdoDrive.Smmu.low (configOf w).table := by rw [low_toNat, h.c_table]
  have th : (high (m.words 8)).toNat = OdoDrive.Smmu.high (configOf w).table := by rw [high_toNat, h.c_table]
  have hw : (if m.words 17 = 1 then (0xd75 : UInt64) else 0).toNat = (if (configOf w).cached = true then 0xd75 else 0) := by
    simp only [h.c_cached]; exact pick_toNat rfl rfl
  have dp := k.2.2.1.2
  have qu := h.queue
  exact ((((((((((((((h.phase (lit 1)).bell (lit 0)).rest (later_now h 10)).due lm).write (lit 96) (by decide) (hp := by decide) (lit 0x28) hw (by decide)
    (by split <;> decide)).write (lit 99) (by decide) (hp := by decide) (lit 0x2c) (lit 4) (by decide) (by decide)).write (lit 102) (by decide) (hp := by decide) (lit 0x80) tl
    (by decide) (low_lt _)).write (lit 105) (by decide) (hp := by decide) (lit 0x84) th (by decide) (high_lt (h.c_table ▸ UInt64.toNat_lt _))).write (lit 108) (by decide)
    (hp := by decide) (lit 0x88) h.c_depth (by decide) (by omega)).write (lit 111) (by decide) (hp := by decide) (lit 0x90) lo.1 (by decide) lo.2).write (lit 114) (by decide)
    (hp := by decide) (lit 0x94) hi.1 (by decide) hi.2).write (lit 117) (by decide) (hp := by decide) (lit 0x98) (lit 0) (by decide) (by decide)).write (lit 120) (by decide)
    (hp := by decide) (lit 0x9c) (lit 0) (by decide) (by decide)).write (lit 123) (by decide) (hp := by decide) (lit 0x20) qu.1 (by decide) (by omega)).finish (lit 126)
    ⟨hs.1, Nat.zero_le _, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun x => by cases x⟩ rfl

theorem Is.idle (h : Is w m s e l n) : Is w (idle m) { s with phase := 4, rest := OdoDrive.Smmu.never, due := OdoDrive.Smmu.never } e l n :=
  ((h.phase (lit 4)).rest (lit never)).due (lit never)

/-! ## Requests -/

theorem refuse_ends (h : Is w m s 96 [] n) (hs : s.Shaped) : Ends w q (refuse m) (s, [], [.refused q]) :=
  (h.tell (k := 2) (lit 0) (lit 0)).quiet hs rfl

theorem meets_iff (a la b lb : UInt64) : meets a la b lb = true ↔ OdoDrive.Smmu.Meets a.toNat la.toNat b.toNat lb.toNat := by
  unfold meets OdoDrive.Smmu.Meets
  by_cases c : a ≤ b
  · rw [ite_eq_left c, ite_eq_left (UInt64.le_iff_toNat_le.mp c), decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ c]
  · have c' : ¬ a.toNat ≤ b.toNat := mt UInt64.le_iff_toNat_le.mpr c
    rw [ite_eq_right c, ite_eq_right c', decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]

theorem lendable_iff (h : Is w m s e l n) (a b : UInt64) : lendable m a b = true ↔ (configOf w).Lendable ⟨a.toNat, b.toNat⟩ := by
  unfold lendable Config.Lendable
  simp only [Bool.and_eq_true, decide_eq_true_eq, eq_iff, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat, h.c_data, h.c_size, UInt64.toNat_mod]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun c1 => and_congr_right fun c2 => ?_
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.c_data]; exact c1)),
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.c_size]; exact c2)), h.c_data, h.c_size]

theorem clashes_iff (h : Is w m s e l n) {key : UInt64} {K : Nat} (hK : key.toNat = K) (bK : K < 17) (stream a b c d : UInt64) :
    clashes m key stream a b c d = true ↔ (s.slots K).Clashes stream.toNat ⟨a.toNat, b.toNat⟩ ⟨c.toNat, d.toNat⟩ := by
  unfold clashes Slot.Clashes
  simp only [Bool.or_eq_true, decide_eq_true_eq, eq_iff, meets_iff, h.s_stream hK bK, h.s_start hK bK, h.s_length hK bK, h.s_data hK bK, h.s_size hK bK]

/-- One round less. -/
theorem less {left : UInt64} (h0 : left ≠ 0) : left.toNat ≠ 0 ∧ (left - 1).toNat = left.toNat - 1 := by
  have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  exact ⟨hl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))⟩

theorem Is.fill (h : Is w m s e l n) {key a b c d f g i : UInt64} {K : Nat} (hK : key.toNat = K) (bK : K < 17) :
    Is w (fill m key a b c d f g i) (s.put K ⟨a.toNat, b.toNat, c.toNat, d.toNat, f.toNat, g.toNat, i.toNat⟩) e l n := by
  have x := ((((((h.p_mark hK bK (v := a) rfl).p_stream hK bK (v := b) rfl).p_link hK bK (v := c) rfl).p_start hK bK (v := d) rfl).p_length hK bK (v := f)
    rfl).p_data hK bK (v := g) rfl).p_size hK bK (v := i) rfl
  simp only [put_put, put_same] at x
  exact x

theorem serial1 (h : Is w m s e l n) (hm : s.serial < many) : (m.words 37 + 1).toNat = s.serial + 1 := by
  unfold many at hm
  rw [UInt64.toNat_add, h.g_serial]; simp only [UInt64.reduceToNat]; omega

theorem accept_ends (h : Is w m s 96 [] n) (hs : s.Shaped) (k : (configOf w).Shaped) {key stream a b c d : UInt64} {K : Nat} (hK : key.toNat = K)
    (bK : K < (configOf w).devices) (hm : s.serial < many) (st : stream.toNat < 2 ^ (configOf w).depth) (l1 : (configOf w).Lendable ⟨a.toNat, b.toNat⟩)
    (l2 : (configOf w).Lendable ⟨c.toNat, d.toNat⟩) :
    Ends w (.lend stream.toNat ⟨a.toNat, b.toNat⟩ ⟨c.toNat, d.toNat⟩) (accept m key stream a b c d)
      ({ s.put K ⟨s.serial + 1, stream.toNat, 0, a.toNat, b.toNat, c.toNat, d.toNat⟩ with
          phase := 5, step := 0, rest := s.now, due := OdoDrive.Smmu.never, key := K, serial := s.serial + 1 }, [],
        [.accepted s.serial (.lend stream.toNat ⟨a.toNat, b.toNat⟩ ⟨c.toNat, d.toNat⟩)]) := by
  have bd := k.2.2.2.1.2
  have s1 := serial1 h hm
  have cn := (h.count k).2
  have g := (h.fill (key := key) (a := m.words 37 + 1) (b := stream) (c := 0) (d := a) (f := b) (g := c) (i := d) hK (by omega)).key hK
  rw [s1] at g
  refine (((((((g.far (lit 0)).phase (lit 5)).rest h.g_now).due (lit never)).serial s1).tell (k := 1) h.g_serial (lit 0)).quiet ?_ rfl)
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := l1
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := l2
  have k5 := k.2.2.2.2
  refine ⟨Nat.zero_le _, hs.2.1, by show K ≤ 16; omega, hm, ?_, fun _ => ?_⟩
  · show ((s.put K _).slots K).stream < _
    rw [put_same]; show stream.toNat < _; omega
  · show ((s.put K _).slots K).start ≤ _ ∧ (1 ≤ ((s.put K _).slots K).length ∧ ((s.put K _).slots K).length ≤ _) ∧ ((s.put K _).slots K).data ≤ _ ∧
      1 ≤ ((s.put K _).slots K).size ∧ ((s.put K _).slots K).size ≤ _
    rw [put_same]
    dsimp only at *
    omega

theorem free_succ (s : State) (n found : Nat) : s.free (n + 1) found = s.free n (if s.Taken n then found else n) := rfl
theorem find_succ (s : State) (stream n found : Nat) :
    s.find stream (n + 1) found = s.find stream n (if s.Taken n ∧ (s.slots n).stream = stream then n else found) := rfl

theorem lend_ends (h : Is w m s 96 [] n) (hs : s.Shaped) (k : (configOf w).Shaped) (hr : m.rounds = 0) (hd : (m.words 16).toNat ≤ 16)
    (stream a b c d : UInt64) : Ends w (.lend stream.toNat ⟨a.toNat, b.toNat⟩ ⟨c.toNat, d.toNat⟩) (lend m stream a b c d hd)
      (OdoDrive.Smmu.lend (configOf w) s stream.toNat ⟨a.toNat, b.toNat⟩ ⟨c.toNat, d.toNat⟩) := by
  have bd := k.2.2.2.1.2
  have g0 : (decide (m.get 30 (by decide) = 4) && (decide (m.get 37 (by decide) < 36028797018963968) && (decide (stream < (1 : UInt64) <<< m.get 15 (by decide)) &&
      (lendable m a b && (lendable m c d && !meets a b c d))))) = true ↔ s.phase = 4 ∧ s.serial < many ∧ stream.toNat < 2 ^ (configOf w).depth ∧
        (configOf w).Lendable ⟨a.toNat, b.toNat⟩ ∧ (configOf w).Lendable ⟨c.toNat, d.toNat⟩ ∧ ¬ OdoDrive.Smmu.Meets a.toNat b.toNat c.toNat d.toNat := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, lendable_iff h, meets_iff]
    to_nat [h.g_phase, h.g_serial, (h.count k).1]
  unfold lend OdoDrive.Smmu.lend
  dsimp only
  by_cases c0 : s.phase = 4 ∧ s.serial < many ∧ stream.toNat < 2 ^ (configOf w).depth ∧
        (configOf w).Lendable ⟨a.toNat, b.toNat⟩ ∧ (configOf w).Lendable ⟨c.toNat, d.toNat⟩ ∧ ¬ OdoDrive.Smmu.Meets a.toNat b.toNat c.toNat d.toNat
  rotate_left
  · rw [ite_eq_right (mt g0.mp c0), ite_eq_right (fun x => c0 ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩)]
    exact refuse_ends h hs
  rw [ite_eq_left (g0.mpr c0)]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := c0
  refine loop_rule
    (inv := fun left found _ _ m' => (m'.words = m.words ∧ m'.rounds + left.toNat ≤ 16) ∧ left.toNat ≤ (configOf w).devices ∧
      s.free left.toNat found.toNat = s.free (configOf w).devices (configOf w).devices ∧
      ∀ key, left.toNat ≤ key → key < (configOf w).devices → s.Taken key → ¬ (s.slots key).Clashes stream.toNat ⟨a.toNat, b.toNat⟩ ⟨c.toNat, d.toNat⟩)
    (result := fun r => Ends w _ r _) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left found _ _ m' h0 known ⟨⟨i1, i2⟩, i3, i4, i5⟩
    obtain ⟨hl, e1⟩ := less h0
    have g : Is w m'.tick s 96 [] n := h.same i1 (by show m'.rounds + 1 ≤ 16; omega)
    have bb : left.toNat - 1 < 17 := by omega
    have tk := g.taken e1 bb
    have cl := clashes_iff g e1 bb stream a b c d
    rw [show s.free left.toNat = s.free (left.toNat - 1 + 1) by congr 1; omega, free_succ] at i4
    by_cases x : s.Taken (left.toNat - 1)
    · rw [ite_eq_left (tk.mpr x)]
      rw [ite_eq_left x] at i4
      by_cases y : (s.slots (left.toNat - 1)).Clashes stream.toNat ⟨a.toNat, b.toNat⟩ ⟨c.toNat, d.toNat⟩
      · rw [ite_eq_left (cl.mpr y)]
        show Ends w _ _ _
        rw [ite_eq_right (fun z => z.2.2.2.2.2.2.2 _ (by omega) x y)]
        exact refuse_ends g hs
      · rw [ite_eq_right (mt cl.mp y)]
        refine ⟨⟨i1, by show m'.rounds + 1 + _ ≤ 16; omega⟩, by omega, by rw [e1]; exact i4, fun key k1 k2 k3 => ?_⟩
        by_cases z : key = left.toNat - 1
        · subst z; exact y
        · exact i5 key (by omega) k2 k3
    · rw [ite_eq_right (mt tk.mp x)]
      rw [ite_eq_right x] at i4
      refine ⟨⟨i1, by show m'.rounds + 1 + _ ≤ 16; omega⟩, by omega, by rw [e1]; exact i4, fun key k1 k2 k3 => ?_⟩
      by_cases z : key = left.toNat - 1
      · subst z; exact absurd k3 x
      · exact i5 key (by omega) k2 k3
  · intro found _ _ m' _ ⟨⟨i1, i2⟩, i3, i4, i5⟩
    have g : Is w m' s 96 [] n := h.same i1 (by simpa using i2)
    have fr : found.toNat = s.free (configOf w).devices (configOf w).devices := i4
    have t : found < m'.get 16 (by decide) ↔ s.free (configOf w).devices (configOf w).devices < (configOf w).devices := by to_nat [g.c_devices, fr]
    by_cases x : s.free (configOf w).devices (configOf w).devices < (configOf w).devices
    · rw [ite_eq_left (t.mpr x), ite_eq_left ⟨p1, p2, p3, p4, p5, p6, x, fun key k2 => i5 key (Nat.zero_le _) k2⟩]
      exact accept_ends g hs k fr x p2 p3 p4 p5
    · rw [ite_eq_right (mt t.mp x), ite_eq_right (fun y => x y.2.2.2.2.2.2.1)]
      exact refuse_ends g hs
  · refine ⟨⟨rfl, ?_⟩, ?_, ?_, fun key k1 k2 => ?_⟩
    · show m.rounds + (m.words 16).toNat ≤ 16; omega
    · show (m.words 16).toNat ≤ _; rw [h.c_devices]; exact Nat.le_refl _
    · show s.free (m.words 16).toNat (m.words 16).toNat = _; rw [h.c_devices]
    · have : (m.words 16).toNat ≤ key := k1
      rw [h.c_devices] at this; omega

theorem sever_ends (h : Is w m s 96 [] n) (hs : s.Shaped) (k : (configOf w).Shaped) {key stream : UInt64} {K : Nat} (hK : key.toNat = K)
    (bK : K < (configOf w).devices) (hp : s.phase = 4) (hm : s.serial < many) (st : stream.toNat < 2 ^ (configOf w).depth) (own : (s.slots K).stream = stream.toNat) :
    Ends w (.cut stream.toNat) (sever m key stream) (OdoDrive.Smmu.flushed (configOf w) { ({ s.put (configOf w).devices { Slot.empty with
        mark := s.serial + 1, stream := stream.toNat } with serial := s.serial + 1 }).relink K 1 with key := K } 8
      [.store ((configOf w).entry stream.toNat) [12] 0] [.accepted s.serial (.cut stream.toNat)]) := by
  have bd := k.2.2.2.1.2
  have s1 := serial1 h hm
  have cn := (h.count k).2
  have g := ((h.fill (a := m.words 37 + 1) (b := stream) (c := 0) (d := 0) (f := 0) (g := 0) (i := 0) h.c_devices (by omega)).p_link hK (by omega) (lit 1)).key hK
  rw [s1] at g
  have g := (g.serial s1).tell (k := 1) h.g_serial (lit 0)
  refine flushed_ends (g.single (g.entry k (x := stream) rfl (by omega)) (lit 12) (by decide)) ?_ (lit 100) (by decide) (lit 8) (by decide) rfl
  refine ⟨hs.1, hs.2.1, by show K ≤ 16; omega, hm, ?_, fun x => absurd (hp.symm.trans x) (by decide)⟩
  show (State.slots (State.put _ K _) K).stream < _
  rw [put_same]
  show (if K = (configOf w).devices then _ else s.slots K : Slot).stream < _
  rw [ite_eq_right (by omega), own]; omega

/-- What the loop of `find` leaves. -/
theorem find_rule (h : Is w m s 96 [] n) (hr : m.rounds = 0) (hd : (m.words 16).toNat ≤ 16) (stream : UInt64)
    (result : M → Prop) (go : UInt64 → M → M)
    (last : ∀ (found : UInt64) (m' : M), Is w m' s 96 [] n → m'.words = m.words →
      found.toNat = s.find stream.toNat (configOf w).devices (configOf w).devices → result (go found m')) : result (find m stream hd go) := by
  unfold find
  refine loop_rule
    (inv := fun left found _ _ m' => (m'.words = m.words ∧ m'.rounds + left.toNat ≤ 16) ∧
      s.find stream.toNat left.toNat found.toNat = s.find stream.toNat (configOf w).devices (configOf w).devices)
    (result := result) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left found _ _ m' h0 known ⟨⟨i1, i2⟩, i4⟩
    obtain ⟨hl, e1⟩ := less h0
    have g : Is w m'.tick s 96 [] n := h.same i1 (by show m'.rounds + 1 ≤ 16; omega)
    have bb : left.toNat - 1 < 17 := by omega
    have t : (taken m'.tick (left - 1) && decide (of m'.tick (left - 1) 1 (by decide) = stream)) = true ↔
        s.Taken (left.toNat - 1) ∧ (s.slots (left.toNat - 1)).stream = stream.toNat := by
      rw [Bool.and_eq_true, g.taken e1 bb, decide_eq_true_eq, eq_iff, g.s_stream e1 bb]
    rw [show s.find stream.toNat left.toNat = s.find stream.toNat (left.toNat - 1 + 1) by congr 1; omega, find_succ] at i4
    refine ⟨⟨i1, by show m'.rounds + 1 + _ ≤ 16; omega⟩, ?_⟩
    rw [e1, ← i4]
    congr 1
    simp only [t]
    exact pick_toNat e1 rfl
  · intro found _ _ m' _ ⟨⟨i1, i2⟩, i4⟩
    exact last found m' (h.same i1 (by simpa using i2)) i1 i4
  · refine ⟨⟨rfl, ?_⟩, ?_⟩
    · show m.rounds + (m.words 16).toNat ≤ 16; omega
    · show s.find _ (m.words 16).toNat (m.words 16).toNat = _; rw [h.c_devices]

/-- A place that was found is that of the stream. -/
theorem find_own (s : State) (stream : Nat) : ∀ n found, s.find stream n found = found ∨ (s.slots (s.find stream n found)).stream = stream := by
  intro n
  induction n with
  | zero => exact fun _ => .inl rfl
  | succ n ih =>
    intro found
    rw [find_succ]
    by_cases x : s.Taken n ∧ (s.slots n).stream = stream
    · rw [ite_eq_left x]
      rcases ih n with y | y
      · rw [y]; exact .inr x.2
      · exact .inr y
    · rw [ite_eq_right x]; exact ih found

theorem cut_ends (h : Is w m s 96 [] n) (hs : s.Shaped) (k : (configOf w).Shaped) (hr : m.rounds = 0) (hd : (m.words 16).toNat ≤ 16)
    (stream : UInt64) : Ends w (.cut stream.toNat) (cut m stream hd) (OdoDrive.Smmu.cut (configOf w) s stream.toNat) := by
  have bd := k.2.2.2.1.2
  have g0 : (decide (m.get 30 (by decide) = 4) && (decide (m.get 37 (by decide) < 36028797018963968) && decide (stream < (1 : UInt64) <<< m.get 15 (by decide)))) = true ↔
      s.phase = 4 ∧ s.serial < many ∧ stream.toNat < 2 ^ (configOf w).depth := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    to_nat [h.g_phase, h.g_serial, (h.count k).1]
  unfold cut OdoDrive.Smmu.cut
  dsimp only
  by_cases c0 : s.phase = 4 ∧ s.serial < many ∧ stream.toNat < 2 ^ (configOf w).depth
  rotate_left
  · rw [ite_eq_right (mt g0.mp c0), ite_eq_right (fun x => c0 ⟨x.1, x.2.1, x.2.2.1⟩)]
    exact refuse_ends h hs
  rw [ite_eq_left (g0.mpr c0)]
  obtain ⟨p1, p2, p3⟩ := c0
  refine find_rule h hr hd stream (fun r => Ends w _ r _) _ fun found m' g _ fo => ?_
  have ow := find_own s stream.toNat (configOf w).devices (configOf w).devices
  generalize s.find stream.toNat (configOf w).devices (configOf w).devices = F at fo ow ⊢
  by_cases x : F < (configOf w).devices
  · have t : (decide (found < m'.get 16 (by decide)) && decide (of m' found 2 (by decide) = 2)) = true ↔ F < (configOf w).devices ∧ (s.slots F).link = 2 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      to_nat [g.c_devices, fo, g.s_link fo (by omega)]
    by_cases y : (s.slots F).link = 2
    · rw [ite_eq_left (t.mpr ⟨x, y⟩), ite_eq_left ⟨p1, p2, p3, x, y⟩]
      exact sever_ends g hs k fo x p1 p2 p3 (ow.resolve_left (by omega))
    · rw [ite_eq_right (fun z => y (t.mp z).2), ite_eq_right (fun z => y z.2.2.2.2)]
      exact refuse_ends g hs
  · have t : ¬ (decide (found < m'.get 16 (by decide)) && decide (of m' found 2 (by decide) = 2)) = true := by
      intro z
      simp only [Bool.and_eq_true, decide_eq_true_eq] at z
      have z := UInt64.lt_iff_toNat_lt.mp z.1
      rw [Mem.get_eq] at z
      simp only [UInt64.reduceToNat, g.c_devices, fo] at z
      exact x z
    rw [ite_eq_right t, ite_eq_right (fun z => x z.2.2.2.1)]
    exact refuse_ends g hs

/-! ## What the SMMU says -/

theorem forgot_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (hs : s.Shaped) (k : (configOf w).Shaped) :
    Ends w q (forgot m) (OdoDrive.Smmu.forgot (configOf w) s) := by
  obtain ⟨_, _⟩ := n; cases hn
  have bd := k.2.2.2.1.2
  have bk := hs.2.2.1
  have kk := h.g_key
  have lm := later_now h (m.words 18)
  rw [h.c_limit] at lm
  have qu := h.queue
  unfold forgot OdoDrive.Smmu.forgot
  dsimp only
  to_nat [h.g_phase]
  by_cases p2 : s.phase = 2
  · rw [ite_eq_left p2, ite_eq_left p2]
    have q1 : (Smmu.queue m + 1).toNat = (configOf w).queue + 1 := by rw [UInt64.toNat_add, qu.1]; simp only [UInt64.reduceToNat]; omega
    exact ((((h.phase (lit 3)).rest (later_now h 10)).due lm).write (lit 96) (by decide) (hp := by decide) (lit 0x20) q1 (by decide) (by omega)).finish (lit 99)
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun x => by cases x⟩ rfl
  rw [ite_eq_right p2, ite_eq_right p2]
  by_cases p6 : s.phase = 6
  · rw [ite_eq_left p6, ite_eq_left p6]
    have g := h.p_link kk (by omega) (lit 1)
    refine flushed_ends (g.single (h.entry k (h.s_stream kk (by omega)) hs.2.2.2.2.1) (lit 13) (by decide)) ?_ (lit 100) (by decide) (lit 7) (by decide) rfl
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_, fun x => absurd (p6.symm.trans x) (by decide)⟩
    show ((s.put s.key _).slots s.key).stream < _
    rw [put_same]; exact hs.2.2.2.2.1
  rw [ite_eq_right p6, ite_eq_right p6]
  by_cases p7 : s.phase = 7
  · rw [ite_eq_left p7, ite_eq_left p7]
    refine (h.p_link kk (by omega) (lit 2)).idle.quiet ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_, fun x => by cases x⟩ rfl
    show ((s.put s.key _).slots s.key).stream < _
    rw [put_same]; exact hs.2.2.2.2.1
  rw [ite_eq_right p7, ite_eq_right p7]
  by_cases p8 : s.phase = 8
  · rw [ite_eq_left p8, ite_eq_left p8]
    have g := (h.p_mark kk (by omega) (lit 0)).p_mark h.c_devices (by omega) (lit 0)
    have e : (if (configOf w).devices = s.key then { s.slots s.key with mark := 0 } else s.slots (configOf w).devices : Slot) =
        (s.put s.key { s.slots s.key with mark := 0 }).slots (configOf w).devices := rfl
    have e' : { (s.put s.key { s.slots s.key with mark := UInt64.toNat 0 }).slots (configOf w).devices with mark := UInt64.toNat 0 } =
        ({ s.slots (configOf w).devices with mark := 0 } : Slot) := by
      show ({ (if (configOf w).devices = s.key then { s.slots s.key with mark := 0 } else s.slots (configOf w).devices : Slot) with mark := 0 } : Slot) = _
      split
      · next c => rw [c]
      · rfl
    rw [e'] at g
    refine ((g.tell (k := 5) (h.s_mark kk (by omega)) (h.s_mark h.c_devices (by omega))).idle).quiet
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_, fun x => by cases x⟩ rfl
    show (if s.key = (configOf w).devices then { s.slots (configOf w).devices with mark := 0 } else if s.key = s.key then { s.slots s.key with mark := 0 }
      else s.slots s.key : Slot).stream < _
    split
    · next c => rw [← c]; exact hs.2.2.2.2.1
    · rw [ite_eq_left rfl]; exact hs.2.2.2.2.1
  rw [ite_eq_right p8, ite_eq_right p8]
  by_cases p11 : s.phase = 11
  · rw [ite_eq_left p11, ite_eq_left p11]
    exact ((((((h.tell (k := 4) h.g_since (lit 0)).since h.g_serial).phase (lit 12)).rest (later_now h 10)).due (lit never)).write (lit 96) (by decide)
      (hp := by decide) (lit 0x20) (lit 0) (by decide) (by decide)).finish (lit 99)
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun x => by cases x⟩ rfl
  rw [ite_eq_right p11, ite_eq_right p11]
  exact h.quiet hs rfl

theorem heard_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (hs : s.Shaped) (k : (configOf w).Shaped) (register v : UInt64) :
    Ends w q (heard m register v) (OdoDrive.Smmu.heard (configOf w) s register.toNat v.toNat) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  have qu := h.queue
  have q1 : (Smmu.queue m + 1).toNat = (configOf w).queue + 1 := by rw [UInt64.toNat_add, qu.1]; simp only [UInt64.reduceToNat]; omega
  have b5 : (v % 32).toNat = bits v.toNat 0 5 := bits_mod 5 rfl
  have still : ∀ {s' : State}, s' = { s with phase := s'.phase, rest := s'.rest, due := s'.due } → s'.phase ≠ 5 → s'.Shaped := fun {s'} e nd => by
    rw [e]; exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun x => absurd x nd⟩
  unfold heard OdoDrive.Smmu.heard
  dsimp only
  to_nat [h.g_phase, h.g_bell, b5, qu.1, q1]
  by_cases r : register.toNat = 0x9c
  · rw [ite_eq_left r, ite_eq_left (show _ = OdoDrive.Smmu.ordersDone from r)]
    by_cases c : v.toNat = s.bell
    · rw [ite_eq_left c, ite_eq_left c]; exact forgot_ends h rfl hs k
    · rw [ite_eq_right c, ite_eq_right c]; exact h.quiet hs rfl
  rw [ite_eq_right r, ite_eq_right (show ¬ _ = OdoDrive.Smmu.ordersDone from r)]
  by_cases r' : register.toNat = 0x24
  rotate_left
  · rw [ite_eq_right r', ite_eq_right (show ¬ _ = OdoDrive.Smmu.controlDone from r')]; exact h.quiet hs rfl
  rw [ite_eq_left r', ite_eq_left (show _ = OdoDrive.Smmu.controlDone from r')]
  by_cases p1 : s.phase = 1
  · rw [ite_eq_left p1, ite_eq_left p1]
    by_cases c : bits v.toNat 0 5 = (configOf w).queue
    · rw [ite_eq_left c, ite_eq_left c]
      exact flushed_ends h hs (lit 96) (by decide) (lit 2) (by decide) rfl
    · rw [ite_eq_right c, ite_eq_right c]; exact h.quiet hs rfl
  rw [ite_eq_right p1, ite_eq_right p1]
  by_cases p3 : s.phase = 3
  · rw [ite_eq_left p3, ite_eq_left p3]
    by_cases c : bits v.toNat 0 5 = (configOf w).queue + 1
    · rw [ite_eq_left c, ite_eq_left c]; exact h.idle.quiet (still rfl (fun x => by cases x)) rfl
    · rw [ite_eq_right c, ite_eq_right c]; exact h.quiet hs rfl
  rw [ite_eq_right p3, ite_eq_right p3]
  by_cases p9 : s.phase = 9
  · rw [ite_eq_left p9, ite_eq_left p9]
    by_cases c : bits v.toNat 0 5 = 0
    · rw [ite_eq_left c, ite_eq_left c]; exact resume_ends h rfl hs
    · rw [ite_eq_right c, ite_eq_right c]; exact h.quiet hs rfl
  rw [ite_eq_right p9, ite_eq_right p9]
  by_cases p10 : s.phase = 10
  · rw [ite_eq_left p10, ite_eq_left p10]
    by_cases c : bits v.toNat 0 5 = (configOf w).queue
    · rw [ite_eq_left c, ite_eq_left c]
      exact flushed_ends h hs (lit 96) (by decide) (lit 11) (by decide) rfl
    · rw [ite_eq_right c, ite_eq_right c]; exact h.quiet hs rfl
  rw [ite_eq_right p10, ite_eq_right p10]
  by_cases p12 : s.phase = 12
  · rw [ite_eq_left p12, ite_eq_left p12]
    by_cases c : bits v.toNat 0 5 = 0
    · rw [ite_eq_left c, ite_eq_left c]
      exact (((h.far (lit 0)).phase (lit 0)).rest h.g_now).quiet
        ⟨Nat.zero_le _, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun x => by cases x⟩ rfl
    · rw [ite_eq_right c, ite_eq_right c]; exact h.quiet hs rfl
  · rw [ite_eq_right p12, ite_eq_right p12]; exact h.quiet hs rfl

/-! ## Time -/

theorem Is.further (h : Is w m s e l n) {x : UInt64} {N : Nat} (hx : x.toNat = N) (bN : N < 2 ^ 21) :
    Is w (further m x) { s with step := N + 1, rest := s.now, due := OdoDrive.Smmu.never } e l n :=
  ((h.far (by rw [UInt64.toNat_add, hx]; simp only [UInt64.reduceToNat]; omega)).rest h.g_now).due (lit never)

theorem prepare_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (hs : s.Shaped) (k : (configOf w).Shaped) (ph : s.phase = 0) :
    Ends w q (prepare m (m.words 31)) (if s.step < 2 ^ (configOf w).depth then ({ s with step := s.step + 1, rest := s.now, due := OdoDrive.Smmu.never },
        [.store ((configOf w).entry s.step) OdoDrive.Smmu.zeros 0], [])
      else if s.step = 2 ^ (configOf w).depth then ({ s with step := s.step + 1, rest := s.now, due := OdoDrive.Smmu.never },
        [.store (configOf w).orders OdoDrive.Smmu.flush 0], [])
      else OdoDrive.Smmu.begin_ (configOf w) s) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  obtain ⟨c1, c2⟩ := h.count k
  have b1 := hs.1
  have sh : s.step ≤ 2 ^ 20 → State.Shaped { s with step := s.step + 1, rest := s.now, due := OdoDrive.Smmu.never } := fun b =>
    ⟨Nat.succ_le_succ b, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, fun x => absurd (ph.symm.trans x) (by decide)⟩
  unfold prepare
  dsimp only
  to_nat [h.g_step, c1]
  by_cases x : s.step < 2 ^ (configOf w).depth
  · rw [ite_eq_left x, ite_eq_left x]
    exact ((h.further h.g_step (by omega)).store (h.entry k h.g_step (by omega)) rfl (by decide)).finish (lit 115) (sh (by omega)) rfl
  rw [ite_eq_right x, ite_eq_right x]
  by_cases y : s.step = 2 ^ (configOf w).depth
  · rw [ite_eq_left y, ite_eq_left y]
    exact ((h.further h.g_step (by omega)).store (h.below k h.c_devices k.2.2.2.1.2).1 rfl (by decide)).finish (lit 115) (sh (by omega)) rfl
  · rw [ite_eq_right y, ite_eq_right y]; exact begin_ends h rfl hs k

theorem kind_toNat (h : Is w m s e l n) (k : (configOf w).Shaped) : (kind m).toNat = (configOf w).kind ∧ (configOf w).kind < 2 ^ 32 := by
  have b := k.2.1
  have cd : ∀ R : Nat, (if R = 32 then 0 else if R = 36 then 1 else if R = 40 then 2 else if R = 42 then 3 else if R = 44 then 4 else 5) ≤ 5 := by
    intro R; repeat' split
    all_goals decide
  have t1 : (64 - m.words 12).toNat = 64 - (configOf w).memory.addressBits := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h.c_bits]; simp only [UInt64.reduceToNat]; omega)), h.c_bits]; rfl
  have t2 : (if m.words 17 = 1 then (0x3500 : UInt64) else 0).toNat = (if (configOf w).cached = true then 0x3500 else 0) := by
    simp only [h.c_cached]; exact pick_toNat rfl rfl
  have b2 : (if (configOf w).cached = true then 0x3500 else 0) ≤ 0x3500 := by split <;> decide
  unfold Config.kind DmaIsolation.Arm.SmmuV3.Chip.code
  have cd := cd (configOf w).chip.reach
  have t3 : (if m.words 13 = 32 then (0 : UInt64) else if m.words 13 = 36 then 1 else if m.words 13 = 40 then 2 else if m.words 13 = 42 then 3
      else if m.words 13 = 44 then 4 else 5).toNat = (if (configOf w).chip.reach = 32 then 0 else if (configOf w).chip.reach = 36 then 1
      else if (configOf w).chip.reach = 40 then 2 else if (configOf w).chip.reach = 42 then 3 else if (configOf w).chip.reach = 44 then 4 else 5) := by
    to_nat [h.c_reach]
    exact pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl (pick_toNat rfl rfl))))
  generalize hr : (if m.words 13 = 32 then (0 : UInt64) else if m.words 13 = 36 then 1 else if m.words 13 = 40 then 2 else if m.words 13 = 42 then 3
      else if m.words 13 = 44 then 4 else 5) = code at t3
  generalize hc : (if m.words 17 = 1 then (0x3500 : UInt64) else 0) = how at t2
  have e : kind m = 64 - m.words 12 + 0x40 + how + 65536 * code + 524288 := by rw [← hr, ← hc]; rfl
  rw [e]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, t1, t2, t3]
  omega

theorem enter_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (hs : s.Shaped) (k : (configOf w).Shaped) :
    Ends w q (enter m (m.words 36)) (OdoDrive.Smmu.flushed (configOf w) s 6
      [.store ((configOf w).entry (s.slots s.key).stream) ((configOf w).words s.key 12) 0] []) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  have bk := hs.2.2.1
  have kk := h.g_key
  obtain ⟨r1, r2⟩ := h.root k kk bk
  have kd := kind_toNat h k
  have k1 : (m.words 36 + 1).toNat = s.key + 1 := by rw [UInt64.toNat_add, kk]; simp only [UInt64.reduceToNat]; omega
  have hi := high_lt (a := (configOf w).root s.key) (by omega)
  refine flushed_ends (h.store (h.entry k (h.s_stream kk (by omega)) hs.2.2.2.2.1) (ws := (configOf w).words s.key 12) ?_ ?_) hs (lit 115) (by decide) (lit 6) (by decide) rfl
  · unfold Config.words
    simp only [low_toNat, high_toNat, r1, k1, kd.1]
    rfl
  · unfold Config.words
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by decide, by decide, by decide, by decide, by omega, kd.2, low_lt _, hi, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem passed_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (hs : s.Shaped) (k : (configOf w).Shaped) :
    Ends w q (passed m) (OdoDrive.Smmu.passed (configOf w) s) := by
  have hn' := hn
  obtain ⟨_, n2⟩ := n; cases hn'
  obtain ⟨r1, -, r2⟩ := h.roots k
  have pc : (64 * Smmu.roots m + 512).toNat = (configOf w).pieces := by
    unfold Config.pieces; rw [UInt64.toNat_add, UInt64.toNat_mul, r1]; simp only [UInt64.reduceToNat]; omega
  have pc' : (configOf w).pieces ≤ 1536 := by unfold Config.pieces; omega
  have du : m.get 34 (by decide) ≤ now m ↔ s.due ≤ s.now := by unfold now; to_nat [h.g_due, h.g_now]
  have dn : m.get 34 (by decide) = never ↔ s.due = OdoDrive.Smmu.never := by to_nat [h.g_due]; exact .rfl
  unfold passed OdoDrive.Smmu.passed
  dsimp only
  simp only [du, dn]
  to_nat [h.g_phase, pc, h.g_step]
  by_cases p4 : s.phase = 4
  · rw [ite_eq_left p4, ite_eq_left p4]; exact h.quiet hs rfl
  rw [ite_eq_right p4, ite_eq_right p4]
  by_cases p0 : s.phase = 0
  · rw [ite_eq_left p0, ite_eq_left p0]; exact prepare_ends h rfl hs k p0
  rw [ite_eq_right p0, ite_eq_right p0]
  by_cases p5 : s.phase = 5
  · rw [ite_eq_left p5, ite_eq_left p5]
    by_cases c : s.step < (configOf w).pieces
    · rw [ite_eq_left c, ite_eq_left c]
      have sm := hs.2.2.2.2.2 p5
      exact piece_ends (h.further h.g_step (by omega)) ⟨by show s.step + 1 ≤ _; omega, hs.2⟩ k h.g_key hs.2.2.1 h.g_step c ⟨sm.1, sm.2.1, sm.2.2.1, sm.2.2.2⟩ rfl
    · rw [ite_eq_right c, ite_eq_right c]; exact enter_ends h rfl hs k
  rw [ite_eq_right p5, ite_eq_right p5]
  have still : ∀ t, State.Shaped { s with rest := t } := fun _ => hs
  have last : ∀ t u, State.Shaped { s with rest := t, due := u } := fun _ _ => hs
  have ch : (decide (s.phase = 1) || (decide (s.phase = 3) || (decide (s.phase = 9) || (decide (s.phase = 10) || decide (s.phase = 12))))) = true ↔
      OdoDrive.Smmu.Changing s.phase := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; rfl
  simp only [ch]
  by_cases p9 : OdoDrive.Smmu.Changing s.phase
  · rw [ite_eq_left p9, ite_eq_left p9]
    have la : (decide (s.due ≤ s.now) || decide (s.due = OdoDrive.Smmu.never)) = true ↔ s.due ≤ s.now ∨ s.due = OdoDrive.Smmu.never := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
    simp only [la]
    by_cases c : s.due ≤ s.now ∨ s.due = OdoDrive.Smmu.never
    · rw [ite_eq_left c, ite_eq_left c]
      exact ((h.rest (later_now h 1000)).due (lit never)).ask (last _ _) (lit 0x24) (by decide) rfl
    · rw [ite_eq_right c, ite_eq_right c]
      exact (h.rest (later_now h 10)).ask (still _) (lit 0x24) (by decide) rfl
  rw [ite_eq_right p9, ite_eq_right p9]
  by_cases c : s.due ≤ s.now
  · rw [ite_eq_left c, ite_eq_left c]
    by_cases l : s.phase < 9
    · rw [ite_eq_left l, ite_eq_left l]; exact fail_ends h hs
    · rw [ite_eq_right l, ite_eq_right l]; exact stop_ends h hs (lit 9) (by decide) rfl
  rw [ite_eq_right c, ite_eq_right c]
  exact (h.rest (later_now h 10)).ask (still _) (lit 0x9c) (by decide) rfl

theorem tick_ends (h : Is w m s 96 [] n) (hn : n.1 = 0) (hs : s.Shaped) (k : (configOf w).Shaped) (late : UInt64) :
    Ends w q (tick m late) (OdoDrive.Smmu.tick (configOf w) s late.toNat) := by
  have t : (if now m < late then late else now m).toNat = max late.toNat s.now := by
    unfold now
    to_nat [h.g_now]
    split
    · omega
    · rw [h.g_now]; omega
  exact passed_ends (h.clock t) hn hs k

end OdoDrive.Core.Smmu
