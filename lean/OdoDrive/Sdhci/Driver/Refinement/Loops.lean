-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Refinement.Steps

/-!
# The SD card driver's core: the loops that write lists

`boards` lists what the board part wants written, and `care` one action for each lent buffer.
-/

set_option linter.unusedSimpArgs false

namespace OdoDrive.Core.Sdhci

open OdoDrive.Core.Actions (Listed)

open OdoDrive.Actions (encode Fits)

open OdoDrive.Sdhci (Config State Phase Stage Answer Job stateIn configOf loanOf Shaped spans levelOf)

variable {m : M} {s : State}

/-- The words that no list has. -/
def Low (j : Nat) : Prop := j < 640

/-- The low words but the core's own. -/
def Rest (j : Nat) : Prop := j < 640 ∧ j ≠ 44

theorem one_more {n i : UInt64} (h : i.toNat < n.toNat) : (i + 1).toNat = i.toNat + 1 := by
  have := n.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

/-- What the board part wants written. -/
def boardList (w : Nat → UInt64) (n : Nat) : List Action :=
  (List.range n).map fun i => .board ((w (96 + i)).toNat / 2 ^ 32) ((w (96 + i)).toNat % 2 ^ 32)

theorem boardList_succ (w : Nat → UInt64) (n : Nat) :
    boardList w (n + 1) = boardList w n ++ [.board ((w (96 + n)).toNat / 2 ^ 32) ((w (96 + n)).toNat % 2 ^ 32)] := by
  simp [boardList, List.range_succ]

theorem boards_list (m : M) (n : UInt64) (h : n.toNat ≤ 8) :
    Same Rest m (boards m n h) ∧ ((boards m n h).words 44).toNat = 640 + 3 * n.toNat ∧
      Draft (boards m n h) (640 + 3 * n.toNat) (boardList m.words n.toNat) ∧
      (boards m n h).rounds ≤ m.rounds + n.toNat := by
  unfold boards
  split
  · next h0 =>
    subst h0
    exact ⟨Same.rfl.set _ _ (by simp [Rest]), by simp, (draft_nil m).set _ _ (by decide), Nat.le_refl _⟩
  · next h0 =>
    have hn : n.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    refine loop_rule
      (inv := fun left i place _ m' => Same Rest m m' ∧ left.toNat = n.toNat - i.toNat ∧ i.toNat < n.toNat ∧
        place.toNat = 640 + 3 * i.toNat ∧ Draft m' place.toNat (boardList m.words i.toNat) ∧
        m'.rounds + left.toNat = m.rounds + n.toNat)
      (result := fun m' => Same Rest m m' ∧ (m'.words 44).toNat = 640 + 3 * n.toNat ∧
        Draft m' (640 + 3 * n.toNat) (boardList m.words n.toNat) ∧ m'.rounds ≤ m.rounds + n.toNat)
      ?_ ?_ _ _ _ _ _ _ ⟨Same.rfl, by simp, by simp; omega, by simp, draft_nil m, rfl⟩
    · rintro left i place d m' h0 k ⟨h1, h2, h3, h4, h5, h6⟩
      have hl : left.toNat ≠ 0 := by omega
      have hd : (left - 1).toNat = left.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
      have e1 : (96 + i).toNat = 96 + i.toNat := toNat_add_of_le (z := 1432) (by simp; omega)
      have e2 := one_more h3
      have e3 : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 1432) (by simp; omega)
      have hw : m'.words (96 + i.toNat) = m.words (96 + i.toNat) := h1 _ ⟨by omega, by omega⟩
      have hx := (m.words (96 + i.toNat)).toNat_lt
      have dr := (h5.same (m' := m'.tick) fun _ _ _ => rfl).put
        (w := 5 + 4294967296 * (m.words (96 + i.toNat) / 4294967296)) (a := m.words (96 + i.toNat) % 4294967296) (b := 0)
        (.board ((m.words (96 + i.toNat)).toNat / 2 ^ 32) ((m.words (96 + i.toNat)).toNat % 2 ^ 32)) (hp := by omega)
        ⟨by omega, by omega⟩ (by
          rw [word_toNat (by decide) (by rw [UInt64.toNat_div]; simp; omega)]
          simp [encode, OdoDrive.Actions.first, UInt64.toNat_div, UInt64.toNat_mod])
      rw [← boardList_succ] at dr
      have sm : Same Rest m (put m'.tick place (5 + 4294967296 * (m.words (96 + i.toNat) / 4294967296))
          (m.words (96 + i.toNat) % 4294967296) 0 (by omega)) :=
        Same.put (m' := m'.tick) (hp := by omega) (fun j hj => h1 j hj) _ _ _ _ fun j hj => by have := hj.1; omega
      simp only [Mem.get_eq, e1]
      rw [show m'.tick.words (96 + i.toNat) = _ from hw]
      by_cases hlast : i + 1 < n
      · rw [dite_eq_left hlast]
        rw [UInt64.lt_iff_toNat_lt, e2] at hlast
        refine ⟨sm, by omega, by omega, by omega, ?_, ?_⟩
        · rw [e2]; exact dr.move e3.symm
        · show m'.rounds + 1 + (left - 1).toNat = _; omega
      · rw [dite_eq_right hlast]
        rw [UInt64.lt_iff_toNat_lt, e2] at hlast
        have en : n.toNat = i.toNat + 1 := by omega
        refine ⟨sm.set _ _ (by simp [Rest]), ?_, ?_, ?_⟩
        · simp; omega
        · rw [en]; exact (dr.move (by omega)).set _ _ (by decide)
        · show m'.rounds + 1 ≤ _; omega
    · rintro i place d m' - ⟨-, h2, h3, -⟩
      simp at h2; omega

/-- One action for each of some buffers. -/
def careList (act : Span → Action) (w : Nat → UInt64) (n : Nat) : List Action := (spans w 128 n).map act

theorem careList_succ (act : Span → Action) (w : Nat → UInt64) (n : Nat) :
    careList act w (n + 1) = careList act w n ++
      [act ⟨(w (128 + 2 * n)).toNat, (w (128 + 2 * n + 1)).toNat⟩] := by
  simp [careList, spans, List.range_succ]

theorem care_list (m : M) (kind n place : UInt64) (h : n.toNat ≤ 128 ∧ place.toNat ≤ 1040) (act : Span → Action)
    (hk : ∀ a b : UInt64, encode (act ⟨a.toNat, b.toNat⟩) = [kind.toNat, a.toNat, b.toNat] ∧
      Fits (act ⟨a.toNat, b.toNat⟩)) {l : List Action} (d : Draft m place.toNat l) :
    Same Low m (care m kind n place h) ∧
      Draft (care m kind n place h) (place.toNat + 3 * n.toNat) (l ++ careList act m.words n.toNat) ∧
      (care m kind n place h).rounds ≤ m.rounds + n.toNat ∧
      ∀ j, j < place.toNat → (care m kind n place h).words j = m.words j := by
  have hp := d.place.1
  unfold care
  split
  · next h0 =>
    subst h0
    exact ⟨Same.rfl, by simpa [careList, spans] using d, Nat.le_refl _, fun _ _ => rfl⟩
  · next h0 =>
    have hn : n.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    refine loop_rule
      (inv := fun left i at_ _ m' => (∀ j, j < place.toNat → m'.words j = m.words j) ∧
        left.toNat = n.toNat - i.toNat ∧ i.toNat < n.toNat ∧ at_.toNat = place.toNat + 3 * i.toNat ∧
        Draft m' at_.toNat (l ++ careList act m.words i.toNat) ∧ m'.rounds + left.toNat = m.rounds + n.toNat)
      (result := fun m' => Same Low m m' ∧ Draft m' (place.toNat + 3 * n.toNat) (l ++ careList act m.words n.toNat) ∧
        m'.rounds ≤ m.rounds + n.toNat ∧ ∀ j, j < place.toNat → m'.words j = m.words j)
      ?_ ?_ _ _ _ _ _ _ ⟨fun _ _ => rfl, by simp, by simp; omega, by simp, by simpa [careList, spans] using d, rfl⟩
    · rintro left i at_ x m' h0 k ⟨h1, h2, h3, h4, h5, h6⟩
      have hd : (left - 1).toNat = left.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl
      have p := place_two (base := 128) (i := i) (by decide) (by omega)
      have e2 := one_more h3
      have e3 : (at_ + 3).toNat = at_.toNat + 3 := toNat_add_of_le (z := 1432) (by simp; omega)
      simp only [UInt64.reduceToNat] at p
      have w1 : m'.words (128 + 2 * i.toNat) = m.words (128 + 2 * i.toNat) := h1 _ (by omega)
      have w2 : m'.words (128 + 2 * i.toNat + 1) = m.words (128 + 2 * i.toNat + 1) := h1 _ (by omega)
      have dr := (h5.same (m' := m'.tick) fun _ _ _ => rfl).put (w := kind)
        (a := m.words (128 + 2 * i.toNat)) (b := m.words (128 + 2 * i.toNat + 1))
        (act ⟨(m.words (128 + 2 * i.toNat)).toNat, (m.words (128 + 2 * i.toNat + 1)).toNat⟩) (hp := by omega)
        (hk _ _).2 (hk _ _).1
      rw [List.append_assoc, ← careList_succ] at dr
      have sm : ∀ j, j < place.toNat → (put m'.tick at_ kind (m.words (128 + 2 * i.toNat))
          (m.words (128 + 2 * i.toNat + 1)) (by omega)).words j = m.words j := fun j hj => by
        rw [put_low (by omega)]; exact h1 j hj
      simp only [Mem.get_eq, p.1, p.2]
      rw [show m'.tick.words (128 + 2 * i.toNat) = _ from w1, show m'.tick.words (128 + 2 * i.toNat + 1) = _ from w2]
      by_cases hlast : i + 1 < n
      · rw [dite_eq_left hlast]
        rw [UInt64.lt_iff_toNat_lt, e2] at hlast
        refine ⟨sm, by omega, by omega, by omega, ?_, ?_⟩
        · rw [e2]; exact dr.move e3.symm
        · show m'.rounds + 1 + (left - 1).toNat = _; omega
      · rw [dite_eq_right hlast]
        rw [UInt64.lt_iff_toNat_lt, e2] at hlast
        have en : n.toNat = i.toNat + 1 := by omega
        refine ⟨fun j hj => sm j (Nat.lt_of_lt_of_le hj hp), ?_, ?_, sm⟩
        · rw [en]; exact dr.move (by omega)
        · show m'.rounds + 1 ≤ _; omega
    · rintro i place d m' - ⟨-, h2, h3, -⟩
      simp at h2; omega

/-! ## The setup after a reset -/

theorem spec_board (m : M) : (configOf m.words).board.map (fun (r, v) => Action.board r v) =
    boardList m.words (m.words 17).toNat := by
  simp [configOf, boardList]

theorem boardList_congr {m m' : M} (h : Shaped m.words) (f : Same Fixed m m') :
    boardList m'.words (m.words 17).toNat = boardList m.words (m.words 17).toNat := by
  have := h.2.2.2.1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [f _ (by unfold Fixed; omega)]

theorem setUp_does (h : Shows m s) (h0 : m.words 41 = 0) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) :
    Does m (setUp m h17) (OdoDrive.Sdhci.setUp (configOf m.words) s) job 8 := by
  have hk : m.words 33 = 0 ↔ s.loan = none := by
    rw [← h.loan, ← UInt64.toNat_inj]
    unfold loanOf
    split <;> simp_all
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = freed m := ⟨_, rfl⟩
  have a1 : Same Fixed m m1 ∧ m1.rounds = m.rounds ∧ Shows m1 (OdoDrive.Sdhci.setUp (configOf m.words) s).1 ∧
      OdoDrive.Sdhci.newsOf m1.words job = (OdoDrive.Sdhci.setUp (configOf m.words) s).2.2 := by
    subst hm1
    unfold freed wake phase news OdoDrive.Sdhci.setUp
    simp only [Mem.get_eq, UInt64.reduceToNat]
    have hv : levelOf (if m.words 47 = 1 ∧ m.words 39 % 4 < 3 then (1 : UInt64) else 0).toNat =
        if (configOf m.words).low = true ∧ s.strikes < 3 then .asking else .high := by
      have a : m.words 39 % 4 < 3 ↔ s.strikes < 3 := by
        rw [← h.strikes, UInt64.lt_iff_toNat_lt, UInt64.toNat_mod]; exact Iff.rfl
      have b : (configOf m.words).low = true ↔ m.words 47 = 1 := by simp [configOf]
      simp only [a, b]
      split <;> rfl
    by_cases hl : m.words 33 = 0
    · have hl' := hk.mp hl
      simp only [hl, hl', ite_true]
      refine ⟨by same, rfl, by state h; all_goals first
        | exact hv
        | simp [hl', h.loan, loanOf, hl], ?_⟩
      simp [OdoDrive.Sdhci.newsOf, h0]
    · have hl' := mt hk.mpr hl
      simp only [hl, ite_false]
      refine ⟨by same, rfl, by state h; all_goals exact hv, ?_⟩
      rw [ite_eq_left (Option.isSome_iff_ne_none.mpr hl')]
      simp [OdoDrive.Sdhci.newsOf, h.next]
  obtain ⟨f1, r1, s1, n1⟩ := a1
  obtain ⟨b1, b2, b3, b4⟩ := boards_list m1 (m.get 17 (by decide)) h17
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = boards m1 (m.get 17 (by decide)) h17 := ⟨_, rfl⟩
  rw [← hm2] at b1 b2 b3 b4
  have hn : (m.words 17).toNat ≤ 8 := h17
  have f2 : Same Fixed m m2 := f1.trans (b1.less fun j hj => by unfold Rest; unfold Fixed at hj; omega)
  have s2 := s1.through (b1.less fun j hj => by unfold Rest; unfold Fixed at hj; omega)
    (b1.less fun j hj => by unfold Rest; unfold Own at hj; omega)
  have c2 : configOf m2.words = configOf m.words := config_congr h.shaped f2
  unfold setUp
  simp only
  rw [← hm1, ← hm2]
  obtain ⟨e, he⟩ : ∃ e, m2.get 44 (by decide) = e := ⟨_, rfl⟩
  rw [he]
  have he : m2.words 44 = e := he
  simp only [Mem.get_eq, UInt64.reduceToNat, he] at b2 b3 b4
  have hle : e ≤ 700 := by rw [UInt64.le_iff_toNat_le]; simp; omega
  unfold settings
  simp only
  rw [dite_eq_left hle]
  have k : ∀ n : UInt64, n.toNat ≤ 24 → (e + n).toNat = e.toNat + n.toNat := fun n hn =>
    toNat_add_of_le (z := 1432) (by simp; omega)
  have k3 := k 3 (by decide); have k6 := k 6 (by decide); have k9 := k 9 (by decide)
  have k12 := k 12 (by decide); have k15 := k 15 (by decide); have k18 := k 18 (by decide)
  have k21 := k 21 (by decide); have k24 := k 24 (by decide)
  simp only [UInt64.reduceToNat] at k3 k6 k9 k12 k15 k18 k21 k24
  have wc := control_eq m2
  have wc' : (control m2).toNat ≤ 24 := by unfold control; split <;> decide
  obtain ⟨d, d'⟩ := divided_toNat (slow m2)
  rw [slow_eq s2] at d d'
  have wd : (divided (slow m2) + 1).toNat = OdoDrive.Sdhci.divided (OdoDrive.Sdhci.slow (configOf m2.words)) + 1 := by
    rw [UInt64.toNat_add, d]; simp; omega
  have ws : (if m2.words 47 = 1 then (0 : UInt64) else 0x0f).toNat =
      (if (configOf m.words).low = true then 0 else 0x0f) ∧
      (if m2.words 47 = 1 then (0 : UInt64) else 0x0f).toNat < 2 ^ 32 := by
    have b : (configOf m.words).low = true ↔ m2.words 47 = 1 := by rw [← c2]; simp [configOf]
    simp only [b]
    split <;> decide
  have d1 := (b3.move b2.symm).w 0x2e 0x0e (e + 3) (by omega) k3 (by decide) (by decide)
  have d2 := d1.w 0x29 (if m2.words 47 = 1 then 0 else 0x0f) (e + 6) (by omega) (by omega) (by decide) ws.2
  have d3 := d2.w 0x28 (control m2) (e + 9) (by omega) (by omega) (by decide) (by omega)
  have d4 := d3.w 0x34 0x23 (e + 12) (by omega) (by omega) (by decide) (by decide)
  have d5 := d4.w 0x36 0x3ff (e + 15) (by omega) (by omega) (by decide) (by decide)
  have d6 := d5.w 0x3a 0x3ff (e + 18) (by omega) (by omega) (by decide) (by decide)
  have d7 := d6.w 0x2c (divided (slow m2) + 1) (e + 21) (by omega) (by omega) (by decide) (by omega)
  have d8 := d7.r 0x2c (e + 24) (by omega) (by omega) (by decide)
  rw [wc, wd, ws.1, c2, boardList_congr h.shaped f1, ← spec_board] at d8
  refine ⟨f2.trans (by same), s2.through (by same) (by same), lists d8 ?_, ?_, ?_⟩
  · simp only [List.append_assoc]; rfl
  · rw [← n1]
    refine news_congr fun j hj => ?_
    have t2 : Same Told m1 m2 := b1.less fun j hj => by unfold Rest; unfold Told at hj; omega
    exact (t2.trans (by same)) j hj
  · show m2.rounds ≤ _; omega

/-! ## The end of a request -/

/-- The kind of a loan, and the count of its buffers. -/
theorem loan_kind (h : Shows m s) :
    (m.words 33 = 1 → s.loan = some (.read (m.words 34).toNat (m.words 35).toNat (spans m.words 128 (m.words 36).toNat))) ∧
    (m.words 33 = 2 → s.loan = some (.write (m.words 34).toNat (m.words 35).toNat (spans m.words 128 (m.words 36).toNat))) ∧
    (m.words 33 ≠ 1 → m.words 33 ≠ 2 → s.loan = none ∨ s.loan = some .flush) := by
  rw [← h.loan]
  unfold loanOf
  refine ⟨fun e => by rw [e]; rfl, fun e => by rw [e]; rfl, fun h1 h2 => ?_⟩
  have h1 : (m.words 33).toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
  have h2 : (m.words 33).toNat ≠ 2 := fun e => h2 (UInt64.toNat_inj.mp e)
  dsimp only
  split
  · exact .inl rfl
  · next e => exact absurd e h1
  · next e => exact absurd e h2
  · exact .inr rfl

theorem cached_iff (m : M) : OdoDrive.Sdhci.Sharing.cached (configOf m.words).memory.buffers = true ↔ m.words 10 ≠ 0 := by
  simp only [configOf, sharingOf]
  rw [ne_eq, ← UInt64.toNat_inj]
  split <;> simp_all [OdoDrive.Sdhci.Sharing.cached]

/-- What `closed` leaves. -/
theorem closed_does (h : Shows m s) (job : Job) :
    Same Fixed m (closed m) ∧ Shows (closed m) { s with phase := .ready, loan := none, wake := OdoDrive.Sdhci.never } ∧
      Draft (closed m) (643 : UInt64).toNat [.write 0x30 0x33] ∧
      OdoDrive.Sdhci.newsOf (closed m).words job =
        [.finished (s.next - 1) (some (512 * (m.words 35).toNat)), .returned (s.next - 1)] ∧
      (closed m).rounds = m.rounds ∧ (∀ j, 34 ≤ j ∧ j ≤ 36 ∨ 128 ≤ j ∧ j < 384 → (closed m).words j = m.words j) := by
  unfold closed clear news wake phase
  refine ⟨by same, by state h, ?_, ?_, rfl, ?_⟩
  · have d := Draft.w (((((((draft m).set 43 (512 * m.get 35 (by decide)) (hi := by decide) (by decide)).set 33 0
      (hi := by decide) (by decide)).set 18 15 (hi := by decide) (by decide)).set 21 never (hi := by decide)
      (by decide)).set 41 4 (hi := by decide) (by decide)).set 42 (last (m.get 23 (by decide))) (hi := by decide)
      (by decide)) 0x30 0x33 643 (by decide) rfl (by decide) (by decide)
    exact d
  · simp [OdoDrive.Sdhci.newsOf, write, h.next]; have := h.few; omega
  · intro j hj
    have hj' : j < 640 := by omega
    simp only [write]
    rw [put_low (by simpa using hj')]
    simp only [Mem.words_set, UInt64.reduceToNat]
    repeat rw [ite_eq_right (by omega)]

theorem succeed_does (h : Shows m s) (h0 : m.words 41 = 0) (job : Job)
    (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (succeed m h36) (OdoDrive.Sdhci.succeed (configOf m.words) s) job 128 := by
  obtain ⟨k1, k2, k3⟩ := loan_kind h
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := closed_does h job
  have cached := cached_iff m
  unfold succeed OdoDrive.Sdhci.succeed
  simp only
  split
  · next hk =>
    rw [k1 hk]
    dsimp only [OdoDrive.Sdhci.care]
    split
    · next h10 =>
      have h10 : m.words 10 = 0 := h10
      rw [ite_eq_right (fun e => cached.mp e h10)]
      refine ⟨c1.trans (by same), c2.through (by same) (by same), c3.finish, ?_, by show (closed m).rounds ≤ _; omega⟩
      exact c4
    · next h10 =>
      have h10 : m.words 10 ≠ 0 := h10
      rw [ite_eq_left (cached.mpr h10)]
      obtain ⟨d1, d2, d3, d4⟩ := care_list (closed m) 7 (m.get 36 (by decide)) 643 ⟨h36, by decide⟩ .refresh
        (fun a b => ⟨rfl, a.toNat_lt, b.toNat_lt⟩) c3
      have hn : (m.words 36).toNat ≤ 128 := h36
      have ln : careList .refresh (closed m).words (m.words 36).toNat =
          (spans m.words 128 (m.words 36).toNat).map .refresh := by
        unfold careList
        rw [spans_congr (w := m.words) fun j _ _ => c6 j (by omega)]
      have e : (643 + 3 * m.words 36).toNat = 643 + 3 * (m.words 36).toNat := by
        have : (3 * m.words 36).toNat = 3 * (m.words 36).toNat := toNat_mul_of_lt (by simp; omega)
        rw [toNat_add_of_le (z := 1432) (by rw [this]; show _ ≤ 1432; simp; omega), this]; rfl
      simp only [Mem.get_eq, UInt64.reduceToNat] at d1 d2 d3 d4 ⊢
      rw [ln] at d2
      refine ⟨(c1.trans (d1.less fun j hj => by unfold Low; unfold Fixed at hj; omega)).trans (by same),
        (c2.through (d1.less fun j hj => by unfold Low; unfold Fixed at hj; omega)
          (d1.less fun j hj => by unfold Low; unfold Own at hj; omega)).through (by same) (by same),
        lists (d2.move e.symm) rfl, ?_, ?_⟩
      · refine Eq.trans ?_ c4
        exact news_congr fun j hj => by
          rw [finish_words, ite_eq_right (by unfold Told at hj; omega), ite_eq_right (by unfold Told at hj; omega)]
          exact d1 j (by unfold Low; unfold Told at hj; omega)
      · show (care _ _ _ _ _).rounds ≤ _; omega
  · next hk =>
    have hk : m.words 33 ≠ 1 := hk
    split
    · next hk2 =>
      rw [k2 hk2]
      have hd := (doubt (m.words 30)).2
      rw [h.written] at hd
      have hw : (closed m).words 30 = m.words 30 := by simp [closed, clear, write, news, wake, phase]
      refine ⟨c1.trans (by same), ?_, (c3.set _ _ (by decide)).finish, ?_, by show (closed m).rounds ≤ _; omega⟩
      · simp only [Mem.get_eq, UInt64.reduceToNat, hw, hd]
        by_cases hx : s.written = .doubtful <;> simp only [hx, ite_true, ite_false] <;> state c2
      · refine Eq.trans ?_ c4
        exact news_congr (by same)
    · next hk2 =>
      have hk2 : m.words 33 ≠ 2 := hk2
      have f := fail_does h h0 job
      rcases k3 hk hk2 with e | e <;> rw [e] <;> exact ⟨f.fixed, f.shows, f.listed, f.news, Nat.le_trans f.rounds (by omega)⟩

end OdoDrive.Core.Sdhci
