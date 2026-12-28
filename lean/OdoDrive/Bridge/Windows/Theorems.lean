-- SPDX-License-Identifier: MIT
import OdoDrive.Bridge.Windows.Refinement

/-!
# The device reaches its own memory and nothing else
-/

namespace OdoDrive.Bridge

/-! ## The blocks are the range -/

/-- A block that a window can have, between these two ends. -/
structure Block.Good (x : Block) (a b : Nat) : Prop where
  /-- It begins at a multiple of its size. -/
  aligned : x.start % 2 ^ x.shift = 0
  /-- A window can have that size. -/
  size : 12 ≤ x.shift ∧ x.shift ≤ 36
  /-- It lies between the ends. -/
  inside : a ≤ x.start ∧ x.start + 2 ^ x.shift ≤ b

theorem Block.Good.wider {x : Block} {a b a' b' : Nat} (h : x.Good a b) (ha : a' ≤ a) (hb : b ≤ b') : x.Good a' b' :=
  ⟨h.aligned, h.size, Nat.le_trans ha h.inside.1, Nat.le_trans h.inside.2 hb⟩

/-- Cutting gives blocks that windows can have. If nothing is left, they hold every place of the range. -/
theorem cut_good : ∀ (n a b : Nat), n ≤ 50 → (a < b → Fine n a b) → (∀ x ∈ (cut n a b).1, x.Good a b) ∧
    ((cut n a b).2 = true → ∀ p, a ≤ p → p < b → ∃ x ∈ (cut n a b).1, x.start ≤ p ∧ p < x.start + 2 ^ x.shift)
  | 0, a, b, _, _ => ⟨by simp [cut], fun h p h1 h2 => by have := of_decide_eq_true h; omega⟩
  | n + 1, a, b, hn, f => by
    unfold cut
    dsimp only
    have bs : 12 ≤ shiftAt n ∧ shiftAt n ≤ 36 := by unfold shiftAt; omega
    by_cases c1 : a < b
    rotate_left
    · rw [ite_eq_right c1]; exact cut_good n a b (by omega) fun x => absurd x c1
    rw [ite_eq_left c1]
    have f := f c1
    by_cases c2 : n % 2 = 1
    · rw [ite_eq_left c2]
      obtain ⟨f1, f2⟩ := fine_left (by omega) c2 f
      by_cases c3 : a / 2 ^ shiftAt n % 2 = 1
      · rw [ite_eq_left c3]
        obtain ⟨g1, g2⟩ := f1 c3
        have g1 := g1 c1
        obtain ⟨i1, i2⟩ := cut_good n (a + 2 ^ shiftAt n) b (by omega) fun _ => g2
        refine ⟨fun x hx => ?_, fun h p h1 h2 => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨Nat.mod_eq_zero_of_dvd ?_, bs, Nat.le_refl _, g1⟩
            have := f.2; rwa [show 12 + (51 - (n + 1)) / 2 = shiftAt n by unfold shiftAt; omega] at this
          · exact (i1 x hx).wider (Nat.le_add_right _ _) (Nat.le_refl _)
        · by_cases q : p < a + 2 ^ shiftAt n
          · exact ⟨_, .head _, h1, q⟩
          · obtain ⟨x, hx, h⟩ := i2 h p (by omega) h2; exact ⟨x, .tail _ hx, h⟩
      · rw [ite_eq_right c3]; exact cut_good n a b (by omega) fun _ => f2 c3
    · rw [ite_eq_right c2]
      obtain ⟨f1, f2⟩ := fine_right (by omega) c2 f
      by_cases c3 : b / 2 ^ shiftAt n % 2 = 1
      · rw [ite_eq_left c3]
        obtain ⟨g1, g2⟩ := f1 c3
        have g1 := g1 c1
        obtain ⟨i1, i2⟩ := cut_good n a (b - 2 ^ shiftAt n) (by omega) fun _ => g2
        refine ⟨fun x hx => ?_, fun h p h1 h2 => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · refine ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_sub ?_ (Nat.dvd_refl _)), bs, by dsimp only; omega, by dsimp only; omega⟩
            have := f.1; rwa [show 12 + (50 - (n + 1)) / 2 = shiftAt n by unfold shiftAt; omega] at this
          · exact (i1 x hx).wider (Nat.le_refl _) (Nat.sub_le _ _)
        · by_cases q : p < b - 2 ^ shiftAt n
          · obtain ⟨x, hx, h⟩ := i2 h p h1 q; exact ⟨x, .tail _ hx, h⟩
          · exact ⟨_, .head _, by dsimp only; omega, by dsimp only; omega⟩
      · rw [ite_eq_right c3]; exact cut_good n a b (by omega) fun _ => f2 c3

/-! ## A window that is open -/

variable {r : Nat → Nat} {A n : Nat} {x : Block}

/-- The registers of window `n` are those of this block. -/
structure Set (A : Nat) (r : Nat → Nat) (n : Nat) (x : Block) : Prop where
  /-- The lower half on the bus, with the size. -/
  low : r (target n) = x.start % 2 ^ 32 + codeOf x.shift
  /-- The upper half. -/
  high : r (target n + 4) = x.start / 2 ^ 32
  /-- The lower half in the main memory, with the bit for access. -/
  mainLow : r (place n) = (x.start - A) % 2 ^ 32 + 1
  /-- The upper half. -/
  mainHigh : r (place n + 4) = (x.start - A) / 2 ^ 32

theorem code_size {k : Nat} (h : 12 ≤ k ∧ k ≤ 36) : sizeOf (codeOf k) = some (2 ^ k) ∧ codeOf k < 32 := by
  have : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ 16 ≤ k := by omega
  rcases this with rfl | rfl | rfl | rfl | h' <;> try exact ⟨rfl, by decide⟩
  unfold codeOf
  rw [ite_eq_right (show ¬ k ≤ 15 by omega)]
  unfold sizeOf
  rw [ite_eq_right (show ¬ k - 15 = 0 by omega), ite_eq_left (show k - 15 ≤ 21 by omega), show k - 15 + 15 = k by omega]
  exact ⟨rfl, by omega⟩

/-- **A window for a block leads to that block.** -/
theorem Set.leads (h : Set A r n x) {a b : Nat} (g : x.Good a b) (hA : A % 2 ^ 36 = 0 ∧ A ≤ x.start) (bus main : Nat) :
    Leads r n bus main ↔ bus = main + A ∧ x.start ≤ bus ∧ bus < x.start + 2 ^ x.shift := by
  obtain ⟨S, K⟩ := x
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, -⟩ := g
  dsimp only at h1 h2 h3 h4 g1 g2 hA ⊢
  obtain ⟨c1, c2⟩ := code_size g2
  have d : (4096 : Nat) ∣ 2 ^ K := Nat.pow_dvd_pow 2 (m := 12) g2.1
  have p : 4096 ≤ 2 ^ K := Nat.le_of_dvd (Nat.two_pow_pos _) d
  have al : S % 4096 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero g1))
  unfold Leads
  rw [h1, h2, h3, h4, show bits (S % 2 ^ 32 + codeOf K) 0 5 = codeOf K by unfold bits; omega, c1]
  dsimp only
  rw [show wide (S % 2 ^ 32 + codeOf K) (S / 2 ^ 32) = S + codeOf K by unfold wide; omega,
    show wide ((S - A) % 2 ^ 32 + 1) ((S - A) / 2 ^ 32) / 4096 * 4096 = S - A by unfold wide; omega]
  generalize 2 ^ K = z at g1 d p
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero g1
  have pz : 0 < z := by omega
  have q1 : (z * q + codeOf K) / z = q := by
    rw [Nat.mul_add_div pz, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  rw [q1]
  have dm := Nat.div_add_mod bus z
  have lt := Nat.mod_lt bus pz
  constructor
  · rintro ⟨-, e, rfl⟩
    rw [e] at dm; omega
  · rintro ⟨rfl, e1, e2⟩
    have e : (main + A) / z = q := by
      refine Nat.div_eq_of_lt_le ?_ ?_
      · rw [Nat.mul_comm]; exact e1
      · rw [Nat.succ_mul, Nat.mul_comm]; exact e2
    rw [e] at dm ⊢
    exact ⟨by omega, rfl, by omega⟩

/-! ## The registers as they are written -/

theorem after_append (r : Nat → Nat) : ∀ (l l' : List Action), after r (l ++ l') = after (after r l) l'
  | [], _ => rfl
  | a :: l, l' => by cases a <;> exact after_append _ l l'

/-- The first windows are those of these blocks, and all others are shut. -/
structure Stand (A : Nat) (r : Nat → Nat) (l : List Block) : Prop where
  /-- Those that are open. -/
  opened : ∀ n (h : n < l.length), Set A r n l[n]
  /-- Those that are shut. -/
  others : ∀ n, l.length ≤ n → n < windows → r (target n) = 0

theorem shut_stands (r : Nat → Nat) : Stand A (after r shut) [] := by
  refine ⟨fun n h => absurd h (by simp), fun n _ h => ?_⟩
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by unfold windows at h; omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Registers of different windows, or different ones of one window, are different. -/
theorem apart {n k : Nat} (hn : n < 10) (hk : k < 10) : (target n = target k ↔ n = k) ∧ (target n + 4 = target k + 4 ↔ n = k) ∧ (place n = place k ↔ n = k) ∧
    (place n + 4 = place k + 4 ↔ n = k) ∧ target n ≠ target k + 4 ∧ target n + 4 ≠ target k ∧ target n ≠ place k ∧ target n ≠ place k + 4 ∧
    target n + 4 ≠ place k ∧ target n + 4 ≠ place k + 4 ∧ place n ≠ target k ∧ place n ≠ target k + 4 ∧ place n + 4 ≠ target k ∧
    place n + 4 ≠ target k + 4 ∧ place n ≠ place k + 4 ∧ place n + 4 ≠ place k := by
  unfold target place
  split <;> split <;> omega

/-- A write to a register of a window that is shut, other than the one that opens it, changes nothing. -/
theorem Stand.write {l : List Block} (h : Stand A r l) (hl : l.length < 10) {reg v : Nat}
    (hr : reg = target l.length + 4 ∨ reg = place l.length ∨ reg = place l.length + 4) :
    Stand A (fun y => if y = reg then v else r y) l := by
  refine ⟨fun n hn => ?_, fun n h1 h2 => ?_⟩
  · have a := apart (n := n) (k := l.length) (by omega) hl
    obtain ⟨o1, o2, o3, o4⟩ := h.opened n hn
    have ne : n ≠ l.length := by omega
    simp only [ne, iff_false] at a
    obtain ⟨-, a2, a3, a4, a5, -, a7, a8, a9, a10, -, a12, -, a14, a15, a16⟩ := a
    rcases hr with rfl | rfl | rfl <;> constructor <;> refine (ite_eq_right (by assumption)).trans (by assumption)
  · have a := apart (n := n) (k := l.length) h2 hl
    obtain ⟨-, -, -, -, a5, -, a7, a8, -⟩ := a
    rcases hr with rfl | rfl | rfl <;> exact (ite_eq_right (by assumption)).trans (h.others n h1 h2)

/-- The four writes open the next window. -/
theorem Stand.opening {l : List Block} (h : Stand A r l) (hl : l.length < 10) (x : Block) :
    Stand A (after r (opening A l.length x)) (l ++ [x]) := by
  have a := apart (n := l.length) (k := l.length) hl hl
  have s1 := h.write hl (v := x.start / 2 ^ 32) (.inl rfl)
  have s2 := s1.write hl (v := (x.start - A) / 2 ^ 32) (.inr (.inr rfl))
  have s3 := s2.write hl (v := (x.start - A) % 2 ^ 32 + 1) (.inr (.inl rfl))
  refine ⟨fun n hn => ?_, fun n h1 h2 => ?_⟩
  · rw [List.length_append, List.length_singleton] at hn
    by_cases e : n = l.length
    · subst e
      obtain ⟨-, -, -, -, -, a6, -, -, a9, a10, a11, -, a13, -, -, a16⟩ := a
      simp only [List.getElem_concat_length]
      constructor
      · exact ite_eq_left rfl
      · exact (ite_eq_right a6).trans ((ite_eq_right a9).trans ((ite_eq_right a10).trans (ite_eq_left rfl)))
      · exact (ite_eq_right a11).trans (ite_eq_left rfl)
      · exact (ite_eq_right a13).trans ((ite_eq_right a16).trans (ite_eq_left rfl))
    · have b := apart (n := n) (k := l.length) (by omega) hl
      rw [List.getElem_append_left (by omega)]
      obtain ⟨o1, o2, o3, o4⟩ := s3.opened n (by omega)
      have ne : n ≠ l.length := by omega
      simp only [ne, iff_false] at b
      obtain ⟨b1, -, -, -, -, b6, -, -, -, -, b11, -, b13, -⟩ := b
      constructor <;> exact (ite_eq_right (by assumption)).trans (by assumption)
  · rw [List.length_append, List.length_singleton] at h1
    have b := apart (n := n) (k := l.length) h2 hl
    exact (ite_eq_right (fun e => by have := b.1.mp e; omega)).trans (s3.others n (by omega) h2)

/-- **At any moment, the windows that are open are those of the first blocks.** -/
theorem Stand.openings : ∀ {rest l : List Block} {r : Nat → Nat}, Stand A r l → l.length + rest.length ≤ 10 →
    Stand A (after r (openings A l.length rest)) (l ++ rest) ∧
      ∀ k, ∃ l', (∀ x ∈ l', x ∈ l ++ rest) ∧ l'.length ≤ 10 ∧ Stand A (after r ((openings A l.length rest).take k)) l'
  | [], l, r, h, hl => ⟨by simpa [OdoDrive.Bridge.openings, after] using h, fun k => ⟨l, by simp, by simpa using hl, by simpa [OdoDrive.Bridge.openings, after] using h⟩⟩
  | x :: rest, l, r, h, hl => by
    rw [List.length_cons] at hl
    have o := h.opening (by omega) x
    obtain ⟨i1, i2⟩ := Stand.openings (rest := rest) o (by rw [List.length_append, List.length_singleton]; omega)
    rw [List.length_append, List.length_singleton] at i1 i2
    refine ⟨by rw [OdoDrive.Bridge.openings, after_append]; simpa using i1, fun k => ?_⟩
    by_cases hk : 4 ≤ k
    · obtain ⟨l', h1, h3, h2⟩ := i2 (k - 4)
      refine ⟨l', by simpa using h1, h3, ?_⟩
      rw [OdoDrive.Bridge.openings, List.take_append, List.take_of_length_le (by exact hk), after_append]
      exact h2
    · refine ⟨l, fun y hy => List.mem_append_left _ hy, by omega, ?_⟩
      have w1 := h.write (by omega) (v := x.start / 2 ^ 32) (.inl rfl)
      have w2 := w1.write (by omega) (v := (x.start - A) / 2 ^ 32) (.inr (.inr rfl))
      have w3 := w2.write (by omega) (v := (x.start - A) % 2 ^ 32 + 1) (.inr (.inl rfl))
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact h
      · exact w1
      · exact w2
      · exact w3

/-- Where the windows lead to. -/
theorem Stand.reaches {l : List Block} (h : Stand A r l) (hl : l.length ≤ 10) (hA : A % 2 ^ 36 = 0)
    (g : ∀ x ∈ l, A ≤ x.start ∧ ∃ a b, x.Good a b) (bus main : Nat) :
    Reaches r bus main ↔ bus = main + A ∧ ∃ x ∈ l, x.start ≤ bus ∧ bus < x.start + 2 ^ x.shift := by
  constructor
  · rintro ⟨n, hn, hw⟩
    by_cases c : n < l.length
    · obtain ⟨g1, a, b, g2⟩ := g _ (List.getElem_mem c)
      obtain ⟨e1, e2⟩ := ((h.opened n c).leads g2 ⟨hA, g1⟩ bus main).mp hw
      exact ⟨e1, _, List.getElem_mem c, e2⟩
    · unfold Leads at hw
      rw [h.others n (by omega) hn] at hw
      exact absurd rfl hw.1
  · rintro ⟨e1, x, hx, e2⟩
    obtain ⟨n, c, rfl⟩ := List.mem_iff_getElem.mp hx
    obtain ⟨g1, a, b, g2⟩ := g _ hx
    exact ⟨n, by unfold windows; omega, ((h.opened n c).leads g2 ⟨hA, g1⟩ bus main).mpr ⟨e1, e2⟩⟩

theorem shut_reaches (r : Nat → Nat) (bus main : Nat) : ¬ Reaches (after r shut) bus main := by
  intro h
  obtain ⟨-, x, hx, -⟩ := ((shut_stands (A := 0) r).reaches (by simp) rfl (by simp) bus main).mp h
  cases hx

/-! ## The plan -/

/-- What is read at the end changes no register. -/
theorem after_read (r : Nat → Nat) (l : List Action) (reg k : Nat) :
    after r ((l ++ [Action.read reg]).take k) = after r (l.take k) := by
  rw [List.take_append]
  rcases Nat.eq_zero_or_pos (k - l.length) with e | e
  · rw [e]; simp
  · rw [List.take_of_length_le (l := [Action.read reg]) (by simp only [List.length_singleton]; omega), after_append]; rfl

theorem take_shut (l : List Action) {k : Nat} (h : windows ≤ k) : (shut ++ l).take k = shut ++ l.take (k - 10) := by
  rw [List.take_append, List.take_of_length_le (by exact h)]; rfl

/-- The blocks of a range that windows can have. -/
theorem blocks_good {s : Span} (h : Sane A s) : (∀ x ∈ (blocksOf s).1, x.Good s.start (s.start + s.length)) ∧
    ((blocksOf s).2 = true → ∀ p, s.Holds p → ∃ x ∈ (blocksOf s).1, x.start ≤ p ∧ p < x.start + 2 ^ x.shift) := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨c1, c2⟩ := cut_good 50 s.start (s.start + s.length) (Nat.le_refl _) fun _ => fine_start h1 (by omega)
  exact ⟨c1, fun h p hp => c2 h p hp.1 hp.2⟩

/-- What the plan needs of its blocks. -/
theorem possible_blocks {rings data : Span} (h : Possible A rings data) :
    ((blocksOf rings).1 ++ (blocksOf data).1).length ≤ 10 ∧ A % 2 ^ 36 = 0 ∧
      (∀ x ∈ (blocksOf rings).1 ++ (blocksOf data).1, A ≤ x.start ∧ ∃ a b, x.Good a b) ∧
      ∀ p, (∃ x ∈ (blocksOf rings).1 ++ (blocksOf data).1, x.start ≤ p ∧ p < x.start + 2 ^ x.shift) ↔ rings.Holds p ∨ data.Holds p := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := h
  obtain ⟨r1, r2⟩ := blocks_good h2
  obtain ⟨d1, d2⟩ := blocks_good h3
  have a2 : A ≤ rings.start := h2.2.2.2
  have a3 : A ≤ data.start := h3.2.2.2
  refine ⟨by rw [List.length_append]; exact h6, h1, fun x hx => ?_, fun p => ⟨?_, ?_⟩⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact ⟨Nat.le_trans a2 (r1 x hx).inside.1, _, _, r1 x hx⟩
    · exact ⟨Nat.le_trans a3 (d1 x hx).inside.1, _, _, d1 x hx⟩
  · rintro ⟨x, hx, e1, e2⟩
    rcases List.mem_append.mp hx with hx | hx
    · have := (r1 x hx).inside; exact .inl ⟨by omega, by omega⟩
    · have := (d1 x hx).inside; exact .inr ⟨by omega, by omega⟩
  · rintro (hp | hp)
    · obtain ⟨x, hx, e⟩ := r2 h4 p hp; exact ⟨x, List.mem_append_left _ hx, e⟩
    · obtain ⟨x, hx, e⟩ := d2 h5 p hp; exact ⟨x, List.mem_append_right _ hx, e⟩

/-- **The windows keep their promises.** -/
theorem plan_keeps : Promise plan := by
  have inside : ∀ above rings data registers k bus main, windows ≤ k →
      Reaches (after registers ((plan above rings data).2.take k)) bus main → Meant above rings data bus main := by
    intro above rings data r k bus main hk h
    unfold plan at h
    split at h
    · next c =>
      obtain ⟨p1, p2, p3, p4⟩ := possible_blocks c
      dsimp only at h
      rw [after_read, take_shut _ hk, after_append] at h
      obtain ⟨-, s⟩ := (shut_stands (A := above) r).openings (rest := (blocksOf rings).1 ++ (blocksOf data).1) (by simpa using p1)
      obtain ⟨l', s1, s2, s3⟩ := s (k - 10)
      rw [List.nil_append] at s1
      obtain ⟨e, x, hx, hp⟩ := (s3.reaches s2 p2 (fun x hx => p3 x (s1 x hx)) bus main).mp h
      exact ⟨e, (p4 bus).mp ⟨x, s1 x hx, hp⟩⟩
    · dsimp only at h
      rw [after_read, List.take_of_length_le (by exact hk)] at h
      exact absurd h (shut_reaches _ _ _)
  have first : ∀ above rings data, (plan above rings data).2.take windows = shut := by
    intro above rings data
    unfold plan
    split
    · dsimp only; rw [List.append_assoc]; exact List.take_left' rfl
    · exact List.take_left' rfl
  have whole : ∀ above rings data r, (plan above rings data).1 = true → ∀ bus main,
      Reaches (after r (plan above rings data).2) bus main ↔ Meant above rings data bus main := by
    intro above rings data r h bus main
    unfold plan at h ⊢
    split
    · next c =>
      obtain ⟨p1, p2, p3, p4⟩ := possible_blocks c
      dsimp only
      rw [after_append, after_append]
      obtain ⟨s, -⟩ := (shut_stands (A := above) r).openings (rest := (blocksOf rings).1 ++ (blocksOf data).1) (by simpa using p1)
      rw [List.nil_append] at s
      exact (s.reaches p1 p2 p3 bus main).trans (and_congr_right fun _ => p4 bus)
    · next c => rw [ite_eq_right c] at h; cases h
  refine ⟨inside, fun above rings data r bus main => by rw [first]; exact shut_reaches _ _ _, fun above rings data r bus main h1 h2 =>
    (whole above rings data r h1 bus main).mpr h2, fun above rings data r bus main h1 h2 => ?_⟩
  by_cases c : (plan above rings data).1 = true
  · rcases h1 with h1 | ⟨h1, h3⟩
    · rw [c] at h1; cases h1
    · obtain ⟨-, h | h⟩ := (whole above rings data r c bus main).mp h2 <;> have := h.1 <;> have := h.2 <;> omega
  · unfold plan at c h2
    split at c
    · exact c rfl
    · next d =>
      rw [ite_eq_right d] at h2
      dsimp only at h2
      rw [after_append] at h2
      exact shut_reaches _ _ _ h2

end OdoDrive.Bridge
