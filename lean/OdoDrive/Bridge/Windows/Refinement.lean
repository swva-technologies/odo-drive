-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Refinement
import OdoDrive.Bridge.Windows.Impl
import OdoDrive.Bridge.Windows.Spec

/-!
# The windows for one device: the core answers what the specification says

On any content of the memory. `Lists` says that the memory holds a list so far, and each write adds one action to it.
-/

namespace OdoDrive.Bridge

/-! ## Where the ends of a range lie -/

/-- With so many looks left, both ends are multiples of the size that is looked at, and one that was looked at of the next one. -/
def Fine (left a b : Nat) : Prop := 2 ^ (12 + (50 - left) / 2) ∣ b ∧ 2 ^ (12 + (51 - left) / 2) ∣ a

theorem fine_start {a b : Nat} (ha : a % 4096 = 0) (hb : b % 4096 = 0) : Fine looks a b :=
  ⟨Nat.dvd_of_mod_eq_zero hb, Nat.dvd_of_mod_eq_zero ha⟩

/-- A multiple whose quotient is odd becomes one of the double by one more step, and the other multiple is one already. -/
theorem double {k x : Nat} (h : 2 ^ k ∣ x) : if x / 2 ^ k % 2 = 1 then 2 ^ (k + 1) ∣ x + 2 ^ k ∧ 2 ^ (k + 1) ∣ x - 2 ^ k else 2 ^ (k + 1) ∣ x := by
  obtain ⟨q, rfl⟩ := h
  have p := Nat.two_pow_pos k
  rw [Nat.mul_div_cancel_left _ p]
  split
  · refine ⟨⟨(q + 1) / 2, ?_⟩, ⟨(q - 1) / 2, ?_⟩⟩
    · rw [Nat.pow_succ, Nat.mul_assoc, show 2 * ((q + 1) / 2) = q + 1 by omega, Nat.mul_succ]
    · rw [Nat.pow_succ, Nat.mul_assoc, show 2 * ((q - 1) / 2) = q - 1 by omega, Nat.mul_sub, Nat.mul_one]
  · exact ⟨q / 2, by rw [Nat.pow_succ, Nat.mul_assoc, show 2 * (q / 2) = q by omega]⟩

/-- Two multiples are a whole step apart. -/
theorem step_le {k a b : Nat} (ha : 2 ^ k ∣ a) (hb : 2 ^ k ∣ b) (h : a < b) : a + 2 ^ k ≤ b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have : x < y := Nat.lt_of_mul_lt_mul_left h
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this

/-- What a look at the start finds. -/
theorem fine_left {n a b : Nat} (hn : n < 50) (o : n % 2 = 1) (f : Fine (n + 1) a b) :
    (a / 2 ^ shiftAt n % 2 = 1 → (a < b → a + 2 ^ shiftAt n ≤ b) ∧ Fine n (a + 2 ^ shiftAt n) b) ∧
      (¬ a / 2 ^ shiftAt n % 2 = 1 → Fine n a b) := by
  unfold Fine at f ⊢
  unfold shiftAt
  rw [show (50 - (n + 1)) / 2 = (49 - n) / 2 by omega, show (51 - (n + 1)) / 2 = (49 - n) / 2 by omega] at f
  rw [show (50 - n) / 2 = (49 - n) / 2 by omega, show 12 + (51 - n) / 2 = 12 + (49 - n) / 2 + 1 by omega]
  have d := double f.2
  constructor <;> intro c
  · rw [ite_eq_left c] at d; exact ⟨step_le f.2 f.1, f.1, d.1⟩
  · rw [ite_eq_right c] at d; exact ⟨f.1, d⟩

/-- What a look at the end finds. -/
theorem fine_right {n a b : Nat} (hn : n < 50) (o : ¬ n % 2 = 1) (f : Fine (n + 1) a b) :
    (b / 2 ^ shiftAt n % 2 = 1 → (a < b → a + 2 ^ shiftAt n ≤ b) ∧ Fine n a (b - 2 ^ shiftAt n)) ∧
      (¬ b / 2 ^ shiftAt n % 2 = 1 → Fine n a b) := by
  unfold Fine at f ⊢
  unfold shiftAt
  rw [show (50 - (n + 1)) / 2 = (49 - n) / 2 by omega, show 12 + (51 - (n + 1)) / 2 = 12 + (49 - n) / 2 + 1 by omega] at f
  rw [show 12 + (50 - n) / 2 = 12 + (49 - n) / 2 + 1 by omega, show 12 + (51 - n) / 2 = 12 + (49 - n) / 2 + 1 by omega]
  have d := double f.1
  constructor <;> intro c
  · rw [ite_eq_left c] at d
    exact ⟨step_le (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ _)) f.2) f.1, d.2, f.2⟩
  · rw [ite_eq_right c] at d; exact ⟨d, f.2⟩

end OdoDrive.Bridge

namespace OdoDrive.Core.Bridge

open OdoDrive.Actions (between encode Fits)
open OdoDrive.Core.Actions (between_cons between_self between_append between_congr Listed)
open OdoDrive.Bridge (Block cut shiftAt codeOf openings blocksOf Sane Possible planned target place Fine)

/-! ## The list -/

/-- The memory holds this list from word 8 up to the place `p`, and from word 168 on what is in `w`. No loop has gone round but so many
times. -/
structure Lists (w : Nat → UInt64) (m : M) (p : Nat) (l : List Action) (r : Nat) : Prop where
  /-- Its words are those of the actions, one after the other. -/
  holds : between m.words 8 p = l.flatMap encode
  /-- The Rust part can carry out each. -/
  fits : ∀ a ∈ l, Fits a
  /-- The list begins before it ends. -/
  begun : 8 ≤ p
  /-- The caller's words are as they were. -/
  same : ∀ j, 168 ≤ j → m.words j = w j
  /-- So many rounds were made. -/
  rounds : m.rounds = r

variable {w : Nat → UInt64} {m : M} {p r : Nat} {l : List Action}

/-- Three more words are one more action. -/
theorem Lists.more (h : Lists w m p l r) {m' : M} {a b c : UInt64} {x : Action} (hp : p + 3 ≤ 168) (f : Fits x)
    (e : encode x = [a.toNat, b.toNat, c.toNat]) (hr : m'.rounds = m.rounds)
    (hw : ∀ j, 8 ≤ j → m'.words j = if j = p + 2 then c else if j = p + 1 then b else if j = p then a else m.words j) :
    Lists w m' (p + 3) (l ++ [x]) r := by
  have b8 := h.begun
  refine ⟨?_, ?_, by omega, fun j hj => ?_, hr.trans h.rounds⟩
  · have t : between m'.words p (p + 3) = encode x := by
      rw [between_cons (by omega), between_cons (by omega), between_cons (by omega), between_self,
        hw p b8, hw (p + 1) (by omega), hw (p + 1 + 1) (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left rfl, e]
    rw [between_append _ (k := p) (by omega) (by omega), List.flatMap_append, ← h.holds, t,
      between_congr (w := m.words) (fun j h1 h2 => by rw [hw j h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])]
    simp
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.fits y hy
    · rw [List.mem_singleton.mp hy]; exact f
  · rw [hw j (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact h.same j hj

theorem first_toNat (k reg : UInt64) (hk : k.toNat < 8) (hr : reg.toNat < 2 ^ 32) :
    (k + 4294967296 * reg).toNat = OdoDrive.Actions.first k.toNat 0 reg.toNat := by
  unfold OdoDrive.Actions.first
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega

/-- A write to a register is listed. -/
theorem Lists.put (h : Lists w m p l r) {P reg value : UInt64} {R V : Nat} {room : P.toNat + 3 ≤ 176} (hP : P.toNat = p) (hp : p + 3 ≤ 168)
    (hR : reg.toNat = R) (hV : value.toNat = V) (bR : R < 2 ^ 32) (bV : V < 2 ^ 32) :
    Lists w (put m P reg value room) (p + 3) (l ++ [.write R V]) r := by
  subst hR hV
  have h1 : (P + 1).toNat = p + 1 := by rw [← hP]; exact toNat_add_of_le (z := 176) (by simp; omega)
  have h2 : (P + 2).toNat = p + 2 := by rw [← hP]; exact toNat_add_of_le (z := 176) (by simp; omega)
  refine h.more (a := 1 + 4294967296 * reg) (b := value) (c := 0) hp ⟨bR, bV⟩ ?_ rfl fun j _ => ?_
  · rw [first_toNat 1 reg (by decide) bR]; rfl
  · simp only [Bridge.put, Mem.words_set, h1, h2, hP]

theorem shut_does (m : M) : Lists m.words (shut m) 38 OdoDrive.Bridge.shut m.rounds := by
  have h : Lists m.words m 8 [] m.rounds := ⟨between_self _ _, by simp, Nat.le_refl _, fun _ _ => rfl, rfl⟩
  have h := h.put (P := 8) (reg := 0x402c) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)
  have h := h.put (P := 11) (reg := 0x4034) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)
  have h := h.put (P := 14) (reg := 0x403c) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)
  have h := h.put (P := 17) (reg := 0x40d4) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)
  have h := h.put (P := 20) (reg := 0x40dc) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)
  have h := h.put (P := 23) (reg := 0x40e4) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)
  have h := h.put (P := 26) (reg := 0x40ec) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)
  have h := h.put (P := 29) (reg := 0x40f4) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)
  have h := h.put (P := 32) (reg := 0x40fc) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)
  exact h.put (P := 35) (reg := 0x4104) (value := 0) (room := by decide) rfl (by decide) rfl rfl (by decide) (by decide)

/-! ## One window -/

theorem opening_does {N A : Nat} (h : Lists w m (38 + 12 * N) l r) {n start shift : UInt64} {S K : Nat} {room : n.toNat < 10}
    (hn : n.toNat = N) (hs : start.toNat = S) (hk : shift.toNat = K) (bK : 12 ≤ K ∧ K ≤ 36) (hA : (w 172).toNat = A) (le : A ≤ S)
    (al : S % 4096 = 0 ∧ A % 4096 = 0) :
    Lists w (opening m n start shift room) (38 + 12 * (N + 1)) (l ++ OdoDrive.Bridge.opening A N ⟨S, K⟩) r := by
  subst hn hs hk hA
  have b := start.toNat_lt
  have main : (start - w 172).toNat = start.toNat - (w 172).toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)
  have e : (38 + 12 * n : UInt64).toNat = 38 + 12 * n.toNat := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have k : ∀ x : UInt64, x.toNat ≤ 9 → (38 + 12 * n + x).toNat = 38 + 12 * n.toNat + x.toNat := fun x hx => by rw [UInt64.toNat_add]; omega
  have n3 : n < 3 ↔ n.toNat < 3 := UInt64.lt_iff_toNat_lt
  have t : (if n < 3 then 0x402c + 8 * n else 0x40bc + 8 * n).toNat = target n.toNat := by
    unfold target; simp only [n3]; split <;> simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] <;> omega
  have q : (if n < 3 then 0x40ac + 8 * n else 0x40f4 + 8 * n).toNat = place n.toNat := by
    unfold place; simp only [n3]; split <;> simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] <;> omega
  have bt : target n.toNat < 0x5000 := by unfold target; split <;> omega
  have bq : place n.toNat < 0x5000 := by unfold place; split <;> omega
  have c : (if shift ≤ 15 then shift + 16 else shift - 15).toNat = codeOf shift.toNat := by
    unfold codeOf; simp only [UInt64.le_iff_toNat_le, UInt64.reduceToNat]
    split
    · rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))]; rfl
  have bc : codeOf shift.toNat < 32 := by unfold codeOf; split <;> omega
  have four : ∀ {x : UInt64} {X : Nat}, x.toNat = X → X < 0x5000 → (x + 4).toNat = X + 4 := fun hx bx => by
    rw [UInt64.toNat_add, hx]; simp only [UInt64.reduceToNat]; omega
  have hi : ∀ {x : UInt64} {X : Nat}, x.toNat = X → (x / 4294967296).toNat = X / 2 ^ 32 := fun hx => by rw [UInt64.toNat_div, hx]; rfl
  have lo : ∀ {x c : UInt64} {X C : Nat}, x.toNat = X → c.toNat = C → C < 32 → (x % 4294967296 + c).toNat = X % 2 ^ 32 + C := fun hx hc bc => by
    rw [UInt64.toNat_add, UInt64.toNat_mod, hx, hc]; simp only [UInt64.reduceToNat]; omega
  have w172 : m.words 172 = w 172 := h.same 172 (by decide)
  unfold opening
  simp only [Mem.get_eq, UInt64.reduceToNat, w172]
  have h := h.put (P := 38 + 12 * n) (room := by omega) e (by omega) (four t bt) (hi (x := start) rfl) (by omega) (by omega)
  have h := h.put (P := 38 + 12 * n + 3) (room := by rw [k 3 (by decide)]; simp; omega) (k 3 (by decide)) (by omega) (four q bq) (hi main) (by omega) (by omega)
  have h := h.put (P := 38 + 12 * n + 6) (room := by rw [k 6 (by decide)]; simp; omega) (k 6 (by decide)) (by omega) q (lo (c := 1) main (C := 1) rfl (by decide))
    (by omega) (by omega)
  have h := h.put (P := 38 + 12 * n + 9) (room := by rw [k 9 (by decide)]; simp; omega) (k 9 (by decide)) (by omega) t (lo (x := start) rfl c bc) (by omega) (by omega)
  simp only [List.append_assoc] at h
  exact h

/-! ## One range -/

/-- What is there after a range: the list is longer and the number of windows is left, or the windows did not suffice. -/
def Ranged (w : Nat → UInt64) (l : List Action) (A N r : Nat) (c : List Block × Bool) (m : M) : Prop :=
  (∀ j, 168 ≤ j → j ≠ 173 → j ≠ 174 → m.words j = w j) ∧ m.rounds ≤ r + 50 ∧
    if c.2 = true ∧ N + c.1.length ≤ 10 then
      m.words 174 = w 174 ∧ (m.words 173).toNat = N + c.1.length ∧
        between m.words 8 (38 + 12 * (N + c.1.length)) = (l ++ openings A N c.1).flatMap encode ∧ ∀ a ∈ l ++ openings A N c.1, Fits a
    else m.words 174 = 0 ∧ ∃ q l', q ≤ 158 ∧ 38 ≤ q ∧ between m.words 8 q = (l ++ l').flatMap encode

theorem openings_append (A : Nat) : ∀ (x y : List Block) (N : Nat), openings A N (x ++ y) = openings A N x ++ openings A (N + x.length) y
  | [], _, _ => rfl
  | b :: x, y, N => by
    simp only [List.cons_append, openings, openings_append A x y (N + 1), List.append_assoc, List.length_cons]
    rw [show N + 1 + x.length = N + (x.length + 1) by omega]

/-- The windows did not suffice. -/
theorem no_ranged {A N q r' : Nat} {c : List Block × Bool} {l' : List Action} (hl : Lists w m q (l ++ l') r') (hr : r' ≤ r + 50) (hq : q ≤ 158 ∧ 38 ≤ q)
    (h : ¬ (c.2 = true ∧ N + c.1.length ≤ 10)) : Ranged w l A N r c (no m) := by
  have wd : ∀ j, (no m).words j = if j = 174 then 0 else m.words j := fun _ => rfl
  refine ⟨fun j h1 h2 h3 => ?_, by show m.rounds ≤ _; rw [hl.rounds]; exact hr, ?_⟩
  · rw [wd, ite_eq_right h3]; exact hl.same j h1
  · rw [ite_eq_right h]
    exact ⟨rfl, q, l', hq.1, hq.2, by rw [← hl.holds]; exact between_congr fun j h1 h2 => by rw [wd, ite_eq_right (by omega)]⟩

/-- In the middle of a range: some blocks have their window, and the rest of the range is still to be cut. -/
structure Midst (w : Nat → UInt64) (l : List Action) (A N r B0 : Nat) (c : List Block × Bool) (left a b n : UInt64) (m : M) (done : List Block) : Prop where
  /-- So many looks are left. -/
  few : left.toNat ≤ 50
  /-- The blocks so far, and those of the rest. -/
  all : c = (done ++ (cut left.toNat a.toNat b.toNat).1, (cut left.toNat a.toNat b.toNat).2)
  /-- So many windows are open. -/
  count : n.toNat = N + done.length ∧ n.toNat ≤ 10
  /-- They are listed. -/
  lists : Lists w m (38 + 12 * (N + done.length)) (l ++ openings A N done) (r + (50 - left.toNat))
  /-- The ends are where a look can use them. -/
  fine : a.toNat < b.toNat → Fine left.toNat a.toNat b.toNat
  /-- The range does not begin before the main memory does. -/
  above : B0 ≤ a.toNat

theorem range_does {A N : Nat} {a b n : UInt64} (h : Lists w m (38 + 12 * N) l r) (hn : n.toNat = N) (bN : N ≤ 10)
    (hA : (w 172).toNat = A) (aA : A % 4096 = 0) (le : A ≤ a.toNat) (f : a.toNat < b.toNat → Fine 50 a.toNat b.toNat) :
    Ranged w l A N r (cut 50 a.toNat b.toNat) (range m a b n) := by
  unfold range
  generalize hc : cut 50 a.toNat b.toNat = c
  refine loop_rule (inv := fun left a b n m => ∃ done, Midst w l A N r A c left a b n m done) (result := Ranged w l A N r c) ?_ ?_ _ _ _ _ _ _ ?_
  · rintro left a b n m h0 - ⟨done, i1, i2, i3, i4, i5, i6⟩
    obtain ⟨L, hL⟩ : ∃ L, left.toNat = L + 1 := ⟨left.toNat - 1, by have : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e); omega⟩
    have hL' : (left - 1).toNat = L := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), hL]; rfl
    rw [hL] at i1 i2 i4 i5
    have i4 : Lists w m.tick (38 + 12 * (N + done.length)) (l ++ openings A N done) (r + (50 - L)) :=
      ⟨i4.holds, i4.fits, i4.begun, i4.same, by show m.rounds + 1 = _; rw [i4.rounds]; omega⟩
    have sh : (12 + (50 - left) / 2 : UInt64).toNat = shiftAt L := by
      unfold shiftAt
      rw [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), hL]
      simp only [UInt64.reduceToNat]; omega
    have bs : 12 ≤ shiftAt L ∧ shiftAt L ≤ 36 := by unfold shiftAt; omega
    have sz : ((1 : UInt64) <<< (12 + (50 - left) / 2)).toNat = 2 ^ shiftAt L := by
      have : 2 ^ shiftAt L ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) bs.2
      rw [UInt64.toNat_shiftLeft, sh, Nat.mod_eq_of_lt (show shiftAt L < 64 by omega), Nat.shiftLeft_eq, UInt64.toNat_one, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this (by decide))
    have odd : ∀ x : UInt64, x / ((1 : UInt64) <<< (12 + (50 - left) / 2)) % 2 = 1 ↔ x.toNat / 2 ^ shiftAt L % 2 = 1 := fun x => by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div, sz]; rfl
    have side : left % 2 = 0 ↔ L % 2 = 1 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, hL]; simp only [UInt64.reduceToNat]; omega
    have p12 : 4096 ∣ 2 ^ shiftAt L := by
      rw [show (4096 : Nat) = 2 ^ 12 from rfl]; exact Nat.pow_dvd_pow 2 bs.1
    simp only [cut] at i2
    -- One more window, or none is left.
    have window : ∀ (s a' b' : UInt64), (∀ (S : Nat), S = s.toNat → c = (done ++ ⟨S, shiftAt L⟩ :: (cut L a'.toNat b'.toNat).1, (cut L a'.toNat b'.toNat).2)) →
        A ≤ s.toNat → s.toNat % 4096 = 0 → Fine L a'.toNat b'.toNat → A ≤ a'.toNat →
        match (if h : n < 10 then .again a' b' (n + 1) (opening m.tick n s (12 + (50 - left) / 2) (UInt64.lt_iff_toNat_lt.mp h)) trivial else .stop (no m.tick) :
            Round 176 Any M (left - 1)) with
        | .again a b d m _ => ∃ done, Midst w l A N r A c (left - 1) a b d m done
        | .stop x => Ranged w l A N r c x := by
      intro s a' b' e1 e2 e3 e4 e5
      by_cases h10 : n < 10
      · rw [dite_eq_left h10]
        have h10' : n.toNat < 10 := UInt64.lt_iff_toNat_lt.mp h10
        refine ⟨done ++ [⟨s.toNat, shiftAt L⟩], by omega, ?_, ?_, ?_, by rw [hL']; exact fun _ => e4, e5⟩
        · rw [hL', e1 _ rfl]; simp
        · have : (n + 1).toNat = n.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
          rw [this]; simp only [List.length_append, List.length_singleton]; omega
        · have o := opening_does (room := h10') i4 i3.1 rfl sh bs hA e2 ⟨e3, aA⟩
          rw [hL', openings_append]
          simp only [openings, List.append_nil, List.length_append, List.length_singleton]
          rw [← List.append_assoc]; exact o
      · rw [dite_eq_right h10]
        have h10' : ¬ n.toNat < 10 := fun x => h10 (UInt64.lt_iff_toNat_lt.mpr x)
        refine no_ranged i4 (by omega) (by omega) fun x => ?_
        rw [e1 _ rfl] at x; simp only [List.length_append, List.length_cons] at x; omega
    have on : c = (done ++ (cut L a.toNat b.toNat).1, (cut L a.toNat b.toNat).2) → (a.toNat < b.toNat → Fine L a.toNat b.toNat) →
        ∃ done, Midst w l A N r A c (left - 1) a b n m.tick done := fun e1 e2 =>
      ⟨done, by omega, by rw [hL']; exact e1, i3, by rw [hL']; exact i4, by rw [hL']; exact e2, i6⟩
    dsimp only
    by_cases c1 : a < b
    rotate_left
    · rw [ite_eq_right c1]
      have c1' : ¬ a.toNat < b.toNat := mt UInt64.lt_iff_toNat_lt.mpr c1
      rw [ite_eq_right c1'] at i2
      exact on i2 fun x => absurd x c1'
    have c1' : a.toNat < b.toNat := UInt64.lt_iff_toNat_lt.mp c1
    have bb := b.toNat_lt
    rw [ite_eq_left c1]
    rw [ite_eq_left c1'] at i2
    have i5 := i5 c1'
    by_cases c2 : L % 2 = 1
    · rw [ite_eq_left (side.mpr c2)]
      rw [ite_eq_left c2] at i2
      obtain ⟨f1, f2⟩ := OdoDrive.Bridge.fine_left (by omega) c2 i5
      by_cases c3 : a.toNat / 2 ^ shiftAt L % 2 = 1
      · rw [ite_eq_left ((odd a).mpr c3)]
        rw [ite_eq_left c3] at i2
        obtain ⟨g1, g2⟩ := f1 c3
        have g1 := g1 c1'
        have s : (a + (1 : UInt64) <<< (12 + (50 - left) / 2)).toNat = a.toNat + 2 ^ shiftAt L := by rw [UInt64.toNat_add, sz]; omega
        have e1 := window a (a + (1 : UInt64) <<< (12 + (50 - left) / 2)) b (fun S hS => ?_) i6 ?_ (by rw [s]; exact g2) (by rw [s]; omega)
        · revert e1
          generalize (dite (n < 10) _ _ : Round 176 Any M (left - 1)) = z
          cases z <;> exact id
        · subst hS; rw [s]; exact i2
        · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 12 ≤ _ by omega)) i5.2)
      · rw [ite_eq_right (mt (odd a).mp c3)]
        rw [ite_eq_right c3] at i2
        exact on i2 fun _ => f2 c3
    · rw [ite_eq_right (mt side.mp c2)]
      rw [ite_eq_right c2] at i2
      obtain ⟨f1, f2⟩ := OdoDrive.Bridge.fine_right (by omega) c2 i5
      by_cases c3 : b.toNat / 2 ^ shiftAt L % 2 = 1
      · rw [ite_eq_left ((odd b).mpr c3)]
        rw [ite_eq_left c3] at i2
        obtain ⟨g1, g2⟩ := f1 c3
        have g1 := g1 c1'
        have s : (b - (1 : UInt64) <<< (12 + (50 - left) / 2)).toNat = b.toNat - 2 ^ shiftAt L := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [sz]; omega)), sz]
        have e1 := window (b - (1 : UInt64) <<< (12 + (50 - left) / 2)) a (b - (1 : UInt64) <<< (12 + (50 - left) / 2)) (fun S hS => ?_) (by rw [s]; omega) ?_
          (by rw [s]; exact g2) i6
        · revert e1
          generalize (dite (n < 10) _ _ : Round 176 Any M (left - 1)) = z
          cases z <;> exact id
        · subst hS; rw [s]; exact i2
        · rw [s]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub (Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 12 ≤ _ by omega)) i5.1) p12)
      · rw [ite_eq_right (mt (odd b).mp c3)]
        rw [ite_eq_right c3] at i2
        exact on i2 fun _ => f2 c3
  · rintro a b n m - ⟨done, i1, i2, i3, i4, i5, i6⟩
    simp only [UInt64.reduceToNat, cut, List.append_nil] at i2
    by_cases c1 : b ≤ a
    · rw [ite_eq_left c1]
      rw [decide_eq_true (UInt64.le_iff_toNat_le.mp c1)] at i2
      subst i2
      refine ⟨fun j h1 h2 _ => ?_, by show m.rounds ≤ _; rw [i4.rounds]; omega, ?_⟩
      · rw [Mem.words_set, ite_eq_right (by simpa using h2)]; exact i4.same j h1
      · rw [ite_eq_left ⟨rfl, by dsimp only; omega⟩]
        refine ⟨i4.same 174 (by decide), i3.1, ?_, i4.fits⟩
        rw [← i4.holds]
        exact between_congr fun j h1 h2 => by dsimp only at h2; rw [Mem.words_set, ite_eq_right (by simp only [UInt64.reduceToNat]; omega)]
    · rw [ite_eq_right c1]
      refine no_ranged i4 (by simp) (by omega) fun x => ?_
      rw [i2] at x
      exact c1 (UInt64.le_iff_toNat_le.mpr (of_decide_eq_true x.1))
  · exact ⟨[], by decide, by rw [← hc]; rfl, ⟨by simpa using hn, by omega⟩, by simpa [openings] using h, f, le⟩

/-! ## Everything -/

theorem sane_iff (above start length : UInt64) : sane above start length = true ↔ Sane above.toNat ⟨start.toNat, length.toNat⟩ := by
  unfold sane Sane
  have := start.toNat_lt
  have e : (18446744073709551615 - start).toNat = 18446744073709551615 - start.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.reduceToNat, e]
  omega

/-- What the memory says after the core. -/
def told (m : M) : Bool × List Action := (decide (m.words 174 = 1), (OdoDrive.Actions.listIn 176 m.words).getD [])

theorem finish_does {n answer : UInt64} {room : n.toNat ≤ 10} (hh : between m.words 8 (38 + 12 * n.toNat) = l.flatMap encode)
    (hf : ∀ a ∈ l, Fits a) : (finish m n answer room).words 174 = answer ∧ (finish m n answer room).rounds = m.rounds ∧
      Listed (finish m n answer room) (l ++ [.read (target 0)]) := by
  have e : (38 + 12 * n : UInt64).toNat = 38 + 12 * n.toNat := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have k : ∀ x : UInt64, x.toNat ≤ 3 → (38 + 12 * n + x).toNat = 38 + 12 * n.toNat + x.toNat := fun x hx => by rw [UInt64.toNat_add, e]; omega
  have wd : ∀ j, (finish m n answer room).words j = if j = 174 then answer else if j = 1 then 38 + 12 * n + 3 else if j = 0 then 8
      else if j = 38 + 12 * n.toNat + 2 then 0 else if j = 38 + 12 * n.toNat + 1 then 0
      else if j = 38 + 12 * n.toNat then 2 + 4294967296 * 0x402c else m.words j := fun j => by
    simp only [finish, Mem.words_set, k 1 (by decide), k 2 (by decide), e, UInt64.reduceToNat]
  have start : Lists m.words m (38 + 12 * n.toNat) l m.rounds := ⟨hh, hf, by omega, fun _ _ => rfl, rfl⟩
  -- The list as it would be without the reader's words.
  have h := start.more (m' := (((m.set (38 + 12 * n) (2 + 4294967296 * 0x402c) (by rw [e]; simp; omega)).set (38 + 12 * n + 1) 0 (by rw [k 1 (by decide)]; simp; omega)).set
      (38 + 12 * n + 2) 0 (by rw [k 2 (by decide)]; simp; omega))) (a := 2 + 4294967296 * 0x402c) (b := 0) (c := 0) (x := .read (target 0)) (by omega)
    (by show target 0 < 2 ^ 32; decide) (by decide) rfl
    (fun j _ => by simp only [Mem.words_set, k 1 (by decide), k 2 (by decide), e, UInt64.reduceToNat])
  refine ⟨by rw [wd]; rfl, rfl, ⟨?_, ?_, h.fits⟩⟩
  · rw [wd 0, wd 1]; simp only [Nat.reduceEqDiff, ite_true, ite_false, Nat.zero_ne_one, k 3 (by decide), OdoDrive.Actions.head, UInt64.reduceToNat]; omega
  · rw [wd 0, wd 1]; simp only [Nat.reduceEqDiff, ite_true, ite_false, Nat.zero_ne_one, k 3 (by decide), UInt64.reduceToNat]
    rw [← h.holds]
    refine between_congr fun j h1 h2 => ?_
    rw [wd, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [Mem.words_set, k 1 (by decide), k 2 (by decide), e, UInt64.reduceToNat]

/-- The device gets nothing. -/
theorem refused {r : Nat} (hh : between m.words 8 38 = OdoDrive.Bridge.shut.flatMap encode) (hr : m.rounds ≤ r) :
    told (finish m 0 0 (by decide)) = (false, OdoDrive.Bridge.shut ++ [.read (target 0)]) ∧ (finish m 0 0 (by decide)).rounds ≤ r := by
  have fits : ∀ a ∈ OdoDrive.Bridge.shut, Fits a := (shut_does ⟨fun _ => 0, 0⟩).fits
  obtain ⟨f1, f2, f3⟩ := finish_does (m := m) (n := 0) (answer := 0) (room := by decide) hh fits
  refine ⟨?_, by rw [f2]; exact hr⟩
  unfold told
  rw [f1, show OdoDrive.Actions.listIn 176 _ = _ from f3.read]; rfl

/-- The list so far, when a range is done, begins with the shutting. -/
theorem prefix_holds {l' : List Action} {q : Nat} (hq : 38 ≤ q) (h : between m.words 8 q = (OdoDrive.Bridge.shut ++ l').flatMap encode) :
    between m.words 8 38 = OdoDrive.Bridge.shut.flatMap encode := by
  rw [between_append _ (k := 38) (by omega) hq, List.flatMap_append] at h
  exact (List.append_inj h (by rw [OdoDrive.Core.Actions.between_length]; rfl)).1

/-- After both ranges, or after what was left of them. -/
theorem ending_does {p : Prop} [Decidable p] {K r : Nat} {l' : List Action} (hr : m.rounds ≤ r) (hK : p → K ≤ 10)
    (h : if p then m.words 174 = 1 ∧ (m.words 173).toNat = K ∧ between m.words 8 (38 + 12 * K) = (OdoDrive.Bridge.shut ++ l').flatMap encode ∧
        ∀ a ∈ OdoDrive.Bridge.shut ++ l', Fits a
      else m.words 174 = 0 ∧ ∃ q l'', q ≤ 158 ∧ 38 ≤ q ∧ between m.words 8 q = (OdoDrive.Bridge.shut ++ l'').flatMap encode) :
    told (ending m) = (if p then (true, OdoDrive.Bridge.shut ++ l' ++ [.read (target 0)]) else (false, OdoDrive.Bridge.shut ++ [.read (target 0)])) ∧
      (ending m).rounds ≤ r := by
  unfold ending
  have g : m.get 174 (by decide) = m.words 174 := rfl
  by_cases c : p
  · rw [ite_eq_left c] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hK := hK c
    subst h2
    rw [ite_eq_left (g.trans h1)]
    dsimp only
    rw [dite_eq_left (show m.get 173 (by decide) ≤ 10 from UInt64.le_iff_toNat_le.mpr hK)]
    obtain ⟨f1, f2, f3⟩ := finish_does (n := m.get 173 (by decide)) (answer := 1) (room := hK) h3 h4
    refine ⟨?_, by rw [f2]; exact hr⟩
    unfold told
    rw [f1, show OdoDrive.Actions.listIn 176 _ = _ from f3.read]; rfl
  · rw [ite_eq_right c] at h ⊢
    obtain ⟨h1, q, l'', -, h2, h3⟩ := h
    rw [ite_eq_right (by rw [g, h1]; decide)]
    exact refused (prefix_holds h2 h3) hr

theorem plan_does (m : M) : told (plan m) = planned m.words ∧ (plan m).rounds ≤ m.rounds + 100 := by
  have s := shut_does m
  obtain ⟨m1, hm1⟩ : ∃ m1 : M, m1 = (shut m).set 174 1 (by decide) := ⟨_, rfl⟩
  have w1 : ∀ j, m1.words j = if j = 174 then 1 else (shut m).words j := fun j => by rw [hm1]; rfl
  have s1 : Lists m1.words m1 (38 + 12 * 0) OdoDrive.Bridge.shut m.rounds :=
    ⟨by rw [← s.holds]; exact between_congr fun j h1 h2 => by rw [w1, ite_eq_right (by omega)], s.fits, by decide, fun _ _ => rfl, by rw [hm1]; exact s.rounds⟩
  have keep : ∀ j, 168 ≤ j → j ≠ 174 → m1.words j = m.words j := fun j h1 h2 => by rw [w1, ite_eq_right h2]; exact s.same j h1
  unfold plan planned OdoDrive.Bridge.plan
  rw [← hm1]
  clear hm1 s
  dsimp only
  obtain ⟨above, ha⟩ : ∃ x, m.words 172 = x := ⟨_, rfl⟩
  obtain ⟨start, hs⟩ : ∃ x, m.words 168 = x := ⟨_, rfl⟩
  obtain ⟨length, hl⟩ : ∃ x, m.words 169 = x := ⟨_, rfl⟩
  obtain ⟨data, hd⟩ : ∃ x, m.words 170 = x := ⟨_, rfl⟩
  obtain ⟨size, hz⟩ : ∃ x, m.words 171 = x := ⟨_, rfl⟩
  rw [show m.get 172 (by decide) = above from ha, show m.get 168 (by decide) = start from hs, show m.get 169 (by decide) = length from hl,
    show m.get 170 (by decide) = data from hd, show m.get 171 (by decide) = size from hz, ha, hs, hl, hd, hz]
  have g : (above % 68719476736 = 0 && (sane above start length && sane above data size) : Bool) = true ↔
      above.toNat % 2 ^ 36 = 0 ∧ Sane above.toNat ⟨start.toNat, length.toNat⟩ ∧ Sane above.toNat ⟨data.toNat, size.toNat⟩ := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, sane_iff, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.reduceToNat]
  by_cases c0 : (above % 68719476736 = 0 && (sane above start length && sane above data size) : Bool) = true
  rotate_left
  · rw [ite_eq_right c0, ite_eq_right (fun x : Possible .. => c0 (g.mpr x.1))]
    exact refused s1.holds (by rw [s1.rounds]; omega)
  have c0' := g.mp c0
  obtain ⟨g0, g1, g2⟩ := c0'
  have a172 : (m1.words 172).toNat = above.toNat := by rw [keep 172 (by decide) (by decide), ha]
  have sum : ∀ {x y : UInt64}, Sane above.toNat ⟨x.toNat, y.toNat⟩ → (x + y).toNat = x.toNat + y.toNat := fun h => by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h.2.2.1
  have fine : ∀ {x y : UInt64}, Sane above.toNat ⟨x.toNat, y.toNat⟩ → Fine 50 x.toNat (x + y).toNat := fun h => by
    rw [sum h]; obtain ⟨h1, h2, -, -⟩ := h
    dsimp only at h1 h2
    exact OdoDrive.Bridge.fine_start h1 (by omega)
  rw [ite_eq_left c0]
  obtain ⟨q1, q2, q3⟩ := range_does (a := start) (b := start + length) (n := 0) s1 rfl (by decide) a172 (by omega) g1.2.2.2 fun _ => fine g1
  rw [sum g1] at q3
  have e : (Possible above.toNat ⟨start.toNat, length.toNat⟩ ⟨data.toNat, size.toNat⟩) ↔
      (blocksOf ⟨start.toNat, length.toNat⟩).2 = true ∧ (blocksOf ⟨data.toNat, size.toNat⟩).2 = true ∧
        (blocksOf ⟨start.toNat, length.toNat⟩).1.length + (blocksOf ⟨data.toNat, size.toNat⟩).1.length ≤ 10 :=
    ⟨fun x => x.2, fun x => ⟨⟨g0, g1, g2⟩, x⟩⟩
  rw [show cut 50 start.toNat (start.toNat + length.toNat) = blocksOf ⟨start.toNat, length.toNat⟩ from rfl] at q3
  generalize blocksOf ⟨start.toNat, length.toNat⟩ = x at q3 e ⊢
  generalize range m1 start (start + length) 0 = m2 at q1 q2 q3 ⊢
  by_cases c1 : x.2 = true ∧ 0 + x.1.length ≤ 10
  rotate_left
  · rw [ite_eq_right c1] at q3
    obtain ⟨h1, q, l'', -, h2, h3⟩ := q3
    rw [ite_eq_right (by rw [show m2.get 174 (by decide) = 0 from h1]; decide), ite_eq_right (fun y => c1 ⟨(e.mp y).1, by have := (e.mp y).2.2; omega⟩)]
    exact refused (prefix_holds h2 h3) (by omega)
  rw [ite_eq_left c1] at q3
  obtain ⟨h1, h2, h3, h4⟩ := q3
  rw [ite_eq_left (show m2.get 174 (by decide) = 1 from h1.trans (w1 174)), show m2.get 173 (by decide) = m2.words 173 from rfl]
  have s2 : Lists m2.words m2 (38 + 12 * (0 + x.1.length)) (OdoDrive.Bridge.shut ++ openings above.toNat 0 x.1) m2.rounds :=
    ⟨h3, h4, by omega, fun _ _ => rfl, rfl⟩
  obtain ⟨t1, t2, t3⟩ := range_does (a := data) (b := data + size) (n := m2.words 173) s2 h2 c1.2
    (by rw [q1 172 (by decide) (by decide) (by decide)]; exact a172) (by omega) g2.2.2.2 fun _ => fine g2
  rw [sum g2, show cut 50 data.toNat (data.toNat + size.toNat) = blocksOf ⟨data.toNat, size.toNat⟩ from rfl] at t3
  generalize blocksOf ⟨data.toNat, size.toNat⟩ = y at t3 e ⊢
  generalize range m2 data (data + size) (m2.words 173) = m3 at t1 t2 t3 ⊢
  have d := ending_does (m := m3) (p := y.2 = true ∧ 0 + x.1.length + y.1.length ≤ 10) (K := 0 + x.1.length + y.1.length) (r := m.rounds + 100)
    (l' := openings above.toNat 0 (x.1 ++ y.1)) (by omega) (fun z => z.2) (by
      by_cases c2 : y.2 = true ∧ 0 + x.1.length + y.1.length ≤ 10
      · rw [ite_eq_left c2] at t3 ⊢
        rw [openings_append, ← List.append_assoc]
        exact ⟨by rw [t3.1, h1, w1]; rfl, t3.2⟩
      · rw [ite_eq_right c2] at t3 ⊢
        obtain ⟨z1, q, l'', z2, z3, z4⟩ := t3
        exact ⟨z1, q, _, z2, z3, by rw [z4, List.append_assoc]⟩)
  refine ⟨d.1.trans ?_, d.2⟩
  have e' : (y.2 = true ∧ 0 + x.1.length + y.1.length ≤ 10) ↔ Possible above.toNat ⟨start.toNat, length.toNat⟩ ⟨data.toNat, size.toNat⟩ := by
    rw [e, Nat.zero_add]; exact ⟨fun z => ⟨c1.1, z⟩, fun z => z.2⟩
  by_cases c2 : y.2 = true ∧ 0 + x.1.length + y.1.length ≤ 10
  · rw [ite_eq_left c2, ite_eq_left (e'.mp c2)]
  · rw [ite_eq_right c2, ite_eq_right (mt e'.mpr c2)]

/-- The core, as a core. Its input is the whole memory, with anything in it. -/
def planner : Core Unit (Nat → UInt64) (Bool × List Action) where
  specification _ words := planned words
  running _ words := told (plan ⟨words, 0⟩)
  rounds _ words := (plan ⟨words, 0⟩).rounds
  budget _ := 100

/-- **The core keeps the promises of a core:** on any content of the memory. -/
theorem planner_keeps : planner.Promise where
  equal _ words := (plan_does ⟨words, 0⟩).1
  bounded _ words := by have := (plan_does ⟨words, 0⟩).2; rwa [Nat.zero_add] at this

end OdoDrive.Core.Bridge
