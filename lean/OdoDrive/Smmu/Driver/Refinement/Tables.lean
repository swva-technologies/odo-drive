-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Refinement.Words

/-!
# The core of an SMMU's driver: the tables of a device

`piece_ends`: the core writes the descriptors that the specification says.
-/

namespace OdoDrive.Core.Smmu

open OdoDrive.Smmu (Config State Slot Answer Job configOf stateOf span)

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat}

/-- The ranges of a device are not too long for sums. -/
structure Small (x : Slot) : Prop where
  /-- The rings. -/
  start : x.start ≤ 2 ^ 44
  /-- They are not empty. -/
  length : 1 ≤ x.length ∧ x.length ≤ 2 ^ 44
  /-- The buffers. -/
  data : x.data ≤ 2 ^ 44
  /-- They are not empty. -/
  size : 1 ≤ x.size ∧ x.size ≤ 2 ^ 44

/-- The words `a` to `d` are the four ends. -/
structure Ends4 (x : Slot) (a b c d : UInt64) : Prop where
  /-- The first byte of the rings. -/
  a : a.toNat = x.start
  /-- The last. -/
  b : b.toNat = x.start + x.length - 1
  /-- The first byte of the buffers. -/
  c : c.toNat = x.data
  /-- The last. -/
  d : d.toNat = x.data + x.size - 1

theorem shifts {a b : UInt64} {B : Nat} (hb : b.toNat = B) (h : B < 64) : (a >>> b).toNat = a.toNat / 2 ^ B := by
  rw [UInt64.toNat_shiftRight, hb, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]

/-- What the shifts of a level stand for. -/
structure Level (level : Nat) (by_ bits : UInt64) (B : Nat) : Prop where
  /-- The shift. -/
  by_ : by_.toNat = B
  /-- It is between that of a page and that of a gigabyte. -/
  small : 12 ≤ B ∧ B ≤ 30
  /-- So many bytes. -/
  span : span level = 2 ^ B
  /-- The last level is that of pages. -/
  last : B = 12 ↔ level = 3
  /-- There are three. -/
  three : level ≤ 3
  /-- What stands beside an address. -/
  bits : bits.toNat = if level = 3 then 0x7ff else 0x7fd

theorem descriptor_toNat {c : Config} {key level B P : Nat} {x : Slot} {a b d f next bits by_ p : UInt64} (v : Level level by_ bits B) (sm : Small x)
    (en : Ends4 x a b d f) (hn : level < 3 → next.toNat = c.below key + 4096 * (4 * (level - 1))) (bn : c.below key ≤ 2 ^ 44) (hp : p.toNat = P)
    (bP : P ≤ 2 ^ 46) : (descriptor a b d f next bits by_ p).toNat = c.descriptor key x level P := by
  obtain ⟨a1, ⟨a2, a3⟩, a4, a5, a6⟩ := sm
  have pw : 2 ^ B ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) v.small.2
  have p1 : 1 ≤ 2 ^ B := Nat.two_pow_pos _
  have sm' := v.small
  have la : (p + (((1 : UInt64) <<< by_) - 1)).toNat = P + (2 ^ B - 1) := by
    have o := shifted (lit 1) v.by_ (by omega) (by simp only [UInt64.reduceToNat]; omega)
    rw [show UInt64.toNat 1 = 1 from rfl, Nat.one_mul] at o
    rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [o]; exact p1)), o, hp]
    simp only [UInt64.reduceToNat]; omega
  have cv : (((decide (a ≤ p) && decide (p + (((1 : UInt64) <<< by_) - 1) ≤ b)) || (decide (d ≤ p) && decide (p + (((1 : UInt64) <<< by_) - 1) ≤ f))) = true) ↔
      x.Covers P (span level) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, la, en.a, en.b, en.c, en.d, hp]
    unfold Slot.Covers
    rw [v.span]
    omega
  have sh : ∀ y : UInt64, (y >>> by_).toNat = y.toNat / 2 ^ B := fun y => shifts v.by_ (by omega)
  have bt := v.bits
  have ls := v.last
  have by12 : by_ = 12 ↔ level = 3 := by rw [eq_iff, v.by_]; exact ls
  unfold descriptor Config.descriptor
  dsimp only
  by_cases c1 : x.Covers P (span level)
  · rw [ite_eq_left (cv.mpr c1), ite_eq_left c1, UInt64.toNat_add, hp, bt]
    split <;> omega
  rw [ite_eq_right (mt cv.mp c1), ite_eq_right c1]
  by_cases c2 : level = 3
  · rw [ite_eq_left (by12.mpr c2), ite_eq_right (by omega)]; rfl
  rw [ite_eq_right (mt by12.mp c2)]
  have l3 : level < 3 := by have := v.three; omega
  have hn := hn l3
  have ad : ∀ y : UInt64, y.toNat ≤ 16384 → (next + y).toNat = c.below key + 4096 * (4 * (level - 1)) + y.toNat := fun y hy => by
    rw [UInt64.toNat_add, hn]; omega
  simp only [eq_iff, sh, hp, en.a, en.b, en.c, en.d]
  unfold Slot.hit Slot.edge
  rw [v.span]
  simp only [Nat.reduceEqDiff, ite_true, ite_false]
  by_cases h0 : x.start / 2 ^ B = P / 2 ^ B
  · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_left ⟨l3, by decide⟩, ad 3 (by decide)]; rfl
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : (x.start + x.length - 1) / 2 ^ B = P / 2 ^ B
  · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left ⟨l3, by decide⟩, ad 4099 (by decide)]; simp only [UInt64.reduceToNat]; omega
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : x.data / 2 ^ B = P / 2 ^ B
  · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left ⟨l3, by decide⟩, ad 8195 (by decide)]; simp only [UInt64.reduceToNat]; omega
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : (x.data + x.size - 1) / 2 ^ B = P / 2 ^ B
  · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left ⟨l3, by decide⟩, ad 12291 (by decide)]; simp only [UInt64.reduceToNat]; omega
  rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right (fun h => absurd h.2 (by decide))]; rfl

theorem eightOf_ends (h : Is w m s 96 [] n) (hs : s.Shaped) {key level B P T : Nat} {x : Slot} {address a b d f next bits by_ p : UInt64}
    (v : Level level by_ bits B) (sm : Small x) (en : Ends4 x a b d f)
    (hn : level < 3 → next.toNat = (configOf w).below key + 4096 * (4 * (level - 1))) (bn : (configOf w).below key ≤ 2 ^ 44) (hp : p.toNat = P)
    (bP : P ≤ 2 ^ 45 + 2 ^ 31) (ht : address.toNat = T) {a' : Answer}
    (ha : (s, [.store T ((configOf w).eight key x level P) 0], tiding (configOf w) s q n) = a') :
    Ends w q (eightOf m address a b d f next bits by_ p) a' := by
  have pw : 2 ^ B ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) v.small.2
  have sm' := v.small
  have o := shifted (lit 1) v.by_ (by omega) (by simp only [UInt64.reduceToNat]; omega)
  rw [show UInt64.toNat 1 = 1 from rfl, Nat.one_mul] at o
  have at_ : ∀ {y : UInt64} {Y : Nat}, y.toNat = Y → Y ≤ 7 → (p + y * ((1 : UInt64) <<< by_)).toNat = P + Y * span level := fun {y Y} hy bY => by
    have : Y * 2 ^ B ≤ 7 * 2 ^ 30 := Nat.mul_le_mul bY pw
    rw [UInt64.toNat_add, UInt64.toNat_mul, hp, hy, o, v.span]; omega
  have d0 := descriptor_toNat (p := p) v sm en hn bn hp (by omega)
  have g : ∀ {y : UInt64} {Y : Nat}, y.toNat = Y → Y ≤ 7 → (descriptor a b d f next bits by_ (p + y * ((1 : UInt64) <<< by_))).toNat =
      (configOf w).descriptor key x level (P + Y * span level) := fun {y Y} hy bY => by
    have : Y * 2 ^ B ≤ 7 * 2 ^ 30 := Nat.mul_le_mul bY pw
    exact descriptor_toNat v sm en hn bn (at_ hy bY) (by rw [v.span]; omega)
  have d1 : (descriptor a b d f next bits by_ (p + ((1 : UInt64) <<< by_))).toNat = (configOf w).descriptor key x level (P + span level) := by
    refine descriptor_toNat v sm en hn bn ?_ (by rw [v.span]; omega)
    rw [UInt64.toNat_add, hp, o, v.span]; omega
  unfold eightOf
  dsimp only
  refine (h.store ht ?_ ?_).finish (lit 115) hs ha
  · unfold Config.eight
    simp only [low_toNat, high_toNat, d0, d1, g (lit 2) (by decide), g (lit 3) (by decide), g (lit 4) (by decide), g (lit 5) (by decide),
      g (lit 6) (by decide), g (lit 7) (by decide)]
    rfl
  · unfold Config.eight
    have b0 := d0 ▸ UInt64.toNat_lt _
    have b1 := d1 ▸ UInt64.toNat_lt _
    have b : ∀ {y : UInt64} {Y : Nat}, y.toNat = Y → Y ≤ 7 → (configOf w).descriptor key x level (P + Y * span level) < 2 ^ 64 := fun hy bY =>
      g hy bY ▸ UInt64.toNat_lt _
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨low_lt _, high_lt b0, low_lt _, high_lt b1, low_lt _, high_lt (b (lit 2) (by decide)), low_lt _, high_lt (b (lit 3) (by decide)),
      low_lt _, high_lt (b (lit 4) (by decide)), low_lt _, high_lt (b (lit 5) (by decide)), low_lt _, high_lt (b (lit 6) (by decide)), low_lt _,
      high_lt (b (lit 7) (by decide))⟩

theorem pick_edge {x : Slot} {a b c d : UInt64} (en : Ends4 x a b c d) {t : UInt64} {T : Nat} (ht : t.toNat = T) :
    (pick t a b c d).toNat = x.edge T := by
  unfold pick Slot.edge
  to_nat [ht]
  exact pick_toNat en.a (pick_toNat en.b (pick_toNat en.c en.d))

theorem edge_le {x : Slot} (sm : Small x) (n : Nat) : x.edge n ≤ 2 ^ 45 := by
  obtain ⟨a1, ⟨a2, a3⟩, a4, a5, a6⟩ := sm
  unfold Slot.edge
  repeat' split
  all_goals omega

theorem piece_ends (h : Is w m s 96 [] n) (hs : s.Shaped) (k : (configOf w).Shaped) {key x : UInt64} {K N : Nat} (hK : key.toNat = K) (bK : K ≤ 16)
    (hN : x.toNat = N) (bN : N < (configOf w).pieces) (sm : Small (s.slots K)) {a' : Answer}
    (ha : (s, [(configOf w).piece K (s.slots K) N], tiding (configOf w) s q n) = a') : Ends w q (piece m key x) a' := by
  obtain ⟨r1, r2, r3⟩ := h.roots k
  obtain ⟨t1, t2⟩ := h.root k hK bK
  obtain ⟨b1, b2⟩ := h.below k hK bK
  obtain ⟨a1, ⟨a2, a3⟩, a4, a5, a6⟩ := sm
  have g1 := h.s_start hK (by omega)
  have g2 := h.s_length hK (by omega)
  have g3 := h.s_data hK (by omega)
  have g4 := h.s_size hK (by omega)
  have en : Ends4 (s.slots K) (of m key 3 (by decide)) (of m key 3 (by decide) + of m key 4 (by decide) - 1) (of m key 5 (by decide))
      (of m key 5 (by decide) + of m key 6 (by decide) - 1) := by
    refine ⟨g1, ?_, g3, ?_⟩
    · have : (of m key 3 (by decide) + of m key 4 (by decide)).toNat = (s.slots K).start + (s.slots K).length := by rw [UInt64.toNat_add, g1, g2]; omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [this]; simp only [UInt64.reduceToNat]; omega)), this]; rfl
    · have : (of m key 5 (by decide) + of m key 6 (by decide)).toNat = (s.slots K).data + (s.slots K).size := by rw [UInt64.toNat_add, g3, g4]; omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [this]; simp only [UInt64.reduceToNat]; omega)), this]; rfl
  have fi : (64 * Smmu.roots m).toNat = 64 * (configOf w).roots := by rw [UInt64.toNat_mul, r1]; simp only [UInt64.reduceToNat]; omega
  unfold Config.pieces at bN
  subst ha
  unfold piece Config.piece
  dsimp only
  to_nat [fi, hN]
  by_cases c : N < 64 * (configOf w).roots
  · rw [ite_eq_left c, ite_eq_left c]
    refine eightOf_ends h hs (level := 1) (B := 30) ⟨rfl, by decide, rfl, by decide, by decide, rfl⟩ ⟨a1, ⟨a2, a3⟩, a4, a5, a6⟩ en (fun _ => b1) (by omega) ?_ (P := 2 ^ 33 * N)
      (by omega) ?_ rfl
    · rw [UInt64.toNat_mul, hN]; simp only [UInt64.reduceToNat]; omega
    · rw [UInt64.toNat_add, UInt64.toNat_mul, t1, hN]; simp only [UInt64.reduceToNat]; omega
  rw [ite_eq_right c, ite_eq_right c]
  have m1 : (x - 64 * Smmu.roots m).toNat = N - 64 * (configOf w).roots := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [fi, hN]; omega)), fi, hN]
  generalize x - 64 * Smmu.roots m = y at m1 ⊢
  have bM : N - 64 * (configOf w).roots < 512 := by omega
  generalize N - 64 * (configOf w).roots = Y at m1 bM ⊢
  have dv : (y / 64).toNat = Y / 64 := by rw [UInt64.toNat_div, m1]; rfl
  have md : (y % 64).toNat = Y % 64 := by rw [UInt64.toNat_mod, m1]; rfl
  have ad : (Smmu.below m key + 64 * y).toNat = (configOf w).below K + 64 * Y := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, b1, m1]; simp only [UInt64.reduceToNat]; omega
  have sm : Small (s.slots K) := ⟨a1, ⟨a2, a3⟩, a4, a5, a6⟩
  to_nat [dv]
  unfold Slot.first OdoDrive.Smmu.levelOf
  by_cases c4 : Y / 64 < 4
  · simp only [ite_eq_left c4]
    have bd := edge_le sm (Y / 64)
    refine eightOf_ends h hs (level := 2) (B := 21) ⟨rfl, by decide, rfl, by decide, by decide, rfl⟩ sm en (fun _ => ?_) (by omega) ?_
      (P := (s.slots K).edge (Y / 64) / 2 ^ 30 * 2 ^ 30 + 8 * span 2 * (Y % 64)) ?_ ad rfl
    · rw [UInt64.toNat_add, b1]; simp only [UInt64.reduceToNat]; omega
    · simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, pick_edge en dv, md, UInt64.reduceToNat, show span 2 = 2 ^ 21 from rfl]; omega
    · rw [show span 2 = 2 ^ 21 from rfl]; omega
  · simp only [ite_eq_right c4]
    have bd := edge_le sm (Y / 64 - 4)
    have d4 : (y / 64 - 4).toNat = Y / 64 - 4 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [dv]; simp only [UInt64.reduceToNat]; omega)), dv]; rfl
    refine eightOf_ends h hs (level := 3) (B := 12) ⟨rfl, by decide, rfl, by decide, by decide, rfl⟩ sm en (fun x => absurd x (by decide)) (by omega) ?_
      (P := (s.slots K).edge (Y / 64 - 4) / 2 ^ 21 * 2 ^ 21 + 8 * span 3 * (Y % 64)) ?_ ad rfl
    · simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, pick_edge en d4, md, UInt64.reduceToNat, show span 3 = 2 ^ 12 from rfl]; omega
    · rw [show span 3 = 2 ^ 12 from rfl]; omega

end OdoDrive.Core.Smmu
