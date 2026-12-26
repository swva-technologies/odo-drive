-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Report.Spec

/-!
# The readers of reports keep their promises
-/

namespace OdoDrive.Usb

theorem after_append (held : List UInt8) (a b : List Act) : after held (a ++ b) = after (after held a) b := by
  unfold after; rw [List.foldl_append]

theorem after_ups (l : List UInt8) : ∀ held : List UInt8, held.Nodup →
    (after held (l.map .up)).Nodup ∧ ∀ k, k ∈ after held (l.map .up) ↔ k ∈ held ∧ k ∉ l := by
  induction l with
  | nil => intro held h; exact ⟨h, fun k => by simp [after]⟩
  | cons a l ih =>
    intro held h
    obtain ⟨h1, h2⟩ := ih (held.erase a) (h.erase a)
    refine ⟨h1, fun k => (h2 k).trans ?_⟩
    rw [h.mem_erase_iff, List.mem_cons, not_or]
    constructor
    · rintro ⟨⟨x, y⟩, z⟩; exact ⟨y, x, z⟩
    · rintro ⟨y, x, z⟩; exact ⟨⟨x, y⟩, z⟩

theorem after_downs (l : List UInt8) : ∀ held : List UInt8, after held (l.map .down) = l.reverse ++ held := by
  induction l with
  | nil => intro held; rfl
  | cons k l ih =>
    intro held
    rw [List.reverse_cons, List.append_assoc]
    exact ih (k :: held)

theorem mem_changes_up {held now : List UInt8} {k : UInt8} : .up k ∈ changes held now ↔ k ∈ held ∧ k ∉ now := by
  simp [changes]

theorem mem_changes_down {held now : List UInt8} {k : UInt8} : .down k ∈ changes held now ↔ k ∈ now ∧ k ∉ held := by
  simp [changes]

theorem moves_changes (held now : List UInt8) : moves (changes held now) = [] := by
  simp [moves, changes, List.filterMap_append, List.filterMap_map, Function.comp_def]

theorem changes_right {held now : List UInt8} (h : held.Nodup) (n : now.Nodup) :
    (after held (changes held now)).Perm now := by
  unfold changes
  obtain ⟨u, m⟩ := after_ups (held.filter fun k => !now.contains k) held h
  rw [after_append, after_downs]
  refine (List.perm_ext_iff_of_nodup ?_ n).mpr fun k => ?_
  · rw [List.nodup_append]
    refine ⟨List.pairwise_reverse.mpr ((n.filter _).imp Ne.symm), u, ?_⟩
    intro a ha b hb e
    subst e
    simp only [List.mem_reverse, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ha
    exact ha.2 ((m _).mp hb).1
  · rw [List.mem_append, m k]
    simp only [List.mem_reverse, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    by_cases a : k ∈ now <;> by_cases b : k ∈ held <;> simp [a, b]

theorem eraseDups_nodup : ∀ (n : Nat) (l : List UInt8), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun x => ?_, eraseDups_nodup n _ (Nat.le_trans (List.length_filter_le _ _) (by simpa using h))⟩
    rw [List.mem_eraseDups] at x
    simp at x

theorem eraseDups_length : ∀ (n : Nat) (l : List UInt8), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have f := List.length_filter_le (fun b => !b == a) l
    have := eraseDups_length n (l.filter fun b => !b == a) (Nat.le_trans f (by simpa using h))
    omega

/-- The eight keys that have a bit of their own. -/
theorem special_nodup (p : Nat → Bool) : (((List.range 8).filter p).map fun i => (224 : UInt8) + i.toUInt8).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range.filter p)
  intro a b ha hb ne e
  have ha := List.mem_range.mp (List.mem_filter.mp ha |>.1)
  have hb := List.mem_range.mp (List.mem_filter.mp hb |>.1)
  refine ne ?_
  have := congrArg UInt8.toNat e
  simp only [UInt8.toNat_add, Nat.toUInt8, UInt8.toNat_ofNat'] at this
  simp at this
  omega

theorem special_range {p : Nat → Bool} {k : UInt8} (h : k ∈ ((List.range 8).filter p).map fun i => (224 : UInt8) + i.toUInt8) :
    224 ≤ k ∧ k ≤ 231 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  have hi := List.mem_range.mp (List.mem_filter.mp hi |>.1)
  simp only [UInt8.le_iff_toNat_le, UInt8.toNat_add, Nat.toUInt8, UInt8.toNat_ofNat']
  simp
  omega

/-- What a keyboard's report says is held has two parts. -/
theorem keys_parts {report now : List UInt8} (h : keys report = some now) :
    ∃ special others, now = special ++ others ∧ special.Nodup ∧ others.Nodup ∧ others.length ≤ 6 ∧
      (∀ k ∈ special, 224 ≤ k ∧ k ≤ 231) ∧ ∀ k ∈ others, ¬ (224 ≤ k ∧ k ≤ 231) := by
  unfold keys at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    refine ⟨_, _, rfl, special_nodup _, eraseDups_nodup _ _ (Nat.le_refl _), ?_, fun k => special_range, ?_⟩
    · refine Nat.le_trans (eraseDups_length _ _ (Nat.le_refl _)) (Nat.le_trans (List.length_filter_le _ _) ?_)
      rw [List.length_take]; exact Nat.min_le_left _ _
    · intro k hk
      rw [List.mem_eraseDups, List.mem_filter] at hk
      have := hk.2
      simp only [decide_eq_true_eq, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at this ⊢
      omega

theorem keys_nodup {report now : List UInt8} (h : keys report = some now) : now.Nodup := by
  obtain ⟨s, o, rfl, hs, ho, -, rs, ro⟩ := keys_parts h
  exact List.nodup_append.mpr ⟨hs, ho, fun a ha b hb e => ro b hb (e ▸ rs a ha)⟩

theorem buttons_nodup {report now : List UInt8} (h : buttons report = some now) : now.Nodup := by
  unfold buttons at h
  split at h
  · cases h
  · cases h
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range.filter _)
    intro a b ha hb ne e
    have ha := List.mem_range.mp (List.mem_filter.mp ha |>.1)
    have hb := List.mem_range.mp (List.mem_filter.mp hb |>.1)
    refine ne ?_
    have := congrArg UInt8.toNat e
    simp only [UInt8.toNat_add, Nat.toUInt8, UInt8.toNat_ofNat'] at this
    simp at this
    omega

theorem buttons_few {report now : List UInt8} (h : buttons report = some now) {k : UInt8} (hk : k ∈ now) : 1 ≤ k ∧ k ≤ 3 := by
  unfold buttons at h
  split at h
  · cases h
  · cases h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    have hi := List.mem_range.mp (List.mem_filter.mp hi |>.1)
    simp only [UInt8.le_iff_toNat_le, UInt8.toNat_add, Nat.toUInt8, UInt8.toNat_ofNat']
    simp
    omega

/-- Two lists without a common member, whose members are all in a third one, are together no longer than that. -/
theorem together {a b l : List UInt8} (ha : a.Nodup) (hb : b.Nodup) (d : ∀ k ∈ a, k ∉ b) (sa : a ⊆ l) (sb : b ⊆ l) :
    a.length + b.length ≤ l.length := by
  rw [← List.length_append]
  have n : (a ++ b).Nodup := List.nodup_append.mpr ⟨ha, hb, fun x hx y hy e => d x hx (e ▸ hy)⟩
  exact n.length_le_of_subset (List.append_subset.mpr ⟨sa, sb⟩)

theorem in_special {k : UInt8} (h : 224 ≤ k ∧ k ≤ 231) : k ∈ [224, 225, 226, 227, 228, 229, 230, (231 : UInt8)] := by
  simp only [UInt8.le_iff_toNat_le] at h
  have : k.toNat = 224 ∨ k.toNat = 225 ∨ k.toNat = 226 ∨ k.toNat = 227 ∨ k.toNat = 228 ∨ k.toNat = 229 ∨ k.toNat = 230 ∨
    k.toNat = 231 := by simp at h; omega
  simp only [List.mem_cons, ← UInt8.toNat_inj]
  simpa using this

theorem in_buttons {k : UInt8} (h : 1 ≤ k ∧ k ≤ 3) : k ∈ [1, 2, (3 : UInt8)] := by
  simp only [UInt8.le_iff_toNat_le] at h
  have : k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3 := by simp at h; omega
  simp only [List.mem_cons, ← UInt8.toNat_inj]
  simpa using this

theorem changes_length (held now : List UInt8) : (changes held now).length =
    (held.filter fun k => !now.contains k).length + (now.filter fun k => !held.contains k).length := by simp [changes]

theorem moves_motion (l : List (Int × Int)) : moves (l.map fun (x, y) => .move x y) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

theorem after_moves (l : List (Int × Int)) (held : List UInt8) : after held (l.map fun (x, y) => .move x y) = held := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

/-- **The readers of reports keep their promises.** -/
theorem report_keeps : Report.Promise keyboard mouse unplugged where
  keyboard_right held report h := by
    unfold keyboard
    cases e : keys report with
    | none => exact .refl _
    | some now => exact changes_right h (keys_nodup e)
  keyboard_only held report h := by
    unfold keyboard
    cases e : keys report with
    | none => exact ⟨fun k => ⟨by simp, by simp⟩, rfl⟩
    | some now =>
      exact ⟨fun k => ⟨fun x => (mem_changes_down.mp x).symm, mem_changes_up.mp⟩, moves_changes _ _⟩
  keyboard_few before held report h := by
    unfold keyboard
    cases e : keys report with
    | none => simp
    | some now =>
      obtain ⟨s, o, rfl, hs, -, lo, rs, ro⟩ := keys_parts h
      obtain ⟨s', o', rfl, hs', -, lo', rs', ro'⟩ := keys_parts e
      dsimp only
      rw [changes_length, List.filter_append, List.filter_append, List.length_append, List.length_append]
      have a := List.length_filter_le (fun k => !(s' ++ o').contains k) o
      have b := List.length_filter_le (fun k => !(s ++ o).contains k) o'
      have c := together (l := [224, 225, 226, 227, 228, 229, 230, 231]) (hs.filter fun k => !(s' ++ o').contains k)
        (hs'.filter fun k => !(s ++ o).contains k)
        (fun k hk hk' => by
          simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append,
            not_or] at hk hk'
          exact hk.2.1 hk'.1)
        (fun k hk => in_special (rs k (List.mem_filter.mp hk |>.1)))
        (fun k hk => in_special (rs' k (List.mem_filter.mp hk |>.1)))
      simp only [List.length_cons, List.length_nil] at c
      omega
  mouse_right held report h := by
    unfold mouse
    rw [after_append, after_moves]
    cases e : buttons report with
    | none => exact .refl _
    | some now => exact changes_right h (buttons_nodup e)
  mouse_only held report h k := by
    unfold mouse
    rw [List.mem_append, List.mem_append]
    have d : ∀ f : UInt8 → Act, (∀ k x y, f k ≠ .move x y) → f k ∉ (motion report).toList.map fun (x, y) => .move x y := by
      intro f hf x
      obtain ⟨⟨a, b⟩, -, y⟩ := List.mem_map.mp x
      exact hf _ _ _ y.symm
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have x := x.resolve_right (d .down (by simp))
      cases e : buttons report with
      | none => rw [e] at x; cases x
      | some now => rw [e] at x; exact (mem_changes_down.mp x).symm
    · have x := x.resolve_right (d .up (by simp))
      cases e : buttons report with
      | none => rw [e] at x; cases x
      | some now => rw [e] at x; exact mem_changes_up.mp x
  mouse_moves held report := by
    unfold mouse moves
    rw [List.filterMap_append]
    have a := moves_motion (motion report).toList
    unfold moves at a
    rw [a]
    cases buttons report with
    | none => rfl
    | some now => rw [show List.filterMap _ (changes held now) = [] from moves_changes held now]; rfl
  mouse_few before held report h := by
    unfold mouse
    rw [List.length_append, List.length_map]
    have b : (motion report).toList.length ≤ 1 := by cases motion report <;> simp
    cases e : buttons report with
    | none => simp; omega
    | some now =>
      dsimp only
      rw [changes_length]
      have c := together (l := [1, 2, 3]) ((buttons_nodup h).filter fun k => !now.contains k)
        ((buttons_nodup e).filter fun k => !held.contains k)
        (fun k hk hk' => by
          simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hk hk'
          exact hk.2 hk'.1)
        (fun k hk => in_buttons (buttons_few h (List.mem_filter.mp hk |>.1)))
        (fun k hk => in_buttons (buttons_few e (List.mem_filter.mp hk |>.1)))
      simp only [List.length_cons, List.length_nil] at c
      omega
  unplugged_right held h := by
    unfold unplugged
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun k x => ?_, by simp⟩
    have x := ((after_ups held held h).2 k).mp x
    exact x.2 x.1

/-! ## Words say the same -/

theorem bit_eq (n i : Nat) : bit n i = decide (n / 2 ^ i % 2 = 1) := by
  unfold bit; rw [Nat.testBit_eq_decide_div_mod_eq]

theorem byte_nat (w : UInt64) (i : Nat) : (byteOf w i).toNat = w.toNat / 2 ^ (8 * i) % 256 := by
  unfold byteOf; simp only [Nat.toUInt8, UInt8.toNat_ofNat']; omega

/-- A word of which no key in the high bytes is one that has a bit of its own. -/
def Tidy (w : UInt64) : Prop := ∀ i < 6, ¬ (224 ≤ byteOf w (i + 2) ∧ byteOf w (i + 2) ≤ 231)

theorem pressed_nat (r : UInt64) : (pressed r).toNat = r.toNat % 256 + (((((kept r 0).toNat * 2 ^ 16 + (kept r 1).toNat * 2 ^ 24) +
    (kept r 2).toNat * 2 ^ 32) + (kept r 3).toNat * 2 ^ 40) + (kept r 4).toNat * 2 ^ 48) + (kept r 5).toNat * 2 ^ 56 := by
  have k0 := (kept r 0).toNat_lt
  have k1 := (kept r 1).toNat_lt
  have k2 := (kept r 2).toNat_lt
  have k3 := (kept r 3).toNat_lt
  have k4 := (kept r 4).toNat_lt
  have k5 := (kept r 5).toNat_lt
  unfold pressed
  simp only [Nat.toUInt64, UInt64.toNat_ofNat']
  omega

theorem six {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i < 6, P i := by
  intro i hi
  match i, hi with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5

theorem byte_pressed (r : UInt64) : ∀ i < 6, byteOf (pressed r) (i + 2) = kept r i := by
  have k0 := (kept r 0).toNat_lt
  have k1 := (kept r 1).toNat_lt
  have k2 := (kept r 2).toNat_lt
  have k3 := (kept r 3).toNat_lt
  have k4 := (kept r 4).toNat_lt
  have k5 := (kept r 5).toNat_lt
  refine six ?_ ?_ ?_ ?_ ?_ ?_ <;>
  · rw [← UInt8.toNat_inj, byte_nat, pressed_nat]
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reducePow]
    omega

theorem bit_low {a b : Nat} (h : a % 256 = b % 256) {i : Nat} (hi : i < 8) : bit a i = bit b i := by
  rw [bit_eq, bit_eq]
  have : a / 2 ^ i % 2 = b / 2 ^ i % 2 := by
    have e := fun x : Nat => Nat.mod_mod_of_dvd x (show 2 ^ i * 2 ∣ 256 from by
      rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow 2 (show i + 1 ≤ 8 by omega))
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← e a, ← e b, h]
  rw [this]

theorem bit_pressed (r : UInt64) {i : Nat} (hi : i < 8) : bit (pressed r).toNat i = bit r.toNat i := by
  refine bit_low ?_ hi
  rw [pressed_nat]; omega

/-- What the reader keeps of six places is what they hold, each key once. -/
theorem kept_all (r : UInt64) (n : Nat) : ((List.range n).map (kept r)).filter (· ≠ 0) =
    (((List.range n).map fun i => byteOf r (i + 2)).filter fun k => 4 ≤ k ∧ (k < 224 ∨ 231 < k)).eraseDups := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.filter_append, List.filter_append, ih, List.eraseDups_append]
    congr 1
    simp only [List.map_cons, List.map_nil]
    generalize hk : byteOf r (n + 2) = k
    have m : (∀ j < n, byteOf r (j + 2) ≠ k) ↔ k ∉ (List.range n).map fun i => byteOf r (i + 2) := by simp
    unfold kept
    dsimp only
    rw [hk]
    generalize hl : ((List.range n).map fun i => byteOf r (i + 2)).filter (fun k => 4 ≤ k ∧ (k < 224 ∨ 231 < k)) = l
    by_cases o : 4 ≤ k ∧ (k < 224 ∨ 231 < k)
    · have z : k ≠ 0 := by rintro rfl; exact absurd o.1 (by decide)
      have ml : k ∈ l ↔ k ∈ (List.range n).map fun i => byteOf r (i + 2) := by
        rw [← hl, List.mem_filter]; exact and_iff_left (by simpa using o)
      have one : [k].filter (fun k => 4 ≤ k ∧ (k < 224 ∨ 231 < k)) = [k] := by simpa using o
      rw [one]
      by_cases a : ∀ j < n, byteOf r (j + 2) ≠ k
      · rw [ite_eq_left ⟨o, a⟩, show [k].removeAll l = [k] by simpa [List.removeAll] using fun x => m.mp a (ml.mp x)]
        simp [z, List.eraseDups_cons]
      · rw [ite_eq_right (fun x => a x.2),
          show [k].removeAll l = [] by simpa [List.removeAll] using ml.mpr (Classical.not_not.mp (mt m.mpr a))]
        simp
    · have none_ : [k].filter (fun k => 4 ≤ k ∧ (k < 224 ∨ 231 < k)) = [] := by simpa using o
      rw [ite_eq_right (fun x => o x.1), none_]
      simp [List.removeAll]

theorem bytes_get (r : UInt64) : (bytesOf r 8).getD 0 0 = byteOf r 0 := rfl

theorem bytes_keys (r : UInt64) : ((bytesOf r 8).drop 2).take 6 = (List.range 6).map fun i => byteOf r (i + 2) := rfl

theorem bit_byte (r : UInt64) {i : Nat} (hi : i < 8) : bit (byteOf r 0).toNat i = bit r.toNat i := by
  refine bit_low ?_ hi
  rw [byte_nat]; simp

theorem filter_bits {f g : Nat → Bool} {n : Nat} (h : ∀ i < n, f i = g i) : (List.range n).filter f = (List.range n).filter g :=
  List.filter_congr fun i hi => h i (List.mem_range.mp hi)

/-- **What the driver keeps of a keyboard's report is what the report says is held.** -/
theorem keys_word (r : UInt64) : keys (bytesOf r 8) = if Unsure r then none else some (keysOf (pressed r)) := by
  unfold keys
  dsimp only
  rw [bytes_keys, bytes_get]
  have u : (((List.range 6).map fun i => byteOf r (i + 2)).any fun k => 1 ≤ k ∧ k ≤ 3) = true ↔ Unsure r := by
    unfold Unsure; simp [List.any_eq_true]
  by_cases h : Unsure r
  · rw [ite_eq_left (Or.inr (u.mpr h)), ite_eq_left h]
  · rw [ite_eq_right (by rintro (x | x); · exact absurd x (by simp [bytesOf])
                         · exact h (u.mp x)), ite_eq_right h, ← kept_all]
    congr 1
    unfold keysOf
    congr 2
    · exact filter_bits fun i hi => (bit_byte r hi).trans (bit_pressed r hi).symm
    · exact List.map_congr_left fun i hi => (byte_pressed r i (List.mem_range.mp hi)).symm

theorem tidy_zero : Tidy 0 := fun i _ => by unfold byteOf; simp

/-- What the driver keeps of a report is tidy. -/
theorem tidy_pressed (r : UInt64) : Tidy (pressed r) := by
  intro i hi
  rw [byte_pressed r i hi]
  unfold kept
  dsimp only
  split
  · next h =>
    have := h.1.2
    simp only [UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le] at this ⊢
    omega
  · decide

theorem mem_special {w : UInt64} {i : Nat} (hi : i < 8) :
    224 + i.toUInt8 ∈ ((List.range 8).filter fun i => bit w.toNat i).map (fun i => (224 : UInt8) + i.toUInt8) ↔
      bit w.toNat i = true := by
  have inj : ∀ a < 8, ∀ b < 8, (224 : UInt8) + a.toUInt8 = 224 + b.toUInt8 → a = b := by decide
  constructor
  · intro h
    obtain ⟨j, hj, e⟩ := List.mem_map.mp h
    rw [List.mem_filter, List.mem_range] at hj
    exact inj j hj.1 i hi e ▸ hj.2
  · intro h
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, h⟩, rfl⟩

theorem byte_shift (w : UInt64) (i : Nat) : ((w / 65536).toNat / 256 ^ i % 256).toUInt8 = byteOf w (i + 2) := by
  unfold byteOf
  have e : 65536 * 256 ^ i = 2 ^ (8 * (i + 2)) := by
    rw [Nat.mul_add, Nat.pow_add, Nat.pow_mul, Nat.mul_comm]
  rw [UInt64.toNat_div, Nat.div_div_eq_div_mul, show UInt64.toNat 65536 = 65536 from rfl, e]

theorem half {a b : UInt64} (hb : Tidy b) (ha : Tidy a) : (keysOf a).filter (fun k => !(keysOf b).contains k) =
    (lowBits (a % 256).toNat (b % 256).toNat 8).map (fun i => 224 + i.toUInt8) ++ others (a / 65536) (b / 65536) 6 := by
  have small : ∀ i < 8, (224 : UInt8) ≤ 224 + i.toUInt8 ∧ (224 : UInt8) + i.toUInt8 ≤ 231 := by decide
  have low : ∀ w : UInt64, ∀ i < 8, bit (w % 256).toNat i = bit w.toNat i := fun w i hi =>
    bit_low (by rw [UInt64.toNat_mod]; simp) hi
  rw [show keysOf a = ((List.range 8).filter fun i => bit a.toNat i).map (fun i => 224 + i.toUInt8) ++
    ((List.range 6).map fun i => byteOf a (i + 2)).filter (· ≠ 0) from rfl, List.filter_append]
  congr 1
  · rw [List.filter_map, List.filter_filter]
    unfold lowBits
    congr 1
    refine List.filter_congr fun i hi => ?_
    have hi := List.mem_range.mp hi
    rw [low a i hi, low b i hi]
    have : (keysOf b).contains (224 + i.toUInt8) = bit b.toNat i := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem]
      unfold keysOf
      rw [List.mem_append, mem_special hi, or_iff_left]
      intro x
      rw [List.mem_filter, List.mem_map] at x
      obtain ⟨⟨j, hj, e⟩, -⟩ := x
      exact hb j (List.mem_range.mp hj) (e ▸ small i hi)
    show (!(keysOf b).contains (224 + i.toUInt8) && bit a.toNat i) = _
    rw [this, Bool.and_comm]
  · unfold others
    rw [List.map_congr_left fun i _ => byte_shift a i, List.map_congr_left fun i _ => byte_shift b i, List.filter_filter]
    refine List.filter_congr fun k hk => ?_
    rw [List.mem_map] at hk
    obtain ⟨j, hj, e⟩ := hk
    have t := ha j (List.mem_range.mp hj)
    rw [e] at t
    by_cases z : k = 0
    · simp [z]
    · have : (keysOf b).contains k = ((List.range 6).map fun i => byteOf b (i + 2)).contains k := by
        rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
        unfold keysOf
        rw [List.mem_append, List.mem_filter, or_iff_right]
        · simp [z]
        · exact fun x => t (special_range x)
      rw [this]; simp [z]

/-- **The acts between two words are those between what they say is held.** -/
theorem keyChanges_eq {held now : UInt64} (h : Tidy held) (n : Tidy now) :
    keyChanges held now = changes (keysOf held) (keysOf now) := by
  unfold keyChanges changes
  rw [half n h, half h n, List.map_append, List.map_append, List.map_map, List.map_map]
  simp only [List.append_assoc]; rfl

theorem halfButtons (a b : UInt64) : (buttonsOf a).filter (fun k => !(buttonsOf b).contains k) =
    (lowBits a.toNat b.toNat 3).map (fun i => 1 + i.toUInt8) := by
  have inj : ∀ a < 3, ∀ b < 3, (1 : UInt8) + a.toUInt8 = 1 + b.toUInt8 → a = b := by decide
  conv => lhs; unfold buttonsOf
  rw [List.filter_map, List.filter_filter]
  unfold lowBits
  congr 1
  refine List.filter_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  have : ((List.map (fun i => (1 : UInt8) + i.toUInt8) ((List.range 3).filter fun i => bit b.toNat i)).contains (1 + i.toUInt8)) =
      bit b.toNat i := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map]
    constructor
    · rintro ⟨j, hj, e⟩
      rw [List.mem_filter, List.mem_range] at hj
      exact inj j hj.1 i hi e ▸ hj.2
    · exact fun x => ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, x⟩, rfl⟩
  show (!_ && bit a.toNat i) = _
  rw [this, Bool.and_comm]

/-- So for a mouse. -/
theorem buttonChanges_eq (held now : UInt64) : buttonChanges held now = changes (buttonsOf held) (buttonsOf now) := by
  unfold buttonChanges changes
  rw [halfButtons, halfButtons, List.map_map, List.map_map]; rfl

/-- What a mouse's report says of buttons. -/
theorem buttons_word (r : UInt64) {n : Nat} (hn : 3 ≤ n) : buttons (bytesOf r n) = some (buttonsOf r) := by
  unfold buttons buttonsOf
  rw [ite_eq_right (by simp [bytesOf]; omega)]
  have : (bytesOf r n).getD 0 0 = byteOf r 0 := by
    unfold bytesOf; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  rw [this]
  exact congrArg (some ∘ List.map _) (filter_bits fun i hi => bit_byte r (by omega))

/-- And of its way. -/
theorem motion_word (r : UInt64) {n : Nat} (hn : 3 ≤ n) :
    (motion (bytesOf r n)).toList.map (fun (x, y) => Act.move x y) = moveWord r := by
  have g : ∀ i < 3, (bytesOf r n).getD i 0 = byteOf r i := fun i hi => by
    unfold bytesOf; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  have l : ¬ (bytesOf r n).length < 3 := by simp [bytesOf]; omega
  unfold motion moveWord
  rw [g 1 (by decide), g 2 (by decide)]
  dsimp only
  have z : ∀ k : UInt8, k.toInt8.toInt = 0 ↔ k.toNat = 0 := by decide
  have c : r / 256 % 65536 = 0 ↔ (byteOf r 1).toInt8.toInt = 0 ∧ (byteOf r 2).toInt8.toInt = 0 := by
    rw [z, z, byte_nat, byte_nat, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]
    simp only [UInt64.reduceToNat, Nat.reduceMul, Nat.reducePow]; omega
  by_cases h : r / 256 % 65536 = 0
  · rw [ite_eq_left h, ite_eq_left (Or.inr (c.mp h))]; rfl
  · rw [ite_eq_right h, ite_eq_right (fun x => x.elim l fun y => h (c.mpr y))]; rfl

end OdoDrive.Usb
