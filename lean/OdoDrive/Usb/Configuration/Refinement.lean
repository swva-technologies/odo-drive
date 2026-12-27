-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Refinement
import OdoDrive.Usb.Configuration.Impl
import OdoDrive.Usb.Configuration.Spec
import OdoDrive.Usb.Report.Spec

/-!
# The core reads a configuration as the specification says

The specification cuts what the device sent into descriptors, and then goes through them. The core does both in one pass,
over the same bytes in words.
-/

namespace OdoDrive.Core.Usb

open OdoDrive.Usb (Boot boots descriptors readBoots readHub bootWord endpointWord Tells byteOf)

/-- The bytes that the device sent, from words 896 on. -/
def sentBytes (w : Nat → UInt64) (n : Nat) : List UInt8 := (List.range n).map fun i => byteOf (w (896 + i / 8)) (i % 8)

/-- The bytes from a place on. -/
def onward (w : Nat → UInt64) (a n : Nat) : List UInt8 := (sentBytes w n).drop a

theorem onward_length (w : Nat → UInt64) (a n : Nat) : (onward w a n).length = n - a := by simp [onward, sentBytes]

theorem onward_get (w : Nat → UInt64) {a n k : Nat} (h : a + k < n) : (onward w a n).getD k 0 = byteOf (w (896 + (a + k) / 8)) ((a + k) % 8) := by
  unfold onward sentBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map, List.getElem?_range h]; rfl

/-- The core reads the same byte. -/
theorem byte_is (m : M) {k : UInt64} (h : k.toNat < 512) : byte m k h = (byteOf (m.words (896 + k.toNat / 8)) (k.toNat % 8)).toUInt64 := by
  apply UInt64.toNat_inj.mp
  unfold byte byteOf
  have r : k.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have e : (8 * (k % 8)).toNat = 8 * (k.toNat % 8) := by
    simp only [UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]; omega
  rw [Mem.get_eq, (byte_place h).1, UInt64.toNat_mod, UInt64.toNat_shiftRight, e, Nat.mod_eq_of_lt (show 8 * (k.toNat % 8) < 64 by omega),
    Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]
  simp only [UInt64.reduceToNat, Nat.toUInt8, UInt8.toNat_ofNat']; omega

/-! ## Both passes in one -/

/-- What a pass has found: the first two keyboards and mice, and the endpoint of a hub, as words. -/
structure Found where
  /-- The first one. -/
  a : UInt64
  /-- The second one. -/
  b : UInt64
  /-- The endpoint. -/
  hub : UInt64

/-- What is open, as a word. -/
def openWord : Option (UInt8 × Bool) → UInt64
  | none => 0
  | some (i, k) => 512 + i.toUInt64 + (if k then 256 else 0)

/-- The boots that fill the places that are still empty. -/
def fill (a b : UInt64) (l : List Boot) : UInt64 × UInt64 :=
  if a = 0 then ((l[0]?.map Boot.word).getD 0, (l[1]?.map Boot.word).getD 0)
  else if b = 0 then (a, (l[0]?.map Boot.word).getD 0) else (a, b)

/-- What the pass still finds. -/
def rest (o : Option (UInt8 × Bool)) (l : List (List UInt8)) (f : Found) : Found :=
  let p := fill f.a f.b (boots o l)
  ⟨p.1, p.2, if f.hub = 0 then (match l.find? fun d => Tells d with | some d => endpointWord d | none => 0) else f.hub⟩

theorem descriptors_nil {l : List UInt8} (h : ¬ (2 ≤ l.length ∧ 2 ≤ (l.getD 0 0).toNat ∧ (l.getD 0 0).toNat ≤ l.length)) : descriptors l = [] := by
  match l with
  | [] => rw [descriptors]
  | x :: r =>
    rw [descriptors, dite_eq_right]
    intro c; exact h ⟨by simp; omega, by simpa using c.1, by simpa using c.2⟩

theorem descriptors_cons {l : List UInt8} (h : 2 ≤ (l.getD 0 0).toNat ∧ (l.getD 0 0).toNat ≤ l.length) :
    descriptors l = l.take (l.getD 0 0).toNat :: descriptors (l.drop (l.getD 0 0).toNat) := by
  match l with
  | [] => simp at h
  | x :: r => rw [descriptors, dite_eq_left (by simpa using h)]; simp

theorem word_ne {x : UInt64} (h : 9223372036854775808 ≤ x) : x ≠ 0 := by rintro rfl; exact absurd h (by decide)

theorem big_word {x : UInt64} (h : x.toNat < 2 ^ 63) : 9223372036854775808 + x ≠ 0 := fun e => by
  have := congrArg UInt64.toNat e
  rw [UInt64.toNat_add] at this; simp only [UInt64.reduceToNat] at this; omega

theorem endpoint_ne (d : List UInt8) : endpointWord d ≠ 0 := by
  unfold endpointWord
  rw [UInt64.add_assoc]
  refine big_word ?_
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]; omega

theorem open_ne (x : UInt8 × Bool) : openWord (some x) ≠ 0 := by
  obtain ⟨i, k⟩ := x
  have := i.toNat_lt
  unfold openWord
  intro e
  have e := congrArg UInt64.toNat e
  simp only [UInt64.toNat_add, UInt8.toNat_toUInt64, UInt64.reduceToNat] at e
  split at e <;> simp only [UInt64.reduceToNat] at e <;> omega

/-- The word of a keyboard or mouse is that of its endpoint and what was open. -/
theorem boot_word (i : UInt8) (k : Bool) (d : List UInt8) :
    (⟨i, k, (d.getD 2 0).toNat % 16, ((d.getD 4 0).toNat + 256 * (d.getD 5 0).toNat) % 2048⟩ : Boot).word =
      endpointWord d + openWord (some (i, k)) % 512 := by
  have h1 := (d.getD 2 0).toNat_lt
  have h2 := (d.getD 4 0).toNat_lt
  have h3 := (d.getD 5 0).toNat_lt
  have h4 := i.toNat_lt
  apply UInt64.toNat_inj.mp
  unfold Boot.word endpointWord openWord
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat, Nat.toUInt64, UInt64.toNat_ofNat', UInt8.toNat_toUInt64]
  cases k <;> simp only [ite_true, Bool.false_eq_true, ite_false, UInt64.reduceToNat] <;> omega

/-- One descriptor: what it opens. -/
def opens (d : List UInt8) : Option (UInt8 × Bool) :=
  if 9 ≤ d.length ∧ d.getD 3 0 = 0 ∧ d.getD 5 0 = 3 ∧ d.getD 6 0 = 1 ∧ (d.getD 7 0 = 1 ∨ d.getD 7 0 = 2) then
    some (d.getD 2 0, d.getD 7 0 = 1) else none

theorem rest_opens {o : Option (UInt8 × Bool)} {d : List UInt8} {l : List (List UInt8)} (f : Found) (h : d.getD 1 0 = 4) :
    rest o (d :: l) f = rest (opens d) l f := by
  have b : boots o (d :: l) = boots (opens d) l := by
    cases o <;> (rw [boots]; dsimp only; rw [ite_eq_left h]; unfold opens; split <;> rfl)
  have t : ¬ Tells d := fun t => absurd (h.symm.trans t.1) (by decide)
  unfold rest
  rw [b, List.find?_cons_of_neg (by simpa using t)]

theorem boots_end {o : Option (UInt8 × Bool)} {d : List UInt8} {l : List (List UInt8)} (h : d.getD 1 0 ≠ 4) :
    boots o (d :: l) = match o with
      | some (i, k) => if Tells d then ⟨i, k, (d.getD 2 0).toNat % 16, ((d.getD 4 0).toNat + 256 * (d.getD 5 0).toNat) % 2048⟩ :: boots none l
        else boots o l
      | none => boots none l := by
  cases o <;> (rw [boots]; dsimp only; rw [ite_eq_right h]; try rfl)

theorem rest_skips {o : Option (UInt8 × Bool)} {d : List UInt8} {l : List (List UInt8)} (f : Found) (h : d.getD 1 0 ≠ 4) (t : ¬ Tells d) :
    rest o (d :: l) f = rest o l f := by
  have b : boots o (d :: l) = boots o l := by
    rw [boots_end h]
    cases o with
    | none => rfl
    | some x => exact ite_eq_right t
  unfold rest
  rw [b, List.find?_cons_of_neg (by simpa using t)]

/-- What the first endpoint after an interface gives. -/
def noted (o : Option (UInt8 × Bool)) (d : List UInt8) (f : Found) : Found :=
  let hub := if f.hub = 0 then endpointWord d else f.hub
  match o with
  | none => ⟨f.a, f.b, hub⟩
  | some x => if f.a = 0 then ⟨endpointWord d + openWord (some x) % 512, f.b, hub⟩
    else if f.b = 0 then ⟨f.a, endpointWord d + openWord (some x) % 512, hub⟩ else ⟨f.a, f.b, hub⟩

theorem boot_ne (x : UInt8 × Bool) (d : List UInt8) : endpointWord d + openWord (some x) % 512 ≠ 0 := by
  unfold endpointWord
  rw [UInt64.add_assoc, UInt64.add_assoc]
  refine big_word ?_
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]; omega

theorem rest_notes {o : Option (UInt8 × Bool)} {d : List UInt8} {l : List (List UInt8)} (f : Found) (h : d.getD 1 0 ≠ 4) (t : Tells d)
    (e : f.a = 0 → f.b = 0) : rest o (d :: l) f = rest none l (noted o d f) ∧ ((noted o d f).a = 0 → (noted o d f).b = 0) := by
  have hub : (if f.hub = 0 then (match (d :: l).find? fun d => Tells d with | some d => endpointWord d | none => 0) else f.hub) =
      if f.hub = 0 then endpointWord d else f.hub := by rw [List.find?_cons_of_pos (by simpa using t)]
  have hub2 : ∀ x, (if (if f.hub = 0 then endpointWord d else f.hub) = 0 then x else (if f.hub = 0 then endpointWord d else f.hub)) =
      if f.hub = 0 then endpointWord d else f.hub := fun x => ite_eq_right (by split; exact endpoint_ne d; assumption)
  cases o with
  | none =>
    have b : boots none (d :: l) = boots none l := boots_end h
    refine ⟨?_, e⟩
    unfold rest noted; dsimp only; rw [b, hub, hub2]
  | some x =>
    obtain ⟨i, k⟩ := x
    have b : boots (some (i, k)) (d :: l) = ⟨i, k, (d.getD 2 0).toNat % 16, ((d.getD 4 0).toNat + 256 * (d.getD 5 0).toNat) % 2048⟩   :: boots none l :=
      (boots_end h).trans (ite_eq_left t)
    have ne := boot_ne (i, k) d
    unfold rest
    rw [b, hub]
    unfold noted fill; dsimp only
    by_cases a0 : f.a = 0
    · simp only [ite_eq_left a0, ite_eq_right ne, e a0, ite_true, hub2, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some,
        Option.getD_some, boot_word]
      exact ⟨trivial, fun h => absurd h ne⟩
    · by_cases b0 : f.b = 0
      · simp only [ite_eq_right a0, ite_eq_left b0, ite_eq_right ne, hub2, List.getElem?_cons_zero, Option.map_some, Option.getD_some, boot_word]
        exact ⟨trivial, fun h => absurd h a0⟩
      · simp only [ite_eq_right a0, ite_eq_right b0, hub2]
        exact ⟨trivial, fun h => absurd h a0⟩

theorem rest_nil {o : Option (UInt8 × Bool)} (f : Found) (e : f.a = 0 → f.b = 0) : rest o [] f = f := by
  have b : boots o [] = [] := by rw [boots]
  unfold rest fill
  rw [b]
  by_cases a0 : f.a = 0
  · cases f; simp_all
  · by_cases b0 : f.b = 0 <;> cases f <;> simp_all

/-! ## The words of one descriptor -/

theorem wide_eq {a : UInt8} {b : UInt64} {c : UInt8} (h : b = c.toUInt64) : a.toUInt64 = b ↔ a = c := by
  subst h; rw [← UInt64.toNat_inj, ← UInt8.toNat_inj, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]

theorem endpointAt_is (m : M) (at_ : UInt64) (h2 : (at_ + 2).toNat < 512) (h3 : (at_ + 3).toNat < 512)
    (h4 : (at_ + 4).toNat < 512) (h5 : (at_ + 5).toNat < 512) (d : List UInt8) (e2 : byte m (at_ + 2) h2 = (d.getD 2 0).toUInt64)
    (e3 : byte m (at_ + 3) h3 = (d.getD 3 0).toUInt64) (e4 : byte m (at_ + 4) h4 = (d.getD 4 0).toUInt64)
    (e5 : byte m (at_ + 5) h5 = (d.getD 5 0).toUInt64) (t : d.getD 1 0 = 5) (l : 7 ≤ d.length) :
    endpointAt m at_ h2 h3 h4 h5 = if Tells d then endpointWord d else 0 := by
  unfold endpointAt
  rw [e2, e3, e4, e5]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  unfold Tells
  have a := (d.getD 4 0).toNat_lt
  have b := (d.getD 5 0).toNat_lt
  simp only [t, l, true_and, UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le, ← UInt64.toNat_inj, ← UInt8.toNat_inj, UInt64.toNat_mod, UInt8.toNat_mod,
    UInt8.toNat_toUInt64, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, UInt8.reduceToNat]
  rw [Nat.mod_eq_of_lt (show 256 * (d.getD 5 0).toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (d.getD 4 0).toNat + 256 * (d.getD 5 0).toNat < 2 ^ 64 by omega)]

theorem openedAt_is (m : M) (at_ : UInt64) (h2 : (at_ + 2).toNat < 512) (h3 : (at_ + 3).toNat < 512)
    (h5 : (at_ + 5).toNat < 512) (h6 : (at_ + 6).toNat < 512) (h7 : (at_ + 7).toNat < 512) (d : List UInt8) (e2 : byte m (at_ + 2) h2 = (d.getD 2 0).toUInt64)
    (e3 : byte m (at_ + 3) h3 = (d.getD 3 0).toUInt64) (e5 : byte m (at_ + 5) h5 = (d.getD 5 0).toUInt64)
    (e6 : byte m (at_ + 6) h6 = (d.getD 6 0).toUInt64) (e7 : byte m (at_ + 7) h7 = (d.getD 7 0).toUInt64) (l : 9 ≤ d.length) :
    openedAt m at_ h2 h3 h5 h6 h7 = openWord (opens d) := by
  unfold openedAt opens
  rw [e2, e3, e5, e6, e7]
  simp only [wide_eq (b := 0) (c := 0) rfl, wide_eq (b := 3) (c := 3) rfl, wide_eq (b := 1) (c := 1) rfl, wide_eq (b := 2) (c := 2) rfl, l, true_and]
  split
  · unfold openWord; simp
  · rfl

/-! ## The pass -/

/-- Everything but what the pass writes is as before. -/
def Beside (w : Nat → UInt64) (m : M) : Prop := ∀ j, j ∉ [37, 38, 39] → m.words j = w j

/-- What is found so far. -/
def found (m : M) : Found := ⟨m.words 37, m.words 38, m.words 39⟩

theorem noteHub_is {w : Nat → UInt64} {m : M} (h : Beside w m) (e : UInt64) :
    Beside w (noteHub m e) ∧ found (noteHub m e) = { found m with hub := if m.words 39 = 0 then e else m.words 39 } ∧ (noteHub m e).rounds = m.rounds := by
  unfold noteHub
  have g : m.get 39 (by decide) = m.words 39 := rfl
  rw [g]
  split
  · next c =>
    refine ⟨fun j hj => ?_, by simp only [found, Mem.words_set]; rfl, rfl⟩
    rw [Mem.words_set, ite_eq_right (by rintro rfl; exact hj (by decide))]; exact h j hj
  · next c => exact ⟨h, by simp only [found], rfl⟩

theorem noteBoot_is {w : Nat → UInt64} {m : M} (h : Beside w m) (e : UInt64) :
    Beside w (noteBoot m e) ∧ found (noteBoot m e) = (if m.words 37 = 0 then { found m with a := e } else if m.words 38 = 0 then { found m with b := e } else found m) ∧
      (noteBoot m e).rounds = m.rounds := by
  unfold noteBoot
  have g : m.get 37 (by decide) = m.words 37 := rfl
  have g2 : m.get 38 (by decide) = m.words 38 := rfl
  rw [g, g2]
  split
  · refine ⟨fun j hj => ?_, by simp only [found, Mem.words_set]; rfl, rfl⟩
    rw [Mem.words_set, ite_eq_right (by rintro rfl; exact hj (by decide))]; exact h j hj
  · split
    · refine ⟨fun j hj => ?_, by simp only [found, Mem.words_set]; rfl, rfl⟩
      rw [Mem.words_set, ite_eq_right (by rintro rfl; exact hj (by decide))]; exact h j hj
    · exact ⟨h, rfl, rfl⟩

theorem note_is {w : Nat → UInt64} {m : M} (h : Beside w m) (x : UInt8 × Bool) (d : List UInt8) :
    Beside w (noteBoot (noteHub m (endpointWord d)) (endpointWord d + openWord (some x) % 512)) ∧
      found (noteBoot (noteHub m (endpointWord d)) (endpointWord d + openWord (some x) % 512)) = noted (some x) d (found m) ∧
      (noteBoot (noteHub m (endpointWord d)) (endpointWord d + openWord (some x) % 512)).rounds = m.rounds := by
  obtain ⟨a1, a2, a3⟩ := noteHub_is h (endpointWord d)
  obtain ⟨b1, b2, b3⟩ := noteBoot_is a1 (endpointWord d + openWord (some x) % 512)
  refine ⟨b1, ?_, b3.trans a3⟩
  have c1 : (noteHub m (endpointWord d)).words 37 = m.words 37 := congrArg Found.a a2
  have c2 : (noteHub m (endpointWord d)).words 38 = m.words 38 := congrArg Found.b a2
  rw [b2, c1, c2, a2]
  unfold noted; rfl

/-- What the pass leaves. -/
def Read (w : Nat → UInt64) (f : Found) (most : Nat) (m : M) : Prop := Beside w m ∧ found m = f ∧ m.rounds ≤ most

theorem known_last (count : UInt64) : (if count < 512 then count else 512 : UInt64).toNat ≤ 512 := by
  split
  · next h => rw [UInt64.lt_iff_toNat_lt] at h; exact Nat.le_of_lt h
  · exact Nat.le_refl _

theorem pass_does (m : M) (count : UInt64) :
    Read m.words (rest none (descriptors (sentBytes m.words (min count.toNat 512))) ⟨0, 0, 0⟩) (m.rounds + 256) (readConfiguration m count) := by
  unfold readConfiguration
  dsimp only
  have hl : (if count < 512 then count else 512 : UInt64).toNat = min count.toNat 512 := by
    split
    · next h => rw [UInt64.lt_iff_toNat_lt] at h; simp only [UInt64.reduceToNat] at h; omega
    · next h => rw [UInt64.lt_iff_toNat_lt] at h; simp only [UInt64.reduceToNat] at h ⊢; omega
  generalize min count.toNat 512 = N at hl
  generalize hF : rest none (descriptors (sentBytes m.words N)) ⟨0, 0, 0⟩ = F
  refine loop_rule (size := 1056) (known := Reads)
    (inv := fun left at_ open_ last' m' => last'.toNat = N ∧ last'.toNat - at_.toNat ≤ 2 * left.toNat ∧ m'.rounds + left.toNat = m.rounds + 256 ∧
      Beside m.words m' ∧ ((found m').a = 0 → (found m').b = 0) ∧
      ∃ o, open_ = openWord o ∧ rest o (descriptors (onward m.words at_.toNat last'.toNat)) (found m') = F)
    (result := Read m.words F (m.rounds + 256)) ?_ ?_ 256 0 0 _ _ _ ?_
  · intro left at_ open_ last' m' h0 known ⟨i1, i2, i3, i4, i5, o, i6, i7⟩
    have h0' : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have l1 : (left - 1).toNat = left.toNat - 1 := room_less h0
    have known : at_.toNat ≤ last'.toNat ∧ last'.toNat ≤ 512 := known
    have len := onward_length m.words at_.toNat last'.toNat
    have sub : (last' - at_).toNat = last'.toNat - at_.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr known.1)
    -- The byte at a place, as the specification sees it.
    have B : ∀ (k : UInt64) (h : (at_ + k).toNat < 512), at_.toNat + k.toNat < last'.toNat →
        byte m'.tick (at_ + k) h = ((onward m.words at_.toNat last'.toNat).getD k.toNat 0).toUInt64 := fun k h lt => by
      have e : (at_ + k).toNat = at_.toNat + k.toNat := toNat_add_of_le (z := last') (by omega)
      rw [byte_is, onward_get _ lt, e]
      show (byteOf (m'.words _) _).toUInt64 = _
      rw [i4 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
    have stop : ¬ (2 ≤ (last' - at_).toNat ∧ 2 ≤ ((onward m.words at_.toNat last'.toNat).getD 0 0).toNat ∧
        ((onward m.words at_.toNat last'.toNat).getD 0 0).toNat ≤ (last' - at_).toNat) → Read m.words F (m.rounds + 256) m'.tick := fun c => by
      rw [descriptors_nil (by rw [len, ← sub]; exact c), rest_nil _ i5] at i7
      exact ⟨i4, i7, by show m'.rounds + 1 ≤ _; omega⟩
    by_cases c2 : 2 ≤ last' - at_
    · have c2' := UInt64.le_iff_toNat_le.mp c2
      have c2' : 2 ≤ (last' - at_).toNat := c2'
      rw [dite_eq_left c2]
      have b0 : byte m'.tick at_ (by omega : at_.toNat < 512) = ((onward m.words at_.toNat last'.toNat).getD 0 0).toUInt64 := by
        have := B 0 (by simpa using (by omega : at_.toNat < 512)) (by simp; omega)
        simpa using this
      have p0 : at_.toNat < 512 := by omega
      by_cases c3 : 2 ≤ byte m'.tick at_ p0 ∧ byte m'.tick at_ p0 ≤ last' - at_
      · rw [dite_eq_left c3]
        have c3a := UInt64.le_iff_toNat_le.mp c3.1
        have c3b := UInt64.le_iff_toNat_le.mp c3.2
        have ln : ((onward m.words at_.toNat last'.toNat).getD 0 0).toNat = (byte m'.tick at_ p0).toNat := by rw [b0, UInt8.toNat_toUInt64]
        simp only [UInt64.reduceToNat] at c3a
        rw [descriptors_cons (by rw [ln, len]; omega), ln] at i7
        have dl : ((onward m.words at_.toNat last'.toNat).take (byte m'.tick at_ p0).toNat).length = (byte m'.tick at_ p0).toNat := by rw [List.length_take, len]; omega
        have D : ∀ k, k < (byte m'.tick at_ p0).toNat → ((onward m.words at_.toNat last'.toNat).take (byte m'.tick at_ p0).toNat).getD k 0 = (onward m.words at_.toNat last'.toNat).getD k 0 :=
          fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hk, List.getD_eq_getElem?_getD]
        have next : (onward m.words at_.toNat last'.toNat).drop (byte m'.tick at_ p0).toNat = onward m.words (at_ + (byte m'.tick at_ p0)).toNat last'.toNat := by
          unfold onward; rw [List.drop_drop, show (at_ + (byte m'.tick at_ p0)).toNat = at_.toNat + (byte m'.tick at_ p0).toNat from toNat_add_of_le (z := last') (by omega)]
        have an : (at_ + (byte m'.tick at_ p0)).toNat = at_.toNat + (byte m'.tick at_ p0).toNat := toNat_add_of_le (z := last') (by omega)
        rw [next] at i7
        generalize ht : (onward m.words at_.toNat last'.toNat).take (byte m'.tick at_ p0).toNat = d at *
        have E : ∀ (k : UInt64) (h : (at_ + k).toNat < 512), k.toNat < (byte m'.tick at_ p0).toNat → byte m'.tick (at_ + k) h = (d.getD k.toNat 0).toUInt64 := fun k h lt => by
          rw [B k h (by omega), D _ lt]
        have go : ∀ (m'' : M) (o' : Option (UInt8 × Bool)), Beside m.words m'' → m''.rounds = m'.rounds + 1 → ((found m'').a = 0 → (found m'').b = 0) →
            rest o' (descriptors (onward m.words (at_ + (byte m'.tick at_ p0)).toNat last'.toNat)) (found m'') = F →
            last'.toNat = N ∧ last'.toNat - (at_ + (byte m'.tick at_ p0)).toNat ≤ 2 * (left - 1).toNat ∧ m''.rounds + (left - 1).toNat = m.rounds + 256 ∧
              Beside m.words m'' ∧ ((found m'').a = 0 → (found m'').b = 0) ∧
              ∃ o, openWord o' = openWord o ∧ rest o (descriptors (onward m.words (at_ + (byte m'.tick at_ p0)).toNat last'.toNat)) (found m'') = F :=
          fun m'' o' g1 g2 g3 g4 => ⟨i1, by omega, by omega, g1, g3, o', rfl, g4⟩
        have e1 := E 1 (by have : (at_ + 1).toNat = at_.toNat + 1 := toNat_add_of_le (z := last') (by simp; omega)
                           omega) (by simp; omega)
        have is4 := wide_eq (a := d.getD 1 0) (b := 4) (c := 4) rfl
        have is5 := wide_eq (a := d.getD 1 0) (b := 5) (c := 5) rfl
        rw [show (d.getD 1 0).toUInt64 = _ from e1.symm] at is4 is5
        by_cases t4 : d.getD 1 0 = 4
        · rw [ite_eq_left (is4.mpr t4)]
          rw [rest_opens _ t4] at i7
          by_cases h9 : 9 ≤ (byte m'.tick at_ p0)
          · rw [dite_eq_left h9]
            have h9' := UInt64.le_iff_toNat_le.mp h9
            simp only [UInt64.reduceToNat] at h9'
            rw [openedAt_is _ _ _ _ _ _ _ d (E 2 _ (by simp; omega)) (E 3 _ (by simp; omega)) (E 5 _ (by simp; omega)) (E 6 _ (by simp; omega))
              (E 7 _ (by simp; omega)) (by omega)]
            exact go m'.tick _ i4 rfl i5 i7
          · rw [dite_eq_right h9]
            rw [UInt64.le_iff_toNat_le] at h9
            simp only [UInt64.reduceToNat] at h9
            have : opens d = none := ite_eq_right fun c => h9 (by omega)
            rw [this] at i7
            exact go m'.tick none i4 rfl i5 i7
        · rw [ite_eq_right (mt is4.mp t4)]
          by_cases h7 : d.getD 1 0 = 5 ∧ 7 ≤ (byte m'.tick at_ p0)
          · rw [dite_eq_left ⟨is5.mpr h7.1, h7.2⟩]
            have h7' := UInt64.le_iff_toNat_le.mp h7.2
            simp only [UInt64.reduceToNat] at h7'
            rw [endpointAt_is _ _ _ _ _ _ d (E 2 _ (by simp; omega)) (E 3 _ (by simp; omega)) (E 4 _ (by simp; omega)) (E 5 _ (by simp; omega)) h7.1 (by omega)]
            by_cases t : Tells d
            · rw [ite_eq_left t, ite_eq_right (endpoint_ne d)]
              obtain ⟨n1, n2⟩ := rest_notes (o := o) (l := descriptors (onward m.words (at_ + (byte m'.tick at_ p0)).toNat last'.toNat)) (found m') t4 t i5
              rw [n1] at i7
              cases o with
              | none =>
                rw [ite_eq_left (show open_ = 0 from i6)]
                obtain ⟨a1, a2, a3⟩ := noteHub_is (m := m'.tick) i4 (endpointWord d)
                have a2 : found (noteHub m'.tick (endpointWord d)) = noted none d (found m') := a2
                exact go _ none a1 a3 (by rw [a2]; exact n2) (by rw [a2]; exact i7)
              | some x =>
                rw [ite_eq_right (by rw [i6]; exact open_ne x), i6]
                obtain ⟨a1, a2, a3⟩ := note_is (m := m'.tick) i4 x d
                have a2 : found (noteBoot (noteHub m'.tick (endpointWord d)) (endpointWord d + openWord (some x) % 512)) = noted (some x) d (found m') := a2
                exact go _ none a1 a3 (by rw [a2]; exact n2) (by rw [a2]; exact i7)
            · rw [ite_eq_right t, ite_eq_left rfl]
              rw [rest_skips _ t4 t] at i7
              rw [i6]; exact go m'.tick o i4 rfl i5 i7
          · rw [dite_eq_right (fun h => h7 ⟨is5.mp h.1, h.2⟩)]
            have t : ¬ Tells d := fun t => h7 ⟨t.1, UInt64.le_iff_toNat_le.mpr (by have := t.2.1; simp only [UInt64.reduceToNat]; omega)⟩
            rw [rest_skips _ t4 t] at i7
            rw [i6]; exact go m'.tick o i4 rfl i5 i7
      · rw [dite_eq_right c3]
        refine stop fun h => c3 ?_
        rw [b0, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]
        exact ⟨h.2.1, h.2.2⟩
    · rw [dite_eq_right c2]
      rw [UInt64.le_iff_toNat_le] at c2
      exact stop fun h => c2 h.1
  · intro at_ open_ last' m' known ⟨i1, i2, i3, i4, i5, o, i6, i7⟩
    have known : at_.toNat ≤ last'.toNat ∧ last'.toNat ≤ 512 := known
    simp only [UInt64.reduceToNat] at i2 i3
    rw [descriptors_nil (by rw [onward_length]; omega), rest_nil _ i5] at i7
    exact ⟨i4, i7, by omega⟩
  · refine ⟨hl, ?_, rfl, fun j hj => ?_, fun _ => rfl, none, rfl, ?_⟩
    · have := known_last count; simp only [UInt64.reduceToNat]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp only [Mem.words_set]
      exact (ite_eq_right hj.2.2).trans ((ite_eq_right hj.2.1).trans (ite_eq_right hj.1))
    · rw [← hF, hl]; unfold onward; rfl

/-- **The core reads what the specification says,** and changes no other word. -/
theorem readConfiguration_does (m : M) (count : UInt64) :
    (readConfiguration m count).words = (fun j =>
        if j = 39 then readHub (sentBytes m.words (min count.toNat 512))
        else if j = 38 then bootWord (sentBytes m.words (min count.toNat 512)) 1
        else if j = 37 then bootWord (sentBytes m.words (min count.toNat 512)) 0 else m.words j) ∧
      (readConfiguration m count).rounds ≤ m.rounds + 256 := by
  obtain ⟨h1, h2, h3⟩ := pass_does m count
  refine ⟨?_, h3⟩
  generalize sentBytes m.words (min count.toNat 512) = bytes at h2 ⊢
  have pick : ∀ n, n < 2 → bootWord bytes n = ((boots none (descriptors bytes))[n]?.map Boot.word).getD 0 := fun n hn => by
    unfold bootWord readBoots
    rw [List.getElem?_take_of_lt hn]
    cases (boots none (descriptors bytes))[n]? <;> rfl
  funext j
  by_cases c : j ∈ [37, 38, 39]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at c
    rcases c with rfl | rfl | rfl
    · exact (congrArg Found.a h2).trans (pick 0 (by decide)).symm
    · exact (congrArg Found.b h2).trans (pick 1 (by decide)).symm
    · exact (congrArg Found.hub h2).trans rfl
  · rw [h1 j c]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at c
    rw [ite_eq_right c.2.2, ite_eq_right c.2.1, ite_eq_right c.1]

end OdoDrive.Core.Usb
