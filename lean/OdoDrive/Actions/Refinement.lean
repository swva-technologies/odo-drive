-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Impl
import OdoDrive.Actions.Spec
import OdoDrive.Memory.Refinement
import OdoDrive.Words.Impl

/-!
# Lists of actions: the proof

`reader_keeps`: the reader that runs answers what `OdoDrive.Actions.read` says, on any memory.

`Listed` says that a memory holds a list of actions. Each writer adds its action to the list and changes
nothing else (`write_listed` and the others, `Adds`), and the reader takes the first one off
(`next_listed`). So the Rust part gets the actions that a driver's core listed, all of them, in order and
no others.
-/

namespace OdoDrive.Actions

/-! ## What was written is what is read -/

theorem first_parts {kind small big : Nat} (h1 : kind < 2 ^ 8) (h2 : small < 2 ^ 24) :
    first kind small big % 2 ^ 8 = kind ∧ first kind small big / 2 ^ 8 % 2 ^ 24 = small ∧
      first kind small big / 2 ^ 32 = big := by
  unfold first; omega

/-- An action that fits is read back as it was written, whatever comes after it. -/
theorem decode_encode (a : Action) (h : Fits a) (rest : List Nat) :
    decode (encode a ++ rest) = some (a, rest) := by
  cases a with
  | store a ws last =>
    obtain ⟨-, h1, h2, -⟩ := h
    obtain ⟨e1, e2, e3⟩ := first_parts (kind := 3) (small := last) (big := ws.length) (by decide) (by omega)
    simp only [encode, List.cons_append, decode, e1, e2, e3]
    simp
  | load a count f =>
    obtain ⟨-, h1, h2⟩ := h
    unfold mostLoaded at h1
    obtain ⟨e1, e2, e3⟩ := first_parts (kind := 4) (small := f) (big := count) (by decide) (by omega)
    simp only [encode, List.cons_append, List.nil_append, decode, e1, e2, e3]
  | write r _ | read r | board r _ | paced r _ _ =>
    simp [encode, decode, first, Nat.add_mul_div_left,
      show ∀ k n, k < 2 ^ 8 → (k + 2 ^ 32 * n) % 2 ^ 8 = k by omega]
  | clean _ | refresh _ => simp [encode, decode, first]

theorem encode_length_pos (a : Action) : 3 ≤ (encode a).length := by
  cases a <;> simp [encode]

/-- A list is read back as it was written. -/
theorem decodeAll_encode (l : List Action) (h : ∀ a ∈ l, Fits a) (n : Nat) (hn : (l.flatMap encode).length ≤ n) :
    decodeAll n (l.flatMap encode) = l := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a l ih =>
    rw [List.flatMap_cons] at hn ⊢
    have := encode_length_pos a
    rw [List.length_append] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [decodeAll, decode_encode a (h a (.head _))]
      simp only
      rw [ih (fun b hb => h b (.tail _ hb)) n (by omega)]

end OdoDrive.Actions

namespace OdoDrive.Core.Actions

open OdoDrive.Actions

variable {size : UInt64}

/-! ## Places -/

theorem between_cons {w : Nat → UInt64} {i e : Nat} (h : i < e) :
    between w i e = (w i).toNat :: between w (i + 1) e := by
  unfold between
  rw [show e - i = (e - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons]

theorem between_append (w : Nat → UInt64) {i k e : Nat} (h1 : i ≤ k) (h2 : k ≤ e) :
    between w i e = between w i k ++ between w k e := by
  unfold between
  rw [← List.map_append, show e - i = (k - i) + (e - k) by omega, ← List.range'_append_1,
    show i + (k - i) = k by omega]

theorem between_length (w : Nat → UInt64) (i e : Nat) : (between w i e).length = e - i := by
  simp [between]

theorem between_congr {w w' : Nat → UInt64} {i e : Nat} (h : ∀ j, i ≤ j → j < e → w' j = w j) :
    between w' i e = between w i e := by
  unfold between
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range'_1] at hj
  rw [h j hj.1 (by omega)]

theorem between_self (w : Nat → UInt64) (i : Nat) : between w i i = [] := by simp [between]

/-! ## The reader -/

/-- What the Rust part makes of words 2 to 7, and where the reader is. -/
def view (m : Mem size) : Found × Nat :=
  let kind := (m.words 2).toNat
  let small := (m.words 3).toNat
  let big := (m.words 4).toNat
  let a := (m.words 5).toNat
  let b := (m.words 6).toNat
  let own := (m.words 7).toNat
  let here := (m.words 0).toNat
  if size.toNat < head then (.bad, here)
  else match kind with
    | 0 => (.over, here)
    | 1 => (.action (.write big a), here)
    | 2 => (.action (.read big), here)
    | 3 => (.action (.store a (between m.words own (own + big)) small), here)
    | 4 => (.action (.load a big small), here)
    | 5 => (.action (.board big a), here)
    | 6 => (.action (.clean ⟨a, b⟩), here)
    | 7 => (.action (.refresh ⟨a, b⟩), here)
    | 8 => (.action (.paced big a b), here)
    | _ => (.bad, here)

/-- The reader as a core: its configuration is the size of the memory, and its input what the memory holds. -/
def reader : Core UInt64 (Nat → UInt64) (Found × Nat) where
  specification size words := OdoDrive.Actions.read size.toNat words
  running size words := view (next size ⟨words, 0⟩)
  rounds size words := (next size ⟨words, 0⟩).rounds
  budget _ := 0

theorem parts (w : UInt64) :
    (w &&& 0xff).toNat = w.toNat % 2 ^ 8 ∧
      ((w >>> 8) &&& 0xffffff).toNat = w.toNat / 2 ^ 8 % 2 ^ 24 ∧
      (w >>> 32).toNat = w.toNat / 2 ^ 32 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 8
  · rw [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 24
  · rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

/-- What `leave` leaves. -/
theorem words_leave (m : Mem size) (h : 8 ≤ size.toNat) (kind small big a b own past : UInt64) (j : Nat) :
    (leave m h kind small big a b own past).words j =
      if j = 0 then past else if j = 7 then own else if j = 6 then b else if j = 5 then a
      else if j = 4 then big else if j = 3 then small else if j = 2 then kind else m.words j := rfl

theorem sub_pred_lt {k : UInt64} : k - 1 < 8 ↔ 1 ≤ k.toNat ∧ k.toNat ≤ 8 := by
  have := k.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub]
  simp only [UInt64.reduceToNat]
  omega

/-- **The reader reads what the specification says,** and leaves everything after its own words as it was. -/
theorem next_eq (size : UInt64) (m : Mem size) :
    view (next size m) = OdoDrive.Actions.read size.toNat m.words ∧
      (next size m).rounds = m.rounds ∧
      ∀ j, j = 1 ∨ 8 ≤ j → (next size m).words j = m.words j := by
  unfold next
  split
  case isFalse h =>
    have h : ¬ 8 ≤ size.toNat := h
    refine ⟨?_, rfl, fun _ _ => rfl⟩
    unfold view OdoDrive.Actions.read
    simp only [head]
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  case isTrue h =>
  have h : 8 ≤ size.toNat := h
  have hsize : ¬ size.toNat < head := by simp only [head]; omega
  unfold OdoDrive.Actions.read
  simp only [Mem.get_eq, UInt64.reduceToNat, ite_eq_right hsize]
  obtain ⟨i, hi⟩ : ∃ i, m.words 0 = i := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, m.words 1 = e := ⟨_, rfl⟩
  simp only [hi, he]
  have bad : ∀ v : UInt64, v = 0 ∨ v = 255 → ∀ hv,
      view (m.set 2 v hv) = (if v = 0 then .over else .bad, i.toNat) := by
    intro v hv _
    unfold view
    simp only [ite_eq_right hsize]
    rcases hv with rfl | rfl <;> simp [hi]
  have same : ∀ v hv j, j = 1 ∨ 8 ≤ j → (m.set 2 v hv).words j = m.words j := by
    intro v hv j hj
    rw [Mem.words_set, ite_eq_right (by simp only [UInt64.reduceToNat]; omega)]
  by_cases hie : i = e
  · rw [ite_eq_left hie, ite_eq_left (by rw [hie])]
    exact ⟨bad 0 (.inl rfl) _, rfl, same _ _⟩
  have hie' : i.toNat ≠ e.toNat := fun x => hie (UInt64.toNat_inj.mp x)
  rw [ite_eq_right hie, ite_eq_right hie']
  split
  case isFalse hn =>
    refine ⟨(bad 255 (.inr rfl) _).trans ?_, rfl, same _ _⟩
    by_cases hr : head ≤ i.toNat ∧ i.toNat ≤ e.toNat ∧ e.toNat ≤ size.toNat
    · rw [ite_eq_left hr]
      have h3 : e.toNat - i.toNat < 3 := by
        refine Nat.lt_of_not_le fun h3 => hn ⟨hr.1, hr.2.1, hr.2.2, ?_⟩
        show 3 ≤ (e - i).toNat
        rw [UInt64.toNat_sub_of_le _ _ hr.2.1]; exact h3
      have hl := between_length m.words i.toNat e.toNat
      have hd : decode (between m.words i.toNat e.toNat) = none := by
        generalize between m.words i.toNat e.toNat = l at hl
        match l, hl with
        | [], _ | [_], _ | [_, _], _ => rfl
        | _ :: _ :: _ :: _, hl => simp only [List.length_cons] at hl; omega
      rw [hd]; rfl
    · rw [ite_eq_right hr]; rfl
  case isTrue hr =>
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have h1 : 8 ≤ i.toNat := h1
  have h4 : 3 ≤ (e - i).toNat := h4
  rw [UInt64.toNat_sub_of_le _ _ h2] at h4
  have e2 := UInt64.toNat_sub_of_le _ _ h2
  have h2 : i.toNat ≤ e.toNat := h2
  have h3 : e.toNat ≤ size.toNat := h3
  have a1 : (i + 1).toNat = i.toNat + 1 := toNat_after (size := size) (n := 3) (by omega) (by decide)
  have a2 : (i + 2).toNat = i.toNat + 2 := toNat_after (size := size) (n := 3) (by omega) (by decide)
  have a3 : (i + 3).toNat = i.toNat + 3 := toNat_after (size := size) (n := 3) (by omega) (by decide)
  have e3 : (e - i - 3).toNat = e.toNat - i.toNat - 3 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega)), e2]
    rfl
  rw [ite_eq_left (show head ≤ i.toNat ∧ i.toNat ≤ e.toNat ∧ e.toNat ≤ size.toNat from ⟨h1, h2, h3⟩),
    between_cons (by omega), between_cons (by omega), between_cons (by omega)]
  simp only [a1, a2, Nat.add_assoc, Nat.reduceAdd]
  obtain ⟨w, hw⟩ : ∃ w, m.words i.toNat = w := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, m.words (i.toNat + 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, m.words (i.toNat + 2) = b := ⟨_, rfl⟩
  simp only [hw, ha, hb]
  obtain ⟨p1, p2, p3⟩ := parts w
  have lf : ∀ own past j, j = 1 ∨ 8 ≤ j →
      (leave m h (w &&& 0xff) ((w >>> 8) &&& 0xffffff) (w >>> 32) a b own past).words j = m.words j := by
    intro own past j hj
    rw [words_leave]
    repeat rw [ite_eq_right (by omega)]
  have lr : ∀ own past, (leave m h (w &&& 0xff) ((w >>> 8) &&& 0xffffff) (w >>> 32) a b own past).rounds =
    m.rounds := fun _ _ => rfl
  have len := between_length m.words (i.toNat + 3) e.toNat
  have k3 : (w &&& 0xff) = 3 ↔ w.toNat % 2 ^ 8 = 3 := by rw [← UInt64.toNat_inj, p1]; rfl
  by_cases hk : (w &&& 0xff) = 3
  · have hk' := k3.mp hk
    rw [ite_eq_left hk]
    by_cases hbig : w >>> 32 ≤ e - i - 3
    · rw [ite_eq_left hbig]
      have hbig : (w >>> 32).toNat ≤ (e - i - 3).toNat := hbig
      rw [p3, e3] at hbig
      refine ⟨?_, lr _ _, lf _ _⟩
      have past : (i + 3 + w >>> (32 : UInt64)).toNat = i.toNat + 3 + w.toNat / 2 ^ 32 := by
        rw [toNat_after (size := size) (n := w.toNat / 2 ^ 32) (by omega) (by omega), a3, p3]
      unfold view decode
      simp only [ite_eq_right hsize, hk', words_leave, Nat.reduceEqDiff, ite_true, ite_false, p1, p2, p3, a3,
        past]
      rw [ite_eq_left (by omega)]
      have own : between (leave m h (w &&& 0xff) ((w >>> 8) &&& 0xffffff) (w >>> 32) a b (i + 3)
          (i + 3 + w >>> (32 : UInt64))).words (i.toNat + 3) (i.toNat + 3 + w.toNat / 2 ^ 32) =
          between m.words (i.toNat + 3) (i.toNat + 3 + w.toNat / 2 ^ 32) :=
        between_congr fun j h5 _ => lf _ _ j (.inr (by omega))
      rw [own, between_append m.words (k := i.toNat + 3 + w.toNat / 2 ^ 32) (e := e.toNat) (by omega) (by omega),
        List.take_left' (by rw [between_length]; omega), List.drop_left' (by rw [between_length]; omega)]
      simp only [between_length]
      rw [show e.toNat - (e.toNat - (i.toNat + 3 + w.toNat / 2 ^ 32)) = i.toNat + 3 + w.toNat / 2 ^ 32 by omega]
    · rw [ite_eq_right hbig]
      have hbig : ¬ (w >>> 32).toNat ≤ (e - i - 3).toNat := hbig
      rw [p3, e3] at hbig
      refine ⟨(bad 255 (.inr rfl) _).trans ?_, rfl, same _ _⟩
      unfold decode
      simp only [hk']
      rw [ite_eq_right (show ¬ w.toNat / 2 ^ 32 ≤ (between m.words (i.toNat + 3) e.toNat).length by omega)]
      rfl
  · have hk' := mt k3.mpr hk
    rw [ite_eq_right hk]
    by_cases h7 : (w &&& 0xff) - 1 < 8
    · rw [ite_eq_left h7]
      rw [sub_pred_lt, p1] at h7
      refine ⟨?_, lr _ _, lf _ _⟩
      unfold view decode
      simp only [ite_eq_right hsize, words_leave, Nat.reduceEqDiff, ite_true, ite_false, p1, p2, p3, a3,
        ]
      have : w.toNat % 2 ^ 8 = 1 ∨ w.toNat % 2 ^ 8 = 2 ∨ w.toNat % 2 ^ 8 = 4 ∨ w.toNat % 2 ^ 8 = 5 ∨
        w.toNat % 2 ^ 8 = 6 ∨ w.toNat % 2 ^ 8 = 7 ∨ w.toNat % 2 ^ 8 = 8 := by omega
      have pl : e.toNat - (between m.words (i.toNat + 3) e.toNat).length = i.toNat + 3 := by omega
      rcases this with h | h | h | h | h | h | h <;> simp only [h, pl]
    · rw [ite_eq_right h7]
      rw [sub_pred_lt, p1] at h7
      refine ⟨(bad 255 (.inr rfl) _).trans ?_, rfl, same _ _⟩
      have hd : ∀ rest, decode (w.toNat :: a.toNat :: b.toNat :: rest) = none := by
        intro rest
        unfold decode
        simp only
        split <;> first | rfl | omega
      rw [hd]; rfl

/-- **The reader keeps the promises of a core.** -/
theorem reader_keeps : reader.Promise where
  equal size words := (next_eq size ⟨words, 0⟩).1
  bounded size words := Nat.le_of_eq (next_eq size ⟨words, 0⟩).2.1

/-! ## The writers -/

/-- The memory holds this list, from the action that is read next to the last one. -/
structure Listed (m : Mem size) (l : List Action) : Prop where
  /-- It lies in the memory, after the reader's own words. -/
  place : head ≤ (m.words 0).toNat ∧ (m.words 0).toNat ≤ (m.words 1).toNat ∧
    (m.words 1).toNat ≤ size.toNat
  /-- Its words are those of the actions, one after the other. -/
  holds : between m.words (m.words 0).toNat (m.words 1).toNat = l.flatMap encode
  /-- The Rust part can carry out each. -/
  fits : ∀ a ∈ l, Fits a

/-- Such a list is what the specification reads. -/
theorem Listed.read {m : Mem size} {l : List Action} (h : Listed m l) :
    listIn size.toNat m.words = some l := by
  unfold listIn
  simp only
  rw [ite_eq_left h.place, h.holds, decodeAll_encode l h.fits _ (by rw [← h.holds, between_length]; omega)]

/-- What a writer does: `m'` is `m` with this action at the end of its list, and nothing else changed. -/
structure Adds (m m' : Mem size) (a : Action) : Prop where
  /-- The list has the action at its end. -/
  listed : ∀ l, Listed m l → Listed m' (l ++ [a])
  /-- So much longer it is. A core uses this to show that the next one has room. -/
  longer : (m'.words 1).toNat = (m.words 1).toNat + (encode a).length
  /-- Everything outside the new words is as it was. -/
  same : ∀ j, j ≠ 1 → j < (m.words 1).toNat ∨ (m'.words 1).toNat ≤ j → m'.words j = m.words j
  /-- No loop ran. -/
  rounds : m'.rounds = m.rounds

/-- A list that was begun is empty. -/
theorem start_listed (m : Mem size) (h : 8 ≤ size.toNat) :
    Listed (start m h) [] ∧ ((start m h).words 1).toNat = 8 ∧
      (∀ j, 2 ≤ j → (start m h).words j = m.words j) ∧ (start m h).rounds = m.rounds := by
  have w : ∀ j, (start m h).words j = if j = 1 then 8 else if j = 0 then 8 else m.words j := fun _ => rfl
  refine ⟨⟨?_, ?_, by simp⟩, by rw [w]; rfl, fun j hj => ?_, rfl⟩
  · simp only [w, ite_true, Nat.zero_ne_one, ite_false]; exact ⟨Nat.le_refl _, Nat.le_refl _, h⟩
  · simp only [w, ite_true, Nat.zero_ne_one, ite_false]; exact between_self _ _
  · rw [w, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem push_adds (m : Mem size) (w a b more : UInt64) (h : Room m (3 + more.toNat)) (x : Action)
    (hx : Fits x) (hw : encode x = w.toNat :: a.toNat :: b.toNat ::
      between m.words ((m.words 1).toNat + 3) ((m.words 1).toNat + 3 + more.toNat)) :
    Adds m (push m w a b more h) x := by
  obtain ⟨h8, h⟩ := h
  obtain ⟨e, he⟩ : ∃ e, m.words 1 = e := ⟨_, rfl⟩
  rw [he] at h hw
  have e1 : (e + 1).toNat = e.toNat + 1 := toNat_after h (by simp; omega)
  have e2 : (e + 2).toNat = e.toNat + 2 := toNat_after h (by simp; omega)
  have e3 : (e + 3).toNat = e.toNat + 3 := toNat_after h (by simp)
  have e4 : (e + 3 + more).toNat = e.toNat + 3 + more.toNat := by
    have := size.toNat_lt
    rw [UInt64.toNat_add, e3]; omega
  have r : ∀ j, (push m w a b more ⟨h8, by rw [he]; exact h⟩).words j =
      if j = 1 then e + 3 + more else if j = e.toNat + 2 then b else if j = e.toNat + 1 then a
      else if j = e.toNat then w else m.words j := by
    intro j
    simp only [push, Mem.words_set, Mem.get_eq, UInt64.reduceToNat, he, e1, e2]
  have hl : (encode x).length = 3 + more.toNat := by
    rw [hw]; simp only [List.length_cons, between_length]; omega
  have r1 := r 1
  rw [ite_eq_left rfl] at r1
  refine ⟨fun l ⟨hp, hh, hf⟩ => ?_, by rw [r1, e4, he, hl]; omega, fun j hj ho => ?_, rfl⟩
  · rw [he] at hp hh
    simp only [head] at hp
    have r0 := r 0
    simp only [Nat.zero_ne_one, ite_false] at r0
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at r0
    refine ⟨?_, ?_, ?_⟩
    · rw [r0, r1, e4]; simp only [head]; omega
    · rw [r0, r1, e4, between_append _ (k := e.toNat) (by omega) (by omega), List.flatMap_append,
        between_congr (w := m.words) (fun j h1 h2 => by
          rw [r, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]), hh,
        between_cons (by omega), between_cons (by omega), between_cons (by omega),
        between_congr (w := m.words) (i := e.toNat + 1 + 1 + 1) (fun j h1 h2 => by
          rw [r, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)])]
      have a0 := r e.toNat
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at a0
      have a1 := r (e.toNat + 1)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl] at a1
      have a2 := r (e.toNat + 1 + 1)
      rw [ite_eq_right (by omega), ite_eq_left rfl] at a2
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hw, a0, a1, a2]
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hf y hy
      · rw [List.mem_singleton.mp hy]; exact hx
  · rw [r1, e4] at ho
    rw [he] at ho
    rw [r, ite_eq_right hj, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem shl {x : UInt64} {n : Nat} (hx : x.toNat < 2 ^ n) :
    (n = 32 → (x <<< (32 : UInt64)).toNat = 2 ^ 32 * x.toNat) ∧
      (n = 24 → (x <<< (8 : UInt64)).toNat = 2 ^ 8 * x.toNat) := by
  constructor <;> rintro rfl <;> rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq] <;>
    simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow] at hx ⊢ <;> omega

theorem toNat_first {k : UInt64} {small big : UInt64} (hk : k.toNat < 2 ^ 8) (hs : small.toNat < 2 ^ 24)
    (hb : big.toNat < 2 ^ 32) :
    (k + (small <<< 8) + (big <<< 32)).toNat = first k.toNat small.toNat big.toNat ∧
      (k + (big <<< 32)).toNat = first k.toNat 0 big.toNat := by
  have h1 := (shl hs).2 rfl
  have h2 := (shl hb).1 rfl
  unfold first
  constructor <;> simp only [UInt64.toNat_add, h1, h2] <;> omega

theorem write_adds (m : Mem size) (r v : UInt64) (h : Room m 3) (hr : r.toNat < 2 ^ 32)
    (hv : v.toNat < 2 ^ 32) : Adds m (write m r v h) (.write r.toNat v.toNat) := by
  refine push_adds m _ _ _ 0 h _ ⟨hr, hv⟩ ?_
  rw [(toNat_first (small := 0) (by decide) (by decide) hr).2]
  exact congrArg (fun l => _ :: _ :: _ :: l) (between_self _ _).symm

theorem read_adds (m : Mem size) (r : UInt64) (h : Room m 3) (hr : r.toNat < 2 ^ 32) :
    Adds m (read m r h) (.read r.toNat) := by
  refine push_adds m _ _ _ 0 h _ hr ?_
  rw [(toNat_first (small := 0) (by decide) (by decide) hr).2]
  exact congrArg (fun l => _ :: _ :: _ :: l) (between_self _ _).symm

theorem board_adds (m : Mem size) (r v : UInt64) (h : Room m 3) (hr : r.toNat < 2 ^ 32)
    (hv : v.toNat < 2 ^ 32) : Adds m (board m r v h) (.board r.toNat v.toNat) := by
  refine push_adds m _ _ _ 0 h _ ⟨hr, hv⟩ ?_
  rw [(toNat_first (small := 0) (by decide) (by decide) hr).2]
  exact congrArg (fun l => _ :: _ :: _ :: l) (between_self _ _).symm

theorem clean_adds (m : Mem size) (a n : UInt64) (h : Room m 3) :
    Adds m (clean m a n h) (.clean ⟨a.toNat, n.toNat⟩) :=
  push_adds m _ _ _ 0 h _ ⟨a.toNat_lt, n.toNat_lt⟩
    (congrArg (fun l => _ :: _ :: _ :: l) (between_self _ _).symm)

theorem paced_adds (m : Mem size) (r v pause : UInt64) (h : Room m 3) (hr : r.toNat < 2 ^ 32)
    (hv : v.toNat < 2 ^ 32) : Adds m (paced m r v pause h) (.paced r.toNat v.toNat pause.toNat) := by
  refine push_adds m _ _ _ 0 h _ ⟨hr, hv, pause.toNat_lt⟩ ?_
  rw [(toNat_first (small := 0) (by decide) (by decide) hr).2]
  exact congrArg (fun l => _ :: _ :: _ :: l) (between_self _ _).symm

theorem refresh_adds (m : Mem size) (a n : UInt64) (h : Room m 3) :
    Adds m (refresh m a n h) (.refresh ⟨a.toNat, n.toNat⟩) :=
  push_adds m _ _ _ 0 h _ ⟨a.toNat_lt, n.toNat_lt⟩
    (congrArg (fun l => _ :: _ :: _ :: l) (between_self _ _).symm)

theorem load_adds (m : Mem size) (a count first : UInt64) (h : Room m 3)
    (hc : count.toNat ≤ mostLoaded) (hf : first.toNat < count.toNat) :
    Adds m (load m a count first h) (.load a.toNat count.toNat first.toNat) := by
  simp only [mostLoaded] at hc
  refine push_adds m _ _ _ 0 h _ ⟨a.toNat_lt, hc, hf⟩ ?_
  rw [(toNat_first (by decide) (by omega) (by omega)).1]
  exact congrArg (fun l => _ :: _ :: _ :: l) (between_self _ _).symm

/-- The words that the next `store` will take, if it takes `count`. -/
def waiting (m : Mem size) (count : Nat) : List Nat :=
  between m.words ((m.words 1).toNat + 3) ((m.words 1).toNat + 3 + count)

/-- A word of a descriptor goes to its place among those that wait, and nothing else changes. -/
theorem word_waits (m : Mem size) (k v : UInt64) (h : Room m (4 + k.toNat)) (h8 : 2 ≤ (m.words 1).toNat) :
    (∀ l, Listed m l → Listed (word m k v h) l) ∧
      (∀ count, waiting (word m k v h) count = (waiting m count).set k.toNat v.toNat) ∧
      (∀ j, j ≠ (m.words 1).toNat + 3 + k.toNat → (word m k v h).words j = m.words j) ∧
      (word m k v h).rounds = m.rounds := by
  obtain ⟨-, h⟩ := h
  have e3 : (m.words 1 + 3).toNat = (m.words 1).toNat + 3 := toNat_after h (by simp; omega)
  have e4 : (m.words 1 + 3 + k).toNat = (m.words 1).toNat + 3 + k.toNat := by
    have := size.toNat_lt
    rw [UInt64.toNat_add, e3]; omega
  have r : ∀ j, (word m k v ⟨by assumption, h⟩).words j =
      if j = (m.words 1).toNat + 3 + k.toNat then v else m.words j := by
    intro j; simp only [word, Mem.words_set, Mem.get_eq, UInt64.reduceToNat, e4]
  have r0 := r 0
  rw [ite_eq_right (by omega)] at r0
  have r1 := r 1
  rw [ite_eq_right (by omega)] at r1
  refine ⟨fun l ⟨hp, hh, hf⟩ => ⟨by rw [r0, r1]; exact hp, ?_, hf⟩, fun count => ?_,
    fun j hj => by rw [r, ite_eq_right hj], rfl⟩
  · rw [r0, r1, ← hh]
    exact between_congr fun j _ h2 => by rw [r, ite_eq_right (by omega)]
  · unfold waiting
    rw [r1]
    refine List.ext_getElem (by simp [between_length]) fun n h1 h2 => ?_
    rw [between_length] at h1
    simp only [between, List.getElem_map, List.getElem_range', List.getElem_set, r]
    by_cases hn : k.toNat = n
    · rw [ite_eq_left hn, ite_eq_left (by omega)]
    · rw [ite_eq_right hn, ite_eq_right (by omega)]

theorem store_adds (m : Mem size) (a count last : UInt64) (h : Room m (3 + count.toNat))
    (hc : count.toNat < 2 ^ 24) (hl : last.toNat < count.toNat)
    (hw : ∀ w ∈ waiting m count.toNat, w < 2 ^ 32) :
    Adds m (store m a count last h) (.store a.toNat (waiting m count.toNat) last.toNat) := by
  have len : (waiting m count.toNat).length = count.toNat := by
    unfold waiting; rw [between_length]; omega
  refine push_adds m _ _ _ _ h _ ⟨a.toNat_lt, by omega, by omega, hw⟩ ?_
  rw [(toNat_first (by decide) (by omega) (by omega)).1, encode, len]
  rfl

/-! ## From the writers to the reader -/

/-- **The reader takes the first action of a list off,** and leaves everything after its own words as it
was. -/
theorem next_listed {m : Mem size} {a : Action} {l : List Action} (h : Listed m (a :: l)) :
    (view (next size m)).1 = .action a ∧ Listed (next size m) l ∧
      ∀ j, j = 1 ∨ 8 ≤ j → (next size m).words j = m.words j := by
  obtain ⟨hv, -, same⟩ := next_eq size m
  obtain ⟨⟨h1, h2, h3⟩, hh, hf⟩ := h
  simp only [head] at h1
  have hd := decode_encode a (hf a (.head _)) (l.flatMap encode)
  rw [List.flatMap_cons] at hh
  have hlen := congrArg List.length hh
  rw [between_length, List.length_append] at hlen
  have hpos := encode_length_pos a
  have hr : OdoDrive.Actions.read size.toNat m.words =
      (.action a, (m.words 0).toNat + (encode a).length) := by
    unfold OdoDrive.Actions.read
    simp only
    rw [ite_eq_right (by simp only [head]; omega), ite_eq_right (by omega),
      ite_eq_left (show head ≤ (m.words 0).toNat ∧ _ ∧ _ from ⟨h1, h2, h3⟩), hh, hd]
    simp only [Prod.mk.injEq, true_and]
    omega
  rw [hr] at hv
  have here : ((next size m).words 0).toNat = (m.words 0).toNat + (encode a).length := by
    have : (view (next size m)).2 = ((next size m).words 0).toNat := by
      unfold view; dsimp only; split
      · rfl
      · split <;> rfl
    rw [← this, hv]
  refine ⟨by rw [hv], ⟨?_, ?_, fun x hx => hf x (.tail _ hx)⟩, same⟩
  · rw [here, same 1 (.inl rfl)]; simp only [head]; omega
  · rw [here, same 1 (.inl rfl), between_congr fun j hj _ => same j (.inr (by omega))]
    rw [between_append m.words (k := (m.words 0).toNat + (encode a).length) (by omega) (by omega)] at hh
    exact (List.append_inj hh (by rw [between_length]; omega)).2

/-- **At the end of a list the reader says so.** -/
theorem next_over {m : Mem size} (h : Listed m []) : (view (next size m)).1 = .over := by
  obtain ⟨⟨h1, h2, h3⟩, hh, -⟩ := h
  simp only [head] at h1
  have hlen := congrArg List.length hh
  rw [between_length] at hlen
  simp only [List.flatMap_nil, List.length_nil] at hlen
  rw [(next_eq size m).1]
  unfold OdoDrive.Actions.read
  simp only
  rw [ite_eq_right (by simp only [head]; omega), ite_eq_left (by omega)]

/-! ## The check of a range -/

/-- What `inside` accepts lies in the range it was compared with. A driver's core compares every address
with the memory that it was given before it writes it anywhere. -/
theorem inside_within {start length from_ room : UInt64} (h : inside start length from_ room = true) :
    Span.Within ⟨start.toNat, length.toNat⟩ ⟨from_.toNat, room.toNat⟩ :=
  .inr ((inside_iff _ _ _ _).mp h)

end OdoDrive.Core.Actions
