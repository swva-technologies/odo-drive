-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Refinement
import OdoDrive.Sdhci.Driver.Impl
import OdoDrive.Sdhci.Driver.Spec

/-!
# The SD card driver's core: words

What the parts do from which every step of the core is made: numbers, the list of actions that is written at
places known in advance (`Draft`), and the words of the driver's state (`Shows`).
-/

namespace OdoDrive.Core.Sdhci

open OdoDrive.Core.Actions (between_cons between_self between_append between_congr Listed)

open OdoDrive.Actions (between encode Fits)

open OdoDrive.Sdhci (Config State Phase Answer Job stateIn configOf loanOf Shaped)

/-! ## Numbers -/

@[simp] theorem later_toNat (t w : UInt64) : (later t w).toNat = OdoDrive.Sdhci.later t.toNat w.toNat := by
  have := t.toNat_lt
  have := w.toNat_lt
  unfold later OdoDrive.Sdhci.later OdoDrive.Sdhci.never
  have e : (never - w).toNat = 2 ^ 64 - 1 - w.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (show w.toNat ≤ 2 ^ 64 - 1 by omega))]; rfl
  have e' : never.toNat = 2 ^ 64 - 1 := rfl
  split
  · next h => rw [UInt64.lt_iff_toNat_lt, e] at h; omega
  · next h => rw [UInt64.lt_iff_toNat_lt, e] at h; rw [UInt64.toNat_add]; omega

theorem set_eq {v p : UInt64} (n : Nat) (h : p.toNat = 2 ^ n) : set v p = bit v.toNat n := by
  unfold set bit
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h]
  congr 1
  rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; rfl

@[simp] theorem last_toNat (n : UInt64) : (last n).toNat = n.toNat - 1 := by
  unfold last
  split
  · next h => rw [h]; rfl
  · next h =>
    have : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl

theorem divided_toNat (n : UInt64) : (divided n).toNat = OdoDrive.Sdhci.divided n.toNat ∧
    OdoDrive.Sdhci.divided n.toNat < 2 ^ 20 := by
  unfold divided OdoDrive.Sdhci.divided
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat]
  omega

theorem ticking_toNat (n on : UInt64) (h : on.toNat < 8) :
    (ticking n on).toNat = OdoDrive.Sdhci.ticking n.toNat on.toNat ∧ (ticking n on).toNat < 2 ^ 32 := by
  obtain ⟨d, d'⟩ := divided_toNat n
  unfold ticking OdoDrive.Sdhci.ticking
  simp only [UInt64.toNat_add, d, UInt64.reduceToNat]
  omega

/-! ## Places that stay as they are -/

/-- Every word of this kind holds what it held. -/
def Same (kind : Nat → Prop) (m m' : M) : Prop := ∀ j, kind j → m'.words j = m.words j

theorem Same.rfl {kind : Nat → Prop} {m : M} : Same kind m m := fun _ _ => Eq.refl _

theorem Same.trans {kind : Nat → Prop} {m m' m'' : M} (h : Same kind m m') (h' : Same kind m' m'') :
    Same kind m m'' := fun j hj => (h' j hj).trans (h j hj)

theorem Same.less {kind kind' : Nat → Prop} {m m' : M} (h : Same kind m m') (hk : ∀ j, kind' j → kind j) :
    Same kind' m m' := fun j hj => h j (hk j hj)

theorem Same.set {kind : Nat → Prop} {m m' : M} (h : Same kind m m') (i v : UInt64)
    {hi : i.toNat < (1432 : UInt64).toNat} (hk : ¬ kind i.toNat) : Same kind m (m'.set i v hi) := fun j hj => by
  rw [Mem.words_set, ite_eq_right (by rintro rfl; exact hk hj)]; exact h j hj

theorem put_words (m : M) (p w a b : UInt64) (h : p.toNat + 3 ≤ 1432) (j : Nat) :
    (put m p w a b h).words j = if j = p.toNat + 2 then b else if j = p.toNat + 1 then a
      else if j = p.toNat then w else m.words j := by
  have h1 : (p + 1).toNat = p.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
  have h2 : (p + 2).toNat = p.toNat + 2 := toNat_add_of_le (z := 1432) (by simp; omega)
  simp only [put, Mem.words_set, h1, h2]

@[simp] theorem put_low {m : M} {p w a b : UInt64} {h : p.toNat + 3 ≤ 1432} {j : Nat} (hj : j < p.toNat) :
    (put m p w a b h).words j = m.words j := by
  rw [put_words, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem Same.put {kind : Nat → Prop} {m m' : M} (h : Same kind m m') (p w a b : UInt64)
    {hp : p.toNat + 3 ≤ 1432} (hk : ∀ j, kind j → j < p.toNat) : Same kind m (put m' p w a b hp) := fun j hj => by
  rw [put_low (hk j hj)]; exact h j hj

@[simp] theorem finish_words (m : M) (e : UInt64) (j : Nat) :
    (finish m e).words j = if j = 1 then e else if j = 0 then 640 else m.words j := by
  simp only [finish, Mem.words_set]; rfl

theorem Same.finish {kind : Nat → Prop} {m m' : M} (h : Same kind m m') (e : UInt64)
    (h0 : ¬ kind 0) (h1 : ¬ kind 1) : Same kind m (finish m' e) := fun j hj => by
  rw [finish_words, ite_eq_right (by rintro rfl; exact h1 hj), ite_eq_right (by rintro rfl; exact h0 hj)]; exact h j hj

/-! ## The list of actions -/

/-- From word 640 up to this place, the words are those of these actions. -/
structure Draft (m : M) (e : Nat) (l : List Action) : Prop where
  /-- The place. -/
  place : 640 ≤ e ∧ e ≤ 1432
  /-- The words. -/
  holds : between m.words 640 e = l.flatMap encode
  /-- The Rust part can carry them out. -/
  fits : ∀ a ∈ l, Fits a

theorem draft_nil (m : M) : Draft m 640 [] := ⟨by decide, between_self _ _, by simp⟩

theorem Draft.move {m : M} {e e' : Nat} {l : List Action} (h : Draft m e l) (he : e = e') : Draft m e' l :=
  he ▸ h

theorem Draft.same {m m' : M} {e : Nat} {l : List Action} (h : Draft m e l)
    (s : ∀ j, 640 ≤ j → j < e → m'.words j = m.words j) : Draft m' e l :=
  ⟨h.place, by rw [← h.holds]; exact between_congr s, h.fits⟩

theorem Draft.set {m : M} {e : Nat} {l : List Action} (h : Draft m e l) (i v : UInt64)
    {hi : i.toNat < (1432 : UInt64).toNat} (hk : i.toNat < 640) : Draft (m.set i v hi) e l :=
  h.same fun j h1 _ => by rw [Mem.words_set, ite_eq_right (by omega)]

theorem Draft.put {m : M} {p w a b : UInt64} {l : List Action} (h : Draft m p.toNat l) (x : Action)
    {hp : p.toNat + 3 ≤ 1432} (hx : Fits x) (e : encode x = [w.toNat, a.toNat, b.toNat]) :
    Draft (put m p w a b hp) (p.toNat + 3) (l ++ [x]) := by
  have w' := put_words m p w a b hp
  refine ⟨⟨by have := h.place; omega, hp⟩, ?_, ?_⟩
  · rw [between_append _ (k := p.toNat) h.place.1 (by omega), List.flatMap_append, ← h.holds,
      between_congr (w := m.words) (fun j _ h2 => put_low h2),
      between_cons (i := p.toNat) (by omega), between_cons (i := p.toNat + 1) (by omega),
      between_cons (i := p.toNat + 1 + 1) (by omega), between_self, w', w', w', ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp [e]
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.fits y hy
    · rw [List.mem_singleton.mp hy]; exact hx

theorem Draft.finish {m : M} {e : UInt64} {l : List Action} (h : Draft m e.toNat l) :
    Listed (finish m e) l := by
  have h0 : (Sdhci.finish m e).words 0 = 640 := by simp
  have h1 : (Sdhci.finish m e).words 1 = e := by simp
  refine ⟨?_, ?_, h.fits⟩ <;> rw [h0, h1]
  · exact ⟨by decide, h.place.1, h.place.2⟩
  · rw [← h.holds]
    exact between_congr fun j h2 _ => by
      rw [finish_words, ite_eq_right (by simp at h2; omega), ite_eq_right (by simp at h2; omega)]

theorem word_toNat {k r : UInt64} (hk : k.toNat < 256) (hr : r.toNat < 2 ^ 32) :
    (k + 4294967296 * r).toNat = k.toNat + 2 ^ 32 * r.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega

theorem Draft.write {m : M} {p r v : UInt64} {l : List Action} (h : Draft m p.toNat l)
    {hp : p.toNat + 3 ≤ 1432} (hr : r.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) :
    Draft (write m p r v hp) (p.toNat + 3) (l ++ [.write r.toNat v.toNat]) :=
  h.put _ ⟨hr, hv⟩ (by rw [word_toNat (by decide) hr]; rfl)

theorem Draft.paced {m : M} {p r v : UInt64} {l : List Action} (h : Draft m p.toNat l)
    {hp : p.toNat + 3 ≤ 1432} (hr : r.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) :
    Draft (paced m p r v hp) (p.toNat + 3) (l ++ [OdoDrive.Sdhci.put true r.toNat v.toNat]) :=
  h.put (.paced r.toNat v.toNat 10) ⟨hr, hv, by decide⟩ (by rw [word_toNat (by decide) hr]; rfl)

theorem Draft.send {m : M} {p r v : UInt64} {l : List Action} (slow : Bool) (h : Draft m p.toNat l)
    {hp : p.toNat + 3 ≤ 1432} (hr : r.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) :
    Draft (send slow m p r v hp) (p.toNat + 3) (l ++ [OdoDrive.Sdhci.put slow r.toNat v.toNat]) := by
  cases slow
  · exact h.write hr hv
  · exact h.paced hr hv

theorem Draft.read {m : M} {p r : UInt64} {l : List Action} (h : Draft m p.toNat l)
    {hp : p.toNat + 3 ≤ 1432} (hr : r.toNat < 2 ^ 32) :
    Draft (read m p r hp) (p.toNat + 3) (l ++ [.read r.toNat]) :=
  h.put _ hr (by rw [word_toNat (by decide) hr]; rfl)

/-! ## The state -/

/-- The words that only the state has. -/
def Own (j : Nat) : Prop := 18 ≤ j ∧ j ≤ 39 ∨ 128 ≤ j ∧ j < 384

/-- The words that a step leaves alone. -/
def Fixed (j : Nat) : Prop := 8 ≤ j ∧ j < 18 ∨ j = 40 ∨ j = 47 ∨ j = 54 ∨ j = 55 ∨ 64 ≤ j ∧ j < 128

/-- Those of the news. -/
def Told (j : Nat) : Prop := 41 ≤ j ∧ j ≤ 43

theorem spans_congr {w w' : Nat → UInt64} {p n : Nat} (h : ∀ j, p ≤ j → j < p + 2 * n → w' j = w j) :
    OdoDrive.Sdhci.spans w' p n = OdoDrive.Sdhci.spans w p n := by
  unfold OdoDrive.Sdhci.spans
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]

theorem loan_congr {w w' : Nat → UInt64} (hn : (w 36).toNat ≤ 128)
    (h : ∀ j, 33 ≤ j ∧ j ≤ 36 ∨ 128 ≤ j ∧ j < 384 → w' j = w j) : loanOf w' = loanOf w := by
  unfold loanOf
  rw [h 33 (by omega), h 34 (by omega), h 35 (by omega), h 36 (by omega),
    spans_congr (w := w) fun j _ _ => h j (by omega)]

theorem config_congr {w w' : Nat → UInt64} (hs : Shaped w) (h : ∀ j, Fixed j → w' j = w j) :
    configOf w' = configOf w := by
  obtain ⟨h1, h2, h3, h4, -, h5⟩ := hs
  unfold configOf
  rw [h 8 (by simp [Fixed]), h 9 (by simp [Fixed]), h 10 (by simp [Fixed]), h 11 (by simp [Fixed]),
    h 12 (by simp [Fixed]), h 13 (by simp [Fixed]), h 14 (by simp [Fixed]), h 15 (by simp [Fixed]),
    h 16 (by simp [Fixed]), h 17 (by simp [Fixed]), h 47 (by simp [Fixed]), h 54 (by simp [Fixed]), h 55 (by simp [Fixed]), h 64 (by simp [Fixed]), h 65 (by simp [Fixed]),
    spans_congr (w := w) fun j _ _ => h j (by unfold Fixed; omega)]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [h _ (by unfold Fixed; omega)]

/-- The number of a phase, as a word. -/
abbrev word (p : Phase) : UInt64 := UInt64.ofNat p.number

theorem word_eq (p : Phase) : (word p).toNat = p.number := by
  cases p with
  | sent stage => cases stage <;> rfl
  | _ => rfl

theorem phaseOf_number (p : Phase) : OdoDrive.Sdhci.phaseOf p.number = some p := by
  cases p with
  | sent stage => cases stage <;> rfl
  | _ => rfl

theorem phaseOf_some {n : Nat} {p : Phase} (h : OdoDrive.Sdhci.phaseOf n = some p) : p.number = n := by
  have := List.find?_some h; simpa using this

/-- The memory holds a driver in this state. -/
structure Shows (m : M) (s : State) : Prop where
  /-- Its numbers have room. -/
  shaped : Shaped m.words
  /-- Its phase. -/
  phase : m.words 18 = word s.phase
  /-- The rest. -/
  state : stateIn m.words s.phase = s

theorem Shows.holds {m : M} {s : State} (h : Shows m s) :
    OdoDrive.Sdhci.holds m.words = some (configOf m.words, s) := by
  unfold OdoDrive.Sdhci.holds
  rw [ite_eq_left h.shaped, h.phase, word_eq, phaseOf_number, Option.map_some, h.state]

/-- What a step leaves in the memory. `job` is the request that the news may be about. -/
structure Does (m m' : M) (answer : Answer) (job : Job) (rounds : Nat) : Prop where
  /-- The configuration is as it was. -/
  fixed : Same Fixed m m'
  /-- The new state. -/
  shows : Shows m' answer.1
  /-- The actions. -/
  listed : Listed m' answer.2.1
  /-- The news. -/
  news : OdoDrive.Sdhci.newsOf m'.words job = answer.2.2
  /-- The loops went round so often at most. -/
  rounds : m'.rounds ≤ m.rounds + rounds

theorem Shows.config {m m' : M} (h : Shaped m.words) (f : Same Fixed m m')
    (h35 : (m'.words 35).toNat ≤ 65535) (h36 : (m'.words 36).toNat ≤ 128) :
    Shaped m'.words := by
  obtain ⟨h1, h2, h3, h4, -, h5⟩ := h
  unfold Shaped
  rw [f 8 (by simp [Fixed]), f 13 (by simp [Fixed]), f 15 (by simp [Fixed]), f 17 (by simp [Fixed])]
  exact ⟨h1, h2, h3, h4, h35, h36⟩

end OdoDrive.Core.Sdhci
