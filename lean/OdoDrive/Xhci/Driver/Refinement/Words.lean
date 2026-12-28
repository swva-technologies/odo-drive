-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Impl
import OdoDrive.Xhci.Driver.Spec
import OdoDrive.Actions.Refinement

/-!
# The xHCI driver's core: words

What the parts do from which every step of the core is made. `Is` says all that is known of the memory in the middle
of a call: the driver's state, the actions so far and the news so far. Each small function of the core has a
theorem that takes one `Is` to the next.
-/

namespace OdoDrive.Core.Xhci

open OdoDrive.Core.Actions (between_cons between_self between_append between_congr Listed)
open OdoDrive.Actions (between encode Fits)
open OdoDrive.Xhci (Config State Lane Shape Answer Work configOf stateOf laneOf tidingOf newsOf closed tickets)

/-! ## Numbers -/

@[simp] theorem later_toNat (t w : UInt64) : (later t w).toNat = OdoDrive.Xhci.later t.toNat w.toNat := by
  have := t.toNat_lt
  have := w.toNat_lt
  unfold later OdoDrive.Xhci.later OdoDrive.Xhci.never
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

@[simp] theorem less_toNat (n : UInt64) : (less n).toNat = n.toNat - 1 := by
  unfold less
  split
  · next h => rw [h]; rfl
  · next h =>
    have : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; rfl

@[simp] theorem low_toNat (a : UInt64) : (low a).toNat = OdoDrive.Xhci.low a.toNat := by
  unfold low OdoDrive.Xhci.low; rw [UInt64.toNat_mod]; rfl

@[simp] theorem high_toNat (a : UInt64) : (high a).toNat = OdoDrive.Xhci.high a.toNat := by
  unfold high OdoDrive.Xhci.high; rw [UInt64.toNat_div]; rfl

theorem low_lt (a : Nat) : OdoDrive.Xhci.low a < 2 ^ 32 := by unfold OdoDrive.Xhci.low; omega

theorem high_lt {a : Nat} (h : a < 2 ^ 64) : OdoDrive.Xhci.high a < 2 ^ 32 := by unfold OdoDrive.Xhci.high; omega

theorem other_toNat {a : UInt64} (h : a.toNat < 2) : (other a).toNat = 1 - a.toNat := by
  unfold other
  split
  · next e => rw [e]; rfl
  · next e =>
    have : a.toNat ≠ 0 := fun x => e (UInt64.toNat_inj.mp x)
    show 0 = _; omega

theorem word_toNat {k r : UInt64} (hk : k.toNat < 256) (hr : r.toNat < 2 ^ 32) :
    (k + 4294967296 * r).toNat = k.toNat + 2 ^ 32 * r.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega

/-- Words are equal if their numbers are. -/
theorem eq_iff {a b : UInt64} : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm

/-! ## The list of actions -/

theorem put_words (m : M) (p w a b : UInt64) (h : p.toNat + 3 ≤ 880) (j : Nat) :
    (put m p w a b h).words j = if j = p.toNat + 2 then b else if j = p.toNat + 1 then a
      else if j = p.toNat then w else m.words j := by
  have h1 : (p + 1).toNat = p.toNat + 1 := toNat_add_of_le (z := 880) (by simp; omega)
  have h2 : (p + 2).toNat = p.toNat + 2 := toNat_add_of_le (z := 880) (by simp; omega)
  simp only [put, Mem.words_set, h1, h2]

theorem put_apart {m : M} {p w a b : UInt64} {h : p.toNat + 3 ≤ 880} {j : Nat} (hj : j < p.toNat ∨ p.toNat + 3 ≤ j) :
    (put m p w a b h).words j = m.words j := by
  rw [put_words, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem store_words (m : M) (p at_ a b d e : UInt64) (h : p.toNat + 7 ≤ 880) (j : Nat) :
    (store m p at_ a b d e h).words j = if j = p.toNat + 6 then e else if j = p.toNat + 5 then d
      else if j = p.toNat + 4 then b else if j = p.toNat + 3 then a
      else (put m p 0x400000303 at_ 0 (by omega)).words j := by
  have h3 : (p + 3).toNat = p.toNat + 3 := toNat_add_of_le (z := 880) (by simp; omega)
  have h4 : (p + 4).toNat = p.toNat + 4 := toNat_add_of_le (z := 880) (by simp; omega)
  have h5 : (p + 5).toNat = p.toNat + 5 := toNat_add_of_le (z := 880) (by simp; omega)
  have h6 : (p + 6).toNat = p.toNat + 6 := toNat_add_of_le (z := 880) (by simp; omega)
  simp only [store, Mem.words_set, h3, h4, h5, h6]

theorem store_low {m : M} {p at_ a b d e : UInt64} {h : p.toNat + 7 ≤ 880} {j : Nat} (hj : j < p.toNat) :
    (store m p at_ a b d e h).words j = m.words j := by
  rw [store_words, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    put_apart (.inl hj)]

@[simp] theorem finish_words (m : M) (e : UInt64) (j : Nat) :
    (finish m e).words j = if j = 1 then e else if j = 0 then 800 else m.words j := by
  simp only [finish, Mem.words_set]; rfl

/-- From word 800 up to this place, the words are those of these actions. -/
structure Draft (m : M) (e : Nat) (l : List Action) : Prop where
  /-- The place. -/
  place : 800 ≤ e ∧ e ≤ 880
  /-- The words. -/
  holds : between m.words 800 e = l.flatMap encode
  /-- The Rust part can carry them out. -/
  fits : ∀ a ∈ l, Fits a

theorem draft_nil (m : M) : Draft m 800 [] := ⟨by decide, between_self _ _, by simp⟩

theorem Draft.same {m m' : M} {e : Nat} {l : List Action} (h : Draft m e l)
    (s : ∀ j, 800 ≤ j → j < e → m'.words j = m.words j) : Draft m' e l :=
  ⟨h.place, by rw [← h.holds]; exact between_congr s, h.fits⟩

theorem Draft.more {m m' : M} {e e' : Nat} {l : List Action} (h : Draft m e l) (x : Action) (hx : Fits x)
    (he : e ≤ e' ∧ e' ≤ 880) (s : ∀ j, 800 ≤ j → j < e → m'.words j = m.words j)
    (w : between m'.words e e' = encode x) : Draft m' e' (l ++ [x]) := by
  refine ⟨⟨by have := h.place; omega, he.2⟩, ?_, ?_⟩
  · rw [between_append _ (k := e) h.place.1 he.1, List.flatMap_append, ← h.holds, between_congr s, w]
    simp
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.fits y hy
    · rw [List.mem_singleton.mp hy]; exact hx

theorem Draft.put {m : M} {p w a b : UInt64} {l : List Action} (h : Draft m p.toNat l) (x : Action)
    {hp : p.toNat + 3 ≤ 880} (hx : Fits x) (e : encode x = [w.toNat, a.toNat, b.toNat]) :
    Draft (put m p w a b hp) (p.toNat + 3) (l ++ [x]) := by
  have w' := put_words m p w a b hp
  refine h.more x hx ⟨by omega, hp⟩ (fun j _ h2 => put_apart (.inl h2)) ?_
  rw [between_cons (i := p.toNat) (by omega), between_cons (i := p.toNat + 1) (by omega),
    between_cons (i := p.toNat + 1 + 1) (by omega), between_self, w', w', w', ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), e]

theorem Draft.store {m : M} {p at_ a b d e : UInt64} {l : List Action} (h : Draft m p.toNat l)
    {hp : p.toNat + 7 ≤ 880} (fit : a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 ∧ d.toNat < 2 ^ 32 ∧ e.toNat < 2 ^ 32) :
    Draft (store m p at_ a b d e hp) (p.toNat + 7) (l ++ [.store at_.toNat [a.toNat, b.toNat, d.toNat, e.toNat] 3]) := by
  have w := store_words m p at_ a b d e hp
  have v := put_words m p 0x400000303 at_ 0 (by omega)
  refine h.more _ ⟨at_.toNat_lt, by simp, by simp, by simp; omega⟩ ⟨by omega, hp⟩ (fun j _ h2 => store_low h2) ?_
  simp only [Nat.add_assoc, Nat.reduceAdd, between_cons (w := (Xhci.store m p at_ a b d e hp).words) (i := p.toNat) (e := p.toNat + 7) (by omega),
    between_cons (w := (Xhci.store m p at_ a b d e hp).words) (i := p.toNat + 1) (e := p.toNat + 7) (by omega),
    between_cons (w := (Xhci.store m p at_ a b d e hp).words) (i := p.toNat + 2) (e := p.toNat + 7) (by omega),
    between_cons (w := (Xhci.store m p at_ a b d e hp).words) (i := p.toNat + 3) (e := p.toNat + 7) (by omega),
    between_cons (w := (Xhci.store m p at_ a b d e hp).words) (i := p.toNat + 4) (e := p.toNat + 7) (by omega),
    between_cons (w := (Xhci.store m p at_ a b d e hp).words) (i := p.toNat + 5) (e := p.toNat + 7) (by omega),
    between_cons (w := (Xhci.store m p at_ a b d e hp).words) (i := p.toNat + 6) (e := p.toNat + 7) (by omega), between_self]
  simp [w, v, encode, OdoDrive.Actions.first]

/-! ## The state -/

/-- The words that no step changes: the configuration, the call and the ports. -/
def Fixed (j : Nat) : Prop := 8 ≤ j ∧ j < 24 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨ 72 ≤ j ∧ j < 128

/-- What holds of the state's numbers in words that are a driver's. -/
structure Bounded (s : State) : Prop where
  /-- The type of a command. -/
  kind : s.kind ≤ 15
  /-- The slot. -/
  slot : s.slot ≤ 32
  /-- The endpoints. -/
  first : s.shape.first.number < 32
  /-- The other one. -/
  second : s.shape.second.number < 32
  /-- The tickets. -/
  serial : s.serial ≤ tickets

/-- The news so far, by their places. -/
structure Tidings where
  /-- At word 57. -/
  a : List (News Work) := []
  /-- At word 60. -/
  b : List (News Work) := []
  /-- At word 63. -/
  d : List (News Work) := []
  /-- At word 66. -/
  e : List (News Work) := []

/-- All of them. -/
def Tidings.all (n : Tidings) : List (News Work) := n.a ++ (n.b ++ (n.d ++ n.e))

/-- **All that is known of the memory in the middle of a call.** -/
structure Is (w : Nat → UInt64) (q : Work) (m : M) (s : State) (e : Nat) (l : List Action) (n : Tidings) : Prop where
  /-- What stays has stayed. -/
  fixed : ∀ j, Fixed j → m.words j = w j
  /-- There is an answer. -/
  answer : m.words 56 = 1
  /-- The state. -/
  state : stateOf m.words = s
  /-- Its numbers. -/
  bounded : Bounded s
  /-- The actions. -/
  draft : Draft m e l
  /-- The news. -/
  news : tidingOf m.words q 0 = n.a ∧ tidingOf m.words q 1 = n.b ∧ tidingOf m.words q 2 = n.d ∧ tidingOf m.words q 3 = n.e
  /-- No loop ran. -/
  rounds : m.rounds = 0

/-- How a call ends: with this answer, and a list that is over before this place. -/
structure Ends (w : Nat → UInt64) (q : Work) (most : Nat) (m : M) (a : Answer) : Prop where
  /-- The answer. -/
  is_ : ∃ n : Tidings, n.all = a.2.2 ∧ Is w q m a.1 (m.words 1).toNat a.2.1 n
  /-- Where the list begins. -/
  first : m.words 0 = 800
  /-- How long it is. -/
  most : (m.words 1).toNat ≤ most

theorem tiding_congr {v v' : Nat → UInt64} {q : Work} {i : Nat} (h : ∀ j, 57 ≤ j ∧ j < 69 → v' j = v j) (hi : i < 4) :
    tidingOf v' q i = tidingOf v q i := by
  unfold tidingOf; rw [h _ (by omega), h _ (by omega), h _ (by omega)]

theorem lane_congr {v v' : Nat → UInt64} {key : Nat} (h : ∀ j, 128 + 5 * key ≤ j → j < 133 + 5 * key → v' j = v j) :
    laneOf v' key = laneOf v key := by
  unfold laneOf
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega),
    h _ (by omega) (by omega)]

/-- The words of the state. -/
def Own (j : Nat) : Prop := 24 ≤ j ∧ j < 53 ∨ 128 ≤ j ∧ j < 788

theorem state_congr {v v' : Nat → UInt64} (h : ∀ j, Own j → v' j = v j) : stateOf v' = stateOf v := by
  have l : (stateOf v').lanes = (stateOf v).lanes := by
    funext key
    show (if key < 132 then _ else _) = if key < 132 then _ else _
    split
    · exact lane_congr fun j h1 h2 => h j (by unfold Own; omega)
    · rfl
  unfold stateOf at l ⊢
  simp only at l
  rw [l]
  simp only [h _ (show Own 24 by unfold Own; omega), h _ (show Own 25 by unfold Own; omega), h _ (show Own 26 by unfold Own; omega),
    h _ (show Own 27 by unfold Own; omega), h _ (show Own 28 by unfold Own; omega), h _ (show Own 29 by unfold Own; omega),
    h _ (show Own 30 by unfold Own; omega), h _ (show Own 31 by unfold Own; omega), h _ (show Own 32 by unfold Own; omega),
    h _ (show Own 33 by unfold Own; omega), h _ (show Own 34 by unfold Own; omega), h _ (show Own 35 by unfold Own; omega),
    h _ (show Own 36 by unfold Own; omega), h _ (show Own 37 by unfold Own; omega), h _ (show Own 38 by unfold Own; omega),
    h _ (show Own 39 by unfold Own; omega), h _ (show Own 40 by unfold Own; omega), h _ (show Own 41 by unfold Own; omega),
    h _ (show Own 42 by unfold Own; omega), h _ (show Own 43 by unfold Own; omega), h _ (show Own 44 by unfold Own; omega),
    h _ (show Own 45 by unfold Own; omega), h _ (show Own 46 by unfold Own; omega), h _ (show Own 47 by unfold Own; omega),
    h _ (show Own 48 by unfold Own; omega), h _ (show Own 49 by unfold Own; omega), h _ (show Own 50 by unfold Own; omega),
    h _ (show Own 51 by unfold Own; omega), h _ (show Own 52 by unfold Own; omega)]

variable {w : Nat → UInt64} {q : Work} {m : M} {s : State} {e : Nat} {l : List Action} {n : Tidings}

/-- Nothing that counts has changed but the state. -/
theorem Is.move {m' : M} {s' : State} (h : Is w q m s e l n) (st : stateOf m'.words = s') (b : Bounded s')
    (o : ∀ j, ¬ Own j → m'.words j = m.words j) (r : m'.rounds = m.rounds) : Is w q m' s' e l n where
  fixed j hj := (o j (by unfold Own Fixed at *; omega)).trans (h.fixed j hj)
  answer := (o 56 (by unfold Own; omega)).trans h.answer
  state := st
  bounded := b
  draft := h.draft.same fun j h1 h2 => o j (by have := h.draft.place; unfold Own; omega)
  news := by
    have t : ∀ i, i < 4 → tidingOf m'.words q i = tidingOf m.words q i := fun i hi =>
      tiding_congr (fun j hj => o j (by unfold Own; omega)) hi
    rw [t 0 (by decide), t 1 (by decide), t 2 (by decide), t 3 (by decide)]; exact h.news
  rounds := r.trans h.rounds

/-! ### One word of the state -/

theorem lanes_set {i v : UInt64} {hi : i.toNat < (880 : UInt64).toNat} (h : i.toNat < 128) :
    (stateOf (m.set i v hi).words).lanes = (stateOf m.words).lanes := by
  funext key
  show (if key < 132 then _ else _) = if key < 132 then _ else _
  split
  · exact lane_congr fun j h1 h2 => by rw [Mem.words_set, ite_eq_right (by omega)]
  · rfl

/-- One word of the state that is no lane's. -/
theorem Is.word (h : Is w q m s e l n) {i v : UInt64} {hi : i.toNat < (880 : UInt64).toNat} {s' : State}
    (hk : 24 ≤ i.toNat ∧ i.toNat < 53) (b : Bounded s')
    (st : { stateOf (m.set i v hi).words with lanes := (stateOf m.words).lanes } = s') : Is w q (m.set i v hi) s' e l n :=
  h.move (by rw [← st, ← lanes_set (i := i) (v := v) (hi := hi) (by omega)]) b
    (fun j hj => by rw [Mem.words_set, ite_eq_right (by unfold Own at hj; omega)]) rfl

section fields

variable (h : Is w q m s e l n) {v : UInt64} {x : Nat} (hx : v.toNat = x)
include h hx

theorem Is.phase : Is w q (phase m v) { s with phase := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.far : Is w q (far m v) { s with step := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.clock : Is w q (m.set 26 v (by decide)) { s with now := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.rest : Is w q (rest m v) { s with rest := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.work : Is w q (work m v) { s with work := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.due : Is w q (due m v) { s with due := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.kind (hk : x ≤ 15) : Is w q (m.set 30 v (by decide)) { s with kind := x } e l n :=
  h.word (by decide) ⟨hk, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.slot (hk : x ≤ 32) : Is w q (slot m v) { s with slot := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, hk, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.ticket : Is w q (m.set 32 v (by decide)) { s with ticket := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.cleared : Is w q (m.set 33 v (by decide)) { s with cleared := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.cycle (hk : x < 2) : Is w q (m.set 44 v (by decide)) { s with cycle := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩
    (by rw [← h.state, ← Nat.mod_eq_of_lt hk, ← hx]; rfl)

theorem Is.turn (hk : x < 32) : Is w q (m.set 45 v (by decide)) { s with turn := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩
    (by rw [← h.state, ← Nat.mod_eq_of_lt hk, ← hx]; rfl)

theorem Is.lap (hk : x < 2) : Is w q (m.set 46 v (by decide)) { s with lap := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩
    (by rw [← h.state, ← Nat.mod_eq_of_lt hk, ← hx]; rfl)

theorem Is.batch : Is w q (m.set 47 v (by decide)) { s with batch := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.look : Is w q (look m v) { s with look := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.serial (hk : x ≤ tickets) : Is w q (m.set 49 v (by decide)) { s with serial := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, hk⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.given : Is w q (m.set 50 v (by decide)) { s with given := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.port : Is w q (m.set 51 v (by decide)) { s with port := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.status : Is w q (m.set 52 v (by decide)) { s with status := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩ (by rw [← h.state, ← hx]; rfl)

end fields

/-! ### Reading the state -/

section reading

variable (h : Is w q m s e l n)
include h

theorem Is.g_phase : (m.words 24).toNat = s.phase := by rw [← h.state]; rfl
theorem Is.g_step : (m.words 25).toNat = s.step := by rw [← h.state]; rfl
theorem Is.g_now : (m.words 26).toNat = s.now := by rw [← h.state]; rfl
theorem Is.g_work : (m.words 28).toNat = s.work := by rw [← h.state]; rfl
theorem Is.g_due : (m.words 29).toNat = s.due := by rw [← h.state]; rfl
theorem Is.g_kind : (m.words 30).toNat = s.kind := by rw [← h.state]; rfl
theorem Is.g_slot : (m.words 31).toNat = s.slot := by rw [← h.state]; rfl
theorem Is.g_ticket : (m.words 32).toNat = s.ticket := by rw [← h.state]; rfl
theorem Is.g_cleared : (m.words 33).toNat = s.cleared := by rw [← h.state]; rfl
theorem Is.g_slot1 : (m.words 34).toNat = s.shape.slot.1 := by rw [← h.state]; rfl
theorem Is.g_slot2 : (m.words 35).toNat = s.shape.slot.2.1 := by rw [← h.state]; rfl
theorem Is.g_slot3 : (m.words 36).toNat = s.shape.slot.2.2 := by rw [← h.state]; rfl
theorem Is.g_packet : (m.words 37).toNat = s.shape.packet := by rw [← h.state]; rfl
theorem Is.g_one : (m.words 38).toNat = s.shape.first.number := by rw [← h.state]; rfl
theorem Is.g_one1 : (m.words 39).toNat = s.shape.first.interval := by rw [← h.state]; rfl
theorem Is.g_one2 : (m.words 40 % 65536).toNat = s.shape.first.packet := by rw [← h.state, UInt64.toNat_mod]; rfl
theorem Is.g_one3 : (m.words 40 / 65536 % 256).toNat = s.shape.first.type := by rw [← h.state, UInt64.toNat_mod, UInt64.toNat_div]; rfl
theorem Is.g_one4 : (m.words 40 / 16777216 % 256).toNat = s.shape.first.burst := by rw [← h.state, UInt64.toNat_mod, UInt64.toNat_div]; rfl
theorem Is.g_two : (m.words 41).toNat = s.shape.second.number := by rw [← h.state]; rfl
theorem Is.g_two1 : (m.words 42).toNat = s.shape.second.interval := by rw [← h.state]; rfl
theorem Is.g_two2 : (m.words 43 % 65536).toNat = s.shape.second.packet := by rw [← h.state, UInt64.toNat_mod]; rfl
theorem Is.g_two3 : (m.words 43 / 65536 % 256).toNat = s.shape.second.type := by rw [← h.state, UInt64.toNat_mod, UInt64.toNat_div]; rfl
theorem Is.g_two4 : (m.words 43 / 16777216 % 256).toNat = s.shape.second.burst := by rw [← h.state, UInt64.toNat_mod, UInt64.toNat_div]; rfl
theorem Is.g_cycle : (m.words 44).toNat % 2 = s.cycle := by rw [← h.state]; rfl
theorem Is.g_turn : (m.words 45).toNat % 32 = s.turn := by rw [← h.state]; rfl
theorem Is.g_lap : (m.words 46).toNat % 2 = s.lap := by rw [← h.state]; rfl
theorem Is.g_batch : (m.words 47).toNat = s.batch := by rw [← h.state]; rfl
theorem Is.g_look : (m.words 48).toNat = s.look := by rw [← h.state]; rfl
theorem Is.g_serial : (m.words 49).toNat = s.serial := by rw [← h.state]; rfl

end reading

/-! ### Lanes -/

theorem lane_toNat {key : UInt64} (h : key.toNat < 132) : (lane key).toNat = 128 + 5 * key.toNat := by
  unfold lane
  rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr h), UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]; omega

theorem lanes_eq (h : Is w q m s e l n) {key : Nat} (hk : key < 132) : s.lanes key = laneOf m.words key := by
  rw [← h.state]; show (if key < 132 then _ else _) = _; rw [ite_eq_left hk]

theorem of_toNat {key k : UInt64} {hk' : k.toNat < 5} (hk : key.toNat < 132) :
    of m key k hk' = m.words (128 + 5 * key.toNat + k.toNat) := by
  unfold of; rw [Mem.get_eq, lane_word _ hk', lane_toNat hk]

section lanes

variable (h : Is w q m s e l n) {key : UInt64} {K : Nat} (hK : key.toNat = K) (hk : K < 132)
include h hK hk

theorem Is.l_mode : (of m key 0 (by decide)).toNat = (s.lanes K).mode := by
  subst hK; rw [of_toNat hk, lanes_eq h hk]; rfl
theorem Is.l_cycle : (of m key 1 (by decide)).toNat % 2 = (s.lanes K).cycle := by
  subst hK; rw [of_toNat hk, lanes_eq h hk]; rfl
theorem Is.l_ticket : (of m key 2 (by decide)).toNat = (s.lanes K).ticket := by
  subst hK; rw [of_toNat hk, lanes_eq h hk]; rfl
theorem Is.l_length : (of m key 3 (by decide)).toNat = (s.lanes K).length := by
  subst hK; rw [of_toNat hk, lanes_eq h hk]; rfl
theorem Is.l_door : (of m key 4 (by decide)).toNat % 256 = (s.lanes K).door := by
  subst hK; rw [of_toNat hk, lanes_eq h hk]; rfl

theorem Is.lane_word {k v : UInt64} {hk' : k.toNat < 5} {L : Lane}
    (hL : laneOf (fun j => if j = 128 + 5 * K + k.toNat then v else m.words j) K = L) :
    Is w q (give m key k v hk') (s.set K L) e l n := by
  have k' : key.toNat < 132 := hK ▸ hk
  have wd : (give m key k v hk').words = fun j => if j = 128 + 5 * K + k.toNat then v else m.words j := by
    funext j; unfold give; rw [Mem.words_set, Xhci.lane_word _ hk', lane_toNat k', hK]
  have g : ∀ j, j < 53 → (give m key k v hk').words j = m.words j := fun j hj => by
    rw [wd]; exact ite_eq_right (by omega)
  refine h.move ?_ ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4, h.bounded.5⟩
    (fun j hj => by rw [wd]; exact ite_eq_right (by unfold Own at hj; omega)) rfl
  have ln : (stateOf (give m key k v hk').words).lanes = (s.set K L).lanes := by
    funext j
    show (if j < 132 then _ else _) = if j = K then L else s.lanes j
    by_cases e : j = K
    · rw [ite_eq_left e, e, ite_eq_left hk, wd, hL]
    · rw [ite_eq_right e, ← h.state]
      show _ = if j < 132 then _ else _
      split
      · exact lane_congr fun i h1 h2 => by rw [wd]; exact ite_eq_right (by omega)
      · rfl
  have own : stateOf (give m key k v hk').words = { stateOf m.words with lanes := (stateOf (give m key k v hk').words).lanes } := by
    unfold stateOf
    simp only [g _ (show 24 < 53 by decide), g _ (show 25 < 53 by decide), g _ (show 26 < 53 by decide), g _ (show 27 < 53 by decide), g _ (show 28 < 53 by decide), g _ (show 29 < 53 by decide), g _ (show 30 < 53 by decide), g _ (show 31 < 53 by decide), g _ (show 32 < 53 by decide), g _ (show 33 < 53 by decide), g _ (show 34 < 53 by decide), g _ (show 35 < 53 by decide), g _ (show 36 < 53 by decide), g _ (show 37 < 53 by decide), g _ (show 38 < 53 by decide), g _ (show 39 < 53 by decide), g _ (show 40 < 53 by decide), g _ (show 41 < 53 by decide), g _ (show 42 < 53 by decide), g _ (show 43 < 53 by decide), g _ (show 44 < 53 by decide), g _ (show 45 < 53 by decide), g _ (show 46 < 53 by decide), g _ (show 47 < 53 by decide), g _ (show 48 < 53 by decide), g _ (show 49 < 53 by decide), g _ (show 50 < 53 by decide), g _ (show 51 < 53 by decide), g _ (show 52 < 53 by decide)]
  rw [own, ln, h.state]; rfl

/-- Another mode of a lane, and so on for its other words. -/
theorem Is.mode {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w q (mode m key v) (s.set K { s.lanes K with mode := x }) e l n :=
  h.lane_word hK hk (by rw [lanes_eq h hk, ← hx]; simp [laneOf])

theorem Is.l_set_cycle {v : UInt64} {x : Nat} (hx : v.toNat = x) (h2 : x < 2) :
    Is w q (give m key 1 v (by decide)) (s.set K { s.lanes K with cycle := x }) e l n :=
  h.lane_word hK hk (by rw [lanes_eq h hk, ← Nat.mod_eq_of_lt h2, ← hx]; simp [laneOf])

theorem Is.l_set_ticket {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w q (give m key 2 v (by decide)) (s.set K { s.lanes K with ticket := x }) e l n :=
  h.lane_word hK hk (by rw [lanes_eq h hk, ← hx]; simp [laneOf])

theorem Is.l_set_length {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w q (give m key 3 v (by decide)) (s.set K { s.lanes K with length := x }) e l n :=
  h.lane_word hK hk (by rw [lanes_eq h hk, ← hx]; simp [laneOf])

theorem Is.l_set_door {v : UInt64} {x : Nat} (hx : v.toNat = x) (h2 : x < 256) :
    Is w q (give m key 4 v (by decide)) (s.set K { s.lanes K with door := x }) e l n :=
  h.lane_word hK hk (by rw [lanes_eq h hk, ← Nat.mod_eq_of_lt h2, ← hx]; simp [laneOf])

end lanes

theorem set_set (s : State) (k : Nat) (a b : Lane) : (s.set k a).set k b = s.set k b := by
  unfold State.set; congr 1; funext j; dsimp only; split <;> rfl

@[simp] theorem set_same (s : State) (k : Nat) (a : Lane) : (s.set k a).lanes k = a := by
  show (if k = k then _ else _) = _; rw [ite_eq_left rfl]

theorem set_other (s : State) {k j : Nat} (a : Lane) (h : j ≠ k) : (s.set k a).lanes j = s.lanes j := by
  show (if j = k then _ else _) = _; rw [ite_eq_right h]

/-! ### The configuration -/

/-- What the words of the configuration have to say. -/
structure Known (w : Nat → UInt64) : Prop where
  /-- How many slots. -/
  slots : (configOf w).slots ≤ 32
  /-- How many ports. -/
  ports : (configOf w).ports.length ≤ 32
  /-- The size of a context. -/
  context : (configOf w).context = 32 ∨ (configOf w).context = 64
  /-- That of a page. -/
  page : (w 18).toNat ≤ 2 ^ 27
  /-- How many pages. -/
  pads : (w 19).toNat ≤ 128
  /-- They lie before the driver's own part. -/
  before : (w 18).toNat * (w 19).toNat ≤ (w 23).toNat
  /-- Where that begins. -/
  aligned : (configOf w).base % 64 = 0
  /-- It has room. -/
  base : (configOf w).base ≤ 2 ^ 64 - 2 ^ 18
  /-- So have the buffers. -/
  data : (configOf w).data ≤ 2 ^ 64 - 2 ^ 18
  /-- The large ones too, if there are any. -/
  wide : (configOf w).large = true → (configOf w).data + 65536 * (configOf w).slots ≤ 2 ^ 64 - 2 ^ 18

theorem base_eq (h : (w 18).toNat * (w 19).toNat ≤ (w 23).toNat) : (configOf w).base = (w 23).toNat :=
  Nat.sub_add_cancel h

theorem known (h : OdoDrive.Xhci.Shaped w) : Known w ∧ Bounded (stateOf w) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hL, h10, h11, h12, h13, h14⟩ := h
  exact ⟨⟨h1, by simpa [configOf] using h2, h3, h4, h5, h6, by rw [base_eq h6]; exact h7, by rw [base_eq h6]; exact h8, h9, fun l => hL (of_decide_eq_true l)⟩,
    ⟨h10, h11, h12, h13, h14⟩⟩

section config

variable (h : Is w q m s e l n)
include h

theorem Is.c_slots : (m.words 14).toNat = (configOf w).slots := by rw [h.fixed 14 (by unfold Fixed; omega)]; rfl
theorem Is.c_ports : (m.words 15).toNat = (configOf w).ports.length := by
  rw [h.fixed 15 (by unfold Fixed; omega)]; simp [configOf]
theorem Is.c_context : (m.words 17).toNat = (configOf w).context := by rw [h.fixed 17 (by unfold Fixed; omega)]; rfl
theorem Is.c_page : (m.words 18).toNat = (configOf w).page := by rw [h.fixed 18 (by unfold Fixed; omega)]; rfl
theorem Is.c_pads : (m.words 19).toNat = (configOf w).scratchpads := by rw [h.fixed 19 (by unfold Fixed; omega)]; rfl
theorem Is.c_limit : (m.words 20).toNat = (configOf w).limit := by rw [h.fixed 20 (by unfold Fixed; omega)]; rfl
theorem Is.c_data : (m.words 21).toNat = (configOf w).data := by rw [h.fixed 21 (by unfold Fixed; omega)]; rfl
theorem Is.c_large : (m.words 55 ≠ 0) ↔ (configOf w).large = true := by
  rw [h.fixed 55 (by unfold Fixed; omega)]; exact decide_eq_true_iff.symm
theorem Is.c_base (k : Known w) : (base m).toNat = (configOf w).base := by
  show (m.words 23).toNat = _; rw [h.fixed 23 (by unfold Fixed; omega), base_eq k.before]

end config

/-- The driver tells the register of a port, by its place. -/
theorem Is.portStatus (h : Is w q m s e l n) (k : Known w) (place : UInt64) :
    (portStatus m place).toNat = OdoDrive.Xhci.portStatus ((configOf w).ports.getD place.toNat 1) ∧
      OdoDrive.Xhci.portStatus ((configOf w).ports.getD place.toNat 1) < 2 ^ 32 := by
  have kp := k.ports
  have cp := h.c_ports
  have wp : (configOf w).ports.length = (w 15).toNat := by simp [configOf]
  have none : ¬ place.toNat < (configOf w).ports.length → (0x10400 : UInt64).toNat =
      OdoDrive.Xhci.portStatus ((configOf w).ports.getD place.toNat 1) ∧
      OdoDrive.Xhci.portStatus ((configOf w).ports.getD place.toNat 1) < 2 ^ 32 := fun hn => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; decide
  unfold Xhci.portStatus
  split
  · next h32 =>
    have h32 : place.toNat < 32 := h32
    dsimp only
    split
    · next hp =>
      rw [UInt64.lt_iff_toNat_lt, Mem.get_eq] at hp
      have hp : place.toNat < (configOf w).ports.length := by rw [← cp]; exact hp
      have e : (96 + place).toNat = 96 + place.toNat := toNat_add_of_le (z := 880) (by simp; omega)
      have v : (configOf w).ports.getD place.toNat 1 = (w (96 + place.toNat)).toNat % 256 := by
        rw [List.getD_eq_getElem?_getD]; simp [configOf]; rw [List.getElem?_range (by omega)]; rfl
      rw [v, UInt64.toNat_add, UInt64.toNat_mul, less_toNat, UInt64.toNat_mod, Mem.get_eq, e,
        h.fixed _ (by unfold Fixed; omega)]
      unfold OdoDrive.Xhci.portStatus
      simp only [UInt64.reduceToNat]
      omega
    · next hp => exact none (by rw [UInt64.lt_iff_toNat_lt, Mem.get_eq] at hp; rw [← cp]; exact hp)
  · next h32 => exact none (by have : ¬ place.toNat < 32 := h32; omega)

/-! ### Actions -/

section actions

variable (h : Is w q m s e l n)
include h

/-- An action has been written, and nothing else has changed. -/
theorem Is.acts {m' : M} {e' : Nat} {l' : List Action} (d : Draft m' e' l')
    (o : ∀ j, j < 800 → m'.words j = m.words j) (r : m'.rounds = m.rounds) : Is w q m' s e' l' n where
  fixed j hj := (o j (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
  answer := (o 56 (by decide)).trans h.answer
  state := (state_congr fun j hj => o j (by unfold Own at hj; omega)).trans h.state
  bounded := h.bounded
  draft := d
  news := by
    have t : ∀ i, i < 4 → tidingOf m'.words q i = tidingOf m.words q i := fun i hi =>
      tiding_congr (fun j hj => o j (by omega)) hi
    rw [t 0 (by decide), t 1 (by decide), t 2 (by decide), t 3 (by decide)]; exact h.news
  rounds := r.trans h.rounds

variable {p : UInt64} (he : p.toNat = e)
include he

theorem Is.put {a b c : UInt64} (x : Action) {hp : p.toNat + 3 ≤ 880} (hx : Fits x)
    (hc : encode x = [a.toNat, b.toNat, c.toNat]) : Is w q (put m p a b c hp) s (e + 3) (l ++ [x]) n := by
  subst he
  have := h.draft.place
  exact h.acts (h.draft.put x hx hc) (fun j hj => put_apart (.inl (by omega))) rfl

theorem Is.write {r v : UInt64} {hp : p.toNat + 3 ≤ 880} {R V : Nat} (hr : r.toNat = R) (hv : v.toNat = V)
    (bR : R < 2 ^ 32) (bV : V < 2 ^ 32) : Is w q (write m p r v hp) s (e + 3) (l ++ [.write R V]) n := by
  subst hr hv
  exact h.put he _ ⟨bR, bV⟩ (by rw [word_toNat (by decide) bR]; rfl)

theorem Is.read {r : UInt64} {hp : p.toNat + 3 ≤ 880} {R : Nat} (hr : r.toNat = R)
    (bR : R < 2 ^ 32) : Is w q (read m p r hp) s (e + 3) (l ++ [.read R]) n := by
  subst hr
  exact h.put he _ bR (by rw [word_toNat (by decide) bR]; rfl)

theorem Is.load {a : UInt64} {hp : p.toNat + 3 ≤ 880} {A : Nat} (ha : a.toNat = A) :
    Is w q (load m p a hp) s (e + 3) (l ++ [.load A 4 3]) n := by
  subst ha
  exact h.put he _ ⟨a.toNat_lt, by decide, by decide⟩ rfl

theorem Is.clean {a b : UInt64} {hp : p.toNat + 3 ≤ 880} {t : Span} (ha : a.toNat = t.start) (hb : b.toNat = t.length) :
    Is w q (care m p 6 a b hp) s (e + 3) (l ++ [.clean t]) n :=
  h.put he _ ⟨ha ▸ a.toNat_lt, hb ▸ b.toNat_lt⟩ (by rw [ha, hb]; rfl)

theorem Is.refresh {a b : UInt64} {hp : p.toNat + 3 ≤ 880} {t : Span} (ha : a.toNat = t.start) (hb : b.toNat = t.length) :
    Is w q (care m p 7 a b hp) s (e + 3) (l ++ [.refresh t]) n :=
  h.put he _ ⟨ha ▸ a.toNat_lt, hb ▸ b.toNat_lt⟩ (by rw [ha, hb]; rfl)

theorem Is.store {at_ a b c d : UInt64} {hp : p.toNat + 7 ≤ 880} {T A B C D : Nat} (ht : at_.toNat = T)
    (ha : a.toNat = A) (hb : b.toNat = B) (hc : c.toNat = C) (hd : d.toNat = D)
    (fit : A < 2 ^ 32 ∧ B < 2 ^ 32 ∧ C < 2 ^ 32 ∧ D < 2 ^ 32) :
    Is w q (store m p at_ a b c d hp) s (e + 7) (l ++ [.store T [A, B, C, D] 3]) n := by
  subst he ht ha hb hc hd
  have := h.draft.place
  exact h.acts (h.draft.store fit) (fun j hj => store_low (by omega)) rfl

/-- The list is over. -/
theorem Is.finish {most : Nat} {a : Answer} (ha : (s, l, n.all) = a) (hm : e ≤ most) : Ends w q most (finish m p) a := by
  subst ha he
  have w1 : (Xhci.finish m p).words 1 = p := by simp
  refine ⟨⟨n, rfl, ?_⟩, by simp, by rw [w1]; exact hm⟩
  have o : ∀ j, 2 ≤ j → (Xhci.finish m p).words j = m.words j := fun j hj => by
    rw [finish_words, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact {
    fixed := fun j hj => (o j (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
    answer := (o 56 (by decide)).trans h.answer
    state := (state_congr fun j hj => o j (by unfold Own at hj; omega)).trans h.state
    bounded := h.bounded
    draft := by rw [w1]; exact h.draft.same fun j h1 _ => o j (by omega)
    news := by
      have t : ∀ i, i < 4 → tidingOf (Xhci.finish m p).words q i = tidingOf m.words q i := fun i hi =>
        tiding_congr (fun j hj => o j (by omega)) hi
      rw [t 0 (by decide), t 1 (by decide), t 2 (by decide), t 3 (by decide)]; exact h.news
    rounds := h.rounds }

end actions

theorem Is.quiet (h : Is w q m s 800 l n) {most : Nat} {a : Answer} (ha : (s, l, n.all) = a) (hm : 800 ≤ most) :
    Ends w q most (quiet m) a := h.finish rfl ha hm

theorem Is.ask (h : Is w q m s 800 [] n) {most : Nat} {a : Answer} {r : UInt64} {R : Nat} (hr : r.toNat = R)
    (bR : R < 2 ^ 32) (ha : (s, [.read R], n.all) = a) (hm : 803 ≤ most) : Ends w q most (ask m r) a :=
  (h.read rfl hr bR).finish rfl ha hm

/-! ### News -/

/-- What the kinds of news mean. -/
def tiding (q : Work) (kind ticket moved : Nat) : List (News Work) :=
  match kind with
  | 0 => []
  | 1 => [.accepted ticket q]
  | 2 => [.refused q]
  | 3 => [.finished ticket none]
  | 4 => [.returned ticket]
  | 5 => closed ticket none
  | _ => closed ticket (some moved)

theorem tell_other {p k t v : UInt64} {hp : p.toNat ≤ 66} (h : Is w q m s e l n) (h57 : 57 ≤ p.toNat) {n' : Tidings}
    (hn : tidingOf (tell m p k t v hp).words q 0 = n'.a ∧ tidingOf (tell m p k t v hp).words q 1 = n'.b ∧
      tidingOf (tell m p k t v hp).words q 2 = n'.d ∧ tidingOf (tell m p k t v hp).words q 3 = n'.e) :
    Is w q (tell m p k t v hp) s e l n' :=
  have o : ∀ j, j < 57 ∨ 69 ≤ j → (tell m p k t v hp).words j = m.words j := fun _ hj =>
    put_apart (by omega)
  have pl := h.draft.place
  { fixed := fun j hj => (o j (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
    answer := (o 56 (by decide)).trans h.answer
    state := (state_congr fun j hj => o j (by unfold Own at hj; omega)).trans h.state
    bounded := h.bounded
    draft := h.draft.same fun j h1 _ => o j (by omega)
    news := hn
    rounds := h.rounds }

theorem tell_tiding (m : M) {p k t v : UInt64} {hp : p.toNat ≤ 66} {i : Nat} (hi : p.toNat = 57 + 3 * i) (j : Nat) :
    tidingOf (tell m p k t v hp).words q j = if j = i then tiding q k.toNat t.toNat v.toNat else tidingOf m.words q j := by
  unfold tell
  split
  · next e =>
    subst e
    have a := put_words m p k t v (by omega)
    have w0 := a (57 + 3 * j)
    have w1 := a (57 + 3 * j + 1)
    have w2 := a (57 + 3 * j + 2)
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at w0
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at w1
    rw [ite_eq_left (by omega)] at w2
    unfold tidingOf
    rw [w0, w1, w2]
    rfl
  · next e =>
    unfold tidingOf
    rw [put_apart (by omega), put_apart (by omega), put_apart (by omega)]

section tells

variable (h : Is w q m s e l n) {k t v : UInt64}
include h

theorem Is.tell57 {x : List (News Work)} (hx : tiding q k.toNat t.toNat v.toNat = x) :
    Is w q (tell m 57 k t v (by decide)) s e l { n with a := x } :=
  have a := tell_tiding (q := q) m (p := 57) (k := k) (t := t) (v := v) (hp := by decide) (i := 0) rfl
  tell_other h (by decide) ⟨(a 0).trans hx, (a 1).trans h.news.2.1, (a 2).trans h.news.2.2.1, (a 3).trans h.news.2.2.2⟩

theorem Is.tell60 {x : List (News Work)} (hx : tiding q k.toNat t.toNat v.toNat = x) :
    Is w q (tell m 60 k t v (by decide)) s e l { n with b := x } :=
  have a := tell_tiding (q := q) m (p := 60) (k := k) (t := t) (v := v) (hp := by decide) (i := 1) rfl
  tell_other h (by decide) ⟨(a 0).trans h.news.1, (a 1).trans hx, (a 2).trans h.news.2.2.1, (a 3).trans h.news.2.2.2⟩

theorem Is.tell63 {x : List (News Work)} (hx : tiding q k.toNat t.toNat v.toNat = x) :
    Is w q (tell m 63 k t v (by decide)) s e l { n with d := x } :=
  have a := tell_tiding (q := q) m (p := 63) (k := k) (t := t) (v := v) (hp := by decide) (i := 2) rfl
  tell_other h (by decide) ⟨(a 0).trans h.news.1, (a 1).trans h.news.2.1, (a 2).trans hx, (a 3).trans h.news.2.2.2⟩

theorem Is.tell66 {x : List (News Work)} (hx : tiding q k.toNat t.toNat v.toNat = x) :
    Is w q (tell m 66 k t v (by decide)) s e l { n with e := x } :=
  have a := tell_tiding (q := q) m (p := 66) (k := k) (t := t) (v := v) (hp := by decide) (i := 3) rfl
  tell_other h (by decide) ⟨(a 0).trans h.news.1, (a 1).trans h.news.2.1, (a 2).trans h.news.2.2.1, (a 3).trans hx⟩

end tells

end OdoDrive.Core.Xhci
