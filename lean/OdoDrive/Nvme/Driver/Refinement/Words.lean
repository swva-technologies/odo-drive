-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Refinement
import OdoDrive.Nvme.Driver.Impl
import OdoDrive.Nvme.Driver.Spec

/-!
# The NVMe driver's core: words

What the parts do from which every step of the core is made. `Is` says all that is known of the memory in the middle
of a call: the driver's state, the actions so far and the news so far. Each small function of the core has a
theorem that takes one `Is` to the next.
-/

namespace OdoDrive.Core.Nvme

open OdoDrive.Core.Actions (between_cons between_self between_append between_congr Listed)
open OdoDrive.Actions (between encode Fits)
open OdoDrive.Nvme (Config State Slot Answer Job configOf stateOf slotOf newsOf closed tickets many asking)

/-! ## Numbers -/

/-- A number that is written out is what it says. -/
theorem lit (v : UInt64) : v.toNat = v.toNat := rfl

theorem pick_toNat {p : Prop} [Decidable p] {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) :
    (if p then a else b).toNat = if p then A else B := by split <;> assumption

@[simp] theorem later_toNat (t w : UInt64) : (later t w).toNat = OdoDrive.Nvme.later t.toNat w.toNat := by
  have := t.toNat_lt
  have := w.toNat_lt
  unfold later OdoDrive.Nvme.later OdoDrive.Nvme.never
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

@[simp] theorem low_toNat (a : UInt64) : (low a).toNat = OdoDrive.Nvme.low a.toNat := by
  unfold low OdoDrive.Nvme.low; rw [UInt64.toNat_mod]; rfl

@[simp] theorem high_toNat (a : UInt64) : (high a).toNat = OdoDrive.Nvme.high a.toNat := by
  unfold high OdoDrive.Nvme.high; rw [UInt64.toNat_div]; rfl

theorem low_lt (a : Nat) : OdoDrive.Nvme.low a < 2 ^ 32 := by unfold OdoDrive.Nvme.low; omega

theorem high_lt {a : Nat} (h : a < 2 ^ 64) : OdoDrive.Nvme.high a < 2 ^ 32 := by unfold OdoDrive.Nvme.high; omega

theorem least_toNat {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) : (least a b).toNat = min A B := by
  subst ha hb
  unfold least
  split
  · next h => rw [UInt64.le_iff_toNat_le] at h; omega
  · next h => rw [UInt64.le_iff_toNat_le] at h; omega

theorem word_toNat {k r : UInt64} (hk : k.toNat < 256) (hr : r.toNat < 2 ^ 32) :
    (k + 4294967296 * r).toNat = k.toNat + 2 ^ 32 * r.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega

/-- Words are equal if their numbers are. -/
theorem eq_iff {a b : UInt64} : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm

/-- Turns questions about words into questions about numbers. -/
macro "to_nat" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [eq_iff, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Mem.get_eq, UInt64.reduceToNat,
    ge_iff_le, gt_iff_lt, ne_eq, $hs,*])

/-! ## The list of actions -/

theorem put_words (m : M) (p w a b : UInt64) (h : p.toNat + 3 ≤ 640) (j : Nat) :
    (put m p w a b h).words j = if j = p.toNat + 2 then b else if j = p.toNat + 1 then a
      else if j = p.toNat then w else m.words j := by
  have h1 : (p + 1).toNat = p.toNat + 1 := toNat_add_of_le (z := 640) (by simp; omega)
  have h2 : (p + 2).toNat = p.toNat + 2 := toNat_add_of_le (z := 640) (by simp; omega)
  simp only [put, Mem.words_set, h1, h2]

theorem put_apart {m : M} {p w a b : UInt64} {h : p.toNat + 3 ≤ 640} {j : Nat} (hj : j < p.toNat ∨ p.toNat + 3 ≤ j) :
    (put m p w a b h).words j = m.words j := by
  rw [put_words, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem eight_words (m : M) (p a b c d e f g i : UInt64) (h : p.toNat + 8 ≤ 640) (j : Nat) :
    (eight m p a b c d e f g i h).words j = if j = p.toNat + 7 then i else if j = p.toNat + 6 then g else if j = p.toNat + 5 then f
      else if j = p.toNat + 4 then e else if j = p.toNat + 3 then d else if j = p.toNat + 2 then c else if j = p.toNat + 1 then b
      else if j = p.toNat then a else m.words j := by
  have k : ∀ n : UInt64, n.toNat < 8 → (p + n).toNat = p.toNat + n.toNat := fun n hn => toNat_add_of_le (z := 640) (by simp; omega)
  simp only [eight, Mem.words_set, k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide), k 6 (by decide),
    k 7 (by decide), UInt64.reduceToNat]

theorem eight_apart {m : M} {p a b c d e f g i : UInt64} {h : p.toNat + 8 ≤ 640} {j : Nat} (hj : j < p.toNat ∨ p.toNat + 8 ≤ j) :
    (eight m p a b c d e f g i h).words j = m.words j := by
  rw [eight_words]
  iterate 8 rw [ite_eq_right (by omega)]

theorem eight_between (m : M) (p a b c d e f g i : UInt64) (h : p.toNat + 8 ≤ 640) {P : Nat} (hP : p.toNat = P) :
    between (eight m p a b c d e f g i h).words P (P + 8) =
      [a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, i.toNat] := by
  subst hP
  have w := eight_words m p a b c d e f g i h
  generalize (eight m p a b c d e f g i h).words = v at w
  iterate 8 rw [between_cons (by omega)]
  simp only [Nat.add_assoc, Nat.reduceAdd, between_self, w, Nat.add_right_cancel_iff, Nat.add_left_cancel_iff, Nat.reduceEqDiff, ite_true,
    ite_false, Nat.add_eq_left, Nat.left_eq_add]

section stores

variable {m : M} {p at_ a b c d e f g i a' b' c' d' e' f' g' i' : UInt64} {h : p.toNat + 19 ≤ 640}

theorem store_apart {j : Nat} (hj : j < p.toNat ∨ p.toNat + 19 ≤ j) :
    (store m p at_ a b c d e f g i a' b' c' d' e' f' g' i' h).words j = m.words j := by
  have h3 : (p + 3).toNat = p.toNat + 3 := toNat_add_of_le (z := 640) (by simp; omega)
  have h11 : (p + 11).toNat = p.toNat + 11 := toNat_add_of_le (z := 640) (by simp; omega)
  unfold store
  rw [eight_apart (by omega), eight_apart (by omega), put_apart (by omega)]

theorem store_between {ws : List Nat} (hw : [a.toNat, b.toNat, c.toNat, d.toNat, e.toNat, f.toNat, g.toNat, i.toNat, a'.toNat, b'.toNat, c'.toNat,
      d'.toNat, e'.toNat, f'.toNat, g'.toNat, i'.toNat] = ws) :
    between (store m p at_ a b c d e f g i a' b' c' d' e' f' g' i' h).words p.toNat (p.toNat + 19) = encode (.store at_.toNat ws 0) := by
  subst hw
  have h3 : (p + 3).toNat = p.toNat + 3 := toNat_add_of_le (z := 640) (by simp; omega)
  have h11 : (p + 11).toNat = p.toNat + 11 := toNat_add_of_le (z := 640) (by simp; omega)
  unfold store
  dsimp only
  have x := eight_between (eight (put m p 0x1000000003 at_ 0 (by omega)) (p + 3) a b c d e f g i (by omega)) (p + 11) a' b' c' d' e' f' g' i' (by omega) h11
  have y := eight_between (put m p 0x1000000003 at_ 0 (by omega)) (p + 3) a b c d e f g i (by omega) h3
  have z := put_words m p 0x1000000003 at_ 0 (by omega)
  rw [between_append _ (k := p.toNat + 11) (by omega) (by omega), x, between_congr (w := (eight (put m p 0x1000000003 at_ 0 (by omega)) (p + 3) a b c d
    e f g i (by omega)).words) (fun j _ _ => eight_apart (by omega)), between_append _ (k := p.toNat + 3) (by omega) (by omega), y,
    between_congr (w := (put m p 0x1000000003 at_ 0 (by omega)).words) (fun j _ _ => eight_apart (by omega))]
  iterate 3 rw [between_cons (by omega)]
  simp [between_self, z, encode, OdoDrive.Actions.first]

end stores

@[simp] theorem finish_words (m : M) (e : UInt64) (j : Nat) :
    (finish m e).words j = if j = 1 then e else if j = 0 then 96 else m.words j := by
  simp only [finish, Mem.words_set]; rfl

/-- From word 96 up to this place, the words are those of these actions. -/
structure Draft (m : M) (e : Nat) (l : List Action) : Prop where
  /-- The place. -/
  place : 96 ≤ e ∧ e ≤ 128
  /-- The words. -/
  holds : between m.words 96 e = l.flatMap encode
  /-- The Rust part can carry them out. -/
  fits : ∀ a ∈ l, Fits a

theorem draft_nil (m : M) : Draft m 96 [] := ⟨by decide, between_self _ _, by simp⟩

theorem Draft.same {m m' : M} {e : Nat} {l : List Action} (h : Draft m e l)
    (s : ∀ j, 96 ≤ j → j < e → m'.words j = m.words j) : Draft m' e l :=
  ⟨h.place, by rw [← h.holds]; exact between_congr s, h.fits⟩

theorem Draft.more {m m' : M} {e e' : Nat} {l : List Action} (h : Draft m e l) (x : Action) (hx : Fits x)
    (he : e ≤ e' ∧ e' ≤ 128) (s : ∀ j, 96 ≤ j → j < e → m'.words j = m.words j)
    (w : between m'.words e e' = encode x) : Draft m' e' (l ++ [x]) := by
  refine ⟨⟨by have := h.place; omega, he.2⟩, ?_, ?_⟩
  · rw [between_append _ (k := e) h.place.1 he.1, List.flatMap_append, ← h.holds, between_congr s, w]
    simp
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.fits y hy
    · rw [List.mem_singleton.mp hy]; exact hx

theorem Draft.put {m : M} {p w a b : UInt64} {l : List Action} (h : Draft m p.toNat l) (x : Action)
    {hp : p.toNat + 3 ≤ 640} (h16 : p.toNat + 3 ≤ 128) (hx : Fits x) (e : encode x = [w.toNat, a.toNat, b.toNat]) :
    Draft (put m p w a b hp) (p.toNat + 3) (l ++ [x]) := by
  have w' := put_words m p w a b hp
  refine h.more x hx ⟨by omega, h16⟩ (fun j _ h2 => put_apart (.inl h2)) ?_
  rw [between_cons (i := p.toNat) (by omega), between_cons (i := p.toNat + 1) (by omega),
    between_cons (i := p.toNat + 1 + 1) (by omega), between_self, w', w', w', ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), e]

/-! ## The state -/

/-- The words that no step changes: the configuration and the call. -/
def Fixed (j : Nat) : Prop := 8 ≤ j ∧ j < 30 ∨ 64 ≤ j ∧ j < 96

/-- What holds of the state's numbers in words that are a driver's. -/
structure Bounded (c : Config) (s : State) : Prop where
  /-- How far the phase is. -/
  step : s.step ≤ 2 ^ 20
  /-- And in the talk. -/
  talk : s.phase = asking → s.step ≤ 7
  /-- The next answer. -/
  head : s.head < c.depth
  /-- Its bit. -/
  turn : s.turn ≤ 1
  /-- The next place. -/
  tail : s.tail < c.depth
  /-- The most bytes. -/
  most : s.most ≤ 2 ^ 20
  /-- The tickets. -/
  serial : s.serial ≤ many

/-- The news that three numbers mean. -/
def tiding (c : Config) (s : State) (q : Job) (n : Nat × Nat × Nat) : List (News Job) :=
  match n.1 with
  | 0 => []
  | 1 => [.accepted n.2.1 q]
  | 2 => [.refused q]
  | 3 => (tickets c s n.2.1).map fun k => .finished k none
  | 4 => (tickets c s n.2.1).map .returned
  | 5 => closed n.2.1 none
  | _ => closed n.2.1 (some n.2.2)

/-- **All that is known of the memory in the middle of a call.** -/
structure Is (w : Nat → UInt64) (m : M) (s : State) (e : Nat) (l : List Action) (n : Nat × Nat × Nat) : Prop where
  /-- What stays has stayed. -/
  fixed : ∀ j, Fixed j → m.words j = w j
  /-- There is an answer. -/
  answer : m.words 56 = 1
  /-- The state. -/
  state : stateOf m.words = s
  /-- Its numbers. -/
  bounded : Bounded (configOf w) s
  /-- The actions. -/
  draft : Draft m e l
  /-- The news. -/
  news : ((m.words 57).toNat, (m.words 58).toNat, (m.words 59).toNat) = n
  /-- The loops went round so often at most. -/
  rounds : m.rounds ≤ 64

/-- How a call ends: with this answer. -/
structure Ends (w : Nat → UInt64) (q : Job) (m : M) (a : Answer) : Prop where
  /-- The answer. -/
  is_ : ∃ n, tiding (configOf w) a.1 q n = a.2.2 ∧ Is w m a.1 (m.words 1).toNat a.2.1 n
  /-- Where the list begins. -/
  first : m.words 0 = 96

theorem slot_congr {v v' : Nat → UInt64} {key : Nat} (h : ∀ j, 128 + 8 * key ≤ j → j < 136 + 8 * key → v' j = v j) :
    slotOf v' key = slotOf v key := by
  unfold slotOf
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]

/-- The words of the state. -/
def Own (j : Nat) : Prop := 30 ≤ j ∧ j < 44 ∨ 128 ≤ j

theorem slots_congr {v v' : Nat → UInt64} (h : ∀ j, 128 ≤ j → j < 640 → v' j = v j) : (stateOf v').slots = (stateOf v).slots := by
  funext key
  show (if key < 64 then _ else _) = if key < 64 then _ else _
  split
  · exact slot_congr fun j h1 h2 => h j (by omega) (by omega)
  · rfl

/-- The state, by its parts. -/
theorem state_parts {v v' : Nat → UInt64} (h : ∀ j, 30 ≤ j → j < 44 → v' j = v j) :
    stateOf v' = { stateOf v with slots := (stateOf v').slots } := by
  unfold stateOf
  simp only [h _ (show 30 ≤ 30 by decide) (by decide), h _ (show 30 ≤ 31 by decide) (by decide), h _ (show 30 ≤ 32 by decide) (by decide),
    h _ (show 30 ≤ 33 by decide) (by decide), h _ (show 30 ≤ 34 by decide) (by decide), h _ (show 30 ≤ 35 by decide) (by decide),
    h _ (show 30 ≤ 36 by decide) (by decide), h _ (show 30 ≤ 37 by decide) (by decide), h _ (show 30 ≤ 38 by decide) (by decide),
    h _ (show 30 ≤ 39 by decide) (by decide), h _ (show 30 ≤ 40 by decide) (by decide), h _ (show 30 ≤ 41 by decide) (by decide),
    h _ (show 30 ≤ 42 by decide) (by decide), h _ (show 30 ≤ 43 by decide) (by decide)]

theorem state_congr {v v' : Nat → UInt64} (h : ∀ j, Own j → v' j = v j) : stateOf v' = stateOf v := by
  rw [state_parts fun j h1 h2 => h j (.inl ⟨h1, h2⟩), slots_congr fun j h1 _ => h j (.inr h1)]

variable {w : Nat → UInt64} {q : Job} {m : M} {s : State} {e : Nat} {l : List Action} {n : Nat × Nat × Nat}

/-- Nothing that counts has changed but the state. -/
theorem Is.move {m' : M} {s' : State} (h : Is w m s e l n) (st : stateOf m'.words = s') (b : Bounded (configOf w) s')
    (o : ∀ j, ¬ Own j → m'.words j = m.words j) (r : m'.rounds = m.rounds) : Is w m' s' e l n where
  fixed j hj := (o j (by unfold Own Fixed at *; omega)).trans (h.fixed j hj)
  answer := (o 56 (by unfold Own; omega)).trans h.answer
  state := st
  bounded := b
  draft := h.draft.same fun j h1 h2 => o j (by have := h.draft.place; unfold Own; omega)
  news := by rw [o 57 (by unfold Own; omega), o 58 (by unfold Own; omega), o 59 (by unfold Own; omega)]; exact h.news
  rounds := r ▸ h.rounds

/-- The memory of a loop after some rounds that changed nothing. -/
theorem Is.same {m' : M} (h : Is w m s e l n) (o : m'.words = m.words) (r : m'.rounds ≤ 64) : Is w m' s e l n where
  fixed j hj := (congrFun o j).trans (h.fixed j hj)
  answer := (congrFun o 56).trans h.answer
  state := (congrArg stateOf o).trans h.state
  bounded := h.bounded
  draft := h.draft.same fun j _ _ => congrFun o j
  news := by rw [o]; exact h.news
  rounds := r

/-! ### One word of the state -/

/-- One word of the state that is no place's. -/
theorem Is.word (h : Is w m s e l n) {i v : UInt64} {hi : i.toNat < (640 : UInt64).toNat} {s' : State}
    (hk : 30 ≤ i.toNat ∧ i.toNat < 44) (b : Bounded (configOf w) s')
    (st : { stateOf (m.set i v hi).words with slots := (stateOf m.words).slots } = s') :
    Is w (m.set i v hi) s' e l n :=
  h.move (by
      rw [← st, ← slots_congr (v := m.words) (v' := (m.set i v hi).words) fun j _ _ => by rw [Mem.words_set, ite_eq_right (by omega)]]) b
    (fun j hj => by rw [Mem.words_set, ite_eq_right (by unfold Own at hj; omega)]) rfl

section fields

variable (h : Is w m s e l n) {v : UInt64} {x : Nat} (hx : v.toNat = x)
include h hx

theorem Is.phase (hk : x = asking → s.step ≤ 7) : Is w (phase m v) { s with phase := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, hk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.far (hk : x ≤ 2 ^ 20) (hk' : s.phase = asking → x ≤ 7) : Is w (far m v) { s with step := x } e l n :=
  h.word (by decide) ⟨hk, hk', h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.clock : Is w (m.set 32 v (by decide)) { s with now := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.rest : Is w (rest m v) { s with rest := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.due : Is w (due m v) { s with due := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.head (hk : x < (configOf w).depth) : Is w (m.set 35 v (by decide)) { s with head := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, hk, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.turn (hk : x ≤ 1) : Is w (m.set 36 v (by decide)) { s with turn := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, hk, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.owed : Is w (m.set 37 v (by decide)) { s with owed := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.tail (hk : x < (configOf w).depth) : Is w (m.set 38 v (by decide)) { s with tail := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, hk, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.most (hk : x ≤ 2 ^ 20) : Is w (m.set 39 v (by decide)) { s with most := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, hk, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.blocks : Is w (m.set 40 v (by decide)) { s with blocks := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.found : Is w (m.set 41 v (by decide)) { s with found := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.serial (hk : x ≤ many) : Is w (m.set 42 v (by decide)) { s with serial := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, hk⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.since : Is w (m.set 43 v (by decide)) { s with since := x } e l n :=
  h.word (by decide) ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩ (by rw [← h.state, ← hx]; rfl)

end fields

/-! ### Reading the state -/

section reading

variable (h : Is w m s e l n)
include h

theorem Is.g_phase : (m.words 30).toNat = s.phase := by rw [← h.state]; rfl
theorem Is.g_step : (m.words 31).toNat = s.step := by rw [← h.state]; rfl
theorem Is.g_now : (m.words 32).toNat = s.now := by rw [← h.state]; rfl
theorem Is.g_rest : (m.words 33).toNat = s.rest := by rw [← h.state]; rfl
theorem Is.g_due : (m.words 34).toNat = s.due := by rw [← h.state]; rfl
theorem Is.g_head : (m.words 35).toNat = s.head := by rw [← h.state]; rfl
theorem Is.g_turn : (m.words 36).toNat = s.turn := by rw [← h.state]; rfl
theorem Is.g_owed : (m.words 37).toNat = s.owed := by rw [← h.state]; rfl
theorem Is.g_tail : (m.words 38).toNat = s.tail := by rw [← h.state]; rfl
theorem Is.g_most : (m.words 39).toNat = s.most := by rw [← h.state]; rfl
theorem Is.g_blocks : (m.words 40).toNat = s.blocks := by rw [← h.state]; rfl
theorem Is.g_found : (m.words 41).toNat = s.found := by rw [← h.state]; rfl
theorem Is.g_serial : (m.words 42).toNat = s.serial := by rw [← h.state]; rfl
theorem Is.g_since : (m.words 43).toNat = s.since := by rw [← h.state]; rfl

end reading

/-! ### Places in the queue -/

theorem slot_toNat {key : UInt64} (h : key.toNat < 64) : (slot key).toNat = 128 + 8 * key.toNat := by
  unfold slot
  rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr h), UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]; omega

theorem slots_eq (h : Is w m s e l n) {key : Nat} (hk : key < 64) : s.slots key = slotOf m.words key := by
  rw [← h.state]; show (if key < 64 then _ else _) = _; rw [ite_eq_left hk]

theorem of_toNat {key k : UInt64} {hk' : k.toNat < 8} (hk : key.toNat < 64) :
    of m key k hk' = m.words (128 + 8 * key.toNat + k.toNat) := by
  unfold of; rw [Mem.get_eq, slot_word _ hk', slot_toNat hk]

section slots

variable (h : Is w m s e l n) {key : UInt64} {K : Nat} (hK : key.toNat = K) (hk : K < 64)
include h hK hk

theorem Is.s_mark : (of m key 0 (by decide)).toNat = (s.slots K).mark := by
  subst hK; rw [of_toNat hk, slots_eq h hk]; simp only [slotOf, UInt64.reduceToNat]; congr 2
theorem Is.s_start : (of m key 1 (by decide)).toNat = (s.slots K).start := by
  subst hK; rw [of_toNat hk, slots_eq h hk]; simp only [slotOf, UInt64.reduceToNat]; congr 2; omega
theorem Is.s_length : (of m key 2 (by decide)).toNat = (s.slots K).length := by
  subst hK; rw [of_toNat hk, slots_eq h hk]; simp only [slotOf, UInt64.reduceToNat]; congr 2; omega
theorem Is.s_due : (of m key 3 (by decide)).toNat = (s.slots K).due := by
  subst hK; rw [of_toNat hk, slots_eq h hk]; simp only [slotOf, UInt64.reduceToNat]; congr 2; omega
theorem Is.s_reads : (of m key 4 (by decide)).toNat = (s.slots K).reads := by
  subst hK; rw [of_toNat hk, slots_eq h hk]; simp only [slotOf, UInt64.reduceToNat]; congr 2; omega

theorem Is.taken : taken m key = true ↔ s.Taken K := by
  unfold Nvme.taken State.Taken
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, h.s_mark hK hk, Mem.get_eq]; simp only [UInt64.reduceToNat, h.g_since]

theorem Is.slot_word {k v : UInt64} {hk' : k.toNat < 8} {L : Slot}
    (hL : slotOf (fun j => if j = 128 + 8 * K + k.toNat then v else m.words j) K = L) :
    Is w (give m key k v hk') (s.put K L) e l n := by
  have k' : key.toNat < 64 := hK ▸ hk
  have wd : (give m key k v hk').words = fun j => if j = 128 + 8 * K + k.toNat then v else m.words j := by
    funext j; unfold give; rw [Mem.words_set, Nvme.slot_word _ hk', slot_toNat k', hK]
  refine h.move ?_ ⟨h.bounded.step, h.bounded.talk, h.bounded.head, h.bounded.turn, h.bounded.tail, h.bounded.most, h.bounded.serial⟩
    (fun j hj => by rw [wd]; exact ite_eq_right (by unfold Own at hj; omega)) rfl
  have ln : (stateOf (give m key k v hk').words).slots = (s.put K L).slots := by
    funext j
    show (if j < 64 then _ else _) = if j = K then L else s.slots j
    by_cases e : j = K
    · rw [ite_eq_left e, e, ite_eq_left hk, wd, hL]
    · rw [ite_eq_right e, ← h.state]
      show _ = if j < 64 then _ else _
      split
      · exact slot_congr fun i h1 h2 => by rw [wd]; exact ite_eq_right (by omega)
      · rfl
  rw [state_parts (v := m.words) fun j _ _ => by rw [wd]; exact ite_eq_right (by omega), ln, h.state]; rfl

theorem Is.p_mark {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w (give m key 0 v (by decide)) (s.put K { s.slots K with mark := x }) e l n :=
  h.slot_word hK hk (by
    rw [slots_eq h hk, ← hx]
    simp [slotOf, show 129 + 8 * K = 128 + 8 * K + 1 by omega, show 130 + 8 * K = 128 + 8 * K + 2 by omega, show 131 + 8 * K = 128 + 8 * K + 3 by omega, show 132 + 8 * K = 128 + 8 * K + 4 by omega])

theorem Is.p_start {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w (give m key 1 v (by decide)) (s.put K { s.slots K with start := x }) e l n :=
  h.slot_word hK hk (by
    rw [slots_eq h hk, ← hx]
    simp [slotOf, show 129 + 8 * K = 128 + 8 * K + 1 by omega, show 130 + 8 * K = 128 + 8 * K + 2 by omega, show 131 + 8 * K = 128 + 8 * K + 3 by omega, show 132 + 8 * K = 128 + 8 * K + 4 by omega])

theorem Is.p_length {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w (give m key 2 v (by decide)) (s.put K { s.slots K with length := x }) e l n :=
  h.slot_word hK hk (by
    rw [slots_eq h hk, ← hx]
    simp [slotOf, show 129 + 8 * K = 128 + 8 * K + 1 by omega, show 130 + 8 * K = 128 + 8 * K + 2 by omega, show 131 + 8 * K = 128 + 8 * K + 3 by omega, show 132 + 8 * K = 128 + 8 * K + 4 by omega])

theorem Is.p_due {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w (give m key 3 v (by decide)) (s.put K { s.slots K with due := x }) e l n :=
  h.slot_word hK hk (by
    rw [slots_eq h hk, ← hx]
    simp [slotOf, show 129 + 8 * K = 128 + 8 * K + 1 by omega, show 130 + 8 * K = 128 + 8 * K + 2 by omega, show 131 + 8 * K = 128 + 8 * K + 3 by omega, show 132 + 8 * K = 128 + 8 * K + 4 by omega])

theorem Is.p_reads {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w (give m key 4 v (by decide)) (s.put K { s.slots K with reads := x }) e l n :=
  h.slot_word hK hk (by
    rw [slots_eq h hk, ← hx]
    simp [slotOf, show 129 + 8 * K = 128 + 8 * K + 1 by omega, show 130 + 8 * K = 128 + 8 * K + 2 by omega, show 131 + 8 * K = 128 + 8 * K + 3 by omega, show 132 + 8 * K = 128 + 8 * K + 4 by omega])

end slots

theorem put_put (s : State) (k : Nat) (a b : Slot) : (s.put k a).put k b = s.put k b := by
  unfold State.put; congr 1; funext j; dsimp only; split <;> rfl

@[simp] theorem put_same (s : State) (k : Nat) (a : Slot) : (s.put k a).slots k = a := by
  show (if k = k then _ else _) = _; rw [ite_eq_left rfl]

/-! ### The configuration -/

/-- What the words of the configuration have to say. -/
structure Known (w : Nat → UInt64) : Prop where
  /-- The rings have room behind their start. -/
  start : (configOf w).memory.grant.rings.start ≤ 2 ^ 64 - 2 ^ 29
  /-- So have the buffers. -/
  data : (configOf w).data ≤ 2 ^ 64 - 2 ^ 29
  /-- The doorbells. -/
  stride : (configOf w).chip.stride < 16
  /-- The blocks. -/
  shift : (configOf w).chip.shift ≤ 12
  /-- The queues. -/
  depth : 1 ≤ (configOf w).depth ∧ (configOf w).depth ≤ 64
  /-- The buffers. -/
  pages : (configOf w).pages ≤ 65536

theorem known (h : OdoDrive.Nvme.Shaped w) : Known w ∧ Bounded (configOf w) (stateOf w) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, ⟨h7, h8, h9, h10, h11, h12, h13⟩⟩

section config

variable (h : Is w m s e l n)
include h

theorem Is.c_start : (m.words 8).toNat = (configOf w).memory.grant.rings.start := by rw [h.fixed 8 (by unfold Fixed; omega)]; rfl
theorem Is.c_stride : (m.words 14).toNat = (configOf w).chip.stride := by rw [h.fixed 14 (by unfold Fixed; omega)]; rfl
theorem Is.c_shift : (m.words 15).toNat = (configOf w).chip.shift := by rw [h.fixed 15 (by unfold Fixed; omega)]; rfl
theorem Is.c_depth : (m.words 16).toNat = (configOf w).depth := by rw [h.fixed 16 (by unfold Fixed; omega)]; rfl
theorem Is.c_pages : (m.words 17).toNat = (configOf w).pages := by rw [h.fixed 17 (by unfold Fixed; omega)]; rfl
theorem Is.c_patience : (m.words 18).toNat = (configOf w).patience := by rw [h.fixed 18 (by unfold Fixed; omega)]; rfl
theorem Is.c_limit : (m.words 19).toNat = (configOf w).limit := by rw [h.fixed 19 (by unfold Fixed; omega)]; rfl
theorem Is.c_data : (m.words 20).toNat = (configOf w).data := by rw [h.fixed 20 (by unfold Fixed; omega)]; rfl

theorem Is.after (k : Known w) {i : UInt64} {I : Nat} (hi : i.toNat = I) (hI : I < (configOf w).depth) :
    (after m i).toNat = (configOf w).after I ∧ (configOf w).after I < (configOf w).depth := by
  have := k.depth
  have e : (i + 1).toNat = I + 1 := by rw [UInt64.toNat_add, hi]; simp only [UInt64.reduceToNat]; omega
  unfold Nvme.after OdoDrive.Nvme.Config.after
  to_nat [e, h.c_depth]
  exact ⟨pick_toNat rfl e, by split <;> omega⟩

theorem Is.bell (k : Known w) {x : UInt64} {X : Nat} (hx : x.toNat = X) (bX : X < 4) :
    (bell m x).toNat = 0x1000 + X * (4 * 2 ^ (configOf w).chip.stride) ∧ 0x1000 + X * (4 * 2 ^ (configOf w).chip.stride) < 2 ^ 32 := by
  have := k.stride
  have p : 2 ^ (configOf w).chip.stride ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) (by omega)
  have e : ((4 : UInt64) <<< m.words 14).toNat = 4 * 2 ^ (configOf w).chip.stride := by
    rw [UInt64.toNat_shiftLeft, h.c_stride, Nat.mod_eq_of_lt (show (configOf w).chip.stride < 64 by omega), Nat.shiftLeft_eq]
    simp only [UInt64.reduceToNat]; omega
  have b : X * (4 * 2 ^ (configOf w).chip.stride) ≤ 3 * (4 * 2 ^ 15) := Nat.mul_le_mul (by omega) (by omega)
  unfold Nvme.bell
  rw [UInt64.toNat_add, UInt64.toNat_mul, hx, Mem.get_eq]
  simp only [UInt64.reduceToNat, e]
  omega

end config

/-! ### Actions -/

section actions

variable (h : Is w m s e l n)
include h

/-- An action has been written, and nothing else has changed. -/
theorem Is.acts {m' : M} {e' : Nat} {l' : List Action} (d : Draft m' e' l')
    (o : ∀ j, j < 96 ∨ 128 ≤ j → m'.words j = m.words j) (r : m'.rounds = m.rounds) : Is w m' s e' l' n where
  fixed j hj := (o j (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
  answer := (o 56 (by decide)).trans h.answer
  state := (state_congr fun j hj => o j (by unfold Own at hj; omega)).trans h.state
  bounded := h.bounded
  draft := d
  news := by rw [o 57 (by decide), o 58 (by decide), o 59 (by decide)]; exact h.news
  rounds := r ▸ h.rounds

variable {p : UInt64} (he : p.toNat = e)
include he

section three

variable (h16 : e + 3 ≤ 128)
include h16

theorem Is.put {a b c : UInt64} (x : Action) {hp : p.toNat + 3 ≤ 640} (hx : Fits x)
    (hc : encode x = [a.toNat, b.toNat, c.toNat]) : Is w (put m p a b c hp) s (e + 3) (l ++ [x]) n := by
  subst he
  have := h.draft.place
  exact h.acts (h.draft.put x h16 hx hc) (fun j hj => put_apart (by omega)) rfl

theorem Is.write {r v : UInt64} {hp : p.toNat + 3 ≤ 640} {R V : Nat} (hr : r.toNat = R) (hv : v.toNat = V)
    (bR : R < 2 ^ 32) (bV : V < 2 ^ 32) : Is w (write m p r v hp) s (e + 3) (l ++ [.write R V]) n := by
  subst hr hv
  exact h.put he h16 _ ⟨bR, bV⟩ (by rw [word_toNat (by decide) bR]; rfl)

theorem Is.read {hp : p.toNat + 3 ≤ 640} : Is w (read m p hp) s (e + 3) (l ++ [.read OdoDrive.Nvme.status]) n :=
  h.put he h16 _ (show OdoDrive.Nvme.status < _ by decide) rfl

theorem Is.load {a c f : UInt64} {hp : p.toNat + 3 ≤ 640} {A C F : Nat} (ha : a.toNat = A) (hc : c.toNat = C) (hf : f.toNat = F)
    (bC : C ≤ 16) (bF : F < C) : Is w (load m p a c f hp) s (e + 3) (l ++ [.load A C F]) n := by
  subst ha hc hf
  refine h.put he h16 _ ⟨a.toNat_lt, bC, bF⟩ ?_
  simp only [encode, OdoDrive.Actions.first, List.cons.injEq, and_true, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
  omega

theorem Is.clean {a b : UInt64} {hp : p.toNat + 3 ≤ 640} {t : Span} (ha : a.toNat = t.start) (hb : b.toNat = t.length) :
    Is w (care m p 6 a b hp) s (e + 3) (l ++ [.clean t]) n :=
  h.put he h16 _ ⟨ha ▸ a.toNat_lt, hb ▸ b.toNat_lt⟩ (by rw [ha, hb]; rfl)

theorem Is.refresh {a b : UInt64} {hp : p.toNat + 3 ≤ 640} {t : Span} (ha : a.toNat = t.start) (hb : b.toNat = t.length) :
    Is w (care m p 7 a b hp) s (e + 3) (l ++ [.refresh t]) n :=
  h.put he h16 _ ⟨ha ▸ a.toNat_lt, hb ▸ b.toNat_lt⟩ (by rw [ha, hb]; rfl)

end three

theorem Is.store (h16 : e + 19 ≤ 128) {at_ a b c d e' f g i a' b' c' d' e'' f' g' i' : UInt64} {hp : p.toNat + 19 ≤ 640} {T : Nat} {ws : List Nat}
    (ht : at_.toNat = T) (hw : [a.toNat, b.toNat, c.toNat, d.toNat, e'.toNat, f.toNat, g.toNat, i.toNat, a'.toNat, b'.toNat, c'.toNat, d'.toNat,
      e''.toNat, f'.toNat, g'.toNat, i'.toNat] = ws) (fit : ∀ x ∈ ws, x < 2 ^ 32) :
    Is w (store m p at_ a b c d e' f g i a' b' c' d' e'' f' g' i' hp) s (e + 19) (l ++ [.store T ws 0]) n := by
  subst he ht
  have := h.draft.place
  have len : ws.length = 16 := by rw [← hw]; rfl
  exact h.acts (h.draft.more _ ⟨at_.toNat_lt, by omega, by omega, fit⟩ ⟨by omega, h16⟩ (fun j _ h2 => store_apart (.inl h2)) (store_between hw))
    (fun j hj => store_apart (by omega)) rfl

/-- The list is over. -/
theorem Is.finish {a : Answer} (ha : (s, l, tiding (configOf w) s q n) = a) : Ends w q (finish m p) a := by
  subst ha he
  have w1 : (Nvme.finish m p).words 1 = p := by simp
  refine ⟨⟨n, rfl, ?_⟩, by simp⟩
  have o : ∀ j, 2 ≤ j → (Nvme.finish m p).words j = m.words j := fun j hj => by
    rw [finish_words, ite_eq_right (by omega), ite_eq_right (by omega)]
  exact {
    fixed := fun j hj => (o j (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
    answer := (o 56 (by decide)).trans h.answer
    state := (state_congr fun j hj => o j (by unfold Own at hj; omega)).trans h.state
    bounded := h.bounded
    draft := by rw [w1]; exact h.draft.same fun j h1 _ => o j (by omega)
    news := by rw [o 57 (by decide), o 58 (by decide), o 59 (by decide)]; exact h.news
    rounds := h.rounds }

end actions

theorem Is.quiet (h : Is w m s 96 l n) {a : Answer} (ha : (s, l, tiding (configOf w) s q n) = a) :
    Ends w q (quiet m) a := h.finish rfl ha

theorem Is.ask (h : Is w m s 96 [] n) {a : Answer} (ha : (s, [.read OdoDrive.Nvme.status], tiding (configOf w) s q n) = a) : Ends w q (ask m) a :=
  (h.read rfl (by decide)).finish rfl ha

/-! ### News -/

theorem Is.tell (h : Is w m s e l n) {k a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) :
    Is w (tell m k a b) s e l (k.toNat, A, B) :=
  have o : ∀ j, j < 57 ∨ 60 ≤ j → (Nvme.tell m k a b).words j = m.words j := fun _ hj => put_apart hj
  have v := put_words m 57 k a b (by decide)
  have pl := h.draft.place
  { fixed := fun j hj => (o j (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
    answer := (o 56 (by decide)).trans h.answer
    state := (state_congr fun j hj => o j (by unfold Own at hj; omega)).trans h.state
    bounded := h.bounded
    draft := h.draft.same fun j h1 _ => o j (by omega)
    news := by unfold Nvme.tell; rw [v, v, v, ← ha, ← hb]; rfl
    rounds := h.rounds }

end OdoDrive.Core.Nvme
