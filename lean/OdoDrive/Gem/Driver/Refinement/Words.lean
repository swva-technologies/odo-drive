-- SPDX-License-Identifier: MIT
import OdoDrive.Ethernet.Frame.Refinement
import OdoDrive.Gem.Driver.Impl
import OdoDrive.Gem.Driver.Spec
import OdoDrive.Actions.Refinement

/-!
# The GEM driver's core: words

What the parts do from which every step of the core is made. `Is` says all that is known of the memory in the middle
of a call: the driver's state, the actions so far and the news so far. Each small function of the core has a
theorem that takes one `Is` to the next.
-/

namespace OdoDrive.Core.Gem

open OdoDrive.Core.Actions (between_cons between_self between_append between_congr Listed)
open OdoDrive.Actions (between encode Fits)
open OdoDrive.Gem (Config State Slot Answer Job configOf stateOf slotOf newsOf closed tickets most)

/-! ## Numbers -/

/-- A number that is written out is what it says. -/
theorem lit (v : UInt64) : v.toNat = v.toNat := rfl

theorem pick_toNat {p : Prop} [Decidable p] {a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) :
    (if p then a else b).toNat = if p then A else B := by split <;> assumption

@[simp] theorem later_toNat (t w : UInt64) : (later t w).toNat = OdoDrive.Gem.later t.toNat w.toNat := by
  have := t.toNat_lt
  have := w.toNat_lt
  unfold later OdoDrive.Gem.later OdoDrive.Gem.never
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

@[simp] theorem low_toNat (a : UInt64) : (low a).toNat = OdoDrive.Gem.low a.toNat := by
  unfold low OdoDrive.Gem.low; rw [UInt64.toNat_mod]; rfl

@[simp] theorem high_toNat (a : UInt64) : (high a).toNat = OdoDrive.Gem.high a.toNat := by
  unfold high OdoDrive.Gem.high; rw [UInt64.toNat_div]; rfl

theorem low_lt (a : Nat) : OdoDrive.Gem.low a < 2 ^ 32 := by unfold OdoDrive.Gem.low; omega

theorem high_lt {a : Nat} (h : a < 2 ^ 64) : OdoDrive.Gem.high a < 2 ^ 32 := by unfold OdoDrive.Gem.high; omega

theorem round_toNat {n size : UInt64} {N S : Nat} (hn : n.toNat = N) (hs : size.toNat = S) :
    (round n size).toNat = OdoDrive.Gem.round N S := by
  subst hn hs
  unfold round OdoDrive.Gem.round
  split
  · next h => rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mp h)]
  · next h =>
    have h : ¬ n.toNat < size.toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x)
    rw [ite_eq_right h, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]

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

theorem put_words (m : M) (p w a b : UInt64) (h : p.toNat + 3 ≤ 3232) (j : Nat) :
    (put m p w a b h).words j = if j = p.toNat + 2 then b else if j = p.toNat + 1 then a
      else if j = p.toNat then w else m.words j := by
  have h1 : (p + 1).toNat = p.toNat + 1 := toNat_add_of_le (z := 3232) (by simp; omega)
  have h2 : (p + 2).toNat = p.toNat + 2 := toNat_add_of_le (z := 3232) (by simp; omega)
  simp only [put, Mem.words_set, h1, h2]

theorem put_apart {m : M} {p w a b : UInt64} {h : p.toNat + 3 ≤ 3232} {j : Nat} (hj : j < p.toNat ∨ p.toNat + 3 ≤ j) :
    (put m p w a b h).words j = m.words j := by
  rw [put_words, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The first word of a descriptor that is stored. -/
theorem store_words (m : M) (p at_ a b d last : UInt64) (h : p.toNat + 7 ≤ 3232) (j : Nat) :
    (store m p at_ a b d last h).words j = if j = p.toNat + 6 then 0 else if j = p.toNat + 5 then d
      else if j = p.toNat + 4 then b else if j = p.toNat + 3 then a
      else (put m p ((if m.words 13 = 1 then 0x400000003 else 0x200000003) + 256 * last) at_ 0 (by omega)).words j := by
  have h3 : (p + 3).toNat = p.toNat + 3 := toNat_add_of_le (z := 3232) (by simp; omega)
  have h4 : (p + 4).toNat = p.toNat + 4 := toNat_add_of_le (z := 3232) (by simp; omega)
  have h5 : (p + 5).toNat = p.toNat + 5 := toNat_add_of_le (z := 3232) (by simp; omega)
  have h6 : (p + 6).toNat = p.toNat + 6 := toNat_add_of_le (z := 3232) (by simp; omega)
  simp only [store, Mem.words_set, h3, h4, h5, h6]; rfl

theorem store_apart {m : M} {p at_ a b d last : UInt64} {h : p.toNat + 7 ≤ 3232} {j : Nat} (hj : j < p.toNat ∨ p.toNat + 7 ≤ j) :
    (store m p at_ a b d last h).words j = m.words j := by
  rw [store_words, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    put_apart (by omega)]

@[simp] theorem finish_words (m : M) (e : UInt64) (j : Nat) :
    (finish m e).words j = if j = 1 then e else if j = 0 then 96 else m.words j := by
  simp only [finish, Mem.words_set]; rfl

/-- From word 96 up to this place, the words are those of these actions. -/
structure Draft (m : M) (e : Nat) (l : List Action) : Prop where
  /-- The place. -/
  place : 96 ≤ e ∧ e ≤ 160
  /-- The words. -/
  holds : between m.words 96 e = l.flatMap encode
  /-- The Rust part can carry them out. -/
  fits : ∀ a ∈ l, Fits a

theorem draft_nil (m : M) : Draft m 96 [] := ⟨by decide, between_self _ _, by simp⟩

theorem Draft.same {m m' : M} {e : Nat} {l : List Action} (h : Draft m e l)
    (s : ∀ j, 96 ≤ j → j < e → m'.words j = m.words j) : Draft m' e l :=
  ⟨h.place, by rw [← h.holds]; exact between_congr s, h.fits⟩

theorem Draft.more {m m' : M} {e e' : Nat} {l : List Action} (h : Draft m e l) (x : Action) (hx : Fits x)
    (he : e ≤ e' ∧ e' ≤ 160) (s : ∀ j, 96 ≤ j → j < e → m'.words j = m.words j)
    (w : between m'.words e e' = encode x) : Draft m' e' (l ++ [x]) := by
  refine ⟨⟨by have := h.place; omega, he.2⟩, ?_, ?_⟩
  · rw [between_append _ (k := e) h.place.1 he.1, List.flatMap_append, ← h.holds, between_congr s, w]
    simp
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact h.fits y hy
    · rw [List.mem_singleton.mp hy]; exact hx

theorem Draft.put {m : M} {p w a b : UInt64} {l : List Action} (h : Draft m p.toNat l) (x : Action)
    {hp : p.toNat + 3 ≤ 3232} (h16 : p.toNat + 3 ≤ 160) (hx : Fits x) (e : encode x = [w.toNat, a.toNat, b.toNat]) :
    Draft (put m p w a b hp) (p.toNat + 3) (l ++ [x]) := by
  have w' := put_words m p w a b hp
  refine h.more x hx ⟨by omega, h16⟩ (fun j _ h2 => put_apart (.inl h2)) ?_
  rw [between_cons (i := p.toNat) (by omega), between_cons (i := p.toNat + 1) (by omega),
    between_cons (i := p.toNat + 1 + 1) (by omega), between_self, w', w', w', ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), e]

theorem Draft.store {m : M} {p at_ a b d last : UInt64} {l : List Action} (h : Draft m p.toNat l)
    {hp : p.toNat + 7 ≤ 3232} (h16 : p.toNat + 7 ≤ 160) (fit : (a.toNat < 2 ^ 32 ∧ b.toNat < 2 ^ 32 ∧ d.toNat < 2 ^ 32) ∧ last.toNat < 2) :
    Draft (store m p at_ a b d last hp) (p.toNat + if m.words 13 = 1 then 7 else 5)
      (l ++ [.store at_.toNat (if m.words 13 = 1 then [a.toNat, b.toNat, d.toNat, 0] else [a.toNat, b.toNat]) last.toNat]) := by
  have w := store_words m p at_ a b d last hp
  have v := put_words m p ((if m.words 13 = 1 then 0x400000003 else 0x200000003) + 256 * last) at_ 0 (by omega)
  have small : ∀ x : UInt64, x.toNat = 0x400000003 ∨ x.toNat = 0x200000003 → (x + 256 * last).toNat = x.toNat + 256 * last.toNat := by
    intro x hx; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  refine h.more _ ⟨at_.toNat_lt, by split <;> simp, by split <;> simp <;> omega, by split <;> simp <;> omega⟩ ⟨by omega, by split <;> omega⟩
    (fun j _ h2 => store_apart (.inl h2)) ?_
  by_cases wide : m.words 13 = 1
  · simp only [wide, ite_true] at *
    simp only [Nat.add_assoc, Nat.reduceAdd, between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat) (e := p.toNat + 7) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 1) (e := p.toNat + 7) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 2) (e := p.toNat + 7) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 3) (e := p.toNat + 7) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 4) (e := p.toNat + 7) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 5) (e := p.toNat + 7) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 6) (e := p.toNat + 7) (by omega), between_self]
    simp [w, v, encode, OdoDrive.Actions.first, small 0x400000003 (.inl rfl)]; omega
  · simp only [wide, ite_false] at *
    simp only [Nat.add_assoc, Nat.reduceAdd, between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat) (e := p.toNat + 5) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 1) (e := p.toNat + 5) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 2) (e := p.toNat + 5) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 3) (e := p.toNat + 5) (by omega),
      between_cons (w := (Gem.store m p at_ a b d last hp).words) (i := p.toNat + 4) (e := p.toNat + 5) (by omega), between_self]
    simp [w, v, encode, OdoDrive.Actions.first, small 0x200000003 (.inr rfl)]; omega

/-! ## The state -/

/-- The words that no step changes: the configuration, the call and the fixes. -/
def Fixed (j : Nat) : Prop := 8 ≤ j ∧ j < 30 ∨ 64 ≤ j ∧ j < 96

/-- What holds of the state's numbers in words that are a driver's. -/
structure Bounded (c : Config) (s : State) : Prop where
  /-- The place in the talk. -/
  talk : s.talk < 32
  /-- The tickets. -/
  serial : s.serial ≤ most
  /-- The places in the rings. -/
  receive : s.receive < c.receives ∧ s.receiving ≤ c.receives
  /-- And for sending. -/
  send : s.send < c.sends ∧ s.sending ≤ c.sends

/-- The news that three numbers mean. -/
def tiding (c : Config) (s : State) (q : Job) (n : Nat × Nat × Nat) : List (News Job) :=
  match n.1 with
  | 0 => []
  | 1 => [.accepted n.2.1 q]
  | 2 => [.refused q]
  | 3 => (tickets c s n.2.1 n.2.2).map fun k => .finished k none
  | 4 => (tickets c s n.2.1 n.2.2).map .returned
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
  /-- No loop ran. -/
  rounds : m.rounds = 0

/-- How a call ends: with this answer. -/
structure Ends (w : Nat → UInt64) (q : Job) (m : M) (a : Answer) : Prop where
  /-- The answer. -/
  is_ : ∃ n, tiding (configOf w) a.1 q n = a.2.2 ∧ Is w m a.1 (m.words 1).toNat a.2.1 n
  /-- Where the list begins. -/
  first : m.words 0 = 96

theorem slot_congr {v v' : Nat → UInt64} {key : Nat} (h : ∀ j, 160 + 4 * key ≤ j → j < 164 + 4 * key → v' j = v j) :
    slotOf v' key = slotOf v key := by
  unfold slotOf
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]

/-- The words of the state. -/
def Own (j : Nat) : Prop := 30 ≤ j ∧ j < 47 ∨ 160 ≤ j

theorem slots_congr {v v' : Nat → UInt64} (h : ∀ j, 160 ≤ j → j < 2208 → v' j = v j) : (stateOf v').slots = (stateOf v).slots := by
  funext key
  show (if key < 512 then _ else _) = if key < 512 then _ else _
  split
  · exact slot_congr fun j h1 h2 => h j (by omega) (by omega)
  · rfl

theorem marks_congr {v v' : Nat → UInt64} (h : ∀ j, 2208 ≤ j → v' j = v j) : (stateOf v').marks = (stateOf v).marks := by
  funext k
  show (if k < 1024 then _ else _) = if k < 1024 then _ else _
  rw [h _ (by omega)]

/-- The state, by its parts. -/
theorem state_parts {v v' : Nat → UInt64} (h : ∀ j, 30 ≤ j → j < 47 → v' j = v j) :
    stateOf v' = { stateOf v with slots := (stateOf v').slots, marks := (stateOf v').marks } := by
  unfold stateOf
  simp only [h _ (show 30 ≤ 30 by decide) (by decide), h _ (show 30 ≤ 31 by decide) (by decide), h _ (show 30 ≤ 32 by decide) (by decide),
    h _ (show 30 ≤ 33 by decide) (by decide), h _ (show 30 ≤ 34 by decide) (by decide), h _ (show 30 ≤ 35 by decide) (by decide),
    h _ (show 30 ≤ 36 by decide) (by decide), h _ (show 30 ≤ 37 by decide) (by decide), h _ (show 30 ≤ 38 by decide) (by decide),
    h _ (show 30 ≤ 39 by decide) (by decide), h _ (show 30 ≤ 40 by decide) (by decide), h _ (show 30 ≤ 41 by decide) (by decide),
    h _ (show 30 ≤ 42 by decide) (by decide), h _ (show 30 ≤ 43 by decide) (by decide), h _ (show 30 ≤ 44 by decide) (by decide),
    h _ (show 30 ≤ 45 by decide) (by decide), h _ (show 30 ≤ 46 by decide) (by decide)]

theorem state_congr {v v' : Nat → UInt64} (h : ∀ j, Own j → v' j = v j) : stateOf v' = stateOf v := by
  rw [state_parts fun j h1 h2 => h j (.inl ⟨h1, h2⟩), slots_congr fun j h1 _ => h j (.inr h1), marks_congr fun j h1 => h j (.inr (by omega))]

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
  rounds := r.trans h.rounds

/-! ### One word of the state -/

/-- One word of the state that is no request's and no mark. -/
theorem Is.word (h : Is w m s e l n) {i v : UInt64} {hi : i.toNat < (3232 : UInt64).toNat} {s' : State}
    (hk : 30 ≤ i.toNat ∧ i.toNat < 47) (b : Bounded (configOf w) s')
    (st : { stateOf (m.set i v hi).words with slots := (stateOf m.words).slots, marks := (stateOf m.words).marks } = s') :
    Is w (m.set i v hi) s' e l n :=
  h.move (by
      rw [← st, ← slots_congr (v := m.words) (v' := (m.set i v hi).words) fun j _ _ => by rw [Mem.words_set, ite_eq_right (by omega)],
        ← marks_congr (v := m.words) (v' := (m.set i v hi).words) fun j _ => by rw [Mem.words_set, ite_eq_right (by omega)]]) b
    (fun j hj => by rw [Mem.words_set, ite_eq_right (by unfold Own at hj; omega)]) rfl

section fields

variable (h : Is w m s e l n) {v : UInt64} {x : Nat} (hx : v.toNat = x)
include h hx

theorem Is.phase : Is w (phase m v) { s with phase := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.far : Is w (far m v) { s with step := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.clock : Is w (m.set 32 v (by decide)) { s with now := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.rest : Is w (rest m v) { s with rest := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.look : Is w (look m v) { s with look := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.asks : Is w (asks m v) { s with asked := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.talk (hk : x < 32) : Is w (talk m v) { s with talk := x } e l n :=
  h.word (by decide) ⟨hk, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.value : Is w (m.set 37 v (by decide)) { s with value := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.link : Is w (m.set 38 v (by decide)) { s with link := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.offer : Is w (m.set 39 v (by decide)) { s with offer := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.mode : Is w (mode m v) { s with mode := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.serial (hk : x ≤ most) : Is w (m.set 41 v (by decide)) { s with serial := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, hk, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.since : Is w (m.set 42 v (by decide)) { s with since := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.receive (hk : x < (configOf w).receives) : Is w (m.set 43 v (by decide)) { s with receive := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, ⟨hk, h.bounded.3.2⟩, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.receiving (hk : x ≤ (configOf w).receives) : Is w (m.set 44 v (by decide)) { s with receiving := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, ⟨h.bounded.3.1, hk⟩, h.bounded.4⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.send (hk : x < (configOf w).sends) : Is w (m.set 45 v (by decide)) { s with send := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, ⟨hk, h.bounded.4.2⟩⟩ (by rw [← h.state, ← hx]; rfl)

theorem Is.sending (hk : x ≤ (configOf w).sends) : Is w (m.set 46 v (by decide)) { s with sending := x } e l n :=
  h.word (by decide) ⟨h.bounded.1, h.bounded.2, h.bounded.3, ⟨h.bounded.4.1, hk⟩⟩ (by rw [← h.state, ← hx]; rfl)

end fields

/-! ### Reading the state -/

section reading

variable (h : Is w m s e l n)
include h

theorem Is.g_phase : (m.words 30).toNat = s.phase := by rw [← h.state]; rfl
theorem Is.g_step : (m.words 31).toNat = s.step := by rw [← h.state]; rfl
theorem Is.g_now : (m.words 32).toNat = s.now := by rw [← h.state]; rfl
theorem Is.g_rest : (m.words 33).toNat = s.rest := by rw [← h.state]; rfl
theorem Is.g_look : (m.words 34).toNat = s.look := by rw [← h.state]; rfl
theorem Is.g_asked : (m.words 35).toNat = s.asked := by rw [← h.state]; rfl
theorem Is.g_talk : (m.words 36).toNat = s.talk := by rw [← h.state]; rfl
theorem Is.g_value : (m.words 37).toNat = s.value := by rw [← h.state]; rfl
theorem Is.g_link : (m.words 38).toNat = s.link := by rw [← h.state]; rfl
theorem Is.g_offer : (m.words 39).toNat = s.offer := by rw [← h.state]; rfl
theorem Is.g_mode : (m.words 40).toNat = s.mode := by rw [← h.state]; rfl
theorem Is.g_serial : (m.words 41).toNat = s.serial := by rw [← h.state]; rfl
theorem Is.g_since : (m.words 42).toNat = s.since := by rw [← h.state]; rfl
theorem Is.g_receive : (m.words 43).toNat = s.receive := by rw [← h.state]; rfl
theorem Is.g_receiving : (m.words 44).toNat = s.receiving := by rw [← h.state]; rfl
theorem Is.g_send : (m.words 45).toNat = s.send := by rw [← h.state]; rfl
theorem Is.g_sending : (m.words 46).toNat = s.sending := by rw [← h.state]; rfl

end reading

/-! ### Requests -/

theorem slot_toNat {key : UInt64} (h : key.toNat < 512) : (slot key).toNat = 160 + 4 * key.toNat := by
  unfold slot
  rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr h), UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]; omega

theorem slots_eq (h : Is w m s e l n) {key : Nat} (hk : key < 512) : s.slots key = slotOf m.words key := by
  rw [← h.state]; show (if key < 512 then _ else _) = _; rw [ite_eq_left hk]

theorem of_toNat {key k : UInt64} {hk' : k.toNat < 4} (hk : key.toNat < 512) :
    of m key k hk' = m.words (160 + 4 * key.toNat + k.toNat) := by
  unfold of; rw [Mem.get_eq, slot_word _ hk', slot_toNat hk]

section slots

variable (h : Is w m s e l n) {key : UInt64} {K : Nat} (hK : key.toNat = K) (hk : K < 512)
include h hK hk

theorem Is.s_ticket : (of m key 0 (by decide)).toNat = (s.slots K).ticket := by
  subst hK; rw [of_toNat hk, slots_eq h hk]; rfl
theorem Is.s_share : (of m key 1 (by decide)).toNat % 1024 = (s.slots K).share := by
  subst hK; rw [of_toNat hk, slots_eq h hk]; simp only [slotOf, UInt64.reduceToNat]; congr 3; omega
theorem Is.s_length : (of m key 2 (by decide)).toNat = (s.slots K).length := by
  subst hK; rw [of_toNat hk, slots_eq h hk]; simp only [slotOf, UInt64.reduceToNat]; congr 2; omega
theorem Is.s_due : (of m key 3 (by decide)).toNat = (s.slots K).due := by
  subst hK; rw [of_toNat hk, slots_eq h hk]; simp only [slotOf, UInt64.reduceToNat]; congr 2; omega

theorem Is.slot_word {k v : UInt64} {hk' : k.toNat < 4} {L : Slot}
    (hL : slotOf (fun j => if j = 160 + 4 * K + k.toNat then v else m.words j) K = L) :
    Is w (give m key k v hk') (s.put K L) e l n := by
  have k' : key.toNat < 512 := hK ▸ hk
  have wd : (give m key k v hk').words = fun j => if j = 160 + 4 * K + k.toNat then v else m.words j := by
    funext j; unfold give; rw [Mem.words_set, Gem.slot_word _ hk', slot_toNat k', hK]
  refine h.move ?_ ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩
    (fun j hj => by rw [wd]; exact ite_eq_right (by unfold Own at hj; omega)) rfl
  have ln : (stateOf (give m key k v hk').words).slots = (s.put K L).slots := by
    funext j
    show (if j < 512 then _ else _) = if j = K then L else s.slots j
    by_cases e : j = K
    · rw [ite_eq_left e, e, ite_eq_left hk, wd, hL]
    · rw [ite_eq_right e, ← h.state]
      show _ = if j < 512 then _ else _
      split
      · exact slot_congr fun i h1 h2 => by rw [wd]; exact ite_eq_right (by omega)
      · rfl
  rw [state_parts (v := m.words) fun j _ _ => by rw [wd]; exact ite_eq_right (by omega), ln,
    marks_congr (v := m.words) fun j _ => by rw [wd]; exact ite_eq_right (by omega), h.state]; rfl

theorem Is.p_ticket {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w (give m key 0 v (by decide)) (s.put K { s.slots K with ticket := x }) e l n :=
  h.slot_word hK hk (by rw [slots_eq h hk, ← hx]; simp [slotOf])

theorem Is.p_share {v : UInt64} {x : Nat} (hx : v.toNat = x) (h2 : x < 1024) :
    Is w (give m key 1 v (by decide)) (s.put K { s.slots K with share := x }) e l n :=
  h.slot_word hK hk (by
    rw [slots_eq h hk, ← Nat.mod_eq_of_lt h2, ← hx]
    simp [slotOf, show 161 + 4 * K = 160 + 4 * K + 1 by omega, show 162 + 4 * K = 160 + 4 * K + 2 by omega, show 163 + 4 * K = 160 + 4 * K + 3 by omega])

theorem Is.p_length {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w (give m key 2 v (by decide)) (s.put K { s.slots K with length := x }) e l n :=
  h.slot_word hK hk (by
    rw [slots_eq h hk, ← hx]
    simp [slotOf, show 161 + 4 * K = 160 + 4 * K + 1 by omega, show 162 + 4 * K = 160 + 4 * K + 2 by omega, show 163 + 4 * K = 160 + 4 * K + 3 by omega])

theorem Is.p_due {v : UInt64} {x : Nat} (hx : v.toNat = x) :
    Is w (give m key 3 v (by decide)) (s.put K { s.slots K with due := x }) e l n :=
  h.slot_word hK hk (by
    rw [slots_eq h hk, ← hx]
    simp [slotOf, show 161 + 4 * K = 160 + 4 * K + 1 by omega, show 162 + 4 * K = 160 + 4 * K + 2 by omega, show 163 + 4 * K = 160 + 4 * K + 3 by omega])

end slots

theorem put_put (s : State) (k : Nat) (a b : Slot) : (s.put k a).put k b = s.put k b := by
  unfold State.put; congr 1; funext j; dsimp only; split <;> rfl

@[simp] theorem put_same (s : State) (k : Nat) (a : Slot) : (s.put k a).slots k = a := by
  show (if k = k then _ else _) = _; rw [ite_eq_left rfl]

/-! ### Marks -/

theorem markAt_toNat {k : UInt64} (h : k.toNat < 1024) : (markAt k).toNat = 2208 + k.toNat := by
  unfold markAt
  rw [ite_eq_left (UInt64.lt_iff_toNat_lt.mpr h), UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega

theorem Is.mark (h : Is w m s e l n) {k v : UInt64} {K V : Nat} (hK : k.toNat = K) (hk : K < 1024) (hv : v.toNat = V) :
    Is w (mark m k v) (s.mark K V) e l n := by
  subst hK hv
  have wd : (Gem.mark m k v).words = fun j => if j = 2208 + k.toNat then v else m.words j := by
    funext j; unfold Gem.mark; rw [Mem.words_set, markAt_toNat hk]
  refine h.move ?_ ⟨h.bounded.1, h.bounded.2, h.bounded.3, h.bounded.4⟩
    (fun j hj => by rw [wd]; exact ite_eq_right (by unfold Own at hj; omega)) rfl
  have mk : (stateOf (Gem.mark m k v).words).marks = (s.mark k.toNat v.toNat).marks := by
    funext j
    show (if j < 1024 then _ else _) = if j = k.toNat then v.toNat else s.marks j
    rw [wd]
    by_cases e : j = k.toNat
    · rw [ite_eq_left e, e, ite_eq_left hk]; simp
    · rw [ite_eq_right e, ← h.state]
      show _ = if j < 1024 then _ else _
      split
      · simp only [ite_eq_right (show ¬ 2208 + j = 2208 + k.toNat by omega)]
      · rfl
  rw [state_parts (v := m.words) fun j _ _ => by rw [wd]; exact ite_eq_right (by omega), mk,
    slots_congr (v := m.words) fun j _ _ => by rw [wd]; exact ite_eq_right (by omega), h.state]; rfl

theorem Is.lent (h : Is w m s e l n) {k : UInt64} {K : Nat} (hK : k.toNat = K) (hk : K < 1024) :
    lent m k = true ↔ s.Lent K := by
  subst hK
  unfold Gem.lent State.Lent
  rw [decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  simp only [Mem.get_eq, UInt64.reduceToNat, markAt_toNat hk, h.g_since]
  rw [show (m.words (2208 + k.toNat)).toNat = s.marks k.toNat by rw [← h.state]; exact (ite_eq_left hk).symm]

/-! ### The configuration -/

/-- The unit is one of three. -/
theorem _root_.OdoDrive.Gem.unitOf_some (sharing : Sharing) :
    OdoDrive.Gem.unitOf sharing = 64 ∨ OdoDrive.Gem.unitOf sharing = 128 ∨ OdoDrive.Gem.unitOf sharing = 256 := by
  unfold OdoDrive.Gem.unitOf
  repeat' split
  all_goals simp

/-- What the words of the configuration have to say. -/
structure Known (w : Nat → UInt64) : Prop where
  /-- The rings have room behind their start. -/
  start : (configOf w).memory.grant.rings.start ≤ 2 ^ 64 - 2 ^ 18
  /-- So have the buffers. -/
  data : (configOf w).data ≤ 2 ^ 64 - 2 ^ 25 ∧ (configOf w).data % 64 = 0
  /-- Queues. -/
  queues : (configOf w).queues ≤ 8
  /-- The width of the way to memory. -/
  bus : (configOf w).bus ≤ 2
  /-- The pins. -/
  pins : (configOf w).pins < 2 ^ 32
  /-- The link chip. -/
  chip : (configOf w).chip < 32
  /-- Its clock. -/
  divider : (configOf w).divider < 8
  /-- The fixes. -/
  fixes : (w 22).toNat ≤ 4
  /-- The rings. -/
  counts : (configOf w).receives ≤ 256 ∧ (configOf w).sends ≤ 256
  /-- The buffers. -/
  buffer : 64 ≤ (configOf w).buffer ∧ (configOf w).buffer ≤ 16320 ∧ (configOf w).buffer % 64 = 0
  /-- The shares. -/
  shares : (configOf w).shares ≤ 1024

theorem known (h : OdoDrive.Gem.Shaped w) : Known w ∧ Bounded (configOf w) (stateOf w) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h15, h16, h17, h18, h19, h20⟩ := h
  exact ⟨⟨h1, ⟨h2, h14⟩, h3, h4, h5, h6, h7, h8, ⟨h9, h10⟩, ⟨h11.1, h11.2, h13⟩, h12⟩, ⟨h15, h16, ⟨h17, h18⟩, ⟨h19, h20⟩⟩⟩

section config

variable (h : Is w m s e l n)
include h

theorem Is.c_wide : (m.words 13).toNat = 1 ↔ (configOf w).wide = true := by
  rw [h.fixed 13 (by unfold Fixed; omega)]; simp only [configOf, decide_eq_true_eq, eq_iff]; rfl
theorem Is.c_clears : (m.words 16).toNat = 1 ↔ (configOf w).clears = true := by
  rw [h.fixed 16 (by unfold Fixed; omega)]; simp only [configOf, decide_eq_true_eq, eq_iff]; rfl
theorem Is.c_hasPins : (m.words 18).toNat = 1 ↔ (configOf w).hasPins = true := by
  rw [h.fixed 18 (by unfold Fixed; omega)]; simp only [configOf, decide_eq_true_eq, eq_iff]; rfl
theorem Is.c_start : (m.words 8).toNat = (configOf w).memory.grant.rings.start := by rw [h.fixed 8 (by unfold Fixed; omega)]; rfl
theorem Is.c_queues : (m.words 14).toNat = (configOf w).queues := by rw [h.fixed 14 (by unfold Fixed; omega)]; rfl
theorem Is.c_bus : (m.words 17).toNat = (configOf w).bus := by rw [h.fixed 17 (by unfold Fixed; omega)]; rfl
theorem Is.c_pins : (m.words 19).toNat = (configOf w).pins := by rw [h.fixed 19 (by unfold Fixed; omega)]; rfl
theorem Is.c_chip : (m.words 20).toNat = (configOf w).chip := by rw [h.fixed 20 (by unfold Fixed; omega)]; rfl
theorem Is.c_divider : (m.words 21).toNat = (configOf w).divider := by rw [h.fixed 21 (by unfold Fixed; omega)]; rfl
theorem Is.c_receives : (m.words 23).toNat = (configOf w).receives := by rw [h.fixed 23 (by unfold Fixed; omega)]; rfl
theorem Is.c_sends : (m.words 24).toNat = (configOf w).sends := by rw [h.fixed 24 (by unfold Fixed; omega)]; rfl
theorem Is.c_buffer : (m.words 25).toNat = (configOf w).buffer := by rw [h.fixed 25 (by unfold Fixed; omega)]; rfl
theorem Is.c_shares : (m.words 26).toNat = (configOf w).shares := by rw [h.fixed 26 (by unfold Fixed; omega)]; rfl
theorem Is.c_limit : (m.words 27).toNat = (configOf w).limit := by rw [h.fixed 27 (by unfold Fixed; omega)]; rfl
theorem Is.c_unit : (unit m).toNat = OdoDrive.Gem.unitOf (configOf w).memory.buffers := by
  have e : (m.words 11).toNat = (w 11).toNat := by rw [h.fixed 11 (by unfold Fixed; omega)]
  show _ = OdoDrive.Gem.unitOf (sharingOf (w 11).toNat)
  rw [← e]
  unfold unit OdoDrive.Gem.unitOf sharingOf
  dsimp only
  simp only [Mem.get_eq, UInt64.reduceToNat, eq_iff]
  generalize (m.words 11).toNat = n
  by_cases z : n = 0
  · subst z; rfl
  · rw [ite_eq_right z]; dsimp only
    split
    · rfl
    · split <;> rfl
theorem Is.c_data : (m.words 28).toNat = (configOf w).data := by rw [h.fixed 28 (by unfold Fixed; omega)]; rfl

end config

/-- Where a descriptor is. -/
theorem Is.place (h : Is w m s e l n) (k : Known w) {i : UInt64} {I : Nat} (hi : i.toNat = I) (hI : I < 2 ^ 14) :
    (place m i).toNat = (configOf w).place I ∧ (configOf w).place I < 2 ^ 64 := by
  have := k.start
  have cw := h.c_wide
  unfold Gem.place OdoDrive.Gem.Config.place OdoDrive.Gem.Config.entry
  rw [UInt64.toNat_add, UInt64.toNat_mul, Mem.get_eq, hi]
  simp only [UInt64.reduceToNat, h.c_start, Mem.get_eq, eq_iff]
  by_cases wd : (configOf w).wide = true
  · rw [ite_eq_left (cw.mpr wd), ite_eq_left wd]; simp only [UInt64.reduceToNat]; omega
  · rw [ite_eq_right (mt cw.mp wd), ite_eq_right wd]; simp only [UInt64.reduceToNat]; omega

/-- A share. -/
theorem share_toNat (h : Is w m s e l n) (k : Known w) {x : UInt64} {X : Nat} (hx : x.toNat = X) (hX : X < 1024) :
    (m.words 28 + m.words 25 * x).toNat = (configOf w).data + (configOf w).buffer * X ∧
      (configOf w).data + (configOf w).buffer * X + (configOf w).buffer < 2 ^ 64 := by
  have h1 := k.data
  have h2 := k.buffer
  have : (configOf w).buffer * X ≤ 16320 * 1023 := Nat.mul_le_mul (by omega) (by omega)
  rw [UInt64.toNat_add, UInt64.toNat_mul, h.c_data, h.c_buffer, hx]
  omega

/-! ### Actions -/

section actions

variable (h : Is w m s e l n)
include h

/-- An action has been written, and nothing else has changed. -/
theorem Is.acts {m' : M} {e' : Nat} {l' : List Action} (d : Draft m' e' l')
    (o : ∀ j, j < 96 ∨ 160 ≤ j → m'.words j = m.words j) (r : m'.rounds = m.rounds) : Is w m' s e' l' n where
  fixed j hj := (o j (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
  answer := (o 56 (by decide)).trans h.answer
  state := (state_congr fun j hj => o j (by unfold Own at hj; omega)).trans h.state
  bounded := h.bounded
  draft := d
  news := by rw [o 57 (by decide), o 58 (by decide), o 59 (by decide)]; exact h.news
  rounds := r.trans h.rounds

variable {p : UInt64} (he : p.toNat = e) (h16 : e + 3 ≤ 160)
include he

section three
include h16

theorem Is.put {a b c : UInt64} (x : Action) {hp : p.toNat + 3 ≤ 3232} (hx : Fits x)
    (hc : encode x = [a.toNat, b.toNat, c.toNat]) : Is w (put m p a b c hp) s (e + 3) (l ++ [x]) n := by
  subst he
  have := h.draft.place
  exact h.acts (h.draft.put x h16 hx hc) (fun j hj => put_apart (by omega)) rfl

theorem Is.write {r v : UInt64} {hp : p.toNat + 3 ≤ 3232} {R V : Nat} (hr : r.toNat = R) (hv : v.toNat = V)
    (bR : R < 2 ^ 32) (bV : V < 2 ^ 32) : Is w (write m p r v hp) s (e + 3) (l ++ [.write R V]) n := by
  subst hr hv
  exact h.put he h16 _ ⟨bR, bV⟩ (by rw [word_toNat (by decide) bR]; rfl)

theorem Is.read {r : UInt64} {hp : p.toNat + 3 ≤ 3232} {R : Nat} (hr : r.toNat = R)
    (bR : R < 2 ^ 32) : Is w (read m p r hp) s (e + 3) (l ++ [.read R]) n := by
  subst hr
  exact h.put he h16 _ bR (by rw [word_toNat (by decide) bR]; rfl)

theorem Is.load {a f : UInt64} {hp : p.toNat + 3 ≤ 3232} {A F : Nat} (ha : a.toNat = A) (hf : f.toNat = F) (bF : F < 2) :
    Is w (load m p a f hp) s (e + 3) (l ++ [.load A 2 F]) n := by
  subst ha hf
  refine h.put he h16 _ ⟨a.toNat_lt, by decide, bF⟩ ?_
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  simp only [encode, OdoDrive.Actions.first, UInt64.reduceToNat, List.cons.injEq, and_true]
  omega

theorem Is.clean {a b : UInt64} {hp : p.toNat + 3 ≤ 3232} {t : Span} (ha : a.toNat = t.start) (hb : b.toNat = t.length) :
    Is w (care m p 6 a b hp) s (e + 3) (l ++ [.clean t]) n :=
  h.put he h16 _ ⟨ha ▸ a.toNat_lt, hb ▸ b.toNat_lt⟩ (by rw [ha, hb]; rfl)

theorem Is.refresh {a b : UInt64} {hp : p.toNat + 3 ≤ 3232} {t : Span} (ha : a.toNat = t.start) (hb : b.toNat = t.length) :
    Is w (care m p 7 a b hp) s (e + 3) (l ++ [.refresh t]) n :=
  h.put he h16 _ ⟨ha ▸ a.toNat_lt, hb ▸ b.toNat_lt⟩ (by rw [ha, hb]; rfl)

end three

theorem Is.store (h16 : e + 7 ≤ 160) {at_ a b d last : UInt64} {hp : p.toNat + 7 ≤ 3232} {T A B D L : Nat} (ht : at_.toNat = T)
    (ha : a.toNat = A) (hb : b.toNat = B) (hd : d.toNat = D) (hl : last.toNat = L)
    (fit : (A < 2 ^ 32 ∧ B < 2 ^ 32 ∧ D < 2 ^ 32) ∧ L < 2) :
    Is w (store m p at_ a b d last hp) s (e + if (configOf w).wide then 7 else 5) (l ++ [.store T ((configOf w).words A B D) L]) n := by
  subst he ht ha hb hd hl
  have := h.draft.place
  have g := h.acts (h.draft.store (hp := hp) h16 fit (at_ := at_)) (fun j hj => store_apart (by omega)) rfl
  have cw : m.words 13 = 1 ↔ (configOf w).wide = true := eq_iff.trans h.c_wide
  unfold OdoDrive.Gem.Config.words
  simp only [cw] at g; exact g

/-- The list is over. -/
theorem Is.finish {a : Answer} (ha : (s, l, tiding (configOf w) s q n) = a) : Ends w q (finish m p) a := by
  subst ha he
  have w1 : (Gem.finish m p).words 1 = p := by simp
  refine ⟨⟨n, rfl, ?_⟩, by simp⟩
  have o : ∀ j, 2 ≤ j → (Gem.finish m p).words j = m.words j := fun j hj => by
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

theorem Is.ask (h : Is w m s 96 [] n) {a : Answer} {r : UInt64} {R : Nat} (hr : r.toNat = R)
    (bR : R < 2 ^ 32) (ha : (s, [.read R], tiding (configOf w) s q n) = a) : Ends w q (ask m r) a :=
  (h.read rfl (by decide) hr bR).finish rfl ha

/-! ### News -/

theorem Is.tell (h : Is w m s e l n) {k a b : UInt64} {A B : Nat} (ha : a.toNat = A) (hb : b.toNat = B) :
    Is w (tell m k a b) s e l (k.toNat, A, B) :=
  have o : ∀ j, j < 57 ∨ 60 ≤ j → (Gem.tell m k a b).words j = m.words j := fun _ hj => put_apart hj
  have v := put_words m 57 k a b (by decide)
  have pl := h.draft.place
  { fixed := fun j hj => (o j (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
    answer := (o 56 (by decide)).trans h.answer
    state := (state_congr fun j hj => o j (by unfold Own at hj; omega)).trans h.state
    bounded := h.bounded
    draft := h.draft.same fun j h1 _ => o j (by omega)
    news := by unfold Gem.tell; rw [v, v, v, ← ha, ← hb]; rfl
    rounds := h.rounds }

end OdoDrive.Core.Gem
