-- SPDX-License-Identifier: MIT
import OdoDrive.Plain.Refinement
import OdoDrive.Rng200.Driver.Impl
import OdoDrive.Rng200.Driver.Spec

/-!
# The driver of the random number generator RNG200: the core does what the specification says

`Is` says all that is known of the memory in the middle of a call, as in `OdoDrive.Pl011.Driver.Refinement`.
-/

namespace OdoDrive.Core.Rng200

open OdoDrive.Core.Plain
open OdoDrive.Core.Actions (Listed)
open OdoDrive.Rng200 (State Answer Bad wordsOf stateOf newsOf toldOf Fits patience filling)

/-- **All that is known of the memory in the middle of a call.** -/
structure Is (m : M) (s : State) (e : Nat) (l : List Action) (k : UInt64) : Prop where
  /-- There is an answer. -/
  answer : m.words 30 = 1
  /-- The state. -/
  state : stateOf m.words = s
  /-- The actions. -/
  draft : Draft m 56 e l
  /-- The kind of the news. -/
  news : m.words 31 = k
  /-- The words that are held for the caller have room. -/
  count : (m.words 24).toNat ≤ 16

/-- How a call ends: with this answer. -/
structure Ends (m : M) (a : Answer) : Prop where
  /-- There is an answer. -/
  answer : m.words 30 = 1
  /-- The state. -/
  state : stateOf m.words = a.1
  /-- The actions. -/
  listed : Listed m a.2.1
  /-- The news. -/
  news : newsOf m.words = a.2.2

variable {m : M} {s : State} {e : Nat} {l : List Action} {k : UInt64}

theorem words_congr {v v' : Nat → UInt64} {n : Nat} (h : ∀ i, i < n → v' (32 + i) = v (32 + i)) : wordsOf v' n = wordsOf v n :=
  List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

theorem state_congr {v v' : Nat → UInt64} (h : ∀ j, 8 ≤ j → j < 48 → j ≠ 31 → v' j = v j) (c : (v 24).toNat ≤ 16) : stateOf v' = stateOf v := by
  unfold stateOf
  rw [h 24 (by decide) (by decide) (by decide), words_congr fun i hi => h _ (by omega) (by omega) (by omega)]
  rw [h 8 (by decide) (by decide) (by decide), h 9 (by decide) (by decide) (by decide), h 10 (by decide) (by decide) (by decide), h 11 (by decide) (by decide) (by decide), h 12 (by decide) (by decide) (by decide),
    h 13 (by decide) (by decide) (by decide), h 14 (by decide) (by decide) (by decide), h 15 (by decide) (by decide) (by decide), h 16 (by decide) (by decide) (by decide), h 17 (by decide) (by decide) (by decide),
    h 18 (by decide) (by decide) (by decide), h 19 (by decide) (by decide) (by decide), h 20 (by decide) (by decide) (by decide), h 21 (by decide) (by decide) (by decide), h 22 (by decide) (by decide) (by decide),
    h 23 (by decide) (by decide) (by decide)]

/-! ## The state -/

/-- One word of the state. -/
theorem Is.word (h : Is m s e l k) {i v : UInt64} {hi : i.toNat < (88 : UInt64).toNat} {s' : State} (hk : 8 ≤ i.toNat ∧ i.toNat < 24)
    (st : { stateOf (m.set i v hi).words with got := (stateOf m.words).got } = s') : Is (m.set i v hi) s' e l k := by
  have o : ∀ j, j ≠ i.toNat → (m.set i v hi).words j = m.words j := fun j hj => by rw [Mem.words_set, ite_eq_right hj]
  have c := h.count
  exact {
    answer := (o 30 (by omega)).trans h.answer
    state := by
      rw [← st]
      have : (stateOf (m.set i v hi).words).got = (stateOf m.words).got := by
        show wordsOf _ (UInt64.toNat _) = wordsOf _ _
        rw [o 24 (by omega)]; exact words_congr fun i _ => o _ (by omega)
      rw [← this]
    draft := h.draft.same fun j h1 _ => o j (by omega)
    news := (o 31 (by omega)).trans h.news
    count := by rw [o 24 (by omega)]; exact c }

section fields

variable (h : Is m s e l k) {v : UInt64} {x : Nat} (hx : v.toNat = x)
include h hx

theorem Is.phase : Is (m.set 8 v (by decide)) { s with phase := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.asks : Is (asking m v) { s with asking := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.speed : Is (m.set 10 v (by decide)) { s with speed := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.queue : Is (m.set 11 v (by decide)) { s with queue := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.source : Is (m.set 12 v (by decide)) { s with source := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.skip : Is (m.set 14 v (by decide)) { s with skip := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.since : Is (m.set 17 v (by decide)) { s with since := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.again : Is (m.set 18 v (by decide)) { s with again := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.now : Is (m.set 19 v (by decide)) { s with now := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.left : Is (m.set 20 v (by decide)) { s with left := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.wake : Is (wake m v) { s with wake := x } e l k := h.word (by decide) (by rw [← h.state, ← hx]; rfl)

end fields

section flags

variable (h : Is m s e l k)
include h

theorem Is.warm {v : UInt64} {x : Bool} (hx : decide (v = 1) = x) : Is (m.set 13 v (by decide)) { s with warm := x } e l k :=
  h.word (by decide) (by rw [← h.state, ← hx]; rfl)

theorem Is.more {v : UInt64} {x : Bool} (hx : decide (v = 1) = x) : Is (m.set 21 v (by decide)) { s with more := x } e l k :=
  h.word (by decide) (by rw [← h.state, ← hx]; rfl)

/-- No word is held back. -/
theorem Is.drop : Is (m.set 15 0 (by decide)) { s with held := none } e l k := h.word (by decide) (by rw [← h.state]; rfl)

/-- This one is, if one was before. -/
theorem Is.swap (hs : m.words 15 = 1) (v : UInt64) : Is (m.set 16 v (by decide)) { s with held := some v.toNat } e l k :=
  h.word (by decide) (by
    have e : (stateOf (m.set 16 v (by decide)).words).held = some v.toNat := by
      show (if m.words 15 = 1 then _ else _) = _
      rw [ite_eq_left hs]; rfl
    rw [← h.state, ← e]; rfl)

/-- This one is. -/
theorem Is.hold (v : UInt64) : Is ((m.set 15 1 (by decide)).set 16 v (by decide)) { s with held := some v.toNat } e l k :=
  (h.word (i := 15) (v := 1) (hi := by decide) (s' := { s with held := some (m.words 16).toNat }) (by decide) (by rw [← h.state]; rfl)).swap rfl v

/-- No word is kept for the caller. -/
theorem Is.empty : Is (m.set 24 0 (by decide)) { s with got := [] } e l k :=
  have o : ∀ j, j ≠ 24 → (m.set 24 0 (by decide)).words j = m.words j := fun j hj => by rw [Mem.words_set]; exact ite_eq_right hj
  { answer := (o 30 (by omega)).trans h.answer
    state := by rw [← h.state]; rfl
    draft := h.draft.same fun j h1 _ => o j (by omega)
    news := (o 31 (by omega)).trans h.news
    count := by show 0 ≤ 16; decide }

/-- One word more is kept for the caller. -/
theorem Is.add {i c v : UInt64} (hi : i.toNat = 32 + (m.words 24).toNat) (lt : (m.words 24).toNat < 16) (hc : c.toNat = (m.words 24).toNat + 1)
    {p : i.toNat < (88 : UInt64).toNat} : Is ((m.set i v p).set 24 c (by decide)) { s with got := s.got ++ [v.toNat] } e l k := by
  have w : ∀ j, ((m.set i v p).set 24 c (by decide)).words j = if j = 24 then c else if j = 32 + (m.words 24).toNat then v else m.words j := fun j => by
    rw [Mem.words_set, Mem.words_set, hi]; rfl
  have o : ∀ j, j ≠ 24 → j ≠ 32 + (m.words 24).toNat → ((m.set i v p).set 24 c (by decide)).words j = m.words j := fun j h1 h2 => by
    rw [w, ite_eq_right h1, ite_eq_right h2]
  have g : wordsOf ((m.set i v p).set 24 c (by decide)).words c.toNat = s.got ++ [v.toNat] := by
    rw [← h.state, hc]
    show List.map _ (List.range (_ + 1)) = wordsOf m.words (m.words 24).toNat ++ _
    rw [List.range_succ, List.map_append]
    congr 1
    · exact words_congr fun j hj => o _ (by omega) (by omega)
    · rw [List.map_singleton, w, ite_eq_right (by omega), ite_eq_left rfl]
  refine ⟨(o 30 (by omega) (by omega)).trans h.answer, ?_, h.draft.same fun j h1 _ => o j (by omega) (by omega), (o 31 (by omega) (by omega)).trans h.news, ?_⟩
  · rw [← g, ← h.state]
    unfold stateOf
    rw [o 8 (by omega) (by omega), o 9 (by omega) (by omega), o 10 (by omega) (by omega), o 11 (by omega) (by omega), o 12 (by omega) (by omega),
      o 13 (by omega) (by omega), o 14 (by omega) (by omega), o 15 (by omega) (by omega), o 16 (by omega) (by omega), o 17 (by omega) (by omega),
      o 18 (by omega) (by omega), o 19 (by omega) (by omega), o 20 (by omega) (by omega), o 21 (by omega) (by omega), o 22 (by omega) (by omega),
      o 23 (by omega) (by omega), w 24, ite_eq_left rfl]
  · rw [w, ite_eq_left rfl, hc]; omega

end flags

section reading

variable (h : Is m s e l k)
include h

theorem Is.g_phase : (m.words 8).toNat = s.phase := by rw [← h.state]; rfl
theorem Is.g_asking : (m.words 9).toNat = s.asking := by rw [← h.state]; rfl
theorem Is.g_speed : (m.words 10).toNat = s.speed := by rw [← h.state]; rfl
theorem Is.g_queue : (m.words 11).toNat = s.queue := by rw [← h.state]; rfl
theorem Is.g_source : (m.words 12).toNat = s.source := by rw [← h.state]; rfl
theorem Is.g_warm : m.words 13 = 1 ↔ s.warm = true := by rw [← h.state]; exact decide_eq_true_iff.symm
theorem Is.g_skip : (m.words 14).toNat = s.skip := by rw [← h.state]; rfl
theorem Is.g_held : (if m.words 15 = 1 then some (m.words 16).toNat else none) = s.held := by rw [← h.state]; rfl
theorem Is.g_since : (m.words 17).toNat = s.since := by rw [← h.state]; rfl
theorem Is.g_again : (m.words 18).toNat = s.again := by rw [← h.state]; rfl
theorem Is.g_now : (m.words 19).toNat = s.now := by rw [← h.state]; rfl
theorem Is.g_left : (m.words 20).toNat = s.left := by rw [← h.state]; rfl
theorem Is.g_more : m.words 21 = 1 ↔ s.more = true := by rw [← h.state]; exact decide_eq_true_iff.symm
theorem Is.g_room : (m.words 23).toNat = s.room := by rw [← h.state]; rfl
theorem Is.g_count : (m.words 24).toNat = s.got.length := by rw [← h.state]; simp [stateOf, wordsOf]

end reading

/-! ## Actions and news -/

/-- Only words of the list have changed. -/
theorem Is.acts (h : Is m s e l k) {m' : M} {e' : Nat} {l' : List Action} (d : Draft m' 56 e' l') (o : ∀ j, 2 ≤ j → j < 56 → m'.words j = m.words j) :
    Is m' s e' l' k where
  answer := (o 30 (by decide) (by decide)).trans h.answer
  state := (state_congr (fun j h1 h2 _ => o j (by omega) (by omega)) h.count).trans h.state
  draft := d
  news := (o 31 (by decide) (by decide)).trans h.news
  count := by rw [o 24 (by decide) (by decide)]; exact h.count

/-- What kind of news there are. -/
theorem Is.tell (h : Is m s e l k) (k' : UInt64) : Is (m.set 31 k' (by decide)) s e l k' :=
  have o : ∀ j, j ≠ 31 → (m.set 31 k' (by decide)).words j = m.words j := fun j hj => by rw [Mem.words_set]; exact ite_eq_right hj
  { answer := (o 30 (by omega)).trans h.answer
    state := (state_congr (fun j _ _ h3 => o j h3) h.count).trans h.state
    draft := h.draft.same fun j h1 _ => o j (by omega)
    news := rfl
    count := by rw [o 24 (by omega)]; exact h.count }

/-- How many words are given. -/
theorem Is.told (h : Is m s e l k) (n : UInt64) : Is (m.set 48 n (by decide)) s e l k :=
  have o : ∀ j, j ≠ 48 → (m.set 48 n (by decide)).words j = m.words j := fun j hj => by rw [Mem.words_set]; exact ite_eq_right hj
  { answer := (o 30 (by omega)).trans h.answer
    state := (state_congr (fun j _ h2 _ => o j (by omega)) h.count).trans h.state
    draft := h.draft.same fun j h1 _ => o j (by omega)
    news := (o 31 (by omega)).trans h.news
    count := by rw [o 24 (by omega)]; exact h.count }

section actions

variable (h : Is m s e l k) {p : UInt64} (he : p.toNat = e)
include h he

theorem Is.write {r v : UInt64} {hp : p.toNat + 3 ≤ (88 : UInt64).toNat} {R V : Nat} (hr : r.toNat = R) (hv : v.toNat = V) (bR : R < 2 ^ 32) (bV : V < 2 ^ 32) :
    Is (write m p r v hp) s (e + 3) (l ++ [.write R V]) k := by
  have pl := h.draft.place
  exact h.acts (h.draft.write he hr hv bR bV) (fun j _ h2 => put_apart (by omega))

theorem Is.read {r : UInt64} {hp : p.toNat + 3 ≤ (88 : UInt64).toNat} {R : Nat} (hr : r.toNat = R) (bR : R < 2 ^ 32) :
    Is (read m p r hp) s (e + 3) (l ++ [.read R]) k := by
  have pl := h.draft.place
  exact h.acts (h.draft.read he hr bR) (fun j _ h2 => put_apart (by omega))

/-- The list is over, and there are these news. -/
theorem Is.tells {n : List OdoDrive.Rng200.News} (hn : newsOf m.words = n) : Ends (finish m 56 p (by decide)) (s, l, n) := by
  have o : ∀ j, 2 ≤ j → (OdoDrive.Core.Plain.finish m 56 p (by decide)).words j = m.words j := fun j h1 => by
    rw [finish_words, ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨(o 30 (by decide)).trans h.answer, (state_congr (fun j h1 _ _ => o j (by omega)) h.count).trans h.state, h.draft.listed rfl he (by decide), ?_⟩
  rw [← hn]
  unfold newsOf
  rw [o 31 (by decide), o 48 (by decide), words_congr fun i _ => o _ (by omega)]

/-- The list is over. -/
theorem Is.finish {a : Answer} (hk : k ≠ 1) (ha : (s, l, if k = 0 then [] else [.failed]) = a) : Ends (finish m 56 p (by decide)) a := by
  subst ha
  exact h.tells he (by unfold newsOf; rw [h.news, ite_eq_right hk])

end actions

theorem Is.quiet (h : Is m s 56 l k) {a : Answer} (hk : k ≠ 1) (ha : (s, l, if k = 0 then [] else [.failed]) = a) : Ends (quiet m) a := h.finish rfl hk ha

theorem Is.ask (h : Is m s 56 [] 0) {r n : UInt64} {R N : Nat} (hn : n.toNat = N) (hr : r.toNat = R) (bR : R < 2 ^ 32) :
    Ends (ask m n r) ({ s with asking := N }, [.read R], []) := ((h.asks hn).read rfl hr bR).finish rfl (by decide) rfl

/-! ## Starting anew, failing and waiting -/

/-- What is needed of the numbers. -/
structure Small (s : State) : Prop where
  /-- One more than each of these has room in a register. -/
  regs : s.speed < 2 ^ 32 - 1 ∧ s.queue < 2 ^ 32 - 1 ∧ s.source < 2 ^ 32 - 1
  /-- And a second more than each of these in a word. -/
  times : s.now < 2 ^ 63 ∧ s.since < 2 ^ 63

theorem one {x : UInt64} {X : Nat} (h : x.toNat = X) (b : X < 2 ^ 32 - 1) : (x + 1).toNat = X + 1 := sum_toNat h (show (1 : UInt64).toNat = 1 from rfl) (by omega)

theorem restart_ends (h : Is m s 56 [] k) (hk : k ≠ 1) (b : Small s) {again : UInt64} {A : Nat} (hA : again.toNat = A) :
    Ends (restart m again) (OdoDrive.Rng200.restart s A (if k = 0 then [] else [.failed])) := by
  obtain ⟨⟨b1, b2, b3⟩, b4, b5⟩ := b
  have wk : (m.words 19 + 500).toNat = s.now + 500 := sum_toNat h.g_now (show (500 : UInt64).toNat = 500 from rfl) (by omega)
  exact ((((((((((((((((((((h.asks (lit 0)).phase (lit 1)).warm (x := false) rfl).skip (lit 32)).drop).since h.g_now).again hA).empty).wake wk).write (lit 56) (lit 0x00)
    h.g_speed (by decide) (by omega) (hp := by decide)).write (lit 59) (lit 0x1c) (lit 0) (by decide) (by decide) (hp := by decide)).write (lit 62) (lit 0x18)
    (lit 0xffffffff) (by decide) (by decide) (hp := by decide)).write (lit 65) (lit 0x08) (one h.g_source b3) (by decide) (by omega) (hp := by decide)).write (lit 68)
    (lit 0x04) (one h.g_queue b2) (by decide) (by omega) (hp := by decide)).write (lit 71) (lit 0x04) h.g_queue (by decide) (by omega) (hp := by decide)).write (lit 74)
    (lit 0x08) h.g_source (by decide) (by omega) (hp := by decide)).write (lit 77) (lit 0x10) (lit 0x40000) (by decide) (by decide) (hp := by decide)).write (lit 80)
    (lit 0x00) (one h.g_speed b1) (by decide) (by omega) (hp := by decide)).finish (lit 83) hk rfl))

theorem second (h : Is m s e l k) (b : Small s) : (m.words 19 + 1000000).toNat = s.now + patience :=
  sum_toNat h.g_now (show (1000000 : UInt64).toNat = 1000000 from rfl) (by have := b.times; have p : patience = 1000000 := rfl; omega)

theorem fail_ends (h : Is m s 56 [] 0) (b : Small s) : Ends (fail m) (OdoDrive.Rng200.fail s) := by
  have g := h.tell 2
  have sc := second h b
  unfold fail OdoDrive.Rng200.fail
  dsimp only
  have c : m.get 18 (by decide) ≤ m.get 19 (by decide) ↔ s.again ≤ s.now := by to_nat [h.g_again, h.g_now]
  by_cases p : s.again ≤ s.now
  · rw [ite_eq_left (c.mpr p), ite_eq_left p]
    exact restart_ends g (by decide) b sc
  · rw [ite_eq_right (mt c.mp p), ite_eq_right p]
    exact ((((g.asks (lit 0)).phase (lit 2)).drop.empty).wake (min_toNat h.g_again sc)).quiet (by decide) rfl

theorem rest_ends (h : Is m s 56 [] 0) (b : Small s) : Ends (rest m) (OdoDrive.Rng200.rest s) :=
  ((h.asks (lit 0)).wake (sum_toNat h.g_now (show (500 : UInt64).toNat = 500 from rfl) (by have := b.times; omega))).quiet (by decide) rfl

theorem missed_ends (h : Is m s 56 [] 0) (b : Small s) :
    Ends (missed m) (if s.since + patience ≤ s.now then OdoDrive.Rng200.fail s else OdoDrive.Rng200.rest s) := by
  have sc : (m.words 17 + 1000000).toNat = s.since + patience :=
    sum_toNat h.g_since (show (1000000 : UInt64).toNat = 1000000 from rfl) (by have := b.times; have p : patience = 1000000 := rfl; omega)
  have c : m.get 17 (by decide) + 1000000 ≤ m.get 19 (by decide) ↔ s.since + patience ≤ s.now := by
    rw [UInt64.le_iff_toNat_le, Mem.get_eq, Mem.get_eq]; simp only [UInt64.reduceToNat, sc, h.g_now]
  unfold missed
  by_cases p : s.since + patience ≤ s.now
  · rw [ite_eq_left (c.mpr p), ite_eq_left p]; exact fail_ends h b
  · rw [ite_eq_right (mt c.mp p), ite_eq_right p]; exact rest_ends h b

/-! ## A call -/

theorem call_ends (h : Is m s 56 [] 0) (b : Small s) (now : UInt64) (bn : now.toNat < 2 ^ 63) : Ends (call m now) (OdoDrive.Rng200.call { s with now := now.toNat }) := by
  have g := h.now (v := now) rfl
  have b' : Small { s with now := now.toNat } := ⟨b.regs, bn, b.times.2⟩
  have sc : (now + 1000000).toNat = now.toNat + patience := sum_toNat rfl (show (1000000 : UInt64).toNat = 1000000 from rfl) (by have p : patience = 1000000 := rfl; omega)
  unfold call OdoDrive.Rng200.call
  dsimp only
  to_nat [h.g_phase, h.g_again]
  by_cases p0 : s.phase = 0
  · rw [ite_eq_left p0, ite_eq_left p0]; exact g.ask (lit 1) (lit 0) (by decide)
  rw [ite_eq_right p0, ite_eq_right p0]
  by_cases p2 : s.phase = 2
  · rw [ite_eq_left p2, ite_eq_left p2]
    by_cases c : s.again ≤ now.toNat
    · rw [ite_eq_left c, ite_eq_left c]; exact restart_ends g (by decide) b' sc
    · rw [ite_eq_right c, ite_eq_right c]
      exact ((g.asks (lit 0)).wake (min_toNat h.g_again sc)).quiet (by decide) rfl
  · rw [ite_eq_right p2, ite_eq_right p2]; exact g.ask (lit 4) (lit 0x18) (by decide)

/-! ## What the chip says -/

theorem bad_iff (v : UInt64) : bad v = true ↔ Bad v.toNat := by
  have e : ∀ (p : UInt64) (n : Nat), p.toNat = 2 ^ n → (v / p % 2 = 1 ↔ bit v.toNat n = true) := fun p n h => by
    unfold bit
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, eq_iff, UInt64.toNat_mod, UInt64.toNat_div, h]; rfl
  unfold bad Bad
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, e 32 5 rfl, e 2147483648 31 rfl]

theorem fetch_ends (h : Is m s 56 [] 0) (b : Small s) {there : UInt64} {T : Nat} (hT : there.toNat = T) : Ends (fetch m there) (OdoDrive.Rng200.fetch s T) := by
  have z : there = 0 ↔ T = 0 := by rw [eq_iff, hT]; rfl
  have r : m.get 23 (by decide) = 0 ↔ s.room = 0 := by to_nat [h.g_room]
  unfold fetch OdoDrive.Rng200.fetch
  dsimp only
  by_cases p : T = 0
  · rw [ite_eq_left (z.mpr p), ite_eq_left p]; exact missed_ends h b
  rw [ite_eq_right (mt z.mp p), ite_eq_right p]
  by_cases q : s.room = 0
  · rw [ite_eq_left (r.mpr q), ite_eq_left q]; exact rest_ends h b
  rw [ite_eq_right (mt r.mp q), ite_eq_right q]
  have n : (sooner (sooner there 16) (m.get 23 (by decide))).toNat = min (min T OdoDrive.Rng200.most) s.room := min_toNat (min_toNat hT rfl) h.g_room
  generalize sooner (sooner there 16) (m.get 23 (by decide)) = x at n ⊢
  have pos : 0 < min (min T OdoDrive.Rng200.most) s.room := by unfold OdoDrive.Rng200.most; omega
  generalize min (min T OdoDrive.Rng200.most) s.room = N at n pos ⊢
  have mr : decide ((if x < there then (1 : UInt64) else 0) = 1) = decide (N < T) := by
    have c : x < there ↔ N < T := by rw [UInt64.lt_iff_toNat_lt, n, hT]
    by_cases y : N < T
    · rw [ite_eq_left (c.mpr y)]; simp [y]
    · rw [ite_eq_right (mt c.mp y)]; simp [y]
  exact (((h.left (pred_toNat n pos)).more mr).empty).ask (lit 7) (lit 0x20) (by decide)

theorem keep_is (h : Is m s 56 [] 0) (v : UInt64) (lt : s.got.length < 16) : Is (keep m v) (OdoDrive.Rng200.keep s v.toNat) 56 [] 0 := by
  have ct := h.g_count
  have hd := h.g_held
  have sk : m.get 14 (by decide) = 0 ↔ s.skip = 0 := by to_nat [h.g_skip]
  unfold keep OdoDrive.Rng200.keep
  dsimp only
  by_cases p : m.words 15 = 1
  · rw [ite_eq_left (show m.get 15 (by decide) = 1 from p)]
    rw [ite_eq_left p] at hd
    rw [← hd]
    dsimp only
    by_cases q : s.skip = 0
    · rw [ite_eq_left (sk.mpr q), ite_eq_left q]
      have lt' : m.get 24 (by decide) < 16 := UInt64.lt_iff_toNat_lt.mpr (by show (m.words 24).toNat < 16; omega)
      rw [dite_eq_left lt']
      exact (h.add (word_place lt') (by omega) (sum_toNat rfl (show (1 : UInt64).toNat = 1 from rfl) (by omega))).swap (by
        show (if 15 = 24 then m.words 24 + 1 else if 15 = (32 + m.get 24 (by decide)).toNat then m.words 16 else m.words 15) = 1
        rw [ite_eq_right (by decide), ite_eq_right (by rw [word_place lt']; omega)]; exact p) v
    · rw [ite_eq_right (mt sk.mp q), ite_eq_right q]
      exact (h.skip (pred_toNat h.g_skip (by omega))).swap p v
  · rw [ite_eq_right (show ¬ m.get 15 (by decide) = 1 from p)]
    rw [ite_eq_right p] at hd
    rw [← hd]
    exact h.hold v

theorem keep_left (s : State) (v : Nat) : (OdoDrive.Rng200.keep s v).left = s.left ∧ (OdoDrive.Rng200.keep s v).now = s.now ∧
    (OdoDrive.Rng200.keep s v).asking = s.asking := by
  unfold OdoDrive.Rng200.keep
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

theorem take_ends (h : Is m s 56 [] 0) (b : Small s) (a7 : s.asking = 7) (v : UInt64) (lt : s.got.length < 16) : Ends (take m v) (OdoDrive.Rng200.take s v.toNat) := by
  have g := keep_is h v lt
  obtain ⟨k1, k2, k3⟩ := keep_left s v.toNat
  have c : (decide (m.get 15 (by decide) = 1) && decide (m.get 16 (by decide) = v)) = true ↔ s.held = some v.toNat := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [← h.g_held]
    show m.words 15 = 1 ∧ m.words 16 = v ↔ _
    split
    · next p => rw [Option.some.injEq, eq_iff (a := m.words 16)]; exact ⟨fun x => x.2, fun x => ⟨p, x⟩⟩
    · next p => exact ⟨fun x => absurd x.1 p, nofun⟩
  have z : m.get 20 (by decide) = 0 ↔ (OdoDrive.Rng200.keep s v.toNat).left = 0 := by to_nat [h.g_left, k1]
  unfold take OdoDrive.Rng200.take
  dsimp only
  by_cases p : s.held = some v.toNat
  · rw [ite_eq_left (c.mpr p), ite_eq_left p]; exact fail_ends h b
  rw [ite_eq_right (mt c.mp p), ite_eq_right p]
  by_cases q : (OdoDrive.Rng200.keep s v.toNat).left = 0
  · rw [ite_eq_left (z.mpr q), ite_eq_left q]
    exact (g.since (h.g_now.trans k2.symm)).ask (lit 8) (lit 0x18) (by decide)
  · rw [ite_eq_right (mt z.mp q), ite_eq_right q]
    have x := (g.left (pred_toNat (h.g_left.trans k1.symm) (by omega))).ask (n := 7) (k3.trans a7).symm (lit 0x20) (by decide)
    exact x

theorem give_ends (h : Is m s 56 [] 0) (b : Small s) :
    Ends (give m) ({ s with asking := 0, got := [], wake := if s.more then s.now else s.now + filling }, [], [.given s.got]) := by
  have nx : (if m.get 21 (by decide) = 1 then m.get 19 (by decide) else m.get 19 (by decide) + 500).toNat = if s.more then s.now else s.now + filling := by
    have c : m.get 21 (by decide) = 1 ↔ s.more = true := h.g_more
    simp only [c]
    exact pick_toNat h.g_now (sum_toNat h.g_now (show (500 : UInt64).toNat = 500 from rfl) (by have := b.times; have p : filling = 500 := rfl; omega))
  have g := (((((h.asks (lit 0)).empty).tell 1).told (m.words 24)).wake nx)
  refine g.tells rfl ?_
  show [OdoDrive.Rng200.News.given (wordsOf _ (m.words 24).toNat)] = _
  have ct := h.count
  rw [← h.state]
  show _ = [OdoDrive.Rng200.News.given (wordsOf m.words (m.words 24).toNat)]
  rw [words_congr (v := m.words) fun i hi => ?_]
  show (if 32 + i = 22 then _ else if 32 + i = 48 then _ else if 32 + i = 31 then _ else if 32 + i = 24 then _ else if 32 + i = 9 then _ else m.words (32 + i)) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem value_ends (h : Is m s 56 [] 0) (b : Small s) (f : s.asking = 7 → s.got.length < 16) (v : UInt64) : Ends (value m v) (OdoDrive.Rng200.value s v.toNat) := by
  have ab : ∀ (p : UInt64) (low : Nat) (d : UInt64), p.toNat = 2 ^ low → d.toNat = 2 ^ (32 - low) → low < 32 →
      (v / p % d * p).toNat = OdoDrive.Rng200.above low v.toNat := fun p low d hp hd hl => by
    unfold OdoDrive.Rng200.above bits
    rw [UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, hp, hd]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)) ?_)
    rw [← Nat.pow_add, show 32 - low + low = 32 by omega]; decide
  have a1 : (v / 2 % 2147483648 * 2).toNat = OdoDrive.Rng200.above 1 v.toNat := ab 2 1 _ rfl rfl (by decide)
  have lt1 : OdoDrive.Rng200.above 1 v.toNat < 2 ^ 32 - 1 := by unfold OdoDrive.Rng200.above bits; omega
  unfold value OdoDrive.Rng200.value
  dsimp only
  simp only [show ∀ k : UInt64, m.get 9 (by decide) = k ↔ s.asking = k.toNat from fun k => by rw [eq_iff, Mem.get_eq]; exact ⟨h.g_asking.symm.trans, h.g_asking.trans⟩,
    UInt64.reduceToNat]
  by_cases p1 : s.asking = 1
  · rw [ite_eq_left p1, ite_eq_left p1]
    exact (h.speed (ab 8192 13 _ rfl rfl (by decide))).ask (lit 2) (lit 4) (by decide)
  rw [ite_eq_right p1, ite_eq_right p1]
  by_cases p2 : s.asking = 2
  · rw [ite_eq_left p2, ite_eq_left p2]
    exact (h.queue a1).ask (lit 3) (lit 8) (by decide)
  rw [ite_eq_right p2, ite_eq_right p2]
  by_cases p3 : s.asking = 3
  · rw [ite_eq_left p3, ite_eq_left p3]
    exact restart_ends (h.source a1) (by decide) ⟨⟨b.regs.1, b.regs.2.1, lt1⟩, b.times⟩ (lit 0)
  rw [ite_eq_right p3, ite_eq_right p3]
  by_cases p4 : s.asking = 4
  · rw [ite_eq_left p4, ite_eq_left p4]
    by_cases c : Bad v.toNat
    · rw [ite_eq_left ((bad_iff v).mpr c), ite_eq_left c]; exact fail_ends h b
    rw [ite_eq_right (mt (bad_iff v).mp c), ite_eq_right c]
    by_cases d : s.warm = true
    · rw [ite_eq_left (show m.get 13 (by decide) = 1 from h.g_warm.mpr d), ite_eq_left d]
      exact h.ask (lit 6) (lit 0x24) (by decide)
    · rw [ite_eq_right (show ¬ m.get 13 (by decide) = 1 from mt h.g_warm.mp d), ite_eq_right d]
      exact h.ask (lit 5) (lit 0x0c) (by decide)
  rw [ite_eq_right p4, ite_eq_right p4]
  by_cases p5 : s.asking = 5
  · rw [ite_eq_left p5, ite_eq_left p5]
    by_cases c : 16 < v.toNat
    · rw [ite_eq_left (show 16 < v from UInt64.lt_iff_toNat_lt.mpr c), ite_eq_left c]
      exact (h.warm (x := true) rfl).ask (lit 6) (lit 0x24) (by decide)
    · rw [ite_eq_right (show ¬ 16 < v from mt UInt64.lt_iff_toNat_lt.mp c), ite_eq_right c]; exact missed_ends h b
  rw [ite_eq_right p5, ite_eq_right p5]
  by_cases p6 : s.asking = 6
  · rw [ite_eq_left p6, ite_eq_left p6]
    exact fetch_ends h b (by unfold bits; rw [UInt64.toNat_mod, Nat.pow_zero, Nat.div_one]; rfl)
  rw [ite_eq_right p6, ite_eq_right p6]
  by_cases p7 : s.asking = 7
  · rw [ite_eq_left p7, ite_eq_left p7]; exact take_ends h b p7 v (f p7)
  rw [ite_eq_right p7, ite_eq_right p7]
  by_cases p8 : s.asking = 8
  · rw [ite_eq_left p8, ite_eq_left p8]
    by_cases c : Bad v.toNat
    · rw [ite_eq_left ((bad_iff v).mpr c), ite_eq_left c]; exact fail_ends h b
    · rw [ite_eq_right (mt (bad_iff v).mp c), ite_eq_right c]; exact give_ends h b
  · rw [ite_eq_right p8, ite_eq_right p8]; exact h.quiet (by decide) rfl

/-! ## A step -/

theorem fits_iff (m : M) (told : OdoDrive.Told Nat) :
    fits m = true ∧ (match told with | .call now _ => now < 2 ^ 63 | .value _ _ => True) ↔ Fits (stateOf m.words) told := by
  have c : (stateOf m.words).got.length = (m.words 24).toNat := by simp [stateOf, wordsOf]
  unfold fits Fits
  rw [c]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr UInt64.lt_iff_toNat_lt (and_congr UInt64.lt_iff_toNat_lt (and_congr UInt64.lt_iff_toNat_lt (and_congr UInt64.lt_iff_toNat_lt
    (and_congr UInt64.lt_iff_toNat_lt ?_))))
  have a : m.get 9 (by decide) = 7 ↔ (stateOf m.words).asking = 7 := eq_iff
  have a' : m.get 24 (by decide) ≤ 16 ↔ (m.words 24).toNat ≤ 16 := UInt64.le_iff_toNat_le
  rw [a']
  refine and_congr_right fun c16 => and_congr ?_ Iff.rfl
  rw [ne_eq, a]
  have l1 : m.get 20 (by decide) < 16 ↔ (stateOf m.words).left < 16 := UInt64.lt_iff_toNat_lt
  have su : (m.get 20 (by decide)).toNat < 16 → (m.get 24 (by decide) + m.get 20 (by decide)).toNat = (m.words 24).toNat + (stateOf m.words).left := fun x =>
    sum_toNat rfl rfl (by have x : (stateOf m.words).left < 16 := x; omega)
  rw [l1]
  constructor
  · rintro (x | ⟨x, y⟩) z
    · exact absurd z x
    · have y := UInt64.lt_iff_toNat_lt.mp y
      rw [su (UInt64.lt_iff_toNat_lt.mp (l1.mpr x))] at y
      exact y
  · intro x
    by_cases z : (stateOf m.words).asking = 7
    · have x := x z
      refine .inr ⟨by omega, UInt64.lt_iff_toNat_lt.mpr ?_⟩
      rw [su (by show (stateOf m.words).left < 16; omega)]
      exact x
    · exact .inl z

theorem step_ends {told : OdoDrive.Told Nat} (ht : toldOf m.words = some told) (hf : Fits (stateOf m.words) told) :
    Ends (step m) (OdoDrive.Rng200.step (stateOf m.words) told) := by
  obtain ⟨g1, g2⟩ := (fits_iff m told).mpr hf
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -⟩ := id hf
  have c16 : (m.words 24).toNat ≤ 16 := by simpa [stateOf, wordsOf] using f6
  have b : Small (stateOf m.words) := ⟨⟨f1, f2, f3⟩, f4, f5⟩
  have start : Is ((m.set 30 1 (by decide)).set 31 0 (by decide)) (stateOf m.words) 56 [] 0 := by
    have o : ∀ j, j ≠ 30 → j ≠ 31 → ((m.set 30 1 (by decide)).set 31 0 (by decide)).words j = m.words j := fun j h1 h2 => by
      simp only [Mem.words_set, UInt64.reduceToNat]
      rw [ite_eq_right h2, ite_eq_right h1]
    refine ⟨rfl, ?_, draft_nil _ (by decide), rfl, by rw [o 24 (by decide) (by decide)]; exact c16⟩
    unfold stateOf
    rw [o 24 (by decide) (by decide), words_congr fun i hi => o _ (by omega) (by omega)]
    rfl
  unfold step
  dsimp only
  rw [ite_eq_left g1]
  unfold toldOf at ht
  by_cases k0 : m.words 28 = 0
  · rw [ite_eq_left k0] at ht
    cases ht
    have g2 : m.words 29 < 9223372036854775808 := UInt64.lt_iff_toNat_lt.mpr g2
    rw [ite_eq_left (show m.get 28 (by decide) = 0 from k0), ite_eq_left (show m.get 29 (by decide) < 9223372036854775808 from g2)]
    exact call_ends start b (m.words 29) (UInt64.lt_iff_toNat_lt.mp g2)
  rw [ite_eq_right k0] at ht
  by_cases k1 : m.words 28 = 1
  · rw [ite_eq_left k1] at ht
    cases ht
    rw [ite_eq_right (show ¬ m.get 28 (by decide) = 0 from k0), ite_eq_left (show m.get 28 (by decide) = 1 from k1)]
    exact value_ends start b (fun x => by have := f7 x; omega) (m.words 29)
  · rw [ite_eq_right k1] at ht; cases ht

/-- A step that has no answer leaves a 0. -/
theorem step_refuses (h : OdoDrive.Rng200.stepped m.words = none) : (step m).words 30 = 0 := by
  have no : (m.set 30 0 (by decide)).words 30 = 0 := by simp
  unfold step
  dsimp only
  split
  rotate_left
  · exact no
  next c =>
  split
  · next k =>
    split
    · next b =>
      exfalso
      have ht : toldOf m.words = some (.call (m.words 29).toNat (m.words 23).toNat) := ite_eq_left (show m.words 28 = 0 from k)
      unfold OdoDrive.Rng200.stepped at h
      rw [ht] at h
      exact absurd ((ite_eq_left ((fits_iff m (.call (m.words 29).toNat (m.words 23).toNat)).mp ⟨c, UInt64.lt_iff_toNat_lt.mp b⟩)).symm.trans h) nofun
    · exact no
  · next k =>
    split
    · next k1 =>
      exfalso
      have ht : toldOf m.words = some (.value 0 (m.words 29).toNat) := (ite_eq_right (show ¬ m.words 28 = 0 from k)).trans (ite_eq_left (show m.words 28 = 1 from k1))
      unfold OdoDrive.Rng200.stepped at h
      rw [ht] at h
      exact absurd ((ite_eq_left ((fits_iff m (.value 0 (m.words 29).toNat)).mp ⟨c, trivial⟩)).symm.trans h) nofun
    · exact no

section rounds

variable (m : M) (v : UInt64)

theorem fail_rounds : (fail m).rounds = m.rounds := by unfold fail; dsimp only; split <;> rfl

theorem missed_rounds : (missed m).rounds = m.rounds := by
  unfold missed
  split
  · exact fail_rounds m
  · rfl

theorem keep_rounds : (keep m v).rounds = m.rounds := by
  unfold keep
  dsimp only
  repeat' split
  all_goals rfl

theorem take_rounds : (take m v).rounds = m.rounds := by
  unfold take
  dsimp only
  repeat' split
  · exact fail_rounds m
  · exact keep_rounds m v
  · exact keep_rounds m v

theorem fetch_rounds : (fetch m v).rounds = m.rounds := by
  unfold fetch
  dsimp only
  repeat' split
  · exact missed_rounds m
  all_goals rfl

theorem call_rounds : (call m v).rounds = m.rounds := by
  unfold call
  dsimp only
  repeat' split
  all_goals rfl

theorem value_rounds : (value m v).rounds = m.rounds := by
  unfold value
  dsimp only
  repeat' split
  · rfl
  · rfl
  · rfl
  · exact fail_rounds m
  · rfl
  · rfl
  · rfl
  · exact missed_rounds m
  · exact fetch_rounds m _
  · exact take_rounds m v
  · exact fail_rounds m
  · rfl
  · rfl

theorem step_rounds : (step m).rounds = m.rounds := by
  unfold step
  dsimp only
  repeat' split
  · exact call_rounds _ _
  · rfl
  · exact value_rounds _ _
  · rfl
  · rfl

end rounds

/-- What the memory says after a step. -/
noncomputable def said (m : M) : Option Answer :=
  if m.words 30 = 1 then (OdoDrive.Actions.listIn 88 m.words).map fun l => (stateOf m.words, l, newsOf m.words) else none

/-- One step, as a core. Its input is the whole memory, with anything in it. -/
noncomputable def stepper : Core Unit (Nat → UInt64) (Option Answer) where
  specification _ words := OdoDrive.Rng200.stepped words
  running _ words := said (step ⟨words, 0⟩)
  rounds _ words := (step ⟨words, 0⟩).rounds
  budget _ := 0

/-- **A step keeps the promises of a core:** on any content of the memory. -/
theorem stepper_keeps : stepper.Promise where
  equal _ words := by
    show said (step ⟨words, 0⟩) = OdoDrive.Rng200.stepped words
    cases hs : OdoDrive.Rng200.stepped words with
    | none => unfold said; rw [step_refuses (m := ⟨words, 0⟩) hs]; rfl
    | some y =>
      unfold OdoDrive.Rng200.stepped at hs
      split at hs
      · next told ht =>
        split at hs
        · next sh =>
          cases hs
          have r := step_ends (m := ⟨words, 0⟩) ht sh
          have li := r.listed.read
          simp only [UInt64.reduceToNat] at li
          unfold said
          rw [ite_eq_left r.answer, li, r.state, r.news]
          rfl
        · cases hs
      · cases hs
  bounded _ words := Nat.le_of_eq (step_rounds ⟨words, 0⟩)

/-! ## The next step -/

/-- What `Fits` says of a state, for every value of a register. -/
def Sound (s : State) : Prop := Small s ∧ s.got.length ≤ 16 ∧ (s.asking = 7 → s.got.length + s.left < 16)

theorem sound_call {s : State} (h : Sound s) {now room : Nat} (hn : now < 2 ^ 63) : Sound (OdoDrive.Rng200.call { s with now, room }).1 := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
  unfold OdoDrive.Rng200.call OdoDrive.Rng200.restart
  repeat' split
  all_goals first
    | exact ⟨⟨h1, hn, h3⟩, h4, nofun⟩
    | exact ⟨⟨h1, hn, hn⟩, Nat.zero_le _, nofun⟩

theorem sound_fail {s : State} (h : Small s) : Sound (OdoDrive.Rng200.fail s).1 := by
  unfold OdoDrive.Rng200.fail
  split
  · exact ⟨⟨h.regs, h.times.1, h.times.1⟩, Nat.zero_le _, nofun⟩
  · exact ⟨⟨h.regs, h.times.1, h.times.2⟩, Nat.zero_le _, nofun⟩

theorem sound_keep {s : State} (h : Small s) (v : Nat) : Small (OdoDrive.Rng200.keep s v) ∧ (OdoDrive.Rng200.keep s v).got.length ≤ s.got.length + 1 := by
  unfold OdoDrive.Rng200.keep
  dsimp only
  split
  · exact ⟨⟨h.regs, h.times⟩, Nat.le_succ _⟩
  · split
    · exact ⟨⟨h.regs, h.times⟩, by simp⟩
    · exact ⟨⟨h.regs, h.times⟩, Nat.le_succ _⟩

theorem sound_value {s : State} (h : Sound s) (v : Nat) : Sound (OdoDrive.Rng200.value s v).1 := by
  obtain ⟨b, h4, h5⟩ := h
  have lt : ∀ low, 0 < low → low < 32 → OdoDrive.Rng200.above low v < 2 ^ 32 - 1 := fun low h1 h2 => by
    unfold OdoDrive.Rng200.above bits
    have x : v / 2 ^ low % 2 ^ (32 - low) + 1 ≤ 2 ^ (32 - low) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have y := Nat.mul_le_mul_right (2 ^ low) x
    rw [← Nat.pow_add, show 32 - low + low = 32 by omega, Nat.add_mul] at y
    have z : 2 ^ 1 ≤ 2 ^ low := Nat.pow_le_pow_right (by decide) h1
    omega
  have rest : Sound (OdoDrive.Rng200.rest s).1 := ⟨⟨b.regs, b.times⟩, h4, nofun⟩
  unfold OdoDrive.Rng200.value
  by_cases p1 : s.asking = 1
  · rw [ite_eq_left p1]; exact ⟨⟨⟨lt 13 (by decide) (by decide), b.regs.2⟩, b.times⟩, h4, nofun⟩
  rw [ite_eq_right p1]
  by_cases p2 : s.asking = 2
  · rw [ite_eq_left p2]; exact ⟨⟨⟨b.regs.1, lt 1 (by decide) (by decide), b.regs.2.2⟩, b.times⟩, h4, nofun⟩
  rw [ite_eq_right p2]
  by_cases p3 : s.asking = 3
  · rw [ite_eq_left p3]; exact ⟨⟨⟨b.regs.1, b.regs.2.1, lt 1 (by decide) (by decide)⟩, b.times.1, b.times.1⟩, Nat.zero_le _, nofun⟩
  rw [ite_eq_right p3]
  by_cases p4 : s.asking = 4
  · rw [ite_eq_left p4]
    repeat' split
    · exact sound_fail b
    · exact ⟨⟨b.regs, b.times⟩, h4, nofun⟩
    · exact ⟨⟨b.regs, b.times⟩, h4, nofun⟩
  rw [ite_eq_right p4]
  by_cases p5 : s.asking = 5
  · rw [ite_eq_left p5]
    repeat' split
    · exact ⟨⟨b.regs, b.times⟩, h4, nofun⟩
    · exact sound_fail b
    · exact rest
  rw [ite_eq_right p5]
  by_cases p6 : s.asking = 6
  · rw [ite_eq_left p6]
    unfold OdoDrive.Rng200.fetch
    repeat' split
    · exact sound_fail b
    · exact rest
    · exact rest
    · refine ⟨⟨b.regs, b.times⟩, Nat.zero_le _, fun _ => ?_⟩
      show 0 + (min (min _ 16) s.room - 1) < 16
      omega
  rw [ite_eq_right p6]
  by_cases p7 : s.asking = 7
  · rw [ite_eq_left p7]
    have h5 := h5 p7
    obtain ⟨k1, k2⟩ := sound_keep b v
    obtain ⟨k3, -, -⟩ := keep_left s v
    unfold OdoDrive.Rng200.take
    dsimp only
    repeat' split
    · exact sound_fail b
    · exact ⟨⟨k1.regs, k1.times.1, k1.times.1⟩, by show (OdoDrive.Rng200.keep s v).got.length ≤ 16; omega, nofun⟩
    · next q =>
      refine ⟨⟨k1.regs, k1.times⟩, by show (OdoDrive.Rng200.keep s v).got.length ≤ 16; omega, fun _ => ?_⟩
      show (OdoDrive.Rng200.keep s v).got.length + ((OdoDrive.Rng200.keep s v).left - 1) < 16
      omega
  rw [ite_eq_right p7]
  split
  · split
    · exact sound_fail b
    · exact ⟨⟨b.regs, b.times⟩, Nat.zero_le _, nofun⟩
  · exact ⟨b, h4, h5⟩

/-- **After a step the memory is still a driver's,** so the next one has an answer too: for every value of a register, and for every call at a time below 2^63. -/
theorem step_fits {words : Nat → UInt64} {told next : OdoDrive.Told Nat} (ht : toldOf words = some told) (hf : Fits (stateOf words) told)
    (hn : match next with | .call now _ => now < 2 ^ 63 | .value _ _ => True) : Fits (stateOf (step ⟨words, 0⟩).words) next := by
  have r := step_ends (m := ⟨words, 0⟩) ht hf
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := hf
  have so : Sound (stateOf words) := ⟨⟨⟨f1, f2, f3⟩, f4, f5⟩, f6, f7⟩
  have so' : Sound (OdoDrive.Rng200.step (stateOf words) told).1 := by
    cases told with
    | call now room => exact sound_call so f8
    | value r v => exact sound_value so v
  rw [r.state]
  exact ⟨so'.1.regs.1, so'.1.regs.2.1, so'.1.regs.2.2, so'.1.times.1, so'.1.times.2, so'.2.1, so'.2.2, hn⟩

/-- A memory full of zeros is the driver at the start, so the core answers the first call. -/
theorem start_fits {now room : Nat} (hn : now < 2 ^ 63) : stateOf (fun _ => 0) = OdoDrive.Rng200.start ∧ Fits OdoDrive.Rng200.start (.call now room) :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, nofun, hn⟩

end OdoDrive.Core.Rng200
