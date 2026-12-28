-- SPDX-License-Identifier: MIT
import OdoDrive.Plain.Refinement
import OdoDrive.Pl011.Driver.Impl
import OdoDrive.Pl011.Driver.Spec

/-!
# The driver of a serial port: the core does what the specification says

`Is` says all that is known of the memory in the middle of a call. Each small function of the core takes one `Is` to the next, and each larger one ends with
the answer of the function of the specification that has the same name.
-/

namespace OdoDrive.Core.Pl011

open OdoDrive.Core.Plain
open OdoDrive.Core.Actions (Listed)
open OdoDrive.Pl011 (Config State Answer Offer configOf offerOf stateOf newsOf toldOf Fits)

/-- The words that no part of a step changes: the configuration, the offer and what the driver is told. -/
def Fixed (j : Nat) : Prop := 8 ≤ j ∧ j < 16 ∨ 23 ≤ j ∧ j < 68

/-- **All that is known of the memory in the middle of a call.** -/
structure Is (w : Nat → UInt64) (m : M) (s : State) (e : Nat) (l : List Action) (n : List OdoDrive.Pl011.News) : Prop where
  /-- What stays has stayed. -/
  fixed : ∀ j, Fixed j → m.words j = w j
  /-- There is an answer. -/
  answer : m.words 68 = 1
  /-- The state. -/
  state : stateOf m.words = s
  /-- The actions. -/
  draft : Draft m 96 e l
  /-- The news. -/
  news : newsOf m.words = n
  /-- The bytes have room. -/
  count : (w 24).toNat ≤ 32

/-- How a call ends: with this answer. -/
structure Ends (w : Nat → UInt64) (m : M) (a : Answer) : Prop where
  /-- What stays has stayed. -/
  fixed : ∀ j, Fixed j → m.words j = w j
  /-- There is an answer. -/
  answer : m.words 68 = 1
  /-- The state. -/
  state : stateOf m.words = a.1
  /-- The actions. -/
  listed : Listed m a.2.1
  /-- The news. -/
  news : newsOf m.words = a.2.2

variable {w : Nat → UInt64} {m : M} {s : State} {e : Nat} {l : List Action} {n : List OdoDrive.Pl011.News}

theorem offer_congr {v v' : Nat → UInt64} (h : ∀ j, 23 ≤ j → j < 68 → v' j = v j) (c : (v 24).toNat ≤ 32) : offerOf v' = offerOf v := by
  unfold offerOf
  rw [h 23 (by decide) (by decide), h 24 (by decide) (by decide)]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  rw [h _ (by omega) (by omega)]

theorem state_parts {v v' : Nat → UInt64} (h : ∀ j, 16 ≤ j → j < 23 → v' j = v j) (o : offerOf v' = offerOf v) : stateOf v' = stateOf v := by
  unfold stateOf
  rw [o, h 16 (by decide) (by decide), h 17 (by decide) (by decide), h 18 (by decide) (by decide), h 19 (by decide) (by decide), h 20 (by decide) (by decide),
    h 21 (by decide) (by decide), h 22 (by decide) (by decide)]

theorem config_congr {v v' : Nat → UInt64} (h : ∀ j, Fixed j → v' j = v j) : configOf v' = configOf v := by
  have f := fun j (h1 : 8 ≤ j) (h2 : j < 16) => h j (.inl ⟨h1, h2⟩)
  unfold configOf
  rw [f 8 (by decide) (by decide), f 9 (by decide) (by decide), f 10 (by decide) (by decide), f 11 (by decide) (by decide), f 12 (by decide) (by decide),
    f 13 (by decide) (by decide)]

theorem news_congr {v v' : Nat → UInt64} (h : ∀ j, 69 ≤ j → j < 73 → v' j = v j) : newsOf v' = newsOf v := by
  unfold newsOf
  rw [h 69 (by decide) (by decide), h 70 (by decide) (by decide), h 71 (by decide) (by decide), h 72 (by decide) (by decide)]

theorem Is.offer (h : Is w m s e l n) : offerOf m.words = offerOf w := offer_congr (fun j h1 h2 => h.fixed j (.inr ⟨h1, h2⟩)) h.count

/-! ## The state -/

/-- One word of the state. -/
theorem Is.word (h : Is w m s e l n) {i v : UInt64} {hi : i.toNat < (200 : UInt64).toNat} {s' : State} (hk : 16 ≤ i.toNat ∧ i.toNat < 23)
    (st : { stateOf (m.set i v hi).words with offer := (stateOf m.words).offer } = s') : Is w (m.set i v hi) s' e l n := by
  have o : ∀ j, j ≠ i.toNat → (m.set i v hi).words j = m.words j := fun j hj => by rw [Mem.words_set, ite_eq_right hj]
  exact {
    fixed := fun j hj => (o j (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
    answer := (o 68 (by omega)).trans h.answer
    state := by
      rw [← st]
      have : (stateOf (m.set i v hi).words).offer = (stateOf m.words).offer :=
        offer_congr (fun j h1 _ => o j (by omega)) (by rw [h.fixed 24 (by unfold Fixed; omega)]; exact h.count)
      rw [← this]
    draft := h.draft.same fun j h1 _ => o j (by omega)
    news := by rw [news_congr fun j h1 _ => o j (by omega)]; exact h.news
    count := h.count }

section fields

variable (h : Is w m s e l n) {v : UInt64} {x : Nat} (hx : v.toNat = x)
include h hx

theorem Is.phase : Is w (m.set 16 v (by decide)) { s with phase := x } e l n := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.asks : Is w (asking m v) { s with asking := x } e l n := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.until_ : Is w (m.set 18 v (by decide)) { s with until_ := x } e l n := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.left : Is w (m.set 20 v (by decide)) { s with left := x } e l n := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.now : Is w (m.set 21 v (by decide)) { s with now := x } e l n := h.word (by decide) (by rw [← h.state, ← hx]; rfl)
theorem Is.wake : Is w (wake m v) { s with wake := x } e l n := h.word (by decide) (by rw [← h.state, ← hx]; rfl)

end fields

theorem Is.waits (h : Is w m s e l n) {v : UInt64} {x : Bool} (hx : decide (v = 1) = x) : Is w (m.set 19 v (by decide)) { s with waits := x } e l n :=
  h.word (by decide) (by rw [← h.state, ← hx]; rfl)

section reading

variable (h : Is w m s e l n)
include h

theorem Is.g_phase : (m.words 16).toNat = s.phase := by rw [← h.state]; rfl
theorem Is.g_asking : (m.words 17).toNat = s.asking := by rw [← h.state]; rfl
theorem Is.g_until : (m.words 18).toNat = s.until_ := by rw [← h.state]; rfl
theorem Is.g_waits : m.words 19 = 1 ↔ s.waits = true := by rw [← h.state]; exact decide_eq_true_iff.symm
theorem Is.g_left : (m.words 20).toNat = s.left := by rw [← h.state]; rfl
theorem Is.g_now : (m.words 21).toNat = s.now := by rw [← h.state]; rfl
theorem Is.g_wake : (m.words 22).toNat = s.wake := by rw [← h.state]; rfl
theorem Is.g_more : m.words 23 = 1 ↔ s.offer.more = true := by rw [← h.state]; exact decide_eq_true_iff.symm
theorem Is.g_count : (m.words 24).toNat = s.offer.bytes.length := by rw [← h.state]; simp [stateOf, offerOf]
theorem Is.g_byte {i : Nat} (hi : i < s.offer.bytes.length) : (m.words (32 + i)).toNat = s.offer.bytes[i] := by
  simp only [← h.state, stateOf, offerOf, List.getElem_map, List.getElem_range]
theorem Is.length : s.offer.bytes.length ≤ 32 := by rw [← h.g_count, h.fixed 24 (by unfold Fixed; omega)]; exact h.count

theorem Is.c_depth : (m.words 8).toNat = (configOf w).depth := by rw [h.fixed 8 (by unfold Fixed; omega)]; rfl
theorem Is.c_whole : (m.words 9).toNat = (configOf w).whole := by rw [h.fixed 9 (by unfold Fixed; omega)]; rfl
theorem Is.c_fraction : (m.words 10).toNat = (configOf w).fraction := by rw [h.fixed 10 (by unfold Fixed; omega)]; rfl
theorem Is.c_drain : (m.words 11).toNat = (configOf w).drain := by rw [h.fixed 11 (by unfold Fixed; omega)]; rfl
theorem Is.c_settle : (m.words 12).toNat = (configOf w).settle := by rw [h.fixed 12 (by unfold Fixed; omega)]; rfl
theorem Is.c_refill : (m.words 13).toNat = (configOf w).refill := by rw [h.fixed 13 (by unfold Fixed; omega)]; rfl

end reading

/-! ## Actions and news -/

/-- Only words of the list and of the news have changed. -/
theorem Is.acts (h : Is w m s e l n) {m' : M} {e' : Nat} {l' : List Action} {n' : List OdoDrive.Pl011.News} (d : Draft m' 96 e' l')
    (o : ∀ j, 2 ≤ j → j < 69 → m'.words j = m.words j) (nw : newsOf m'.words = n') : Is w m' s e' l' n' where
  fixed j hj := (o j (by unfold Fixed at hj; omega) (by unfold Fixed at hj; omega)).trans (h.fixed j hj)
  answer := (o 68 (by decide) (by decide)).trans h.answer
  state := (state_parts (fun j h1 h2 => o j (by omega) (by omega)) (offer_congr (fun j h1 h2 => o j (by omega) (by omega))
    (by rw [h.fixed 24 (by unfold Fixed; omega)]; exact h.count))).trans h.state
  draft := d
  news := nw
  count := h.count

section actions

variable (h : Is w m s e l n) {p : UInt64} (he : p.toNat = e)
include h he

theorem Is.write {r v : UInt64} {hp : p.toNat + 3 ≤ (200 : UInt64).toNat} {R V : Nat} (hr : r.toNat = R) (hv : v.toNat = V) (bR : R < 2 ^ 32) (bV : V < 2 ^ 32) :
    Is w (write m p r v hp) s (e + 3) (l ++ [.write R V]) n := by
  have pl := h.draft.place
  exact h.acts (h.draft.write he hr hv bR bV) (fun j _ h2 => put_apart (by omega))
    ((news_congr fun j _ h2 => put_apart (by omega)).trans h.news)

theorem Is.read {r : UInt64} {hp : p.toNat + 3 ≤ (200 : UInt64).toNat} {R : Nat} (hr : r.toNat = R) (bR : R < 2 ^ 32) :
    Is w (read m p r hp) s (e + 3) (l ++ [.read R]) n := by
  have pl := h.draft.place
  exact h.acts (h.draft.read he hr bR) (fun j _ h2 => put_apart (by omega))
    ((news_congr fun j _ h2 => put_apart (by omega)).trans h.news)

/-- The list is over. -/
theorem Is.finish {a : Answer} (ha : (s, l, n) = a) : Ends w (finish m 96 p (by decide)) a := by
  subst ha
  have x : Is w (OdoDrive.Core.Plain.finish m 96 p (by decide)) s e l n := h.acts (h.draft.same fun j h1 _ => by rw [finish_words, ite_eq_right (by omega), ite_eq_right (by omega)])
    (fun j h1 _ => by rw [finish_words, ite_eq_right (by omega), ite_eq_right (by omega)])
    (by rw [news_congr fun j h1 _ => by rw [finish_words, ite_eq_right (by omega), ite_eq_right (by omega)]]; exact h.news)
  exact ⟨x.fixed, x.answer, x.state, h.draft.listed rfl he (by decide), x.news⟩

end actions

theorem Is.quiet (h : Is w m s 96 l n) {a : Answer} (ha : (s, l, n) = a) : Ends w (quiet m) a := h.finish rfl ha

theorem Is.ask (h : Is w m s 96 [] n) {r : UInt64} {R : Nat} (hr : r.toNat = R) (bR : R < 2 ^ 32) {a : Answer} (ha : (s, [.read R], n) = a) :
    Ends w (ask m r) a := (h.read rfl hr bR).finish rfl ha

/-- News of what was sent. -/
theorem Is.sent (h : Is w m s 96 [] n) {c : UInt64} {C : Nat} (hc : c.toNat = C) : Is w ((m.set 69 1 (by decide)).set 70 c (by decide)) s 96 [] [.sent C] :=
  h.acts (draft_nil _ (by decide)) (fun j _ h2 => by simp only [Mem.words_set, UInt64.reduceToNat]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    (by rw [← hc]; rfl)

/-! ## Sending -/

theorem byte_toNat (v : UInt64) : (v % 256).toNat = v.toNat % 256 := by rw [UInt64.toNat_mod]; rfl

theorem send_ends (h : Is w m s 96 [] n) (hr : m.rounds = 0) {count mask : UInt64} {C : Nat} (hc : count.toNat = C) (le : C ≤ s.offer.bytes.length) (h32 : count.toNat ≤ 32)
    (bm : mask.toNat < 2 ^ 32) {a : Answer}
    (ha : (s, (s.offer.bytes.take C).map (fun b => .write OdoDrive.Pl011.data (b % 256)) ++
      (if mask.toNat = 0 then [] else [.write OdoDrive.Pl011.interrupts mask.toNat]), n) = a) :
    Ends w (send m count mask h32) a ∧ (send m count mask h32).rounds ≤ 32 := by
  subst ha
  unfold send
  refine loop_rule
    (inv := fun left done k _ m' => (k = mask ∧ left.toNat + done.toNat = C ∧ m'.rounds + left.toNat ≤ 32) ∧
      Is w m' s (96 + 3 * done.toNat) ((s.offer.bytes.take done.toNat).map (fun b => .write OdoDrive.Pl011.data (b % 256))) n)
    (result := fun r => Ends w r _ ∧ r.rounds ≤ 32) ?_ ?_ _ _ _ _ _ _ ?_
  · intro left done k _ m' h0 known ⟨⟨i1, i2, i3⟩, i4⟩
    obtain ⟨hl, e1⟩ := less h0
    have hd : done.toNat ≤ 32 := by omega
    obtain ⟨p1, p2, p3⟩ := byte_place hd
    have lt : done.toNat < s.offer.bytes.length := by omega
    refine ⟨⟨i1, by rw [e1, p3]; omega, by show m'.rounds + 1 + _ ≤ 32; omega⟩, ?_⟩
    have g : Is w m'.tick s _ _ n := ⟨i4.fixed, i4.answer, i4.state, ⟨i4.draft.place, i4.draft.holds, i4.draft.fits⟩, i4.news, i4.count⟩
    rw [p3, List.take_add_one, List.getElem?_eq_getElem lt, List.map_append]
    refine g.write p2 (lit 0) ?_ (by decide) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 256 < 2 ^ 32))
    rw [byte_toNat, Mem.get_eq, p1, g.g_byte lt]
  · intro done k _ m' known ⟨⟨i1, i2, i3⟩, i4⟩
    subst i1
    have i2 : 0 + done.toNat = C := i2
    have i3 : m'.rounds + 0 ≤ 32 := i3
    rw [Nat.zero_add] at i2
    obtain ⟨p1, p2, p3⟩ := byte_place (n := done) (by omega)
    subst i2
    have z : k = 0 ↔ k.toNat = 0 := eq_iff
    by_cases c : k = 0
    · dsimp only
      rw [ite_eq_left c, ite_eq_left (z.mp c), List.append_nil]
      exact ⟨i4.finish p2 rfl, i3⟩
    · dsimp only
      rw [ite_eq_right c, ite_eq_right (mt z.mpr c)]
      exact ⟨(i4.write p2 (lit 0x38) rfl (by decide) bm).finish (by exact sum_toNat p2 (show (3 : UInt64).toNat = 3 from rfl) (by omega)) rfl, i3⟩
  · refine ⟨⟨rfl, by simpa using hc, by show m.rounds + _ ≤ 32; omega⟩, ?_⟩
    simpa using h

theorem close_ends (h : Is w m s 96 [] n) (hr : m.rounds = 0) (hf : (configOf w).refill < 2 ^ 62) (hn : s.now < 2 ^ 63) {room at_ : UInt64} {R W : Nat}
    (hR : room.toNat = R) (hW : at_.toNat = W) (h32 : (m.get 24 (by decide)).toNat ≤ 32) :
    Ends w (close m room at_ h32) (OdoDrive.Pl011.finish (configOf w) { s with wake := W } R) ∧ (close m room at_ h32).rounds ≤ 32 := by
  have ct := h.g_count
  have end_ : (m.words 21 + m.words 13).toNat = s.now + (configOf w).refill := sum_toNat h.g_now h.c_refill (by omega)
  have wk : (if at_ ≤ m.words 21 + m.words 13 then at_ else m.words 21 + m.words 13).toNat = min W (s.now + (configOf w).refill) := min_toNat hW end_
  have le : m.get 24 (by decide) ≤ room ↔ s.offer.bytes.length ≤ R := by rw [UInt64.le_iff_toNat_le, Mem.get_eq, ← hR, ← ct]; rfl
  unfold close OdoDrive.Pl011.finish
  dsimp only
  by_cases c : s.offer.bytes.length ≤ R
  · rw [dite_eq_left (le.mpr c)]
    have mn : min R s.offer.bytes.length = s.offer.bytes.length := Nat.min_eq_right c
    by_cases d : s.offer.more = true
    · rw [ite_eq_left (show m.get 23 (by decide) = 1 from h.g_more.mpr d)]
      refine send_ends ((((h.asks (lit 0)).waits (x := true) rfl).sent ct).wake wk) hr ct (Nat.le_refl _) _ (by split <;> decide) ?_
      simp only [mn, d, Mem.get_eq, UInt64.reduceToNat, h.g_waits]
      cases s.waits <;> simp
    · rw [ite_eq_right (show ¬ m.get 23 (by decide) = 1 from mt h.g_more.mp d)]
      refine send_ends ((((h.asks (lit 0)).waits (x := false) rfl).sent ct).wake hW) hr ct (Nat.le_refl _) _ (by split <;> decide) ?_
      simp only [mn, d, Mem.get_eq, UInt64.reduceToNat, h.g_waits]
      cases s.waits <;> simp
  · rw [dite_eq_right (mt le.mp c)]
    have mn : min R s.offer.bytes.length = R := Nat.min_eq_left (by omega)
    have lt : R < s.offer.bytes.length := by omega
    refine send_ends ((((h.asks (lit 0)).waits (x := true) rfl).sent hR).wake wk) hr hR (by show R ≤ s.offer.bytes.length; omega) _ (by split <;> decide) ?_
    simp only [mn, Mem.get_eq, UInt64.reduceToNat, h.g_waits, lt]
    cases s.waits <;> simp

/-! ## A call -/

theorem settings_ends (h : Is w m s 96 [] n) (b1 : (configOf w).whole < 2 ^ 16) (b2 : (configOf w).fraction < 64) {a : Answer}
    (ha : (s, OdoDrive.Pl011.setting (configOf w), n) = a) : Ends w (settings m) a :=
  ((((((((((h.write (lit 96) (lit 0x2c) (lit 0) (by decide) (by decide) (hp := by decide)).write (lit 99) (lit 0x48) (lit 0) (by decide) (by decide)
    (hp := by decide)).write (lit 102) (lit 0x24) h.c_whole (by decide) (by omega) (hp := by decide)).write (lit 105) (lit 0x28) h.c_fraction (by decide) (by omega)
    (hp := by decide)).write (lit 108) (lit 0x2c) (lit 0x70) (by decide) (by decide) (hp := by decide)).write (lit 111) (lit 0x34) (lit 0x10) (by decide) (by decide)
    (hp := by decide)).write (lit 114) (lit 0x38) (lit 0x50) (by decide) (by decide) (hp := by decide)).write (lit 117) (lit 0x44) (lit 0x7ff) (by decide) (by decide)
    (hp := by decide)).write (lit 120) (lit 0x30) (lit 0xf01) (by decide) (by decide) (hp := by decide)).finish (lit 123) ha)

theorem call_ends (h : Is w m s 96 [] n) (hn : n = []) (now : UInt64) (b1 : now.toNat < 2 ^ 63) (b2 : (configOf w).drain < 2 ^ 62) (b3 : (configOf w).whole < 2 ^ 16)
    (b4 : (configOf w).fraction < 64) : Ends w (call m now) (OdoDrive.Pl011.call (configOf w) { s with now := now.toNat }) := by
  subst hn
  have g := h.now (v := now) rfl
  unfold call OdoDrive.Pl011.call
  dsimp only
  to_nat [h.g_phase, h.g_until]
  by_cases p0 : s.phase = 0
  · rw [ite_eq_left p0, ite_eq_left p0]
    exact ((((g.asks (lit 1)).phase (lit 1)).until_ (sum_toNat rfl h.c_drain (by omega))).write (lit 96) (lit 0x38) (lit 0) (by decide) (by decide)
      (hp := by decide)).read (lit 99) (lit 0x18) (by decide) (hp := by decide) |>.finish (lit 102) rfl
  rw [ite_eq_right p0, ite_eq_right p0]
  by_cases p1 : s.phase = 1
  · rw [ite_eq_left p1, ite_eq_left p1]
    exact (g.asks (lit 1)).ask (lit 0x18) (by decide) rfl
  rw [ite_eq_right p1, ite_eq_right p1]
  by_cases p2 : s.phase = 2
  · rw [ite_eq_left p2, ite_eq_left p2]
    by_cases c : s.until_ ≤ now.toNat
    · rw [ite_eq_left c, ite_eq_left c]
      exact settings_ends ((((g.asks (lit 0)).phase (lit 3)).waits (x := false) rfl).wake rfl) b3 b4 rfl
    · rw [ite_eq_right c, ite_eq_right c]
      exact ((g.asks (lit 0)).wake h.g_until).quiet rfl
  · rw [ite_eq_right p2, ite_eq_right p2]
    exact (((g.asks (lit 2)).left (lit 64)).write (lit 96) (lit 0x44) (lit 0x7d0) (by decide) (by decide) (hp := by decide)).read (lit 99) (lit 0x18) (by decide)
      (hp := by decide) |>.finish (lit 102) rfl

/-! ## What the port says -/

theorem set_eq {v p : UInt64} (k : Nat) (h : p.toNat = 2 ^ k) : set v p = bit v.toNat k := by
  unfold set bit
  rw [Nat.testBit_eq_decide_div_mod_eq, ← h]
  congr 1
  rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; rfl

theorem drained_ends (h : Is w m s 96 [] []) (b1 : s.now < 2 ^ 63) (b2 : (configOf w).settle < 2 ^ 62) (v : UInt64) :
    Ends w (drained m v) (if ¬ bit v.toNat 3 ∨ s.until_ ≤ s.now then
      ({ s with phase := 2, asking := 0, until_ := s.now + (configOf w).settle, wake := s.now + (configOf w).settle }, [.write OdoDrive.Pl011.control 0], [])
      else ({ s with asking := 0, wake := min s.until_ (s.now + (configOf w).settle) }, [], [])) := by
  have nx : (m.words 21 + m.words 12).toNat = s.now + (configOf w).settle := sum_toNat h.g_now h.c_settle (by omega)
  unfold drained
  dsimp only
  have t : (set v 8 && decide (m.get 21 (by decide) < m.get 18 (by decide))) = true ↔ ¬ (¬ bit v.toNat 3 ∨ s.until_ ≤ s.now) := by
    rw [set_eq (v := v) (p := 8) 3 rfl, Bool.and_eq_true, decide_eq_true_eq]
    to_nat [h.g_now, h.g_until]
    simp only [not_or, Decidable.not_not, Nat.not_le]
  by_cases c : ¬ bit v.toNat 3 ∨ s.until_ ≤ s.now
  · rw [ite_eq_left c, ite_eq_right (fun x => t.mp x c)]
    exact ((((h.asks (lit 0)).phase (lit 2)).until_ nx).wake nx).write (lit 96) (lit 0x30) (lit 0) (by decide) (by decide) (hp := by decide) |>.finish (lit 99) rfl
  · rw [ite_eq_right c, ite_eq_left (t.mpr c)]
    exact ((h.asks (lit 0)).wake (min_toNat h.g_until nx)).quiet rfl

theorem heard_ends (h : Is w m s 96 [] []) (v : UInt64) :
    Ends w (heard m v) ({ s with asking := 2 }, [.read OdoDrive.Pl011.flags], [.heard (OdoDrive.Pl011.heard v.toNat)]) := by
  have g : Is w (((m.set 69 2 (by decide)).set 70 (v % 256) (by decide)).set 71 (if set v 1024 then 2 else if set v 512 || set v 256 then 1 else 0) (by decide) |>.set 72
      (if set v 2048 then 1 else 0) (by decide)) s 96 [] [.heard (OdoDrive.Pl011.heard v.toNat)] := by
    refine h.acts (draft_nil _ (by decide)) (fun j _ h2 => by
      simp only [Mem.words_set, UInt64.reduceToNat]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]) ?_
    show [OdoDrive.Pl011.News.heard ⟨(v % 256).toNat, OdoDrive.Pl011.qualityOf (if set v 1024 then 2 else if set v 512 || set v 256 then 1 else 0),
      decide ((if set v 2048 then (1 : UInt64) else 0) = 1)⟩] = _
    unfold OdoDrive.Pl011.heard
    rw [set_eq (v := v) (p := 1024) 10 rfl, set_eq (v := v) (p := 512) 9 rfl, set_eq (v := v) (p := 256) 8 rfl, set_eq (v := v) (p := 2048) 11 rfl, byte_toNat]
    rw [show bits v.toNat 0 8 = v.toNat % 256 by unfold bits; rw [Nat.pow_zero, Nat.div_one]]
    cases bit v.toNat 10 <;> cases bit v.toNat 9 <;> cases bit v.toNat 8 <;> cases bit v.toNat 11 <;> rfl
  exact (g.asks (lit 2)).ask (lit 0x18) (by decide) rfl

theorem looked_ends (h : Is w m s 96 [] []) (hr : m.rounds = 0) (hf : (configOf w).refill < 2 ^ 62) (hn : s.now < 2 ^ 63) (ha : s.asking = 2) (v : UInt64)
    (h32 : (m.get 24 (by decide)).toNat ≤ 32) :
    Ends w (looked m v h32) (OdoDrive.Pl011.value (configOf w) s v.toNat) ∧ (looked m v h32).rounds ≤ 32 := by
  have t : (!set v 16 && decide (0 < m.get 20 (by decide))) = true ↔ ¬ bit v.toNat 4 ∧ 0 < s.left := by
    rw [set_eq (v := v) (p := 16) 4 rfl, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_true]
    to_nat [h.g_left]
  have wk : (if set v 16 then never else m.get 21 (by decide)).toNat = if bit v.toNat 4 then OdoDrive.Pl011.never else s.now := by
    rw [set_eq (v := v) (p := 16) 4 rfl]; exact pick_toNat rfl h.g_now
  have z : m.get 24 (by decide) = 0 ↔ s.offer.bytes.length = 0 := by to_nat [h.g_count]
  unfold looked OdoDrive.Pl011.value
  dsimp only
  rw [ite_eq_right (show ¬ s.asking = 1 by omega), ite_eq_left ha]
  by_cases c : ¬ bit v.toNat 4 ∧ 0 < s.left
  · rw [ite_eq_left (t.mpr c), ite_eq_left c]
    exact ⟨((h.asks (lit 3)).left (pred_toNat h.g_left c.2)).ask (lit 0) (by decide) rfl, by show m.rounds ≤ 32; omega⟩
  rw [ite_eq_right (mt t.mp c), ite_eq_right c]
  by_cases c0 : s.offer.bytes.length = 0
  · rw [ite_eq_left (z.mpr c0), ite_eq_left c0]
    exact close_ends h hr hf hn (lit 0) wk h32
  rw [ite_eq_right (mt z.mp c0), ite_eq_right c0, set_eq (v := v) (p := 128) 7 rfl]
  by_cases c7 : bit v.toNat 7 = true
  · rw [ite_eq_left c7, ite_eq_left c7]
    exact close_ends h hr hf hn h.c_depth wk h32
  · rw [ite_eq_right c7, ite_eq_right c7]
    exact ⟨((h.wake wk).asks (lit 4)).ask (lit 0x3c) (by decide) rfl, by show m.rounds ≤ 32; omega⟩

theorem value_ends (h : Is w m s 96 [] []) (hr : m.rounds = 0) (hf : (configOf w).refill < 2 ^ 62) (hn : s.now < 2 ^ 63) (hs : (configOf w).settle < 2 ^ 62) (v : UInt64)
    (h32 : (m.get 24 (by decide)).toNat ≤ 32) :
    Ends w (value m v h32) (OdoDrive.Pl011.value (configOf w) s v.toNat) ∧ (value m v h32).rounds ≤ 32 := by
  unfold value
  dsimp only
  simp only [show ∀ k : UInt64, m.get 17 (by decide) = k ↔ s.asking = k.toNat from fun k => by rw [eq_iff, Mem.get_eq]; exact ⟨h.g_asking.symm.trans, h.g_asking.trans⟩,
    UInt64.reduceToNat]
  by_cases a1 : s.asking = 1
  · rw [ite_eq_left a1]
    unfold OdoDrive.Pl011.value
    rw [ite_eq_left a1]
    refine ⟨drained_ends h hn hs v, ?_⟩
    unfold drained; dsimp only; split <;> (show m.rounds ≤ 32; omega)
  rw [ite_eq_right a1]
  by_cases a2 : s.asking = 2
  · rw [ite_eq_left a2]; exact looked_ends h hr hf hn a2 v h32
  rw [ite_eq_right a2]
  unfold OdoDrive.Pl011.value
  rw [ite_eq_right a1, ite_eq_right a2]
  by_cases a3 : s.asking = 3
  · rw [ite_eq_left a3, ite_eq_left a3]
    exact ⟨heard_ends h v, by show m.rounds ≤ 32; omega⟩
  rw [ite_eq_right a3, ite_eq_right a3]
  by_cases a4 : s.asking = 4
  · rw [ite_eq_left a4, ite_eq_left a4, set_eq (v := v) (p := 32) 5 rfl]
    refine close_ends (s := s) (W := s.wake) h hr hf hn (pick_toNat ?_ rfl) h.g_wake h32
    have e : (m.words 8 / 8).toNat = (configOf w).depth / 8 := by rw [UInt64.toNat_div, h.c_depth]; rfl
    show (m.words 8 - m.words 8 / 8).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e, h.c_depth]; exact Nat.div_le_self _ _)), e, h.c_depth]
  · rw [ite_eq_right a4, ite_eq_right a4]
    exact ⟨h.quiet rfl, by show m.rounds ≤ 32; omega⟩

/-! ## A step -/

theorem fits_iff (m : M) (told : OdoDrive.Told Offer) :
    (fits m = true ∧ m.get 24 (by decide) ≤ 32) ∧ (match told with | .call now _ => now < 2 ^ 63 | .value _ _ => True) ↔ Fits (configOf m.words) (stateOf m.words) told := by
  have c : (stateOf m.words).offer.bytes.length = (m.words 24).toNat := by simp [stateOf, offerOf]
  unfold fits Fits
  rw [c]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  to_nat []
  simp only [and_assoc]
  exact Iff.rfl

theorem step_ends {told : OdoDrive.Told Offer} (hr : m.rounds = 0) (ht : toldOf m.words = some told) (hf : Fits (configOf m.words) (stateOf m.words) told) :
    Ends m.words (step m) (OdoDrive.Pl011.step (configOf m.words) (stateOf m.words) told) ∧ (step m).rounds ≤ 32 := by
  obtain ⟨g1, g2⟩ := (fits_iff m told).mpr hf
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -⟩ := id hf
  have c32 : (m.words 24).toNat ≤ 32 := UInt64.le_iff_toNat_le.mp g1.2
  have start : Is m.words ((m.set 68 1 (by decide)).set 69 0 (by decide)) (stateOf m.words) 96 [] [] := by
    have o : ∀ j, j ≠ 68 → j ≠ 69 → ((m.set 68 1 (by decide)).set 69 0 (by decide)).words j = m.words j := fun j h1 h2 => by
      simp only [Mem.words_set, UInt64.reduceToNat]
      rw [ite_eq_right h2, ite_eq_right h1]
    exact {
      fixed := fun j hj => by unfold Fixed at hj; exact o j (by omega) (by omega)
      answer := rfl
      state := state_parts (fun j h1 h2 => o j (by omega) (by omega)) (offer_congr (fun j h1 h2 => o j (by omega) (by omega)) c32)
      draft := draft_nil _ (by decide)
      news := rfl
      count := c32 }
  unfold step
  dsimp only
  rw [dite_eq_left g1]
  unfold toldOf at ht
  by_cases k0 : m.words 64 = 0
  · rw [ite_eq_left k0] at ht
    cases ht
    have g2 : m.words 65 < 9223372036854775808 := UInt64.lt_iff_toNat_lt.mpr g2
    rw [ite_eq_left (show m.get 64 (by decide) = 0 from k0), ite_eq_left (show m.get 65 (by decide) < 9223372036854775808 from g2)]
    refine ⟨call_ends start rfl (m.words 65) (UInt64.lt_iff_toNat_lt.mp g2) f4 f2 f3, ?_⟩
    unfold call
    dsimp only
    repeat' split
    all_goals (show m.rounds ≤ 32; omega)
  rw [ite_eq_right k0] at ht
  by_cases k1 : m.words 64 = 1
  · rw [ite_eq_left k1] at ht
    cases ht
    rw [ite_eq_right (show ¬ m.get 64 (by decide) = 0 from k0), ite_eq_left (show m.get 64 (by decide) = 1 from k1)]
    exact value_ends start hr f6 f7 f5 (m.words 65) _
  · rw [ite_eq_right k1] at ht; cases ht

/-- A step that has no answer leaves a 0. -/
theorem step_refuses (hr : m.rounds = 0) (h : OdoDrive.Pl011.stepped m.words = none) : (step m).words 68 = 0 ∧ (step m).rounds = 0 := by
  have no : (m.set 68 0 (by decide)).words 68 = 0 ∧ (m.set 68 0 (by decide)).rounds = 0 := ⟨by simp, hr⟩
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
      have ht : toldOf m.words = some (.call (m.words 65).toNat (offerOf m.words)) := ite_eq_left (show m.words 64 = 0 from k)
      unfold OdoDrive.Pl011.stepped at h
      rw [ht] at h
      exact absurd ((ite_eq_left ((fits_iff m (.call (m.words 65).toNat (offerOf m.words))).mp ⟨c, UInt64.lt_iff_toNat_lt.mp b⟩)).symm.trans h) nofun
    · exact no
  · next k =>
    split
    · next k1 =>
      exfalso
      have ht : toldOf m.words = some (.value 0 (m.words 65).toNat) := (ite_eq_right (show ¬ m.words 64 = 0 from k)).trans (ite_eq_left (show m.words 64 = 1 from k1))
      unfold OdoDrive.Pl011.stepped at h
      rw [ht] at h
      exact absurd ((ite_eq_left ((fits_iff m (.value 0 (m.words 65).toNat)).mp ⟨c, trivial⟩)).symm.trans h) nofun
    · exact no

/-- What the memory says after a step. -/
noncomputable def said (m : M) : Option (Config × Answer) :=
  if m.words 68 = 1 then (OdoDrive.Actions.listIn 200 m.words).map fun l => (configOf m.words, stateOf m.words, l, newsOf m.words) else none

/-- One step, as a core. Its input is the whole memory, with anything in it. The configuration has to be as it was. -/
noncomputable def stepper : Core Unit (Nat → UInt64) (Option (Config × Answer)) where
  specification _ words := (OdoDrive.Pl011.stepped words).map fun a => (configOf words, a)
  running _ words := said (step ⟨words, 0⟩)
  rounds _ words := (step ⟨words, 0⟩).rounds
  budget _ := 32

/-- **A step keeps the promises of a core:** on any content of the memory. -/
theorem stepper_keeps : stepper.Promise := by
  have both : ∀ words : Nat → UInt64, stepper.running () words = stepper.specification () words ∧ stepper.rounds () words ≤ 32 := by
    intro words
    cases hs : OdoDrive.Pl011.stepped words with
    | none =>
      obtain ⟨r1, r2⟩ := step_refuses (m := ⟨words, 0⟩) rfl hs
      refine ⟨?_, by show (step _).rounds ≤ 32; omega⟩
      show said _ = (OdoDrive.Pl011.stepped words).map _
      unfold said; rw [r1, hs]; rfl
    | some y =>
      have hs' := hs
      unfold OdoDrive.Pl011.stepped at hs
      split at hs
      · next told ht =>
        split at hs
        · next sh =>
          cases hs
          obtain ⟨r, r'⟩ := step_ends (m := ⟨words, 0⟩) rfl ht sh
          refine ⟨?_, r'⟩
          show said _ = (OdoDrive.Pl011.stepped words).map _
          rw [hs']
          have li := r.listed.read
          simp only [UInt64.reduceToNat] at li
          unfold said
          rw [ite_eq_left r.answer, li, config_congr r.fixed, r.state, r.news]
          rfl
        · cases hs
      · cases hs
  exact ⟨fun _ i => (both i).1, fun _ i => (both i).2⟩

/-- No step forgets the time or the offer. -/
theorem step_same (c : Config) (s : State) (told : OdoDrive.Told Offer) : (OdoDrive.Pl011.step c s told).1.now = (match told with | .call now _ => now | .value _ _ => s.now) ∧
    (OdoDrive.Pl011.step c s told).1.offer = (match told with | .call _ offer => offer | .value _ _ => s.offer) := by
  cases told with
  | call now offer =>
    show (OdoDrive.Pl011.call c { s with now, offer }).1.now = now ∧ (OdoDrive.Pl011.call c { s with now, offer }).1.offer = offer
    unfold OdoDrive.Pl011.call
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  | value r v =>
    show (OdoDrive.Pl011.value c s v).1.now = s.now ∧ (OdoDrive.Pl011.value c s v).1.offer = s.offer
    unfold OdoDrive.Pl011.value
    dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl⟩

/-- **After a step the memory is still a driver's,** so the next one has an answer too: for every value of a register, and for every call at a time below 2^63. -/
theorem step_fits {words : Nat → UInt64} {told next : OdoDrive.Told Offer} (ht : toldOf words = some told) (hf : Fits (configOf words) (stateOf words) told)
    (hn : match next with | .call now _ => now < 2 ^ 63 | .value _ _ => True) :
    Fits (configOf (step ⟨words, 0⟩).words) (stateOf (step ⟨words, 0⟩).words) next := by
  obtain ⟨r, -⟩ := step_ends (m := ⟨words, 0⟩) rfl ht hf
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hf
  rw [config_congr r.fixed, r.state]
  obtain ⟨s1, s2⟩ := step_same (configOf words) (stateOf words) told
  refine ⟨f1, f2, f3, f4, f5, f6, ?_, ?_, hn⟩
  · rw [s1]
    cases told with
    | call now offer => exact f9
    | value r v => exact f7
  · rw [s2]
    unfold toldOf at ht
    split at ht
    · cases ht; exact f8
    · split at ht
      · cases ht; exact f8
      · cases ht

end OdoDrive.Core.Pl011
