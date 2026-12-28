-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Answers

/-!
# The lists that hand something to the controller

A transfer writes the ring of its lane, from the link back to the first entry. A command writes its input context, and then
the command ring in the same way.
-/

namespace OdoDrive.Xhci

variable {c : Config} {t : Trace} {J : Plan} {s : State}

/-! ## Words -/

theorem bit_command {type cycle : Nat} (e n : Nat) : bit (last type 0 cycle + 2 ^ 16 * e + 2 ^ 24 * n) 0 = bit cycle 0 := by
  unfold bit last; rw [Nat.testBit_zero, Nat.testBit_zero]; congr 1; apply propext; omega

theorem bit_last {type flags cycle : Nat} (hf : flags % 2 = 0) (n : Nat := 0) : bit (last type flags cycle + 2 ^ 24 * n) 0 = bit cycle 0 := by
  unfold bit last; rw [Nat.testBit_zero, Nat.testBit_zero]; congr 1; apply propext; omega

theorem bit_turned {cycle : Nat} (h : cycle ≤ 1) : bit (1 - cycle) 0 = !bit cycle 0 := by
  rcases (by omega : cycle = 0 ∨ cycle = 1) with rfl | rfl <;> decide

theorem kind_plain {type flags cycle : Nat} (h1 : type < 64) (h2 : flags % 65536 + cycle < 1024) : kind (last type flags cycle) = type :=
  (kind_of h1 h2)

/-- The link that the driver writes leads back to the first entry, and then the other cycle bit counts. -/
theorem link_leads {at_ r cycle : Nat} (hc : cycle ≤ 1) (hr : r % 16 = 0) :
    Leads at_ r (!bit cycle 0) (bit cycle 0) (low r) (high r) 0 (last 6 2 (1 - cycle)) := by
  have k : kind (last 6 2 (1 - cycle)) = 6 := kind_plain (by decide) (by omega)
  refine ⟨?_, by rw [k]; decide, ?_⟩
  · rw [← bit_turned hc]; exact bit_last (n := 0) rfl
  · rw [ite_eq_left k]
    refine ⟨wide_aligned 4 rfl (by decide) hr, ?_⟩
    rcases (by omega : cycle = 0 ∨ cycle = 1) with rfl | rfl <;> decide

/-- Any other entry leads to the next one. -/
theorem entry_leads {at_ a b d type flags cycle : Nat} (hc : cycle ≤ 1) (h1 : type < 64) (h2 : flags % 65536 + 1 < 1024) (hf : flags % 2 = 0)
    (h0 : type ≠ 0) (h6 : type ≠ 6) : Leads at_ (at_ + 16) (bit cycle 0) (bit cycle 0) a b d (last type flags cycle) := by
  have k : kind (last type flags cycle) = type := kind_plain h1 (by omega)
  refine ⟨bit_last (n := 0) hf, by rw [k]; exact h0, ?_⟩
  rw [k, ite_eq_right h6]; exact ⟨rfl, rfl⟩

/-- Even one that is a link: it leads to the next one. -/
theorem skip_leads {at_ cycle : Nat} (hc : cycle ≤ 1) (hr : at_ % 16 = 0) :
    Leads at_ (at_ + 16) (bit cycle 0) (bit cycle 0) (low (at_ + 16)) (high (at_ + 16)) 0 (last 6 0 cycle) := by
  have k : kind (last 6 0 cycle) = 6 := kind_plain (by decide) (by omega)
  refine ⟨bit_last (n := 0) rfl, by rw [k]; decide, ?_⟩
  rw [ite_eq_left k]
  refine ⟨wide_aligned 4 rfl (by decide) (by omega), ?_⟩
  rcases (by omega : cycle = 0 ∨ cycle = 1) with rfl | rfl <;> decide

/-! ## A request of a lane -/

theorem Plan.put_put (J : Plan) (n l : Nat) (g g' : Stage) (y y' : Bool) : (J.put n l g y).put n l g' y' = J.put n l g' y' := by
  unfold Plan.put
  congr 1
  · funext m k; simp only; split <;> rfl
  · funext m k; simp only; split <;> rfl

theorem Plan.put_ring (J : Plan) (n l : Nat) (g : Stage) (y : Bool) : (J.put n l g y).ring n l = g ∧ (J.put n l g y).turn n l = y :=
  ⟨ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩⟩

theorem ring_aligned (z : c.Sizes) (n l : Nat) : c.ring n l % 16 = 0 := by
  have := z.aligned.2.2
  unfold Config.ring; omega

/-- The link of a lane's ring is written first. -/
theorem Does.lane_link (z : c.Sizes) {n l cycle : Nat} (hn : 1 ≤ n ∧ n ≤ c.slots) (hl : l < 3) (hc : cycle ≤ 1) (idle : J.ring n l = .idle)
    (turn : J.turn n l = bit cycle 0) (free : J.Gives → n = J.slot → ¬ J.Names l) :
    Does c J (J.put n l .linked (J.turn n l)) t [.store (c.ring n l + 16 * links l) (link (c.ring n l) cycle) 3] :=
  .lane z hn hl (Nat.le_refl _) (.inl ⟨idle, rfl⟩) (fun h => rung_link (links_pos l).1 (idle ▸ h.shows.lanes n l hn.1 hn.2 hl) (by
      rw [turn]; exact link_leads hc (ring_aligned z n l)))
    (fun _ _ s => spot_link (idle ▸ s)) free

/-- Then an entry between. -/
theorem Does.lane_middle (z : c.Sizes) {n l i a b d e : Nat} (hn : 1 ≤ n ∧ n ≤ c.slots) (hl : l < 3) (hi : 1 ≤ i ∧ i < links l) {y : Bool}
    (free : J.Gives → n = J.slot → ¬ J.Names l) :
    Does c (J.put n l .linked y) (J.put n l .linked y) t [.store (c.ring n l + 16 * i) [a, b, d, e] 3] := by
  have := Does.lane (J := J.put n l .linked y) (t := t) (a := a) (b := b) (d := d) (e := e) (last := 3) z hn hl (Nat.le_of_lt hi.2) (g := .linked) (y := y)
    (.inr ⟨(J.put_ring ..).1, hi.2⟩) (fun h => ?_) (fun a' y' s => ?_) free
  · rwa [Plan.put_put] at this
  · have := h.shows.lanes n l hn.1 hn.2 hl
    rw [(J.put_ring ..).1, (J.put_ring ..).2] at this
    exact rung_middle hi this
  · rw [(J.put_ring ..).1, (J.put_ring ..).2] at s
    exact s

/-- And the first entry last. -/
theorem Does.lane_first (z : c.Sizes) {n l a b d e : Nat} (hn : 1 ≤ n ∧ n ≤ c.slots) (hl : l < 3) {y : Bool}
    (free : J.Gives → n = J.slot → ¬ J.Names l) (k : Leads (c.ring n l) (c.ring n l + 16) y y a b d e)
    (more : ∀ i, 1 ≤ i → i < links l → Cell t (c.ring n l + 16 * i) (Leads (c.ring n l + 16 * i) (c.ring n l + 16 * i + 16) y y)) :
    Does c (J.put n l .linked y) (J.put n l .full (!y)) t [.store (c.ring n l) [a, b, d, e] 3] := by
  have := Does.lane (J := J.put n l .linked y) (t := t) (i := 0) (a := a) (b := b) (d := d) (e := e) (last := 3) z hn hl (Nat.zero_le _) (g := .full) (y := !y)
    (.inr ⟨(J.put_ring ..).1, (links_pos l).1⟩) (fun h => ?_) (fun a' y' s => ?_) free
  · rwa [Plan.put_put] at this
  · have := h.shows.lanes n l hn.1 hn.2 hl
    rw [(J.put_ring ..).1, (J.put_ring ..).2] at this
    exact rung_first (links_pos l).1 this k more
  · rw [(J.put_ring ..).1, (J.put_ring ..).2] at s
    exact spot_first s

/-- **A control transfer is written.** -/
theorem does_control (z : c.Sizes) {n cycle setup : Nat} (data : Option Span) (hn : 1 ≤ n ∧ n ≤ c.slots) (hc : cycle ≤ 1)
    (idle : J.ring n 0 = .idle) (turn : J.turn n 0 = bit cycle 0) (free : J.Gives → n = J.slot → ¬ J.Names 0) :
    Does c J (J.put n 0 .full (!J.turn n 0)) t (control (c.ring n 0) cycle setup data) := by
  have al := ring_aligned z n 0
  have go : ∀ (x1 x2 x3 y1 y2 y3 w1 w2 w3 k1 f1 k2 f2 e0 : Nat), (∀ a, Leads a (a + 16) (bit cycle 0) (bit cycle 0) x1 x2 x3 (last k1 f1 cycle)) →
      (∀ a, Leads a (a + 16) (bit cycle 0) (bit cycle 0) y1 y2 y3 (last k2 f2 cycle)) →
      Leads (c.ring n 0) (c.ring n 0 + 16) (bit cycle 0) (bit cycle 0) w1 w2 w3 e0 →
      Does c J (J.put n 0 .full (!J.turn n 0)) t [.store (c.ring n 0 + 48) (link (c.ring n 0) cycle) 3,
        .store (c.ring n 0 + 32) [x1, x2, x3, last k1 f1 cycle] 3, .store (c.ring n 0 + 16) [y1, y2, y3, last k2 f2 cycle] 3,
        .store (c.ring n 0) [w1, w2, w3, e0] 3] := by
    intro x1 x2 x3 y1 y2 y3 w1 w2 w3 k1 f1 k2 f2 e0 l2 l1 l0
    refine (Does.lane_link z hn (by decide) hc idle turn free).cons ?_
    refine (Does.lane_middle (i := 2) z hn (by decide) (by decide) free).cons ?_
    refine (Does.lane_middle (i := 1) z hn (by decide) (by decide) free).cons ?_
    refine Does.lane_first z hn (by decide) free (by rw [turn]; exact l0) fun i h1 h2 => ?_
    have h2 : i < 3 := h2
    rw [turn]
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · exact cell_same (l1 _)
    · exact cell_other (by omega) (cell_same (l2 _))
  unfold control
  cases data with
  | some b =>
    exact go _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => entry_leads hc (by decide) (by decide) rfl (by decide) (by decide))
      (fun _ => entry_leads hc (by decide) (by decide) rfl (by decide) (by decide)) (entry_leads hc (by decide) (by decide) rfl (by decide) (by decide))
  | none =>
    exact go _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ => entry_leads hc (by decide) (by decide) rfl (by decide) (by decide))
      (fun _ => entry_leads hc (by decide) (by decide) rfl (by decide) (by decide)) (skip_leads hc al)

/-- **A wait for a report is written.** -/
theorem does_interrupt (z : c.Sizes) {n l cycle : Nat} (b : Span) (hn : 1 ≤ n ∧ n ≤ c.slots) (hl : l < 3 ∧ l ≠ 0) (hc : cycle ≤ 1)
    (idle : J.ring n l = .idle) (turn : J.turn n l = bit cycle 0) (free : J.Gives → n = J.slot → ¬ J.Names l) :
    Does c J (J.put n l .full (!J.turn n l)) t (interrupt (c.ring n l) cycle b) := by
  have one : links l = 1 := ite_eq_right hl.2
  have first := Does.lane_link (t := t) z hn hl.1 hc idle turn free
  rw [one] at first
  refine first.cons ?_
  refine Does.lane_first z hn hl.1 free ?_ fun i h1 h2 => by omega
  rw [turn]; exact entry_leads hc (by decide) (by decide) rfl (by decide) (by decide)

/-! ## The input context of a command -/

/-- The input context of the slot names these lanes only, with their rings as the plan has them. -/
def Listed (c : Config) (J : Plan) (kind slot : Nat) (t : Trace) : Prop :=
  ∀ flags e, t.Word (c.input slot + 4) flags → 1 ≤ e → e < 32 → bit flags e →
    ∃ lane, (lane < 3 ∧ (lane = 0 ↔ kind ≠ 12)) ∧ Cell t (c.input slot + (e + 1) * c.context) fun _ _ d e' =>
      wide (d / 16 * 16) e' = c.ring slot lane ∧ bit d 0 = J.turn slot lane

/-- A store into the input context of a slot, while no command is at work. -/
theorem Does.input (z : c.Sizes) {x a b d e n i : Nat} (hx : x = c.input n + 16 * i) (hn : 1 ≤ n ∧ n ≤ c.slots) (hi : i < 192) (idle : J.stage = .idle) :
    Does c J J t [.store x [a, b, d, e] 3] := by
  rw [show x = c.base + 16 * (256 * n + i) by rw [hx]; unfold Config.input; omega]
  exact .context z hn (.inl ⟨by rw [idle]; decide, by omega, by omega⟩) fun g => by have := g.1; rw [idle] at this; cases this

theorem does_endpoint (z : c.Sizes) {x n i lane interval type packet cycle : Nat} (hx : x = c.input n + 16 * i) (hn : 1 ≤ n ∧ n ≤ c.slots)
    (hi : i < 191) (idle : J.stage = .idle) : Does c J J t (c.endpoint x n lane interval type packet cycle) :=
  (Does.input (i := i) z hx hn (by omega) idle).cons (Does.input (i := i + 1) z (by omega) hn (by omega) idle)

/-- What an endpoint's context says of its ring. -/
theorem endpoint_ring (z : c.Sizes) {n l cycle : Nat} (hc : cycle ≤ 1) :
    wide ((low (c.ring n l) + cycle) / 16 * 16) (high (c.ring n l)) = c.ring n l ∧ bit (low (c.ring n l) + cycle) 0 = bit cycle 0 := by
  have := ring_aligned z n l
  constructor
  · unfold wide low high; omega
  · unfold bit low; rw [Nat.testBit_zero, Nat.testBit_zero]; congr 1; apply propext; omega

theorem bit_one (e : Nat) : Nat.testBit 1 e = decide (0 = e) := Nat.testBit_two_pow (n := 0)

/-- The flags of an Add for two endpoints. -/
theorem flags_two {a b e : Nat} (ha : 1 ≤ a ∧ a < b) (he : 1 ≤ e) (h : bit (low (1 + 2 ^ a + 2 ^ b)) e = true) : e = a ∨ e = b := by
  have s1 : (2 : Nat) ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) ha.2
  have s0 : (2 : Nat) ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha.1
  have s2 : (2 : Nat) ^ a * 2 ≤ 2 ^ b := by rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) ha.2
  have e1 : 1 + 2 ^ a + 2 ^ b = 2 ^ b * 1 + (2 ^ a * 1 + 1) := by omega
  unfold bit low at h
  rw [e1, Nat.testBit_mod_two_pow, Nat.two_pow_add_eq_or_of_lt (by omega), Nat.two_pow_add_eq_or_of_lt (by omega), Nat.testBit_or, Nat.testBit_or,
    Nat.mul_one, Nat.mul_one, Nat.testBit_two_pow, Nat.testBit_two_pow, bit_one] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

theorem flags_one {a e : Nat} (ha : 1 ≤ a) (he : 1 ≤ e) (h : bit (low (1 + 2 ^ a + 0)) e = true) : e = a := by
  have s0 : (2 : Nat) ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have e1 : 1 + 2 ^ a + 0 = 2 ^ a * 1 + 1 := by omega
  unfold bit low at h
  rw [e1, Nat.testBit_mod_two_pow, Nat.two_pow_add_eq_or_of_lt (by omega), Nat.testBit_or, Nat.mul_one, Nat.testBit_two_pow, bit_one] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  omega

/-- **The input context is written.** -/
theorem does_contexts (z : c.Sizes) (hs : s.kind = 11 ∨ s.kind = 12 ∨ s.kind = 13 → 1 ≤ s.slot ∧ s.slot ≤ c.slots)
    (two : s.kind = 12 → s.shape.first.good ∧ (s.shape.second.number = 0 ∨ s.shape.second.good ∧ s.shape.second.number ≠ s.shape.first.number))
    (cyc : ∀ k, (s.lanes k).cycle ≤ 1) (idle : J.stage = .idle) (turns : ∀ l, l < 3 → J.turn s.slot l = bit (s.lanes (4 * s.slot + l)).cycle 0) :
    Does c J J t (contexts c s) ∧ (s.kind = 11 ∨ s.kind = 12 ∨ s.kind = 13 → Listed c J s.kind s.slot (added (contexts c s) ++ t)) := by
  have ctx := z.context
  obtain ⟨m, hm, hm'⟩ : ∃ m, c.context = 16 * m ∧ (m = 2 ∨ m = 4) := by rcases ctx with h | h; exact ⟨2, h, .inl rfl⟩; exact ⟨4, h, .inr rfl⟩
  have place : ∀ e, (e + 1) * c.context = 16 * ((e + 1) * m) := fun e => by rw [hm, Nat.mul_left_comm]
  have small : ∀ e, e < 32 → (e + 1) * m < 191 := fun e he => by rcases hm' with rfl | rfl <;> omega
  have ring : ∀ l, l < 3 → ∀ {x : Nat} {t : Trace} {a b : Nat}, Cell (.store x [a, b, low (c.ring s.slot l) + (s.lanes (4 * s.slot + l)).cycle, high (c.ring s.slot l)] 3 :: t) x
      fun _ _ d e' => wide (d / 16 * 16) e' = c.ring s.slot l ∧ bit d 0 = J.turn s.slot l := fun l hl => by
    intro x t a b
    refine cell_same ?_
    rw [turns l hl]; exact endpoint_ring z (cyc _)
  unfold contexts
  simp only
  by_cases h11 : s.kind = 11
  · rw [ite_eq_left h11, h11]
    have hs := hs (.inl h11)
    constructor
    · refine ((Does.input (i := m) z (by omega) hs (by omega) idle).append (does_endpoint (i := 2 * m) z (by omega) hs (by omega) idle)).append
        (Does.input (i := 0) z rfl hs (by omega) idle)
    · intro _ flags e hf h1 h2 h3
      have hf := (Trace.word_stored (k := 1) (by simp)).mp hf
      simp at hf
      subst hf
      have e1 : e = 1 := flags_one (a := 1) (by decide) h1 (by exact h3)
      subst e1
      refine ⟨0, by decide, ?_⟩
      exact cell_other (by omega) (cell_other (by omega) (ring 0 (by decide)))
  rw [ite_eq_right h11]
  by_cases h13 : s.kind = 13
  · rw [ite_eq_left h13, h13]
    have hs := hs (.inr (.inr h13))
    constructor
    · exact (does_endpoint (i := 2 * m) z (by omega) hs (by omega) idle).append (Does.input (i := 0) z rfl hs (by omega) idle)
    · intro _ flags e hf h1 h2 h3
      have hf := (Trace.word_stored (k := 1) (by simp)).mp hf
      simp at hf
      subst hf
      have e1 : e = 1 := by
        unfold bit at h3
        rw [show 2 = 2 ^ 1 from rfl, Nat.testBit_two_pow] at h3
        exact (of_decide_eq_true h3).symm
      subst e1
      refine ⟨0, by decide, ?_⟩
      exact cell_other (by omega) (cell_other (by omega) (ring 0 (by decide)))
  rw [ite_eq_right h13]
  by_cases h12 : s.kind = 12
  · rw [ite_eq_left h12, h12]
    have hs := hs (.inr (.inl h12))
    obtain ⟨⟨f1, f2⟩, two⟩ := two h12
    have p1 := place s.shape.first.number
    have q1 := small _ f2
    by_cases h0 : s.shape.second.number = 0
    · rw [ite_eq_left h0, ite_eq_left h0]
      constructor
      · exact (((Does.input (i := m) z (by omega) hs (by omega) idle).append (does_endpoint z (by rw [p1]) hs q1 idle)).append .nil).append
          (Does.input (i := 0) z rfl hs (by omega) idle)
      · intro _ flags e hf h1 h2 h3
        have hf := (Trace.word_stored (k := 1) (by simp)).mp hf
        simp at hf
        subst hf
        have e1 := flags_one (by omega) h1 h3
        subst e1
        refine ⟨1, by decide, ?_⟩
        have : 2 ≤ (s.shape.first.number + 1) * m := by rcases hm' with rfl | rfl <;> omega
        exact cell_other (by omega) (cell_other (by omega) (ring 1 (by decide)))
    · rw [ite_eq_right h0, ite_eq_right h0]
      obtain ⟨⟨g1, g2⟩, ne⟩ := two.resolve_left h0
      have p2 := place s.shape.second.number
      have q2 := small _ g2
      constructor
      · exact (((Does.input (i := m) z (by omega) hs (by omega) idle).append (does_endpoint z (by rw [p1]) hs q1 idle)).append
          (does_endpoint z (by rw [p2]) hs q2 idle)).append (Does.input (i := 0) z rfl hs (by omega) idle)
      · intro _ flags e hf h1 h2 h3
        have hf := (Trace.word_stored (k := 1) (by simp)).mp hf
        simp at hf
        subst hf
        have e1 : e = s.shape.first.number ∨ e = s.shape.second.number := by
          by_cases lt : s.shape.first.number < s.shape.second.number
          · exact flags_two ⟨by omega, lt⟩ h1 h3
          · refine (flags_two (a := s.shape.second.number) (b := s.shape.first.number) ⟨by omega, by omega⟩ h1 ?_).symm
            rwa [show 1 + 2 ^ s.shape.second.number + 2 ^ s.shape.first.number = 1 + 2 ^ s.shape.first.number + 2 ^ s.shape.second.number by omega]
        have a1 : 2 ≤ (s.shape.first.number + 1) * m := by rcases hm' with rfl | rfl <;> omega
        have a2 : 2 ≤ (s.shape.second.number + 1) * m := by rcases hm' with rfl | rfl <;> omega
        have a3 : (s.shape.first.number + 1) * m + 2 ≤ (s.shape.second.number + 1) * m ∨
          (s.shape.second.number + 1) * m + 2 ≤ (s.shape.first.number + 1) * m := by rcases hm' with rfl | rfl <;> omega
        rcases e1 with rfl | rfl
        · refine ⟨1, by decide, ?_⟩
          exact cell_other (by omega) (cell_other (by omega) (cell_other (by omega) (cell_other (by omega) (ring 1 (by decide)))))
        · refine ⟨2, by decide, ?_⟩
          exact cell_other (by omega) (cell_other (by omega) (ring 2 (by decide)))
  · rw [ite_eq_right h12]
    exact ⟨.nil, fun h => by omega⟩

/-- The plan with a command at work. -/
def Plan.sent (J : Plan) (kind slot : Nat) : Plan := { J with stage := .full, cycle := !J.cycle, kind, slot }

/-- **A command is written.** -/
theorem does_send (z : c.Sizes) (hk : 9 ≤ s.kind ∧ s.kind ≤ 15) (hc : s.cycle ≤ 1) (ht : s.slot ≤ c.slots)
    (hs : s.kind = 11 ∨ s.kind = 12 ∨ s.kind = 13 → 1 ≤ s.slot)
    (two : s.kind = 12 → s.shape.first.good ∧ (s.shape.second.number = 0 ∨ s.shape.second.good ∧ s.shape.second.number ≠ s.shape.first.number))
    (cyc : ∀ k, (s.lanes k).cycle ≤ 1) (idle : J.stage = .idle) (cycle : J.cycle = bit s.cycle 0)
    (turns : ∀ l, l < 3 → J.turn s.slot l = bit (s.lanes (4 * s.slot + l)).cycle 0)
    (free : s.kind = 11 ∨ s.kind = 12 ∨ s.kind = 13 → ∀ l, l < 3 → (l = 0 ↔ s.kind ≠ 12) → J.ring s.slot l = .idle) :
    Does c J (J.sent s.kind s.slot) t (send c s).2 := by
  have al := z.aligned.2.2
  have hz := z.slots
  obtain ⟨d1, listed⟩ := does_contexts (t := t) z (fun h => ⟨hs h, ht⟩) two cyc idle turns
  have kl := kind_last (flags := 0) (cycle := s.cycle) (show s.kind < 64 by omega) (by omega) (show s.slot < 256 by omega) (target_small s)
  unfold send command
  simp only
  refine d1.append ?_
  generalize added (contexts c s) ++ t = u at listed
  generalize (if s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15 then 0 else c.input s.slot) = p
  have second : Does c J { J with stage := .linked, cycle := J.cycle, kind := s.kind, slot := s.slot } u
      [.store (c.base + 2048 + 16 * 1) (link (c.base + 2048) s.cycle) 3] :=
    .command z (Nat.le_refl 1) (.inl ⟨idle, rfl⟩) (fun h => rung_link (Nat.le_refl 1) (idle ▸ h.shows.command) (by
      rw [cycle]; exact link_leads hc (by omega))) (fun _ _ s => spot_link (idle ▸ s)) nofun
  refine second.cons ?_
  have third : Does c { J with stage := .linked, cycle := J.cycle, kind := s.kind, slot := s.slot } (J.sent s.kind s.slot)
      (added [.store (c.base + 2048 + 16 * 1) (link (c.base + 2048) s.cycle) 3] ++ u)
      [.store (c.base + 2048 + 16 * 0) [low p, high p, 0, last s.kind 0 s.cycle + 2 ^ 16 * s.target + 2 ^ 24 * s.slot] 3] := by
    refine .command (kind := s.kind) (slot := s.slot) (g := .full) (y := !J.cycle) z (by decide) (.inr ⟨rfl, by decide⟩) (fun h => ?_)
      (fun _ _ s => spot_first s) (fun _ h => ?_)
    · refine rung_first (Nat.le_refl 1) h.shows.command ⟨?_, ?_, ?_⟩ fun i h1 h2 => by omega
      · rw [cycle]; exact bit_command _ _
      · rw [kl.1]; omega
      · rw [kl.1, ite_eq_right (by omega)]; exact ⟨rfl, rfl⟩
    · refine ⟨rfl, kl.1, kl.2, fun gives => ⟨hs gives, ?_⟩⟩
      rintro J' rfl
      refine ⟨fun lane names => free gives lane names.1 names.2, fun flags e hf h1 h2 h3 => ?_⟩
      have hs := hs gives
      have hf : Trace.Word (.store (c.base + 2048 + 16 * 1) (link (c.base + 2048) s.cycle) 3 :: u) (c.input s.slot + 4) flags := hf
      rw [Trace.word_apart (by unfold Config.input; simp only [link, List.length_cons, List.length_nil]; omega)] at hf
      obtain ⟨l, h4, h5⟩ := listed gives flags e hf h1 h2 h3
      exact ⟨l, h4, cell_other (by unfold Config.input; omega) h5⟩
  refine third.cons (.slight z ?_)
  simp only [List.forall_mem_cons]
  refine ⟨?_, nofun⟩
  rintro e ⟨⟩
  exact ⟨by decide, by decide, by decide, .inr (.inr (.inr ⟨0, by decide, rfl⟩))⟩

end OdoDrive.Xhci
