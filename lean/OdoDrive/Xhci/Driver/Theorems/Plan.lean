-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Events

/-!
# Where the controller is while the xHCI driver works

A ring has a few entries and a link back to the first. The driver writes a ring only when the controller waits for it: then
the controller stands at the first entry or at the link, and finds that it is not its turn. `Plan` says of every ring how far
it is, and of every slot what the controller has of it. `Live` says that the controller is only where the plan has it, and
that the memory is as the plan says. Everything here is about what the rings hold and what events say, not about the
driver's state.
-/

namespace OdoDrive.Xhci

variable {c : Config} {t : Trace} {r n a : Nat} {y z : Bool}

/-! ## One ring -/

/-- How far a ring is. -/
inductive Stage where
  /-- It has no request, and the controller waits. -/
  | idle
  /-- The link is written, and the entries are being written. -/
  | linked
  /-- It has a request. -/
  | full
  deriving DecidableEq

/-- An entry that is not for a controller that looks for this cycle bit. -/
def Dark (y : Bool) (_ _ _ e : Nat) : Prop := bit e 0 ≠ y

/-- An entry at one place that leads to another, and perhaps to the other cycle bit. -/
def Leads (at_ to : Nat) (y y' : Bool) (a b _ e : Nat) : Prop :=
  bit e 0 = y ∧ kind e ≠ 0 ∧ if kind e = 6 then wide (a / 16 * 16) b = to ∧ y' = (y ^^ bit e 1) else to = at_ + 16 ∧ y' = y

/-- Where the controller can be in the ring that begins at `r` and has `n` entries and a link. The next request has the cycle
bit `z`. -/
def Spot (t : Trace) (r n : Nat) (g : Stage) (z : Bool) (a : Nat) (y : Bool) : Prop :=
  match g with
  | .idle => a = r ∧ y = z ∨ (a = r + 16 * n ∧ y = !z) ∧ Cell t a (Dark y)
  | .linked => a = r ∧ y = z ∨ a = r + 16 * n ∧ y = !z
  | .full => (∃ i, i ≤ n ∧ a = r + 16 * i ∧ y = !z) ∨ a = r + 16 * n ∧ y = z

/-- What the ring holds. -/
def Rung (t : Trace) (r n : Nat) (g : Stage) (z : Bool) : Prop :=
  match g with
  | .idle => Cell t r (Dark z)
  | .linked => Cell t r (Dark z) ∧ Cell t (r + 16 * n) (Leads (r + 16 * n) r (!z) z)
  | .full => (∀ i, i < n → Cell t (r + 16 * i) (Leads (r + 16 * i) (r + 16 * i + 16) (!z) (!z))) ∧
      Cell t (r + 16 * n) (Leads (r + 16 * n) r z (!z))

theorem Cell.last {p : Nat → Nat → Nat → Nat → Prop} (h : Cell t a p) {e : Nat} (he : t.Word (a + 12) e) : ∃ x y z, p x y z e := by
  obtain ⟨x, hx⟩ := word_exists t a
  obtain ⟨y, hy⟩ := word_exists t (a + 4)
  obtain ⟨z, hz⟩ := word_exists t (a + 8)
  exact ⟨x, y, z, h _ _ _ _ hx hy hz he⟩

theorem dark (h : Cell t a (Dark y)) {last : Nat} : ¬ Ready t a y last := fun r => by
  obtain ⟨_, _, _, h⟩ := h.last r.1; exact h r.2

theorem leads_dark {b : Nat} {y' : Bool} (h : Cell t a (Leads a b y y')) : Cell t a (Dark !y) := fun _ _ _ _ h0 h1 h2 h3 => by
  have := (h _ _ _ _ h0 h1 h2 h3).1
  unfold Dark; rw [this]; cases y <;> decide

/-- An entry leads to one place. -/
theorem leads_next {a' b : Nat} {y1 y' : Bool} (h : Cell t a (Leads a b y y')) (m : Next t a y a' y1) : a' = b ∧ y1 = y' := by
  obtain ⟨last, hr, h0, m⟩ := m
  obtain ⟨d, hd⟩ := word_exists t (a + 8)
  by_cases h6 : kind last = 6
  · rw [ite_eq_left h6] at m
    obtain ⟨⟨u, v, hu, hv, rfl⟩, rfl⟩ := m
    obtain ⟨-, -, k⟩ := h _ _ _ _ hu hv hd hr.1
    rw [ite_eq_left h6] at k
    exact ⟨k.1, k.2.symm⟩
  · rw [ite_eq_right h6] at m
    obtain ⟨_, _, _, -, -, k⟩ := h.last hr.1
    rw [ite_eq_right h6] at k
    exact ⟨m.1.trans k.1.symm, m.2.trans k.2.symm⟩

/-- And it does lead there. -/
theorem leads_step {b : Nat} {y' : Bool} (h : Cell t a (Leads a b y y')) : (∃ last, Ready t a y last) ∧ Next t a y b y' := by
  obtain ⟨u, hu⟩ := word_exists t a
  obtain ⟨v, hv⟩ := word_exists t (a + 4)
  obtain ⟨d, hd⟩ := word_exists t (a + 8)
  obtain ⟨e, he⟩ := word_exists t (a + 12)
  obtain ⟨k1, k2, k3⟩ := h _ _ _ _ hu hv hd he
  refine ⟨⟨e, he, k1⟩, e, ⟨he, k1⟩, k2, ?_⟩
  split at k3
  · next h6 => rw [ite_eq_left h6]; exact ⟨⟨u, v, hu, hv, k3.1.symm⟩, k3.2⟩
  · next h6 => rw [ite_eq_right h6]; exact k3

theorem next_ready {b : Nat} {y' : Bool} (m : Next t a y b y') : ∃ last, Ready t a y last := by
  obtain ⟨last, h, -⟩ := m; exact ⟨last, h⟩

/-- **The controller stays where it can be.** -/
theorem Spot.next {g : Stage} {b : Nat} {y' : Bool} (h : Rung t r n g z) (s : Spot t r n g z a y) (m : Next t a y b y') :
    Spot t r n g z b y' := by
  obtain ⟨last, hr⟩ := next_ready m
  cases g with
  | idle =>
    rcases s with ⟨rfl, rfl⟩ | ⟨-, s⟩
    · exact absurd hr (dark h)
    · exact absurd hr (dark s)
  | linked =>
    rcases s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hr (dark h.1)
    · exact .inl (leads_next h.2 m)
  | full =>
    rcases s with ⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases e : i = n
      · subst e; exact absurd hr (dark (leads_dark h.2))
      · obtain ⟨rfl, rfl⟩ := leads_next (h.1 i (by omega)) m
        exact .inl ⟨i + 1, by omega, by omega, rfl⟩
    · obtain ⟨rfl, rfl⟩ := leads_next h.2 m
      exact .inl ⟨0, Nat.zero_le _, rfl, rfl⟩

/-- A store elsewhere changes neither. -/
theorem Spot.other {g : Stage} {x u v w e last : Nat} (s : Spot t r n g z a y) (h : x + 16 ≤ r ∨ r + 16 * n + 16 ≤ x) :
    Spot (.store x [u, v, w, e] last :: t) r n g z a y := by
  cases g with
  | idle =>
    rcases s with s | ⟨s, s'⟩
    · exact .inl s
    · exact .inr ⟨s, cell_other (by omega) s'⟩
  | linked => exact s
  | full => exact s

theorem Rung.other {g : Stage} {x u v w e last : Nat} (s : Rung t r n g z) (h : x + 16 ≤ r ∨ r + 16 * n + 16 ≤ x) :
    Rung (.store x [u, v, w, e] last :: t) r n g z := by
  cases g with
  | idle => exact cell_other (by omega) s
  | linked => exact ⟨cell_other (by omega) s.1, cell_other (by omega) s.2⟩
  | full => exact ⟨fun i hi => cell_other (by omega) (s.1 i hi), cell_other (by omega) s.2⟩

/-- The link is written first, while the controller waits. -/
theorem rung_link {u v w e last : Nat} (hn : 1 ≤ n) (s : Rung t r n .idle z) (k : Leads (r + 16 * n) r (!z) z u v w e) :
    Rung (.store (r + 16 * n) [u, v, w, e] last :: t) r n .linked z := ⟨cell_other (by omega) s, cell_same k⟩

/-- Then the entries between. -/
theorem rung_middle {u v w e last i : Nat} (hi : 1 ≤ i ∧ i < n) (s : Rung t r n .linked z) :
    Rung (.store (r + 16 * i) [u, v, w, e] last :: t) r n .linked z := ⟨cell_other (by omega) s.1, cell_other (by omega) s.2⟩

/-- And the first entry hands all of them over. -/
theorem rung_first {u v w e last : Nat} (hn : 1 ≤ n) (s : Rung t r n .linked z) (k : Leads r (r + 16) z z u v w e)
    (more : ∀ i, 1 ≤ i → i < n → Cell t (r + 16 * i) (Leads (r + 16 * i) (r + 16 * i + 16) z z)) :
    Rung (.store r [u, v, w, e] last :: t) r n .full (!z) := by
  constructor
  · intro i hi
    rw [Bool.not_not]
    by_cases h : i = 0
    · subst h; exact cell_same k
    · exact cell_other (by omega) (more i (by omega) hi)
  · rw [Bool.not_not]; exact cell_other (by omega) s.2

theorem spot_link {t' : Trace} (s : Spot t r n .idle z a y) : Spot t' r n .linked z a y := s.imp id (·.1)

theorem spot_first {t' : Trace} (s : Spot t r n .linked z a y) : Spot t' r n .full (!z) a y := by
  rcases s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨0, Nat.zero_le _, rfl, (Bool.not_not _).symm⟩
  · exact .inr ⟨rfl, rfl⟩

/-- An entry that is written as long as the ring has no request is not for the controller. -/
theorem spot_waits {g : Stage} {i last : Nat} (h : Rung t r n g z) (s : Spot t r n g z a y) (hn : 1 ≤ n)
    (hg : g = .idle ∧ i = n ∨ g = .linked ∧ i < n) (ha : a = r + 16 * i) : ¬ Ready t a y last := by
  rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, hi⟩
  · rcases s with ⟨h1, -⟩ | ⟨-, s⟩
    · omega
    · exact dark s
  · rcases s with ⟨rfl, rfl⟩ | ⟨h1, -⟩
    · exact dark h.1
    · omega

/-! ## The plan -/

/-- How far everything is that the driver shares with the controller. -/
structure Plan where
  /-- The cycle bit of the next command. -/
  cycle : Bool
  /-- How far the command ring is. -/
  stage : Stage
  /-- The type of the command in it. -/
  kind : Nat
  /-- Its slot. -/
  slot : Nat
  /-- The cycle bit of the next request of a lane, by its slot and its number. -/
  turn : Nat → Nat → Bool
  /-- How far the ring of a lane is. -/
  ring : Nat → Nat → Stage
  /-- The controller may have the context of this slot. -/
  held : Nat → Prop

/-- How many entries the ring of a lane has before its link. -/
def links (lane : Nat) : Nat := if lane = 0 then 3 else 1

/-- The command has an input context and gives the slot's context to the controller. -/
def Plan.Gives (J : Plan) : Prop := J.stage = .full ∧ (J.kind = 11 ∨ J.kind = 12 ∨ J.kind = 13)

/-- The lanes that it names: the control endpoint, or the two others. -/
def Plan.Names (J : Plan) (lane : Nat) : Prop := lane < 3 ∧ (lane = 0 ↔ J.kind ≠ 12)

/-- The controller may be at this place. -/
def Plan.In (J : Plan) (c : Config) (t : Trace) : Place → Prop
  | .command a y => Spot t (c.base + 2048) 1 J.stage J.cycle a y
  | .transfer slot a y => ∃ lane, lane < 3 ∧ Spot t (c.ring slot lane) (links lane) (J.ring slot lane) (J.turn slot lane) a y
  | .input slot _ => J.Gives ∧ slot = J.slot
  | .context slot _ => J.held slot ∨ J.Gives ∧ slot = J.slot
  | _ => True

/-- What the memory holds. -/
structure Plan.Shows (J : Plan) (c : Config) (t : Trace) : Prop where
  /-- The command ring. -/
  command : Rung t (c.base + 2048) 1 J.stage J.cycle
  /-- The command. -/
  order : J.stage = .full → Cell t (c.base + 2048) fun _ _ _ e => Xhci.kind e = J.kind ∧ bits e 24 8 = J.slot
  /-- The rings of the lanes. -/
  lanes : ∀ slot lane, 1 ≤ slot → slot ≤ c.slots → lane < 3 →
    Rung t (c.ring slot lane) (links lane) (J.ring slot lane) (J.turn slot lane)
  /-- The lanes that a command names have no request. -/
  free : J.Gives → ∀ lane, J.Names lane → J.ring J.slot lane = .idle
  /-- The input context names only such lanes. -/
  input : J.Gives → ∀ flags e, t.Word (c.input J.slot + 4) flags → 1 ≤ e → e < 32 → bit flags e →
    ∃ lane, J.Names lane ∧ Cell t (c.input J.slot + (e + 1) * c.context) fun _ _ d e' =>
      wide (d / 16 * 16) e' = c.ring J.slot lane ∧ bit d 0 = J.turn J.slot lane

/-- The controller is where the plan has it, and the memory is as it says. -/
structure Live (c : Config) (J : Plan) (t : Trace) : Prop where
  /-- The controller. -/
  at_ : ∀ p, (hardware c.chip).At t p → J.In c t p
  /-- The memory. -/
  shows : J.Shows c t

theorem links_pos (lane : Nat) : 1 ≤ links lane ∧ links lane ≤ 3 := by unfold links; split <;> omega

theorem at_prepared (z : c.Sizes) (k : t.Kept (Allows c)) {p : (hardware c.chip).Place} (f : (hardware c.chip).At t p) : Prepared c t p := by
  induction f with
  | begins b => exact begins z k b
  | moves _ m ih => exact moves z k (ih k) m
  | stays _ _ _ ih => exact stays k.1 (ih k.2)

/-- **Where the controller goes on to,** if `command` says where it can be in the command ring. -/
theorem Plan.moves_from {J : Plan} {command : Nat → Bool → Prop} (z : c.Sizes) (k : t.Kept (Allows c))
    (lanes : ∀ slot lane, 1 ≤ slot → slot ≤ c.slots → lane < 3 → Rung t (c.ring slot lane) (links lane) (J.ring slot lane) (J.turn slot lane))
    (free : J.Gives → ∀ lane, J.Names lane → J.ring J.slot lane = .idle)
    (input : J.Gives → ∀ flags e, t.Word (c.input J.slot + 4) flags → 1 ≤ e → e < 32 → bit flags e →
      ∃ lane, J.Names lane ∧ Cell t (c.input J.slot + (e + 1) * c.context) fun _ _ d e' =>
        wide (d / 16 * 16) e' = c.ring J.slot lane ∧ bit d 0 = J.turn J.slot lane)
    (next : ∀ a y b y', command a y → Next t a y b y' → command b y')
    (first : ∀ y last, command (c.base + 2048) y → Ready t (c.base + 2048) y last → Xhci.kind last ∈ [11, 12, 13] →
      J.Gives ∧ bits last 24 8 = J.slot)
    {I : Place → Prop} (com : ∀ a y, I (.command a y) ↔ command a y) (other : ∀ p, (∀ a y, p ≠ .command a y) → (I p ↔ J.In c t p))
    {p q : Place} (f : (hardware c.chip).At t p) (i : I p) (m : (walk c.chip).Moves t p q) : I q := by
  obtain ⟨at_, told, fill, held⟩ := at_prepared z k f
  -- Only the first entry of the command ring is a command.
  have first : ∀ {a : Nat} {y : Bool} {last : Nat}, Xhci.At c (.command a y) → command a y → Ready t a y last →
      Xhci.kind last ∈ [11, 12, 13] → J.Gives ∧ bits last 24 8 = J.slot := by
    intro a y last at_ i hr hk
    obtain ⟨j, hj, rfl⟩ := at_
    obtain ⟨u, hu⟩ := word_exists t (c.base + 2048 + 16 * j)
    obtain ⟨v, hv⟩ := word_exists t (c.base + 2048 + 16 * j + 4)
    have hk' := hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    have j0 : j = 0 := by rcases command_okay fill hj hu hv hr.1 with h | h | h <;> omega
    subst j0
    exact first y last i hr hk'
  cases p <;> cases q <;> simp only [walk] at m <;> try first | exact m.elim | exact (other _ (by intro _ _ e; cases e)).mpr trivial
  case command.command a y b y' => exact (com _ _).mpr (next _ _ _ _ ((com _ _).mp i) m)
  case command.input a y slot b =>
    obtain ⟨last, hr, hk, -, rfl⟩ := m
    exact (other _ (by intro _ _ e; cases e)).mpr (first at_ ((com _ _).mp i) hr hk)
  case command.context a y slot b =>
    obtain ⟨last, _, _, hr, hk, rfl, -⟩ := m
    exact (other _ (by intro _ _ e; cases e)).mpr (.inr (first at_ ((com _ _).mp i) hr hk))
  case command.transfer a y slot b y' =>
    obtain ⟨last, low, hr, hk, ⟨u, v, hu, hv, rfl⟩, -⟩ := m
    obtain ⟨j, hj, rfl⟩ := at_
    rcases command_okay fill hj hu hv hr.1 with h | h | h <;> omega
  case input.transfer slot a slot' b y =>
    obtain ⟨rfl, size, flags, e, lo, hs, hf, h1, h2, h3, ⟨u, v, hu, hv, rfl⟩, hl, rfl⟩ := m
    obtain ⟨s1, s2, rfl⟩ := at_
    obtain ⟨given, rfl⟩ := (other _ (by intro _ _ e; cases e)).mp i
    obtain rfl := told.size hs
    obtain ⟨lane, hn, cell⟩ := input given flags e hf h1 h2 h3
    obtain ⟨u0, hu0⟩ := word_exists t (c.input J.slot + (e + 1) * c.context)
    obtain ⟨u1, hu1⟩ := word_exists t (c.input J.slot + (e + 1) * c.context + 4)
    rw [show c.input J.slot + (e + 1) * c.context + 8 + 4 = c.input J.slot + (e + 1) * c.context + 12 by omega] at hv
    refine (other _ (by intro _ _ e; cases e)).mpr ⟨lane, hn.1, ?_⟩
    rw [free given lane hn]
    exact .inl ⟨(cell _ _ _ _ hu0 hu1 hu hv).1, (cell _ _ _ _ hu0 hu1 hl hv).2⟩
  case transfer.transfer slot a y slot' b y' =>
    obtain ⟨rfl, m⟩ := m
    obtain ⟨lane, hl, i⟩ := (other _ (by intro _ _ e; cases e)).mp i
    exact (other _ (by intro _ _ e; cases e)).mpr ⟨lane, hl, i.next (lanes _ _ at_.1.1 at_.1.2 hl) m⟩

/-- **From where the plan has it the controller goes only to other such places.** -/
theorem Plan.moves {J : Plan} (z : c.Sizes) (k : t.Kept (Allows c)) (h : J.Shows c t) {p q : Place} (f : (hardware c.chip).At t p) (i : J.In c t p)
    (m : (walk c.chip).Moves t p q) : J.In c t q := by
  refine J.moves_from z k h.lanes h.free h.input (command := Spot t (c.base + 2048) 1 J.stage J.cycle) (fun _ _ _ _ s m => s.next h.command m)
    (fun y last i hr hk => ?_) (I := J.In c t) (fun _ _ => .rfl) (fun _ _ => .rfl) f i m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  have full : J.stage = .full := by
    have cm := h.command
    cases hg : J.stage with
    | full => rfl
    | idle =>
      simp only [hg] at i cm
      rcases i with ⟨-, rfl⟩ | ⟨i, -⟩
      · exact absurd hr (dark cm)
      · omega
    | linked =>
      simp only [hg] at i cm
      rcases i with ⟨-, rfl⟩ | i
      · exact absurd hr (dark cm.1)
      · omega
  obtain ⟨_, _, _, o⟩ := (h.order full).last hr.1
  exact ⟨⟨full, by omega⟩, o.2⟩

/-- How a plan holds after an event. -/
theorem live_next {J : Plan} {e : Event} (z : c.Sizes) (k : Trace.Kept (Allows c) (e :: t)) (h : J.Shows c (e :: t))
    (b : ∀ a y, (walk c.chip).Begins (e :: t) (.command a y) → J.In c (e :: t) (.command a y))
    (s : ∀ p, (hardware c.chip).At t p → ¬ (hardware c.chip).Leaves e t p → J.In c (e :: t) p) : Live c J (e :: t) := by
  refine ⟨Hardware.at_next (fun p hb => ?_) s fun p q f i m => J.moves z k h f i m, h⟩
  cases p with
  | command a y => exact b a y hb
  | array | table => trivial
  | _ => exact hb.elim

end OdoDrive.Xhci
