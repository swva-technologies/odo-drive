-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Hears

/-!
# The xHCI driver's facts hold after the time and after a request
-/

namespace OdoDrive.Xhci

variable {c : Config} {s s' : State} {t t' : Trace} {time n n' : Nat} {loans loans' : Loans Work}

/-! ## Time -/

/-- What was said before. -/
theorem Fully.before {l : List Action} {a b : List (News Work)} (h : Says c t time n loans a n loans')
    (f : Fully c t time n loans' (s, l, b)) : Fully c t time n loans (s, l, a ++ b) := by
  obtain ⟨⟨n', l', h1, h2, h3⟩, h4⟩ := f
  exact ⟨⟨n', l', h.append h1, h2, h3⟩, h4⟩

theorem Good.later (g : Good c s t time loans) (now : Nat) :
    Good c { s with now := max now s.now } t (max now time) loans :=
  { now := by rw [g.now], kept := g.kept, told := g.told, ports := g.ports, cycles := g.cycles, idle := g.idle, still := g.still
    zero := g.zero, shut := g.shut, partly := g.partly, filled := g.filled, small := g.small, nowhere := g.nowhere, lanes := g.lanes
    control := g.control, settling := g.settling, command := g.command }

/-- The driver looks at what it waits for. -/
theorem Good.polls (g : Good c s t time loans) (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap) :
    Fully c t time n loans (poll s) ∧ (poll s).2.2 = [] := by
  unfold poll ask
  split
  · next h =>
    exact ⟨⟨⟨n, loans, .nil, id, g.stops (g.idle (by rw [h]; decide)) _ _⟩, fun h => by rcases h with h | h <;> cases h⟩, rfl⟩
  split
  · generalize OdoDrive.Xhci.later s.now 1000 = rest
    exact ⟨fully_quiet (g.waits rest _ _ _ _ _ _ _ _ _) tu rfl, rfl⟩
  · generalize (if s.phase = running then never else OdoDrive.Xhci.later s.now 1000) = rest
    exact ⟨fully_quiet (g.waits rest _ _ _ _ _ _ _ _ _) tu rfl, rfl⟩

/-- **It is now this late.** -/
theorem Good.ticks (g : Good c s t time loans) (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap)
    (now : Nat) : Fully c t (max now time) n loans (tick c s now) := by
  have g' := g.later now
  unfold tick
  simp only
  split
  · exact (g'.polls tu).1
  · next h0 =>
    have hr : s.phase = running := Decidable.byContradiction fun e => h0 (.inl (g.idle e))
    split
    · next h1 =>
      obtain ⟨h2, h3⟩ := g'.closes (.inl h1.1) none nofun n
      have h3 : Good c { s with now := max now s.now, work := 3, due := OdoDrive.Xhci.later (max now s.now) c.limit } t
          (max now time) (loans.set 0 none) :=
        { now := h3.now, kept := h3.kept, told := h3.told, ports := h3.ports, cycles := h3.cycles, idle := fun e => absurd hr e
          still := h3.still, zero := h3.zero, shut := h3.shut, partly := h3.partly, filled := h3.filled, small := h3.small
          nowhere := h3.nowhere, lanes := h3.lanes
          control := ⟨nofun, fun slot e => absurd e (g.no_control (by omega) slot)⟩
          settling := ⟨nofun, fun k e => absurd e (g.no_settling (by omega) k)⟩
          command := ⟨(by rintro (h | h) <;> cases h), nofun, fun _ => by
            obtain ⟨-, -, k3, k4, -, k6, -⟩ := g.command.1 (.inl h1.1)
            exact ⟨h1.2, k4 (by have := h1.2; omega), k3, k6 h1.2⟩⟩ }
      refine fully_fine (P := fun _ => False) h2 id h3 hr (tu (.inr hr)) ?_ spare_none
      simp only [List.forall_mem_cons]
      refine ⟨⟨by decide, ?_⟩, ⟨by decide, by aims⟩, nofun⟩
      refine ⟨?_, ?_, ?_, fun _ => ⟨4 + (1 - s.cycle), by omega, (Nat.add_assoc ..)⟩, ?_, ?_, ?_, ?_⟩ <;> intro h
      all_goals try exact absurd h (by decide)
      intro hi e; simp only [commandLow, segments, interrupters] at e hi; omega
    split
    · exact fully_fails g'
    · obtain ⟨loans', h1, h2, h3, h4, h5, h6, h7, h8⟩ := g'.gives_up n
      have tu' : (giveUp { s with now := max now s.now }).1.phase = starting ∨
          (giveUp { s with now := max now s.now }).1.phase = running →
          Turned c t (giveUp { s with now := max now s.now }).1.turn (giveUp { s with now := max now s.now }).1.lap := by
        rw [h4, h6, h7]; exact tu
      obtain ⟨p1, p2⟩ := h2.polls (n := n) tu'
      have : poll (giveUp { s with now := max now s.now }).1 = ((poll (giveUp { s with now := max now s.now }).1).1,
        (poll (giveUp { s with now := max now s.now }).1).2.1, []) := by rw [← p2]
      rw [this] at p1
      have := p1.before h1
      rwa [List.append_nil] at this

/-! ## Commands and resets -/

theorem later_le (time wait : Nat) : later time wait ≤ time + wait := Nat.min_le_left _ _

/-- A request without buffers is taken. -/
theorem says_takes (h0 : loans 0 = none) (hn : n ≤ 256 * s.serial) {q : Work} (hq : q.buffers = []) :
    Says c t time n loans [.accepted (s.fresh 0) q] (256 * s.serial + 1)
      (loans.set 0 (some ⟨s.fresh 0, q, t, time, false⟩)) := by
  refine .takes (d := driver) 0 (s.fresh 0) q h0 hn ?_ ?_ ?_ .nil <;> rw [show driver.buffers q = [] from hq]
  · exact nofun
  · exact .nil
  · exact nofun

/-- The work is open. -/
theorem Good.opens (g : Good c s t time loans) (hw : s.work = 0) (hr : s.phase = running) {work kind slot : Nat} {shape : Shape}
    {q : Work} (hq : q.buffers = []) (h : work = 2 ∨ work = 4)
    (hk : work = 2 → 9 ≤ kind ∧ kind ≤ 13 ∧ slot ≤ c.slots ∧ (kind ≠ 9 → 1 ≤ slot) ∧
      (kind = 12 → shape.first.good ∧ (shape.second.number = 0 ∨ shape.second.good)) ∧
      (kind = 11 → (s.lanes (4 * slot)).mode = 0) ∧
      (kind = 12 → (s.lanes (4 * slot + 1)).mode = 0 ∧ (s.lanes (4 * slot + 2)).mode = 0)) :
    Good c (opened c s work kind slot shape) t time (loans.set 0 (some ⟨s.fresh 0, q, t, time, false⟩)) :=
  { now := g.now, kept := g.kept, told := g.told, ports := g.ports, cycles := g.cycles, idle := fun e => absurd hr e
    still := g.still, zero := g.zero, shut := g.shut, partly := g.partly, filled := g.filled
    small := by
      have : (opened c s work kind slot shape).work = 1 ∨ (opened c s work kind slot shape).work = 2 ∨
        (opened c s work kind slot shape).work = 4 := .inr h
      rw [ite_eq_left this]
      exact ⟨_, Loans.set_self .., rfl, rfl, hq, by
        have := later_le s.now c.limit; rw [g.now] at this
        show OdoDrive.Xhci.later s.now c.limit ≤ time + c.limit; rw [g.now]; exact this⟩
    nowhere := g.nowhere
    lanes := fun k hk => by rw [Loans.set_other _ _ (by omega)]; exact g.lanes k hk
    control := ⟨fun e => (by have e : work = 5 := e; omega), fun slot e => absurd e (g.no_control (by omega) slot)⟩
    settling := ⟨fun e => (by have e : work = 6 := e; omega), fun k e => absurd e (g.no_settling (by omega) k)⟩
    command := ⟨fun e => (hk (by have e : work = 1 ∨ work = 2 := e; omega)).imp id (·.imp .inl id), fun e => (by have e : work = 1 := e; omega), fun e => (by have e : work = 3 := e; omega)⟩ }

/-! ## One lane changes -/

/-- What becomes of the work with a limit when a lane changes from `l0` to `l`, whose loan is then `x`. -/
def Turns (c : Config) (s s' : State) (key : Nat) (l0 l : Lane) (x : Option (Loan Work)) : Prop :=
  -- The lane has nothing to do with it.
  (s'.work = s.work ∧ s'.due = s.due ∧ s'.slot = s.slot ∧ key % 4 ≠ 0 ∧ l.mode ≠ 3 ∧ l0.mode ≠ 0) ∨
  -- Or it has, and there was no other.
  (s.work = 0 ∨ (s.work = 5 ∨ s.work = 6) ∧ key = 4 * s.slot) ∧
    (s'.work = 0 ∧ l.mode ≠ 2 ∧ l.mode ≠ 3 ∨
      s'.work = 5 ∧ key = 4 * s'.slot ∧ l.mode = 2 ∧ (∀ y, x = some y → s'.due ≤ y.time + c.limit) ∨
      s'.work = 6 ∧ key = 4 * s'.slot ∧ l.mode = 3)

/-- **One lane changes while the controller runs,** and its loan with it. -/
theorem Good.sets {P : Nat → Prop} (g : Good c s t time loans) (hr : s.phase = running) (k : Keeps c P t t') {key : Nat}
    (hk : 1 ≤ key) {l : Lane} {x : Option (Loan Work)} (hc : l.cycle ≤ 1) (has : l.Has c t' key x) (hp : P 128 → s.work ≠ 1)
    (others : ∀ j, j ≠ key → 1 ≤ j / 4 → j / 4 ≤ c.slots → j % 4 < 3 → ¬ P (cellOf (j / 4) (j % 4) + if j % 4 = 0 then 1 else 0))
    (e : s'.phase = s.phase ∧ s'.now = s.now ∧ s'.cycle = s.cycle ∧ s'.kind = s.kind ∧ s'.ticket = s.ticket ∧ s'.shape = s.shape)
    (m : ∀ j, s'.lanes j = if j = key then l else s.lanes j) (w : Turns c s s' key (s.lanes key) l x) :
    Good c s' t' time (loans.set key x) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  have hr' : s'.phase = running := e1.trans hr
  exact {
    now := e2.trans g.now, kept := k.kept g.kept, told := k.told g.told, ports := g.ports
    cycles := ⟨by rw [e3]; exact g.cycles.1, fun j => by rw [m]; split; exact hc; exact g.cycles.2 j⟩
    idle := fun h => absurd hr' h
    still := fun h => (by rw [hr'] at h; rcases h with h | h <;> cases h)
    zero := fun _ h => (by rw [hr'] at h; exact absurd h (by decide))
    shut := ⟨fun h => (by rw [hr'] at h; cases h), fun _ h => absurd hr' h⟩
    partly := fun h => (by rw [hr'] at h; cases h)
    filled := fun _ => k.filled _ (g.filled (.inr hr))
    small := by
      rw [Loans.set_other _ _ (show 0 ≠ key by omega)]
      rcases w with ⟨w1, w2, w3, _⟩ | ⟨w1, w2⟩
      · rw [w1, w2, e5]; exact g.small
      · rw [ite_eq_right (by omega)]; exact g.no_small (by omega)
    nowhere := by rw [m, ite_eq_right (by omega)]; exact g.nowhere
    lanes := fun j hj => by
      rw [m]
      by_cases h : j = key
      · rw [ite_eq_left h, h, Loans.set_self]; exact has
      · rw [ite_eq_right h, Loans.set_other _ _ h]; exact (g.lanes j hj).keeps k (others j h)
    control := by
      rcases w with ⟨w1, w2, w3, w4, w5, w6⟩ | ⟨w1, w2⟩
      · rw [w1, w2, w3]
        have ne : ∀ slot, 4 * slot ≠ key := fun slot => by omega
        refine ⟨fun h => ?_, fun slot h => ?_⟩
        · rw [m, ite_eq_right (ne _), Loans.set_other _ _ (ne _)]; exact g.control.1 h
        · rw [m, ite_eq_right (ne _)] at h; exact g.control.2 slot h
      · refine ⟨fun h => ?_, fun slot h => ?_⟩
        · obtain ⟨a1, a2, a3⟩ : key = 4 * s'.slot ∧ l.mode = 2 ∧ ∀ y, x = some y → s'.due ≤ y.time + c.limit := by
            rcases w2 with w2 | w2 | w2
            · omega
            · exact w2.2
            · omega
          rw [m, ite_eq_left a1.symm, ← a1, Loans.set_self]
          exact ⟨by omega, a2, a3⟩
        · rw [m] at h
          split at h
          · omega
          · next ne => have := g.control.2 slot h; omega
    settling := by
      rcases w with ⟨w1, w2, w3, w4, w5, w6⟩ | ⟨w1, w2⟩
      · rw [w1, w3]
        refine ⟨fun h => ?_, fun j h => ?_⟩
        · rw [m, ite_eq_right (by omega)]; exact g.settling.1 h
        · rw [m] at h
          split at h
          · exact absurd h w5
          · exact g.settling.2 j h
      · refine ⟨fun h => ?_, fun j h => ?_⟩
        · have a : key = 4 * s'.slot ∧ l.mode = 3 := by omega
          rw [m, ite_eq_left a.1.symm]; exact ⟨by omega, a.2⟩
        · rw [m] at h
          split at h
          · omega
          · next ne => have := g.settling.2 j h; omega
    command := by
      rcases w with ⟨w1, w2, w3, w4, w5, w6⟩ | ⟨w1, w2⟩
      · rw [w1, w3, e4, e6]
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := g.command.1 h
          refine ⟨a1, a2, a3, a4, a5, fun h => ?_, fun h => ?_⟩
          · rw [m, ite_eq_right (by omega)]; exact a6 h
          · obtain ⟨b1, b2⟩ := a7 h
            rw [m, m, ite_eq_right (by rintro rfl; exact w6 b1), ite_eq_right (by rintro rfl; exact w6 b2)]
            exact ⟨b1, b2⟩
        · obtain ⟨cy, a, b, d, x, h1, h2⟩ := g.command.2.1 h
          exact ⟨cy, a, b, d, x, h1, k.holds _ _ (by simp) (fun hx => hp hx h) h2⟩
        · rw [m, ite_eq_right (by omega)]; exact g.command.2.2 h
      · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩ }

/-! ## Transfers -/

/-- The cells of the ring of a lane. -/
def OfLane (slot lane i : Nat) : Prop := cellOf slot lane ≤ i ∧ i < cellOf slot lane + 4

theorem Fine.mono {P Q : Nat → Prop} {a : Action} (h : Fine c P a) (pq : ∀ i, P i → Q i) : Fine c Q a := by
  cases a with
  | store at_ ws last =>
    obtain ⟨h1, i, a, b, d, e, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, i, a, b, d, e, h2, h3, h4, h5, pq i h6, h7⟩
  | _ => exact h

/-- An entry of a lane's ring, by its number. -/
theorem lane_entry (z : c.Sizes) {slot lane j a b d e : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots) (hl : lane < 3) (hj : j < 4)
    (h : Entry (c.ring slot lane) j (fun start length => c.Owns slot lane ⟨start, length⟩) a b d e) {at_ : Nat}
    (ha : at_ = c.base + 16 * (cellOf slot lane + j)) :
    Fine c (fun i => i = cellOf slot lane + j) (.store at_ [a, b, d, e] 3) := by
  have hz := z.slots
  refine ⟨rfl, cellOf slot lane + j, a, b, d, e, ?_, ha, rfl, ?_, rfl, ?_⟩
  · unfold cellOf Config.cells; omega
  · unfold Okay cellOf
    simp only
    have p : (256 * slot + 192 + 4 * lane + j) / 256 = slot := by omega
    have q : (256 * slot + 192 + 4 * lane + j) % 256 = 192 + 4 * lane + j := by omega
    rw [p, q, ite_eq_right (by omega), ite_eq_left hs.2]
    refine ⟨fun h => by omega, fun _ _ => ?_⟩
    rw [show (192 + 4 * lane + j - 192) / 4 = lane by omega, show (192 + 4 * lane + j - 192) % 4 = j by omega]
    exact h
  · unfold Ring cellOf; omega

theorem lane_cell (z : c.Sizes) {slot lane j a b d e : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots) (hl : lane < 3) (hj : j < 4)
    (h : Entry (c.ring slot lane) j (fun start length => c.Owns slot lane ⟨start, length⟩) a b d e) {at_ : Nat}
    (ha : at_ = c.base + 16 * (cellOf slot lane + j)) : Fine c (OfLane slot lane) (.store at_ [a, b, d, e] 3) :=
  (lane_entry z hs hl hj h ha).mono fun i e => by unfold OfLane; omega

theorem kind_of {type flags cycle : Nat} (h1 : type < 64) (h2 : flags % 65536 + cycle < 1024) :
    kind (last type flags cycle) = type := by
  unfold kind bits last; omega

theorem ring_place (slot lane : Nat) : c.ring slot lane = c.base + 16 * cellOf slot lane := by
  unfold Config.ring cellOf; omega

theorem link_entry (z : c.Sizes) {slot lane j cycle : Nat} (hc : cycle ≤ 1) (data : Nat → Nat → Prop) :
    Entry (c.ring slot lane) j data (low (c.ring slot lane)) (high (c.ring slot lane)) 0 (last 6 2 cycle) :=
  .inr (.inl ⟨kind_of (by decide) (by omega), .inl (wide_aligned 4 rfl (by decide)
    (by have := z.aligned.2.2; unfold Config.ring; omega))⟩)

/-- An entry that only leads on to the next. -/
theorem skip_entry (z : c.Sizes) {slot lane j cycle : Nat} (hc : cycle ≤ 1) (data : Nat → Nat → Prop) :
    Entry (c.ring slot lane) j data (low (c.ring slot lane + 16)) (high (c.ring slot lane + 16)) 0 (last 6 0 cycle) :=
  .inr (.inl ⟨kind_of (by decide) (by omega), .inr (wide_aligned 4 rfl (by decide)
    (by have := z.aligned.2.2; unfold Config.ring; omega))⟩)

/-- No buffer is longer than an entry can say. -/
theorem place_short (c : Config) (slot lane length : Nat) : (c.place slot lane length).length ≤ 65536 := by
  unfold Config.place Config.window Config.share shareLength; split
  · exact Nat.le_refl _
  · simp only; split <;> omega

/-- A lane's buffer lies where it may. -/
theorem owns_place {slot lane : Nat} {b : Span} (hb : b.start = (c.place slot lane b.length).start ∧ 1 ≤ b.length ∧
    b.length ≤ (c.place slot lane b.length).length) : c.Owns slot lane b := by
  by_cases h : c.Big lane b.length
  · rw [show c.place slot lane b.length = c.window slot from ite_eq_left h] at hb
    exact .inr ⟨h.1, h.2.1, .inr (by omega)⟩
  · rw [show c.place slot lane b.length = c.share slot lane from ite_eq_right h] at hb
    exact .inl (.inr (by omega))

/-- An entry that names the buffer. -/
theorem data_entry {slot lane j type flags cycle : Nat} {b : Span} (hj : j < 3)
    (ht : type = 1 ∨ type = 3) (hf : flags % 65536 + cycle < 1024)
    (hb : b.start = (c.place slot lane b.length).start ∧ 1 ≤ b.length ∧ b.length ≤ (c.place slot lane b.length).length) :
    Entry (c.ring slot lane) j (fun start length => c.Owns slot lane ⟨start, length⟩) (low b.start) (high b.start)
      b.length (last type flags cycle) := by
  refine .inr (.inr ⟨hj, .inl ⟨by rw [kind_of (by omega) hf]; exact ht, ?_⟩⟩)
  rw [wide_low_high]
  have := place_short c slot lane b.length
  have e : bits b.length 0 17 = b.length := by unfold bits; omega
  rw [e]
  exact owns_place hb

/-- The share of a lane belongs to no other lane. -/
theorem shares_apart {slot lane slot' lane' : Nat} (hl : lane < 3) (hl' : lane' < 3) (h : slot ≠ slot' ∨ lane ≠ lane') {b b' : Span}
    (hb : b.Within (c.share slot lane)) (hb' : b'.Within (c.share slot' lane')) : b.Apart b' := by
  unfold Span.Within Config.share shareStart shareLength at *
  unfold Span.Apart
  simp only at *
  split at hb <;> split at hb' <;> omega

/-- What the lanes of one slot may use is no other slot's. -/
theorem owns_apart (z : c.Sizes) {slot lane slot' lane' : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots) (hs' : 1 ≤ slot' ∧ slot' ≤ c.slots)
    (hl : lane < 3) (hl' : lane' < 3) (h : slot ≠ slot') {b b' : Span}
    (hb : c.Owns slot lane b) (hb' : c.Owns slot' lane' b') : b.Apart b' := by
  have := z.slots
  rcases hb with hb | ⟨-, -, hb⟩ <;> rcases hb' with hb' | ⟨-, -, hb'⟩
  · exact shares_apart hl hl' (.inl h) hb hb'
  rotate_left 2
  · unfold Config.window windowLength Span.Within at *
    unfold Span.Apart
    simp only at *
    omega
  all_goals
    unfold Config.share shareStart shareLength Config.window windowLength Span.Within at *
    unfold Span.Apart
    simp only at *
    (try split at hb) <;> (try split at hb') <;> omega

/-- The large buffer of a slot is with one of its lanes at a time. -/
theorem places_apart (z : c.Sizes) {slot lane slot' lane' : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots) (hs' : 1 ≤ slot' ∧ slot' ≤ c.slots)
    (hl : lane < 3) (hl' : lane' < 3) {b b' : Span}
    (h : slot ≠ slot' ∨ lane ≠ lane' ∧ (c.Big lane b.length → ¬ c.Big lane' b'.length))
    (hb : b.start = (c.place slot lane b.length).start ∧ 1 ≤ b.length ∧ b.length ≤ (c.place slot lane b.length).length)
    (hb' : b'.start = (c.place slot' lane' b'.length).start ∧ 1 ≤ b'.length ∧ b'.length ≤ (c.place slot' lane' b'.length).length) :
    b.Apart b' := by
  rcases h with h | ⟨h, nb⟩
  · exact owns_apart z hs hs' hl hl' h (owns_place hb) (owns_place hb')
  have := z.slots
  have small : ∀ {slot lane : Nat} {b : Span}, b.start = (c.place slot lane b.length).start ∧ 1 ≤ b.length ∧
      b.length ≤ (c.place slot lane b.length).length → ¬ c.Big lane b.length → b.Within (c.share slot lane) := fun {slot lane b} hb nb => by
    rw [show c.place slot lane b.length = c.share slot lane from ite_eq_right nb] at hb; exact .inr (by omega)
  by_cases big : c.Big lane b.length
  · have w := small hb' (nb big)
    rcases owns_place hb with hb | ⟨-, -, hb⟩
    · exact shares_apart hl hl' (.inr h) hb w
    · clear nb big small
      unfold Config.share shareStart shareLength Config.window windowLength Span.Within at *
      unfold Span.Apart
      simp only at *
      split at w <;> omega
  · have w := small hb big
    rcases owns_place hb' with hb' | ⟨-, -, hb'⟩
    · exact shares_apart hl hl' (.inr h) w hb'
    · clear nb big small
      unfold Config.share shareStart shareLength Config.window windowLength Span.Within at *
      unfold Span.Apart
      simp only at *
      split at w <;> omega

theorem setup_entry {ring j setup flags cycle : Nat} (hj : j < 3) (hc : cycle ≤ 1) (hf : flags % 65536 = 64) {data : Nat → Nat → Prop} :
    Entry ring j data (low setup) (high setup) 8 (last 2 flags cycle) := by
  refine .inr (.inr ⟨hj, .inr (.inl ⟨kind_of (by decide) (by omega), ?_⟩)⟩)
  unfold bit last; rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]; omega

theorem control_fine (z : c.Sizes) {slot cycle setup : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots) (hc : cycle ≤ 1) {data : Option Span}
    (hd : ∀ b, data = some b → b.start = (c.place slot 0 b.length).start ∧ 1 ≤ b.length ∧ b.length ≤ (c.place slot 0 b.length).length) :
    ∀ a ∈ control (c.ring slot 0) cycle setup data, Fine c (OfLane slot 0) a := by
  have hp := ring_place (c := c) slot 0
  cases data with
  | none =>
    unfold control
    simp only [List.forall_mem_cons]
    exact ⟨lane_cell z hs (by decide) (j := 3) (by decide) (link_entry z (by omega) _) (by omega),
      lane_cell z hs (by decide) (j := 2) (by decide) (.inr (.inr ⟨by decide, .inr (.inr (kind_of (by decide) (by omega)))⟩)) (by omega),
      lane_cell z hs (by decide) (j := 1) (by decide) (setup_entry (by decide) hc (by decide)) (by omega),
      lane_cell z hs (by decide) (j := 0) (by decide) (skip_entry z hc _) (by omega), nofun⟩
  | some b =>
    unfold control
    simp only [List.forall_mem_cons]
    exact ⟨lane_cell z hs (by decide) (j := 3) (by decide) (link_entry z (by omega) _) (by omega),
      lane_cell z hs (by decide) (j := 2) (by decide) (.inr (.inr ⟨by decide, .inr (.inr (kind_of (by decide) (by omega)))⟩)) (by omega),
      lane_cell z hs (by decide) (j := 1) (by decide) (data_entry (by decide) (.inr rfl) (by omega) (hd b rfl)) (by omega),
      lane_cell z hs (by decide) (j := 0) (by decide) (setup_entry (by decide) hc (by decide)) (by omega), nofun⟩

theorem interrupt_fine (z : c.Sizes) {slot lane cycle : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots) (hl : lane < 3) (hc : cycle ≤ 1) {b : Span}
    (hd : b.start = (c.place slot lane b.length).start ∧ 1 ≤ b.length ∧ b.length ≤ (c.place slot lane b.length).length) :
    ∀ a ∈ interrupt (c.ring slot lane) cycle b, Fine c (OfLane slot lane) a := by
  have hp := ring_place (c := c) slot lane
  unfold interrupt
  simp only [List.forall_mem_cons]
  exact ⟨lane_cell z hs hl (j := 1) (by decide) (link_entry z (by omega) _) (by omega),
    lane_cell z hs hl (j := 0) (by decide) (data_entry (by decide) (.inl rfl) (by omega) hd) (by omega), nofun⟩

theorem Holds.first {i a b d e : Nat} (h : Holds c t i [a, b, d, e]) : Holds c t i [a, b, d] := by
  intro k v hk
  refine h k v ?_
  match k, hk with
  | 0, hk => exact hk
  | 1, hk => exact hk
  | 2, hk => exact hk

/-- A store in the middle of a list, after which nothing touches its cell. -/
theorem holds_in {P : Nat → Prop} {i last : Nat} {ws : List Nat} {l l1 l2 : List Action}
    (e : l = l1 ++ .store (c.base + 16 * i) ws last :: l2) (h : ∀ a ∈ l2, Fine c P a) (hp : ¬ P i) (hl : ws.length ≤ 4) :
    Holds c (added l ++ t) i ws := by
  rw [e, added_append, List.append_assoc]; exact holds_store h hp hl

/-- What a transfer request must be, and who has the work with a limit then. -/
structure Lends (c : Config) (s : State) (slot lane length work slot' due : Nat) (setup : Option Nat) (data : Option Span) : Prop where
  /-- The lane. -/
  place : 1 ≤ slot ∧ slot ≤ c.slots ∧ lane < 3
  /-- It is idle. -/
  mode : (s.lanes (4 * slot + lane)).mode = 1
  /-- The buffer. -/
  data : match data with
    | none => length = 0
    | some b => b.start = (c.place slot lane b.length).start ∧ 1 ≤ b.length ∧ b.length ≤ (c.place slot lane b.length).length ∧ length = b.length
  /-- The large buffer of the slot is not with its other lane. -/
  shut : c.Big lane length → ¬ s.Shut slot lane
  /-- Only the control endpoint has a setup packet. -/
  setup : setup = none ↔ lane ≠ 0
  /-- The work. -/
  work : lane ≠ 0 ∧ work = s.work ∧ slot' = s.slot ∧ due = s.due ∨
    lane = 0 ∧ s.work = 0 ∧ work = 5 ∧ slot' = slot ∧ due = later s.now c.limit

/-- **A transfer is lent its buffer.** -/
theorem Good.lends (g : Good c s t time loans) (hr : s.phase = running) (hn : n ≤ 256 * s.serial) (z : c.Sizes)
    {slot lane length work slot' due : Nat} {setup : Option Nat} {data : Option Span}
    (h : Lends c s slot lane length work slot' due setup data) (k : Keeps c (OfLane slot lane) t t')
    (hh : ∀ b, data = some b → Holds c t' (cellOf slot lane + if lane = 0 then 1 else 0) [low b.start, high b.start, b.length]) :
    let key := 4 * slot + lane
    let x : Loan Work := ⟨s.fresh key, .transfer slot lane setup data, t, time, false⟩
    Says c t time n loans [.accepted (s.fresh key) (.transfer slot lane setup data)] (s.fresh key + 1) (loans.set key (some x)) ∧
      Good c { s.set key { s.lanes key with mode := 2, cycle := 1 - (s.lanes key).cycle, ticket := s.fresh key, length } with
        serial := s.serial + 1, work, slot := slot', due } t' time (loans.set key (some x)) := by
  intro key x
  obtain ⟨h1, h2, h3, h6, h4, h5⟩ := h
  have hkey : key = 4 * slot + lane := rfl
  have hk1 : 1 ≤ key := by omega
  have free : loans key = none := (has_none (l := s.lanes key) (by rw [h2]; decide) (by rw [h2]; decide)).mp (g.lanes key hk1)
  constructor
  · refine .takes key (s.fresh key) _ free (by unfold State.fresh; omega) ?_ ?_ ?_ .nil
    · intro b hb
      cases data with
      | none => cases hb
      | some b' =>
        cases hb with
        | tail _ hb => cases hb
        | head =>
          exact owns_covered z h1.2.1 h1.2.2 (owns_place ⟨h3.1, h3.2.1, h3.2.2.1⟩)
    · cases data <;> simp [Work.buffers]
    · intro j y hy b hb b' hb'
      cases data with
      | none => cases hb
      | some d =>
        cases hb with
        | tail _ hb => cases hb
        | head =>
          by_cases hj : j = 0
          · subst hj
            have := g.small
            split at this
            · obtain ⟨y', e, hs⟩ := this
              rw [e] at hy; cases hy
              rw [show driver.buffers y.request = [] from hs.buffers] at hb'; cases hb'
            · rw [this] at hy; cases hy
          have hl := g.lanes j (by omega)
          have lent : Lent c t (j / 4) (j % 4) (s.lanes j) y := by
            by_cases m2 : (s.lanes j).mode = 2
            · obtain ⟨y', e, _, hl⟩ := (has_busy m2).mp hl; rw [e] at hy; cases hy; exact hl
            · by_cases m5 : (s.lanes j).mode = 5
              · obtain ⟨y', e, _, hl⟩ := (has_dead m5).mp hl; rw [e] at hy; cases hy; exact hl
              · rw [(has_none m2 m5).mp hl] at hy; cases hy
          obtain ⟨setup', data', e, _, hd⟩ := lent.request
          rw [e] at hb'
          cases data' with
          | none => cases hb'
          | some d' =>
            cases hb' with
            | tail _ hb' => cases hb'
            | head =>
              have ne : j ≠ key := by rintro rfl; rw [free] at hy; cases hy
              refine places_apart z ⟨h1.1, h1.2.1⟩ ⟨lent.place.1, lent.place.2.1⟩ h1.2.2 lent.place.2.2 ?_
                ⟨h3.1, h3.2.1, h3.2.2.1⟩ ⟨hd.1, hd.2.1, hd.2.2.1⟩
              by_cases es : slot = j / 4
              rotate_left
              · exact .inl es
              refine .inr ⟨by omega, fun big big' => ?_⟩
              rw [← h3.2.2.2] at big
              refine h6 big ?_
              have ho : 4 * slot + (3 - lane) = j := by have := big.2.1; have := big'.2.1; have := lent.place.2.2; have := h1.2.2; omega
              unfold State.Shut
              simp only [ho]
              exact Decidable.byContradiction fun m => by
                rw [(has_none (fun x => m (.inl x)) (fun x => m (.inr x))).mp hl] at hy; cases hy
  · refine g.sets hr k hk1 (l := { s.lanes key with mode := 2, cycle := 1 - (s.lanes key).cycle, ticket := s.fresh key, length })
      (Nat.sub_le _ _) ?_ (fun h => by unfold OfLane cellOf at h; omega) (fun j hj a1 a2 a3 hx => ?_) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun _ => rfl) ?_
    · rw [has_busy rfl]
      refine ⟨x, rfl, rfl, ?_⟩
      rw [show key / 4 = slot by omega, show key % 4 = lane by omega]
      refine ⟨h1, rfl, k.more, setup, data, rfl, h4, ?_⟩
      cases data with
      | none => exact h3
      | some b => exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2, hh b rfl⟩
    · unfold OfLane cellOf at hx
      split at hx <;> omega
    · rcases h5 with ⟨hl, h5⟩ | ⟨hl, h5, h6, h7, h8⟩
      · exact .inl ⟨h5.1, h5.2.2, h5.2.1, by omega, by simp only; decide, by rw [h2]; decide⟩
      · refine .inr ⟨.inl h5, .inr (.inl ⟨h6, ?_, rfl, ?_⟩)⟩
        · show key = 4 * slot'; omega
        · intro y hy; cases hy
          show due ≤ time + c.limit
          rw [h8, g.now]; exact later_le _ _

/-! ## Requests -/

/-- A state whose serial number is one more has the same facts. -/
theorem fully_refused (g : Good c s t time loans) (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap)
    (q : Work) : Fully c t time n loans (s, [], [.refused q]) :=
  ⟨⟨n, loans, .refuses (d := driver) q .nil, id, g⟩, tu⟩

/-- **The caller wants something.** -/
theorem Good.submits (z : c.Sizes) (g : Good c s t time loans)
    (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap) (hn : n ≤ 256 * s.serial) (q : Work) :
    Fully c t time n loans (submit c s q) := by
  have no := fun q => fully_refused (n := n) g tu q
  unfold submit
  simp only
  by_cases hr' : s.phase ≠ running ∨ tickets ≤ s.serial
  · rw [ite_eq_left hr']; exact no q
  rw [ite_eq_right hr']
  have hr : s.phase = running := Decidable.byContradiction fun h => hr' (.inl h)
  have tr := tu (.inr hr)
  cases q with
  | command kind slot shape =>
    simp only
    split
    rotate_left
    · exact no _
    next h =>
    obtain ⟨hw, ha⟩ := h
    have h0 := g.no_small (by omega)
    have says := says_takes (c := c) (t := t) (time := time) h0 hn (q := .command kind slot shape) rfl
    have hk : 9 ≤ kind ∧ kind ≤ 13 ∧ slot ≤ c.slots ∧ (kind ≠ 9 → 1 ≤ slot) ∧
        (kind = 12 → shape.first.good ∧ (shape.second.number = 0 ∨ shape.second.good)) ∧
        (kind = 11 → (s.lanes (4 * slot)).mode = 0) ∧
        (kind = 12 → (s.lanes (4 * slot + 1)).mode = 0 ∧ (s.lanes (4 * slot + 2)).mode = 0) := by
      unfold Allowed at ha
      simp only [Nat.add_zero] at ha
      replace ha := ha.2
      split at ha
      · next h9 => exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · obtain ⟨a1, a2⟩ := ha
        rcases a2 with a2 | ⟨_, a2 | a2 | a2⟩
        · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ => a2.2, by omega⟩
        · exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exact ⟨by omega, by omega, by omega, by omega, fun _ => ⟨a2.2.2.2.2.1, a2.2.2.2.2.2.imp id (·.1)⟩, by omega,
            fun _ => ⟨a2.2.2.1, a2.2.2.2.1⟩⟩
    split
    · -- Nothing is given to the controller.
      refine ⟨⟨_, _, says.append (says_closed (Loans.set_self ..) rfl (free_none rfl t)
        (fun m e => by cases e; exact Nat.zero_le _)), fun _ => by simp only; omega, ?_⟩, fun _ => tr⟩
      rw [Loans.set_set, Loans.set_same h0]
      exact g.waits _ _ _ _ _ _ _ _ _ _
    split
    · next h11 =>
      exact ⟨⟨_, _, says, fun _ => by simp only [opened]; omega, g.opens hw hr rfl (.inl rfl) fun _ => hk⟩, fun _ => tr⟩
    · have o := g.opens hw hr (work := 2) (q := .command kind slot shape) rfl (.inl rfl) fun _ => hk
      by_cases h10 : kind = 10
      · rw [ite_eq_left h10]
        obtain ⟨h3, h4⟩ := o.closes_slot z hr (.inr rfl) (hk.2.2.2.1 (by omega))
        exact ⟨⟨_, _, says, fun _ => (show 256 * s.serial + 1 ≤ 256 * (s.serial + 1) by omega), h3⟩, fun _ => h4 _ _ tr⟩
      · rw [ite_eq_right h10]
        obtain ⟨h3, h4⟩ := o.sends z hr rfl
        exact ⟨⟨_, _, says, fun _ => (show 256 * s.serial + 1 ≤ 256 * (s.serial + 1) by omega), h3⟩, fun _ => h4 _ _ tr⟩
  | reset place =>
    simp only
    split
    rotate_left
    · exact no _
    next h =>
    have h0 := g.no_small (by omega)
    have says := says_takes (c := c) (t := t) (time := time) h0 hn (q := .reset place) rfl
    refine fully_fine (P := fun _ => False) says (fun _ => (show 256 * s.serial + 1 ≤ 256 * (s.serial + 1) by omega))
      (g.opens h.1 hr rfl (.inr rfl) nofun) hr tr ?_ spare_none
    simp only [List.forall_mem_cons]
    exact ⟨fine_port g _ _, nofun⟩
  | transfer slot lane setup data =>
    have hz := z.slots
    simp only
    split
    · next setup =>
      split
      rotate_left
      · exact no _
      next h =>
      obtain ⟨⟨h1, h2, h4⟩, rfl, hw, -⟩ := h
      have hs : 1 ≤ slot ∧ slot ≤ c.slots := ⟨h1.1, h1.2.1⟩
      have cy := g.cycles.2 (4 * slot + 0)
      have fine : ∀ a ∈ (.clean ⟨(c.place slot 0 (lengthOf data)).start, lengthOf data⟩ :: OdoDrive.Xhci.control (c.ring slot 0) (s.lanes (4 * slot + 0)).cycle setup data ++
          [.write (doorbell slot) 1] : List Action), Fine c (OfLane slot 0) a := by
        rw [List.forall_mem_append, List.forall_mem_cons]
        exact ⟨⟨trivial, control_fine z hs cy fun b e => by have := h2 b e; rw [e] at this; exact this⟩, by simpa using fine_bell⟩
      obtain ⟨l1, l2⟩ := g.lends hr hn z (slot := slot) (lane := 0) (setup := some setup) (data := data) (work := 5) (slot' := slot)
        (due := OdoDrive.Xhci.later s.now c.limit) (length := lengthOf data)
        ⟨h1.imp id (·.imp id (·.1)), h1.2.2.2.1, by
          cases data with
          | none => rfl
          | some b => exact ⟨(h2 b rfl).1, (h2 b rfl).2.1, (h2 b rfl).2.2, rfl⟩, h4, by simp, .inr ⟨rfl, hw, rfl, rfl, rfl⟩⟩
        (keeps_actions fine) (by
          rintro b rfl
          refine Holds.first (e := last 3 (65536 + 32 + 4) (s.lanes (4 * slot + 0)).cycle) ?_
          have hp := ring_place (c := c) slot 0
          refine holds_in (P := fun i => i = cellOf slot 0 + 0) (last := 3) (l1 := [_, _, _]) (l2 := [_, _])
            (by rw [show c.base + 16 * (cellOf slot 0 + if 0 = 0 then 1 else 0) = c.ring slot 0 + 16 by
              rw [hp, ite_eq_left rfl]; omega]; rfl) ?_ (by simp) (by simp)
          simp only [List.forall_mem_cons]
          exact ⟨lane_entry z hs (by decide) (by decide) (setup_entry (by decide) cy (by decide)) (by omega), fine_bell, nofun⟩)
      exact ⟨⟨_, _, l1, fun _ => (show s.fresh (4 * slot + 0) + 1 ≤ 256 * (s.serial + 1) by unfold State.fresh; omega), l2⟩,
        fun _ => tr.keeps (keeps_actions fine)⟩
    · next b =>
      split
      rotate_left
      · exact no _
      next h =>
      obtain ⟨⟨h1, h2, h4⟩, h3⟩ := h
      have hs : 1 ≤ slot ∧ slot ≤ c.slots := ⟨h1.1, h1.2.1⟩
      have cy := g.cycles.2 (4 * slot + lane)
      have fine : ∀ a ∈ (.clean b :: interrupt (c.ring slot lane) (s.lanes (4 * slot + lane)).cycle b ++
          [.write (doorbell slot) (s.lanes (4 * slot + lane)).door] : List Action), Fine c (OfLane slot lane) a := by
        rw [List.forall_mem_append, List.forall_mem_cons]
        exact ⟨⟨trivial, interrupt_fine z hs h1.2.2.1 cy (h2 b rfl)⟩, by simpa using fine_bell⟩
      obtain ⟨l1, l2⟩ := g.lends hr hn z (slot := slot) (lane := lane) (setup := none) (data := some b) (work := s.work)
        (slot' := s.slot) (due := s.due) (length := b.length)
        ⟨h1.imp id (·.imp id (·.1)), h1.2.2.2.1, ⟨(h2 b rfl).1, (h2 b rfl).2.1, (h2 b rfl).2.2, rfl⟩, h4, by simp [h3],
          .inl ⟨h3, rfl, rfl, rfl⟩⟩
        (keeps_actions fine) (by
          intro b' e
          cases e
          refine Holds.first (e := last 1 (32 + 4) (s.lanes (4 * slot + lane)).cycle) ?_
          have hp := ring_place (c := c) slot lane
          refine holds_in (P := fun i => False) (last := 3) (l1 := [_, _]) (l2 := [_])
            (by rw [show c.base + 16 * (cellOf slot lane + if lane = 0 then 1 else 0) = c.ring slot lane by
              rw [hp, ite_eq_right h3]; omega]; rfl) ?_ (by simp) (by simp)
          simp only [List.forall_mem_cons]
          exact ⟨fine_bell, nofun⟩)
      exact ⟨⟨_, _, l1, fun _ => (show s.fresh (4 * slot + lane) + 1 ≤ 256 * (s.serial + 1) by unfold State.fresh; omega), l2⟩,
        fun _ => tr.keeps (keeps_actions fine)⟩
    · exact no _

end OdoDrive.Xhci
