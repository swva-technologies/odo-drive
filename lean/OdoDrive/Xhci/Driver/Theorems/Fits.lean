-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Sends

/-!
# The driver's state and where the controller is

`Fits` says that a plan is the one that the driver's state stands for. `Works` says that a step of a controller that runs goes
from such a plan to another, and that all its stores are careful.
-/

namespace OdoDrive.Xhci

variable {c : Config} {t : Trace} {J : Plan} {s s' : State} {time : Nat} {loans : Loans Work}

/-- A lane in this mode may have a ring that is so far. -/
def Lane.Goes (l : Lane) (g : Stage) : Prop :=
  g ≠ .linked ∧ (l.mode = 0 ∨ l.mode = 1 → g = .idle) ∧ (l.mode = 2 ∨ l.mode = 3 → g = .full)

/-- The plan is the state's. -/
structure Fits (c : Config) (J : Plan) (s : State) : Prop where
  /-- The cycle bit of the next command. -/
  cycle : J.cycle = bit s.cycle 0
  /-- There is a command in the ring as long as the driver waits for its end. -/
  stage : J.stage = if s.work = 1 ∨ s.work = 3 then .full else .idle
  /-- It is the one in the state. -/
  order : s.work = 1 ∨ s.work = 3 → J.kind = s.kind ∧ J.slot = s.slot
  /-- The cycle bits of the lanes. -/
  turn : ∀ n l, n ≤ c.slots → l < 3 → J.turn n l = bit (s.lanes (4 * n + l)).cycle 0
  /-- Their rings. -/
  ring : ∀ n l, n ≤ c.slots → l < 3 → (s.lanes (4 * n + l)).Goes (J.ring n l)
  /-- A slot whose context was given to the controller is not free. -/
  held : ∀ n, n ≤ c.slots → J.held n → (s.lanes (4 * n)).mode ≠ 0
  /-- Nor is one that a command is about. -/
  given : s.work = 1 → s.kind = 12 ∨ s.kind = 13 → (s.lanes (4 * s.slot)).mode ≠ 0
  /-- Only for an Address Device is a context cleared. -/
  clears : s.work = 2 → s.kind = 11
  /-- An endpoint that sends by interrupts has no request without data. -/
  data : ∀ n l, n ≤ c.slots → l < 3 → l ≠ 0 → (s.lanes (4 * n + l)).mode = 2 → (s.lanes (4 * n + l)).length ≠ 0

/-- Nothing changed that the plan is about. -/
theorem Fits.same (f : Fits c J s) (e : s'.cycle = s.cycle ∧ s'.work = s.work ∧ s'.kind = s.kind ∧ s'.slot = s.slot ∧ s'.lanes = s.lanes) :
    Fits c J s' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := f
  constructor
  · rw [e1]; exact h1
  · rw [e2]; exact h2
  · rw [e2, e3, e4]; exact h3
  · rw [e5]; exact h4
  · rw [e5]; exact h5
  · rw [e5]; exact h6
  · rw [e2, e3, e4, e5]; exact h7
  · rw [e2, e3]; exact h8
  · rw [e5]; exact h9

/-- Without a command, one may take on other work that is none. -/
theorem Fits.takes (f : Fits c J s) (hw : s.work ≠ 1 ∧ s.work ≠ 3) (hw' : s'.work ≠ 1 ∧ s'.work ≠ 3) (h2 : s'.work = 2 → s'.kind = 11)
    (e : s'.cycle = s.cycle ∧ s'.lanes = s.lanes) : Fits c J s' where
  cycle := by rw [e.1]; exact f.cycle
  stage := by rw [f.stage, ite_eq_right (by omega), ite_eq_right (by omega)]
  order h := by omega
  turn := by rw [e.2]; exact f.turn
  ring := by rw [e.2]; exact f.ring
  held := by rw [e.2]; exact f.held
  given h := by omega
  clears := h2
  data := by rw [e.2]; exact f.data

/-- Lanes of slots that the driver does not serve do not matter. -/
theorem Fits.far (f : Fits c J s) (hw : s.work ≠ 1 ∧ s.work ≠ 3) (hw' : s'.work ≠ 1 ∧ s'.work ≠ 3 ∧ s'.work ≠ 2) (e : s'.cycle = s.cycle)
    (m : ∀ n l, n ≤ c.slots → l < 3 → s'.lanes (4 * n + l) = s.lanes (4 * n + l)) : Fits c J s' where
  cycle := by rw [e]; exact f.cycle
  stage := by rw [f.stage, ite_eq_right (by omega), ite_eq_right (by omega)]
  order h := by omega
  turn n l h1 h2 := by rw [m n l h1 h2]; exact f.turn n l h1 h2
  ring n l h1 h2 := by rw [m n l h1 h2]; exact f.ring n l h1 h2
  held n h1 := by have := m n 0 h1 (by decide); rw [Nat.add_zero] at this; rw [this]; exact f.held n h1
  given h := by omega
  clears h := by omega
  data n l h1 h2 := by rw [m n l h1 h2]; exact f.data n l h1 h2

theorem Plan.put_self (J : Plan) (n l : Nat) : J.put n l (J.ring n l) (J.turn n l) = J := by
  unfold Plan.put
  have h1 : (fun m k => if m = n ∧ k = l then J.turn n l else J.turn m k) = J.turn := by
    funext m k; split
    · next e => rw [e.1, e.2]
    · rfl
  have h2 : (fun m k => if m = n ∧ k = l then J.ring n l else J.ring m k) = J.ring := by
    funext m k; split
    · next e => rw [e.1, e.2]
    · rfl
  rw [h1, h2]

/-- One lane changes, and perhaps other work than a command ends or begins. -/
theorem Fits.sets (f : Fits c J s) {n l : Nat} (hl : l < 3) {L : Lane} {g : Stage} {y : Bool} (hy : y = bit L.cycle 0) (hg : L.Goes g)
    (h0 : l = 0 → L.mode ≠ 0) (hd : l ≠ 0 → L.mode = 2 → L.length ≠ 0) (e : s'.cycle = s.cycle)
    (work : s'.work = s.work ∧ s'.kind = s.kind ∧ s'.slot = s.slot ∨ (s.work ≠ 1 ∧ s.work ≠ 3) ∧ s'.work ≠ 1 ∧ s'.work ≠ 3 ∧ s'.work ≠ 2)
    (m : ∀ k, s'.lanes k = if k = 4 * n + l then L else s.lanes k) : Fits c (J.put n l g y) s' where
  cycle := by rw [e]; exact f.cycle
  stage := by
    show J.stage = _
    rcases work with w | w
    · rw [w.1]; exact f.stage
    · rw [f.stage, ite_eq_right (by omega), ite_eq_right (by omega)]
  order h := by
    rcases work with w | w
    · rw [w.1] at h; rw [w.2.1, w.2.2]; exact f.order h
    · omega
  turn n' l' h1 h2 := by
    rw [m]; unfold Plan.put; simp only
    by_cases e' : n' = n ∧ l' = l
    · rw [ite_eq_left e', ite_eq_left (by omega)]; exact hy
    · rw [ite_eq_right e', ite_eq_right (by omega)]; exact f.turn _ _ h1 h2
  ring n' l' h1 h2 := by
    rw [m]; unfold Plan.put; simp only
    by_cases e' : n' = n ∧ l' = l
    · rw [ite_eq_left e', ite_eq_left (by omega)]; exact hg
    · rw [ite_eq_right e', ite_eq_right (by omega)]; exact f.ring _ _ h1 h2
  held n' h1 h2 := by
    rw [m]; split
    · exact h0 (by omega)
    · exact f.held _ h1 h2
  given h1 h2 := by
    rcases work with w | w
    · rw [w.1] at h1; rw [w.2.1] at h2; rw [w.2.2, m]; split
      · exact h0 (by omega)
      · exact f.given h1 h2
    · omega
  clears h1 := by
    rcases work with w | w
    · rw [w.1] at h1; rw [w.2.1]; exact f.clears h1
    · omega
  data n' l' h1 h2 h3 := by
    rw [m]; split
    · exact hd (by omega)
    · exact f.data _ _ h1 h2 h3

/-- **A command is over,** and the lanes of its slot may have changed. -/
theorem Fits.over (f : Fits c J s) (gone : Prop) [Decidable gone] (hw : s'.work = 0) (e : s'.cycle = s.cycle)
    (lanes : ∀ n l, n ≤ c.slots → l < 3 → s'.lanes (4 * n + l) = s.lanes (4 * n + l) ∧ ¬ (gone ∧ n = J.slot) ∨
      (s'.lanes (4 * n + l)).cycle = (s.lanes (4 * n + l)).cycle ∧ (s'.lanes (4 * n + l)).mode ≠ 2 ∧ (s'.lanes (4 * n + l)).mode ≠ 3 ∧
        (gone ∧ n = J.slot ∨ J.ring n l = .idle))
    (held : ∀ n, n ≤ c.slots → (J.held n ∨ J.Gives ∧ n = J.slot) → ¬ (gone ∧ n = J.slot) → (s'.lanes (4 * n)).mode ≠ 0) :
    Fits c (J.done gone) s' where
  cycle := by rw [e]; exact f.cycle
  stage := (ite_eq_right (by omega)).symm
  order h := by omega
  turn n l h1 h2 := by
    show J.turn n l = _
    rw [f.turn n l h1 h2]
    rcases lanes n l h1 h2 with h | h
    · rw [h.1]
    · rw [h.1]
  ring n l h1 h2 := by
    unfold Plan.done; simp only
    rcases lanes n l h1 h2 with h | ⟨-, h3, h4, h5⟩
    · rw [h.1, ite_eq_right h.2]; exact f.ring n l h1 h2
    · have : (if gone ∧ n = J.slot then Stage.idle else J.ring n l) = .idle := by
        split
        · rfl
        · next ne => exact h5.resolve_left ne
      rw [this]
      exact ⟨by decide, fun _ => rfl, fun h => by omega⟩
  held n h1 h2 := held n h1 h2.1 h2.2
  given h := by omega
  clears h := by omega
  data n l h1 h2 h3 h4 := by
    rcases lanes n l h1 h2 with h | h
    · rw [h.1] at h4 ⊢; exact f.data n l h1 h2 h3 h4
    · exact absurd h4 h.2.1

/-- A step of a controller that runs: its stores are careful, and another plan holds, unless the controller failed. -/
def Works (c : Config) (t : Trace) (a : Answer) : Prop :=
  (added a.2.1 ++ t).Kept (Allows c) → (t.Kept (hardware c.chip).Careful → (added a.2.1 ++ t).Kept (hardware c.chip).Careful) ∧
    (a.1.phase = starting ∨ a.1.phase = running → ∃ J, Live c J (added a.2.1 ++ t) ∧ Fits c J a.1)

theorem Does.works {l : List Action} {news : List (News Work)} {J' : Plan} (h : Live c J t) (d : Does c J J' t l) (f : Fits c J' s') :
    Works c t (s', l, news) := fun k =>
  have ⟨d1, d2⟩ := d h k
  ⟨d1, fun _ => ⟨J', d2, f⟩⟩

theorem slight_read (r : Nat) : Slight (.read r) := by rintro e ⟨⟩
theorem slight_load (a b n : Nat) : Slight (.load a b n) := by rintro e ⟨⟩
theorem slight_clean (b : Span) : Slight (.clean b) := by rintro e ⟨⟩
theorem slight_refresh (b : Span) : Slight (.refresh b) := by rintro e ⟨⟩
theorem slight_write {r v : Nat} (h : r ≠ usbCommand ∧ r ≠ commandLow ∧ r ≠ commandHigh) (k : Known r) : Slight (.write r v) := by
  rintro e ⟨⟩; exact ⟨h.1, h.2.1, h.2.2, k⟩

/-- **The controller has failed.** It is told to stand still, which writes nothing to the memory. -/
theorem works_fail (s : State) : Works c t (fail s) := fun _ =>
  ⟨fun k => ⟨.inl (by decide), k⟩, fun h => by rcases h with h | h <;> exact absurd (show halting = _ from h) (by decide)⟩

theorem works_quiet (h : Live c J t) (f : Fits c J s) : Works c t (quiet s) := Does.nil.works h f

/-! ## An endpoint has news -/

theorem works_transferred (z : c.Sizes) (g : Good c s t time loans) (hl : Live c J t) (f : Fits c J s) {slot lane entry at_ a b d e : Nat}
    (hs : 1 ≤ slot ∧ slot ≤ c.slots ∧ lane < 3) (new : New t at_ [a, b, d, e]) (k : Trace.Kept (Allows c) (.load at_ [a, b, d, e] 3 :: t))
    (he : wide a b = c.base + 16 * (cellOf slot lane + entry)) (h1 : kind e = 32) (h2 : bit e 2 = false) (left : Nat) :
    Works c (.load at_ [a, b, d, e] 3 :: t) (transferred c s slot lane entry (bits d 24 8) left) := by
  have h' := (hl.light z (e := .load at_ [a, b, d, e] 3) trivial k).2
  have cy := f.turn slot lane hs.2.1 hs.2.2
  have rg := f.ring slot lane hs.2.1 hs.2.2
  have dt := f.data slot lane hs.2.1 hs.2.2
  have refresh : ∀ {J' : Plan}, Does c J' J' (.load at_ [a, b, d, e] 3 :: t) [.refresh ⟨(c.place slot lane (s.lanes (4 * slot + lane)).length).start, (s.lanes (4 * slot + lane)).length⟩] :=
    .slight z (by simp only [List.forall_mem_cons]; exact ⟨slight_refresh _, nofun⟩)
  -- What the lane's ring holds is over, and it waits.
  have over : ∀ {l : List Action} {news : List (News Work)} {L : Lane}, (∀ J' : Plan, Does c J' J' (.load at_ [a, b, d, e] 3 :: t) l) → J.ring slot lane = .full →
      entry = links lane - 1 → bits d 24 8 ∈ [1, 13] → L.mode = 1 → L.cycle = (s.lanes (4 * slot + lane)).cycle →
      (lane = 0 → s.work ≠ 1 ∧ s.work ≠ 3) →
      Works c (.load at_ [a, b, d, e] 3 :: t) ({ s with work := if lane = 0 then 0 else s.work }.set (4 * slot + lane) L, l, news) := by
    intro l news L dl full last ok m1 m2 w
    have hx := (hl.transfer_over z k new h1 h2 ok ⟨hs.1, hs.2.1⟩ hs.2.2 (by
      show wide a b = _
      rw [he, last, ring_place]; omega) full).2
    refine (dl _).works hx (f.sets hs.2.2 (L := L) ?_ ⟨by decide, fun _ => rfl, fun h => by omega⟩ (fun _ => by omega) (fun _ h => by omega) rfl ?_ fun _ => rfl)
    · rw [m2]; exact cy
    · by_cases h0 : lane = 0
      · refine .inr ⟨w h0, ?_⟩
        show (if lane = 0 then 0 else s.work) ≠ 1 ∧ (if lane = 0 then 0 else s.work) ≠ 3 ∧ (if lane = 0 then 0 else s.work) ≠ 2
        rw [ite_eq_left h0]; decide
      · exact .inl ⟨ite_eq_right h0, rfl, rfl⟩
  -- Or it stays as it is.
  have stays : ∀ {l : List Action} {news : List (News Work)} {L : Lane} {w : Nat}, (∀ J' : Plan, Does c J' J' (.load at_ [a, b, d, e] 3 :: t) l) → J.ring slot lane = .full →
      L.mode ≠ 0 → L.mode ≠ 1 → L.mode ≠ 2 → L.cycle = (s.lanes (4 * slot + lane)).cycle →
      (w = s.work ∨ (s.work ≠ 1 ∧ s.work ≠ 3) ∧ w ≠ 1 ∧ w ≠ 3 ∧ w ≠ 2) →
      Works c (.load at_ [a, b, d, e] 3 :: t) ({ s with work := w }.set (4 * slot + lane) L, l, news) := by
    intro l news L w dl full m0 m1 m2 m3 hw
    refine (dl _).works h' ?_
    have := f.sets (s' := { s with work := w }.set (4 * slot + lane) L) hs.2.2 (L := L) (g := J.ring slot lane) (y := J.turn slot lane) (by rw [m3]; exact cy)
      ⟨by rw [full]; decide, fun h => by omega, fun _ => full⟩ (fun _ => m0) (fun _ h => absurd h m2) rfl
      (hw.imp (fun h => ⟨h, rfl, rfl⟩) id) fun _ => rfl
    rwa [Plan.put_self] at this
  have nil : ∀ J', Does c J' J' (.load at_ [a, b, d, e] 3 :: t) [] := fun _ => .nil
  have work0 : (lane = 0 → s.work ≠ 1 ∧ s.work ≠ 3) →
      ((if lane = 0 then 0 else s.work) = s.work ∨ (s.work ≠ 1 ∧ s.work ≠ 3) ∧ (if lane = 0 then 0 else s.work) ≠ 1 ∧
        (if lane = 0 then 0 else s.work) ≠ 3 ∧ (if lane = 0 then 0 else s.work) ≠ 2) := fun h => by
    by_cases h0 : lane = 0
    · rw [ite_eq_left h0]; exact .inr ⟨h h0, by decide⟩
    · exact .inl (ite_eq_right h0)
  have hquiet : Works c (.load at_ [a, b, d, e] 3 :: t) (quiet s) := works_quiet h' f
  have mode : ∀ (P : Prop) [Decidable P], P → (if P then 1 else 4) = 1 := fun _ _ h => ite_eq_left h
  have mode' : ∀ (P : Prop) [Decidable P], ¬ P → (if P then 1 else 4) = 4 := fun _ _ h => ite_eq_right h
  unfold transferred
  simp only
  by_cases m2 : (s.lanes (4 * slot + lane)).mode = 2
  · rw [ite_eq_left m2]
    have full := rg.2.2 (.inl m2)
    have w5 : lane = 0 → s.work ≠ 1 ∧ s.work ≠ 3 := by
      rintro rfl; have := (g.control.2 slot m2).1; omega
    by_cases hx : (s.lanes (4 * slot + lane)).length ≠ 0 ∧ entry = if lane = 0 then 1 else 0
    · rw [ite_eq_left hx]
      by_cases hy : (bits d 24 8 = 1 ∨ bits d 24 8 = 13) ∧ lane = 0
      · rw [ite_eq_left hy]
        exact stays (w := 6) (L := { s.lanes (4 * slot + lane) with mode := 3 }) (fun _ => refresh) full (by simp) (by simp) (by simp) rfl (.inr ⟨w5 hy.2, by decide⟩)
      · rw [ite_eq_right hy]
        by_cases ok : bits d 24 8 = 1 ∨ bits d 24 8 = 13
        · rw [mode _ ok]
          have h0 : lane ≠ 0 := fun h => hy ⟨ok, h⟩
          refine over (L := { s.lanes (4 * slot + lane) with mode := 1 }) (fun _ => refresh) full ?_ (by simpa using ok) rfl rfl w5
          rw [hx.2, ite_eq_right h0]; unfold links; rw [ite_eq_right h0]
        · rw [mode' _ ok]
          exact stays (L := { s.lanes (4 * slot + lane) with mode := 4 }) (fun _ => refresh) full (by simp) (by simp) (by simp) rfl (work0 w5)
    rw [ite_eq_right hx]
    by_cases hx : (s.lanes (4 * slot + lane)).length = 0 ∧ entry = 2
    · rw [ite_eq_left hx]
      have h0 : lane = 0 := Decidable.byContradiction fun h => dt h m2 hx.1
      by_cases ok : bits d 24 8 = 1
      · rw [mode _ ok]
        refine over (L := { s.lanes (4 * slot + lane) with mode := 1 }) nil full ?_ (by simp [ok]) rfl rfl w5
        rw [hx.2, h0]; rfl
      · rw [mode' _ ok]
        exact stays (L := { s.lanes (4 * slot + lane) with mode := 4 }) nil full (by simp) (by simp) (by simp) rfl (work0 w5)
    · rw [ite_eq_right hx]
      exact stays (L := { s.lanes (4 * slot + lane) with mode := 5 }) nil full (by simp) (by simp) (by simp) rfl (work0 w5)
  · rw [ite_eq_right m2]
    by_cases hx : (s.lanes (4 * slot + lane)).mode = 3 ∧ entry = 2
    · rw [ite_eq_left hx]
      have full := rg.2.2 (.inr hx.1)
      obtain ⟨w6, h0⟩ := g.settling.2 _ hx.1
      have h0 : lane = 0 := by omega
      unfold quiet
      by_cases ok : bits d 24 8 = 1
      · rw [mode _ ok]
        refine over (L := { s.lanes (4 * slot + lane) with mode := 1 }) nil full ?_ (by simp [ok]) rfl rfl fun _ => by omega
        rw [hx.2, h0]; rfl
      · rw [mode' _ ok]
        exact stays (L := { s.lanes (4 * slot + lane) with mode := 4 }) nil full (by simp) (by simp) (by simp) rfl (work0 fun _ => by omega)
    · rw [ite_eq_right hx]; exact hquiet

/-! ## A command is over -/

/-- **The next step on the way to give a slot back.** -/
theorem does_closing (z : c.Sizes) {s0 : State} (f : Fits c J s0) (h0 : s0.work = 0) (e : s.cycle = s0.cycle ∧ s.lanes = s0.lanes)
    (cy : s0.cycle ≤ 1 ∧ ∀ k, (s0.lanes k).cycle ≤ 1) (hs : s.slot ≤ c.slots) :
    ∃ J', Does c J J' t (closing c s).2 ∧ Fits c J' (closing c s).1 := by
  have idle : J.stage = .idle := by rw [f.stage, ite_eq_right (by omega)]
  have kinds : (if s.unstopped = 3 then 10 else 15) = 10 ∨ (if s.unstopped = 3 then 10 else 15) = 15 := by split <;> simp
  unfold closing
  simp only
  generalize (if s.unstopped = 3 then 10 else 15) = k at kinds
  have d := does_send (s := { s with cleared := s.unstopped, kind := k }) (J := J) (t := t) z ⟨by simp only; omega, by simp only; omega⟩
    (by rw [show ({ s with cleared := s.unstopped, kind := k } : State).cycle = s0.cycle from e.1]; exact cy.1) hs
    (fun h => by simp only at h; omega) (fun h => by simp only at h; omega) (fun j => by
      rw [show ({ s with cleared := s.unstopped, kind := k } : State).lanes = s0.lanes from e.2]; exact cy.2 j) idle
    (by rw [f.cycle, ← e.1]) (fun l hl => by rw [f.turn _ l hs hl, ← e.2]) fun h => by simp only at h; omega
  obtain ⟨hcy, -, -, turn, ring, held, -, -, data⟩ := f
  rw [← e.2] at turn ring held data
  refine ⟨_, d, ?_⟩
  exact { cycle := by
            show (!J.cycle) = bit (1 - s.cycle) 0
            rw [hcy, e.1, bit_turned cy.1]
          stage := rfl, order := fun _ => ⟨rfl, rfl⟩
          turn := turn, ring := ring, held := held, given := fun _ h => (by have h : k = 12 ∨ k = 13 := h; omega), clears := nofun, data := data }

theorem opens_lanes (s : State) (key door j : Nat) : (s.opens key door).lanes j = s.lanes j ∨
    j = key ∧ ((s.opens key door).lanes j).cycle = (s.lanes j).cycle ∧ ((s.opens key door).lanes j).mode = 1 := by
  unfold State.opens
  split
  · exact .inl rfl
  · by_cases e : j = key
    · refine .inr ⟨e, ?_⟩
      subst e
      have : (s.set j { s.lanes j with mode := 1, door }).lanes j = { s.lanes j with mode := 1, door } := ite_eq_left rfl
      rw [this]; exact ⟨rfl, rfl⟩
    · exact .inl (ite_eq_right e)

theorem opens_rest (s : State) (key door : Nat) : (s.opens key door).work = s.work ∧ (s.opens key door).cycle = s.cycle := by
  unfold State.opens; split <;> exact ⟨rfl, rfl⟩

/-- What a lane is after a device was disabled. -/
theorem shut_lanes (s : State) (key j : Nat) :
    let close := fun (s : State) e => s.set (key + e) { s.lanes (key + e) with mode := 0 }
    (close (close (close (close s 0) 1) 2) 3).lanes j = if key ≤ j ∧ j ≤ key + 3 then { s.lanes j with mode := 0 } else s.lanes j := by
  simp only [set_lane]
  by_cases h : key ≤ j ∧ j ≤ key + 3
  · rw [ite_eq_left h]
    rcases (by omega : j = key + 0 ∨ j = key + 1 ∨ j = key + 2 ∨ j = key + 3) with rfl | rfl | rfl | rfl <;> simp
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem works_completed (z : c.Sizes) (g : Good c s t time loans) (hl : Live c J t) (f : Fits c J s) {at_ a b d e : Nat} (hw : s.work = 1)
    (new : New t at_ [a, b, d, e]) (k : Trace.Kept (Allows c) (.load at_ [a, b, d, e] 3 :: t))
    (he : wide a b = c.base + 2048) (h1 : kind e = 33) (h2 : bits d 24 8 ≠ 24) (slot : Nat) :
    Works c (.load at_ [a, b, d, e] 3 :: t) (completed c s (bits d 24 8) slot) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := g.command.1 (.inl hw)
  have full : J.stage = .full := by rw [f.stage, ite_eq_left (.inl hw)]
  obtain ⟨o1, o2⟩ := f.order (.inl hw)
  -- The command is over, and the plan with it.
  have over : ∀ (gone : Prop) [Decidable gone] {s' : State} {news : List (News Work)}, (gone → bits d 24 8 = 1 ∧ s.kind = 10) → Fits c (J.done gone) s' →
      Works c (.load at_ [a, b, d, e] 3 :: t) (s', [], news) := fun gone _ s' news hg f' => by
    refine Does.nil.works (hl.command_over z k new h1 h2 he full gone (fun h => ⟨(hg h).1, o1.trans (hg h).2⟩) fun n l h h' => (f.ring n l h h').1).2 f'
  have held : ∀ n, n ≤ c.slots → (J.held n ∨ J.Gives ∧ n = J.slot) → (s.lanes (4 * n)).mode ≠ 0 ∨ s.kind = 11 ∧ n = s.slot := fun n h h' => by
    rcases h' with h' | ⟨h', rfl⟩
    · exact .inl (f.held n h h')
    · rcases h'.2 with x | x
      · exact .inr ⟨o1 ▸ x, o2⟩
      · rw [o1] at x; rw [o2]; exact .inl (f.given hw x)
  have same : ∀ {s1 : State} {news : List (News Work)}, s.kind ≠ 11 → s1.work = 0 → s1.cycle = s.cycle →
      (∀ n l, l < 3 → s1.lanes (4 * n + l) = s.lanes (4 * n + l)) → Works c (.load at_ [a, b, d, e] 3 :: t) (s1, [], news) := fun h11 w cy l => by
    refine over False nofun (f.over False w cy (fun n l' _ h => .inl ⟨l n l' h, fun x => x.1⟩) fun n h h' _ => ?_)
    have := l n 0 (by decide)
    rw [Nat.add_zero] at this
    rw [this]
    exact (held n h h').resolve_right fun x => h11 x.1
  unfold completed
  simp only
  by_cases h9 : s.kind = 9
  · rw [ite_eq_left h9]
    split
    · exact same (by omega) rfl rfl fun _ _ _ => rfl
    split
    · refine same (by omega) rfl rfl fun n l h => ?_
      exact ite_eq_right (by omega)
    · exact works_fail _
  rw [ite_eq_right h9]
  by_cases h10 : s.kind = 10
  · rw [ite_eq_left h10]
    split
    · exact works_fail _
    next hc =>
    have hc : bits d 24 8 = 1 := Decidable.not_not.mp hc
    have m := shut_lanes { s with work := 0 } (4 * s.slot)
    simp only at m
    refine over True (fun _ => ⟨hc, h10⟩) (f.over True rfl rfl (fun n l h h' => ?_) fun n h h' ne => ?_)
    · rw [m]
      by_cases e' : n = s.slot
      · rw [ite_eq_left (by omega)]
        exact .inr ⟨rfl, by simp, by simp, .inl ⟨trivial, e'.trans o2.symm⟩⟩
      · rw [ite_eq_right (by omega)]
        exact .inl ⟨rfl, fun x => e' (x.2.trans o2)⟩
    · have ne : n ≠ s.slot := fun x => ne ⟨trivial, x.trans o2.symm⟩
      rw [m, ite_eq_right (by omega)]
      exact (held n h h').resolve_right fun x => ne x.2
  rw [ite_eq_right h10]
  by_cases h15 : s.kind = 15
  · rw [ite_eq_left h15]
    split
    · have l1 := (hl.command_over z k new h1 h2 he full False nofun fun n l h h' => (f.ring n l h h').1).2
      have f1 : Fits c (J.done False) { s with work := 0 } := f.over False rfl rfl (fun n l _ h => .inl ⟨rfl, fun x => x.1⟩)
        fun n h h' _ => (held n h h').resolve_right fun x => by omega
      obtain ⟨J', d, f2⟩ := does_closing (s := { s with cleared := s.cleared + 1 }) (t := .load at_ [a, b, d, e] 3 :: t) z f1 rfl ⟨rfl, rfl⟩ g.cycles k3
      exact Does.works l1 d f2
    · exact works_fail _
  rw [ite_eq_right h15]
  -- The lanes of the slot that the command was about were closed, or failed.
  have idle : ∀ l, l < 3 → (s.lanes (4 * s.slot + l)).mode = 0 → J.ring s.slot l = .idle := fun l h h0 =>
    (f.ring s.slot l k3 h).2.1 (.inl h0)
  by_cases ok : bits d 24 8 = 1
  rotate_left
  · rw [ite_eq_left ok]
    by_cases h11 : s.kind = 11
    · rw [ite_eq_left h11]
      have m0 := idle 0 (by decide) (k6 h11)
      refine over False nofun (f.over False rfl rfl (fun n l h h' => ?_) fun n h h' _ => ?_)
      · rw [set_lane]; split
        · next e' =>
          have : n = s.slot ∧ l = 0 := by omega
          obtain ⟨rfl, rfl⟩ := this
          exact .inr ⟨rfl, by simp, by simp, .inr m0⟩
        · exact .inl ⟨rfl, fun x => x.1⟩
      · rw [set_lane]; split
        · simp
        · exact (held n h h').resolve_right (by omega)
    · rw [ite_eq_right h11]
      exact same h11 rfl rfl fun _ _ _ => rfl
  rw [ite_eq_right (by omega)]
  by_cases h11 : s.kind = 11
  · rw [ite_eq_left h11]
    have m0 := idle 0 (by decide) (k6 h11)
    have ol := opens_lanes { s with work := 0 } (4 * s.slot) 1
    refine over False nofun (f.over False (opens_rest ..).1 (opens_rest ..).2 (fun n l h h' => ?_) fun n h h' _ => ?_)
    · rcases ol (4 * n + l) with x | ⟨x, x1, x2⟩
      · exact .inl ⟨x, fun x => x.1⟩
      · have : n = s.slot ∧ l = 0 := by omega
        obtain ⟨rfl, rfl⟩ := this
        exact .inr ⟨x1, by omega, by omega, .inr m0⟩
    · by_cases e' : n = s.slot
      · subst e'
        have : ((State.opens { s with work := 0 } (4 * s.slot) 1).lanes (4 * s.slot)).mode = 1 := by
          unfold State.opens; rw [ite_eq_right (by decide), set_lane, ite_eq_left rfl]
        rw [this]; decide
      · rcases ol (4 * n) with x | ⟨x, -⟩
        · rw [x]; exact (held n h h').resolve_right fun x => e' x.2
        · omega
  rw [ite_eq_right h11]
  by_cases h12 : s.kind = 12
  · rw [ite_eq_left h12]
    have m1 := idle 1 (by decide) (k7 h12).1
    have m2 := idle 2 (by decide) (k7 h12).2
    have ol := opens_lanes { s with work := 0 } (4 * s.slot + 1) s.shape.first.number
    have pl := opens_lanes (State.opens { s with work := 0 } (4 * s.slot + 1) s.shape.first.number) (4 * s.slot + 2) s.shape.second.number
    refine over False nofun (f.over False ((opens_rest ..).1.trans (opens_rest ..).1) ((opens_rest ..).2.trans (opens_rest ..).2) (fun n l h h' => ?_) fun n h h' _ => ?_)
    · rcases pl (4 * n + l) with y | ⟨y, y1, y2⟩
      · rw [y]
        rcases ol (4 * n + l) with x | ⟨x, x1, x2⟩
        · exact .inl ⟨x, fun x => x.1⟩
        · have : n = s.slot ∧ l = 1 := by omega
          obtain ⟨rfl, rfl⟩ := this
          exact .inr ⟨x1, by omega, by omega, .inr m1⟩
      · have : n = s.slot ∧ l = 2 := by omega
        obtain ⟨rfl, rfl⟩ := this
        refine .inr ⟨y1.trans ?_, by omega, by omega, .inr m2⟩
        rcases ol (4 * s.slot + 2) with x | ⟨x, -⟩
        · rw [x]
        · omega
    · rcases pl (4 * n) with y | ⟨y, -⟩
      · rcases ol (4 * n) with x | ⟨x, -⟩
        · rw [y, x]; exact (held n h h').resolve_right fun x => h11 x.1
        · omega
      · omega
  · rw [ite_eq_right h12]
    exact same h11 rfl rfl fun _ _ _ => rfl

/-! ## Any event -/

/-- **The command ring stands still,** and the driver takes the command out of it. -/
theorem works_stopped (z : c.Sizes) (g : Good c s t time loans) (hl : Live c J t) (f : Fits c J s) {at_ : Nat} {words : List Nat} (hw : s.work = 3)
    (new : New t at_ words) (k : Trace.Kept (Allows c) (.load at_ words 3 :: t)) (h1 : kind (words.getD 3 0) = 33) (h2 : code words = 24) :
    Works c (.load at_ words 3 :: t) ({ s with work := 0, cycle := 1 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := 4 },
      [.store (c.base + 2048) [0, 0, 0, 0] 3, .write commandLow (low (c.base + 2048) + 1), .write commandHigh (high (c.base + 2048))], []) := by
  obtain ⟨h11, s1, s2, m0⟩ := g.command.2.2 hw
  obtain ⟨-, o2⟩ := f.order (.inr hw)
  have ha := z.aligned.2.2
  intro kn
  obtain ⟨d1, d2⟩ := (hl.light z (e := .load at_ words 3) trivial k).2.clears z (o2 ▸ s1)
    ⟨[], _, t, words, rfl, ⟨at_, rfl, new⟩, h1, h2, nofun⟩ (v := low (c.base + 2048) + 1) (w := high (c.base + 2048))
    (by unfold bit low; rw [Nat.testBit_zero]; exact decide_eq_true (by omega)) kn
  refine ⟨d1, fun _ => ⟨_, d2, ?_⟩⟩
  have f0 : Fits c (J.done False) ({ s with work := 0 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := 4 }) := by
    refine f.over False rfl rfl (fun n l h h' => ?_) fun n h h' _ => ?_
    · rw [set_lane]; split
      · next e' =>
        have : n = s.slot ∧ l = 0 := by omega
        obtain ⟨rfl, rfl⟩ := this
        exact .inr ⟨rfl, by simp, by simp, .inr ((f.ring _ 0 s2 (by decide)).2.1 (.inl m0))⟩
      · exact .inl ⟨rfl, fun x => x.1⟩
    · rw [set_lane]; split
      · simp
      · next e' =>
        rcases h' with h' | ⟨-, h'⟩
        · exact f.held n h h'
        · omega
  exact { cycle := (by decide : true = bit 1 0), stage := f0.stage, order := f0.order, turn := f0.turn, ring := f0.ring, held := f0.held, given := f0.given
          clears := f0.clears, data := f0.data }

/-- **Whatever event comes.** -/
theorem works_event (z : c.Sizes) (g : Good c s t time loans) (hl : Live c J t) (f : Fits c J s) {at_ a b d e : Nat} (new : New t at_ [a, b, d, e])
    (k : Trace.Kept (Allows c) (.load at_ [a, b, d, e] 3 :: t)) : Works c (.load at_ [a, b, d, e] 3 :: t) (event c s a b d e) := by
  have still : Works c (.load at_ [a, b, d, e] 3 :: t) (quiet s) := works_quiet (hl.light z (e := .load at_ [a, b, d, e] 3) trivial k).2 f
  unfold event
  simp only
  split
  · next h1 =>
    split
    · next h =>
      obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := h
      refine works_transferred z g hl f ⟨by omega, h5, by omega⟩ new k ?_ h1 (by simpa using h2) _
      unfold cellOf; omega
    · exact still
  split
  · next h1 =>
    split
    · next hw =>
      split
      · next he =>
        split
        · exact works_fail _
        · next h25 => exact works_completed z g hl f hw new k he h1 h25 _
      · exact still
    split
    · next hw => exact works_stopped z g hl f hw.1 new k h1 hw.2
    · exact still
  split
  · exact works_quiet (hl.light z (e := .load at_ [a, b, d, e] 3) trivial k).2 (f.same ⟨rfl, rfl, rfl, rfl, rfl⟩)
  split
  · exact works_fail _
  · exact still

/-! ## More of the same call -/

/-- Things follow that the controller does not notice, and the driver's other counters change. -/
theorem Works.more (z : c.Sizes) {l l' : List Action} {news news' : List (News Work)} (w : Works c t (s, l, news)) (r : s.phase = running)
    (sl : ∀ a ∈ l', Slight a) (e : s'.cycle = s.cycle ∧ s'.work = s.work ∧ s'.kind = s.kind ∧ s'.slot = s.slot ∧ s'.lanes = s.lanes) :
    Works c t (s', l ++ l', news') := by
  intro k
  simp only [added_append, List.append_assoc] at k ⊢
  obtain ⟨w1, w2⟩ := w (k.suffix (List.suffix_append _ _))
  obtain ⟨J, live, f⟩ := w2 (.inr r)
  obtain ⟨d1, d2⟩ := Does.slight z sl live k
  exact ⟨d1 ∘ w1, fun _ => ⟨J, d2, f.same e⟩⟩

/-- Going on with the ports asks at most a question. -/
theorem onward_slight (s : State) (before : List Action) : ∃ l, onward c s before = (s, before ++ l, []) ∧ ∀ a ∈ l, Slight a := by
  unfold onward
  split
  · exact ⟨[], by simp, nofun⟩
  · exact ⟨_, rfl, by simp only [List.forall_mem_cons]; exact ⟨slight_read _, nofun⟩⟩

theorem slight_dequeue (v w : Nat) : ∀ a ∈ ([.write dequeueLow v, .write dequeueHigh w] : List Action), Slight a := by
  simp only [List.forall_mem_cons]
  exact ⟨slight_write (by decide) (.inl (by decide)), slight_write (by decide) (.inl (by decide)), nofun⟩

/-! ## What the caller asks for -/

theorem works_submit (z : c.Sizes) (g : Good c s t time loans) (ports : ∀ p ∈ c.ports, 1 ≤ p ∧ p ≤ 255) (hl : Live c J t) (f : Fits c J s) (q : Work) :
    Works c t (submit c s q) := by
  have refused : Works c t (s, [], [.refused q]) := Does.nil.works hl f
  have hz := z.slots
  unfold submit
  simp only
  split
  · exact refused
  split
  · next kind slot shape =>
    split
    rotate_left
    · exact refused
    next h =>
    obtain ⟨hw, ⟨small1, small2⟩, ok⟩ := h
    split
    · exact Does.nil.works hl (f.same ⟨rfl, rfl, rfl, rfl, rfl⟩)
    split
    · next h11 =>
      refine Does.works hl (.slight z ?_) (f.takes (by omega) (by simp only [opened]; decide) (fun _ => h11) ⟨rfl, rfl⟩)
      simp only [List.forall_mem_cons]; exact ⟨slight_read _, nofun⟩
    · next h11 =>
      have idle : J.stage = .idle := by rw [f.stage, ite_eq_right (by omega)]
      -- What `Allowed` says of the lanes that the command names.
      have facts : (9 ≤ kind ∧ kind ≤ 13) ∧ slot ≤ c.slots ∧ (kind = 12 ∨ kind = 13 → 1 ≤ slot ∧ (s.lanes (4 * slot)).mode = 1) ∧
          (kind = 12 → (shape.first.good ∧ (shape.second.number = 0 ∨ shape.second.good ∧ shape.second.number ≠ shape.first.number)) ∧
            (s.lanes (4 * slot + 1)).mode = 0 ∧ (s.lanes (4 * slot + 2)).mode = 0) := by
        by_cases h9 : kind = 9
        · rw [ite_eq_left h9] at ok
          exact ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
        · rw [ite_eq_right h9] at ok
          obtain ⟨⟨s1, s2⟩, h | ⟨-, h | h | h⟩⟩ := ok
          · exact ⟨by omega, s2, fun h => by omega, fun h => by omega⟩
          · exact absurd h.1 h11
          · exact ⟨by omega, s2, fun _ => ⟨s1, h.2⟩, fun h => by omega⟩
          · exact ⟨by omega, s2, fun _ => ⟨s1, h.2.1⟩, fun _ => ⟨⟨h.2.2.2.2.1, h.2.2.2.2.2⟩, h.2.2.1, h.2.2.2.1⟩⟩
      obtain ⟨f1, f2, f3, f4⟩ := facts
      by_cases h10 : kind = 10
      · rw [ite_eq_left h10]
        obtain ⟨J', d, f'⟩ := does_closing (s := opened c s 1 kind slot shape) (t := t) z f hw ⟨rfl, rfl⟩ g.cycles f2
        exact Does.works hl d f'
      rw [ite_eq_right h10]
      have d := does_send (s := opened c s 1 kind slot shape) (J := J) (t := t) z ⟨f1.1, Nat.le_succ_of_le (Nat.le_succ_of_le f1.2)⟩ g.cycles.1 f2 (fun h => (f3 (h.resolve_left h11)).1)
        (fun h => (f4 h).1) g.cycles.2 idle f.cycle (fun l hl => f.turn slot l f2 hl) (fun h l hl hl' => ?_)
      · refine d.works hl ?_
        exact { cycle := by
                  show (!J.cycle) = bit (1 - s.cycle) 0
                  rw [f.cycle, bit_turned g.cycles.1]
                stage := rfl, order := fun _ => ⟨rfl, rfl⟩, turn := f.turn, ring := f.ring
                held := f.held
                given := fun _ h => by
                  have : (s.lanes (4 * slot)).mode ≠ 0 := by rw [(f3 h).2]; decide
                  exact this
                clears := nofun, data := f.data }
      · have h : kind = 11 ∨ kind = 12 ∨ kind = 13 := h
        have hl' : l = 0 ↔ kind ≠ 12 := hl'
        refine (f.ring slot l f2 hl).2.1 ?_
        by_cases h12 : kind = 12
        · rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
          · exact .inl (f4 h12).2.1
          · exact .inl (f4 h12).2.2
        · obtain rfl : l = 0 := hl'.mpr h12
          exact .inr (f3 (by omega)).2
  · next place =>
    split
    · next h =>
      refine Does.works hl (.slight z ?_) (f.takes (by omega) (by simp only [opened]; decide) (by simp only [opened]; exact nofun) ⟨rfl, rfl⟩)
      simp only [List.forall_mem_cons]
      have p := ports (c.ports.getD place 1) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.2]; exact List.getElem_mem h.2)
      exact ⟨slight_write (by unfold portStatus; simp only [usbCommand, commandLow, commandHigh]; omega) (.inr (.inr (.inl ⟨_, p.1, p.2, rfl⟩))), nofun⟩
    · exact refused
  · next slot lane setup data =>
    have bell : ∀ v, slot ≤ c.slots → Slight (.write (doorbell slot) v) := fun v h =>
      slight_write (by unfold doorbell; simp only [usbCommand, commandLow, commandHigh]; omega) (.inr (.inr (.inr ⟨slot, by omega, rfl⟩)))
    split
    · next setup =>
      split
      rotate_left
      · exact refused
      next h =>
      obtain ⟨⟨⟨h1, h2, h3, m1, -⟩, -⟩, rfl, hw, -⟩ := h
      have idle : J.stage = .idle := by rw [f.stage, ite_eq_right (by omega)]
      have d := does_control (J := J) (t := added [.clean ⟨(c.place slot 0 (lengthOf data)).start, lengthOf data⟩] ++ t) z (setup := setup) data ⟨h1, h2⟩ (g.cycles.2 (4 * slot + 0)) ((f.ring slot 0 h2 h3).2.1 (.inr m1))
        (f.turn slot 0 h2 h3) (fun gv => by have := gv.1; rw [idle] at this; cases this)
      refine Does.works hl (((Does.slight (l := [_]) z ?_).append d).append (.slight z ?_)) ?_
      · simp only [List.forall_mem_cons]; exact ⟨slight_clean _, nofun⟩
      · simp only [List.forall_mem_cons]; exact ⟨bell _ h2, nofun⟩
      · refine f.sets (n := slot) (l := 0) h3 (L := ⟨2, 1 - (s.lanes (4 * slot + 0)).cycle, s.fresh (4 * slot + 0), _, (s.lanes (4 * slot + 0)).door⟩) ?_ ⟨by decide, fun h => ?_, fun _ => rfl⟩ (fun _ => by simp only; decide)
          (fun h => absurd rfl h) rfl (.inr ⟨by omega, by simp only; decide⟩) fun _ => rfl
        · rw [f.turn slot 0 h2 h3]; exact (bit_turned (g.cycles.2 _)).symm
        · simp only at h; omega
    · next b =>
      split
      rotate_left
      · exact refused
      next h =>
      obtain ⟨⟨⟨h1, h2, h3, m1, -⟩, hb, -⟩, h0⟩ := h
      obtain ⟨-, b1, -⟩ := hb b rfl
      have d := does_interrupt (J := J) (t := added [.clean b] ++ t) z b ⟨h1, h2⟩ ⟨h3, h0⟩ (g.cycles.2 (4 * slot + lane)) ((f.ring slot lane h2 h3).2.1 (.inr m1))
        (f.turn slot lane h2 h3) (fun gv hs nm => by
          have w : s.work = 1 ∨ s.work = 3 := Decidable.byContradiction fun x => by
            have := gv.1; rw [f.stage, ite_eq_right x] at this; cases this
          obtain ⟨o1, o2⟩ := f.order w
          have h12 : s.kind = 12 := o1 ▸ Decidable.byContradiction fun x => h0 (nm.2.mpr x)
          have w1 : s.work = 1 := w.resolve_right fun x => by have := (g.command.2.2 x).1; omega
          have := (g.command.1 (.inl w1)).2.2.2.2.2.2 h12
          rw [← o2, ← hs] at this
          rcases (by omega : lane = 1 ∨ lane = 2) with rfl | rfl <;> omega)
      refine Does.works hl (((Does.slight (l := [_]) z ?_).append d).append (.slight z ?_)) ?_
      · simp only [List.forall_mem_cons]; exact ⟨slight_clean _, nofun⟩
      · simp only [List.forall_mem_cons]; exact ⟨bell _ h2, nofun⟩
      · refine f.sets (n := slot) (l := lane) h3 (L := ⟨2, 1 - (s.lanes (4 * slot + lane)).cycle, s.fresh (4 * slot + lane), b.length, (s.lanes (4 * slot + lane)).door⟩) ?_ ⟨by decide, fun h => ?_, fun _ => rfl⟩ (fun _ => by simp only; decide)
          (fun _ _ => by simp only; omega) rfl (.inl ⟨rfl, rfl, rfl⟩) fun _ => rfl
        · rw [f.turn slot lane h2 h3]; exact (bit_turned (g.cycles.2 _)).symm
        · simp only at h; omega
    · exact refused

end OdoDrive.Xhci
