-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Refinement.Words

/-!
# The SD card driver's core: the steps without a loop

Each step of the core does what the step of the same name in `OdoDrive.Sdhci.Driver.Spec` says.
-/

set_option linter.unusedSimpArgs false

namespace OdoDrive.Core.Sdhci

open OdoDrive.Core.Actions (Listed)

open OdoDrive.Actions (encode Fits)

open OdoDrive.Sdhci (Config State Phase Stage Answer Job stateIn configOf loanOf Shaped writtenOf)

variable {m m' : M} {s : State}

/-! ## The state, word by word -/

theorem Shows.now (h : Shows m s) : (m.words 19).toNat = s.now := by rw [← h.state]; rfl

theorem Shows.due (h : Shows m s) : (m.words 20).toNat = s.due := by rw [← h.state]; rfl

theorem Shows.wake (h : Shows m s) : (m.words 21).toNat = s.wake := by rw [← h.state]; rfl

theorem Shows.rest (h : Shows m s) : (m.words 22).toNat = s.rest := by rw [← h.state]; rfl

theorem Shows.next (h : Shows m s) : (m.words 23).toNat = s.next := by rw [← h.state]; rfl

theorem Shows.seen (h : Shows m s) : (m.words 24).toNat % 2 ^ 32 = s.seen := by rw [← h.state]; rfl

theorem Shows.identity (h : Shows m s) : (m.words 25).toNat = s.identity := by rw [← h.state]; rfl

theorem Shows.number (h : Shows m s) : (m.words 26).toNat = s.number := by rw [← h.state]; rfl

theorem Shows.address (h : Shows m s) : (m.words 27).toNat = s.address := by rw [← h.state]; rfl

theorem Shows.csdLow (h : Shows m s) : (m.words 28).toNat = s.csdLow := by rw [← h.state]; rfl

theorem Shows.csdHigh (h : Shows m s) : (m.words 29).toNat = s.csdHigh := by rw [← h.state]; rfl

theorem Shows.written (h : Shows m s) : writtenOf (m.words 30).toNat = s.written := by rw [← h.state]; rfl

theorem Shows.fetched (h : Shows m s) : (m.words 31).toNat = s.fetched := by rw [← h.state]; rfl

theorem Shows.quick (h : Shows m s) : decide (m.words 32 = 1) = s.quick := by rw [← h.state]; rfl

theorem Shows.loan (h : Shows m s) : loanOf m.words = s.loan := by rw [← h.state]; rfl

theorem Shows.few (h : Shows m s) : (m.words 35).toNat ≤ 65535 := h.shaped.2.2.2.2.1

theorem Shows.lent (h : Shows m s) : (m.words 36).toNat ≤ 128 := h.shaped.2.2.2.2.2

/-- The words of a new state. -/
theorem shows_of {s' : State} (h : Shows m s) (f : Same Fixed m m') (h35 : (m'.words 35).toNat ≤ 65535)
    (h36 : (m'.words 36).toNat ≤ 128)
    (phase : m'.words 18 = word s'.phase) (now : (m'.words 19).toNat = s'.now)
    (due : (m'.words 20).toNat = s'.due) (wake : (m'.words 21).toNat = s'.wake)
    (rest : (m'.words 22).toNat = s'.rest) (next : (m'.words 23).toNat = s'.next)
    (seen : (m'.words 24).toNat % 2 ^ 32 = s'.seen) (identity : (m'.words 25).toNat = s'.identity)
    (number : (m'.words 26).toNat = s'.number) (address : (m'.words 27).toNat = s'.address)
    (csdLow : (m'.words 28).toNat = s'.csdLow) (csdHigh : (m'.words 29).toNat = s'.csdHigh)
    (written : writtenOf (m'.words 30).toNat = s'.written) (fetched : (m'.words 31).toNat = s'.fetched)
    (quick : decide (m'.words 32 = 1) = s'.quick) (loan : loanOf m'.words = s'.loan) : Shows m' s' := by
  refine ⟨Shows.config h.shaped f h35 h36, phase, ?_⟩
  obtain ⟨⟩ := s'
  simp only at *
  unfold stateIn
  simp only [*]

/-- The words of a loan. -/
def Loaned (j : Nat) : Prop := 33 ≤ j ∧ j ≤ 36 ∨ 128 ≤ j ∧ j < 384

theorem Shows.same_loan (h : Shows m s) (f : Same Loaned m m') : loanOf m'.words = s.loan :=
  (loan_congr h.lent f).trans h.loan

/-- Writes elsewhere do not change what the memory shows. -/
theorem Shows.through (h : Shows m s) (f : Same Fixed m m') (o : Same Own m m') : Shows m' s := by
  have h' : ∀ j, 18 ≤ j → j ≤ 36 → m'.words j = m.words j := fun j h1 h2 => o j (.inl ⟨h1, h2⟩)
  refine ⟨Shows.config h.shaped f (by rw [h' 35 (by decide) (by decide)]; exact h.few) (by rw [h' 36 (by decide) (by decide)]; exact h.lent),
    by rw [h' 18 (by decide) (by decide)]; exact h.phase, ?_⟩
  refine Eq.trans ?_ h.state
  unfold stateIn
  rw [h' 19 (by decide) (by decide), h' 20 (by decide) (by decide), h' 21 (by decide) (by decide),
    h' 22 (by decide) (by decide), h' 23 (by decide) (by decide), h' 24 (by decide) (by decide),
    h' 25 (by decide) (by decide), h' 26 (by decide) (by decide), h' 27 (by decide) (by decide),
    h' 28 (by decide) (by decide), h' 29 (by decide) (by decide), h' 30 (by decide) (by decide),
    h' 31 (by decide) (by decide), h' 32 (by decide) (by decide),
    loan_congr h.lent fun j hj => o j (by unfold Own; omega)]

/-- What a step leaves that says nothing new. -/
structure Goes (m m' : M) (s' : State) (l : List Action) : Prop where
  /-- The configuration is as it was. -/
  fixed : Same Fixed m m'
  /-- So is the news. -/
  told : Same Told m m'
  /-- The new state. -/
  shows : Shows m' s'
  /-- The actions. -/
  listed : Listed m' l
  /-- No loop ran. -/
  rounds : m'.rounds = m.rounds

theorem news_congr {w w' : Nat → UInt64} {job : Job} (h : ∀ j, Told j → w' j = w j) :
    OdoDrive.Sdhci.newsOf w' job = OdoDrive.Sdhci.newsOf w job := by
  unfold OdoDrive.Sdhci.newsOf
  rw [h 41 (by simp [Told]), h 42 (by simp [Told]), h 43 (by simp [Told])]

/-- A step without news. -/
theorem Goes.does {s' : State} {l : List Action} {job : Job} {n : Nat} (g : Goes m m' s' l)
    (h : m.words 41 = 0) : Does m m' (s', l, []) job n :=
  ⟨g.fixed, g.shows, g.listed, by rw [news_congr g.told]; simp [OdoDrive.Sdhci.newsOf, h],
    by rw [g.rounds]; omega⟩

/-- A step after some news. -/
theorem Goes.after {m0 : M} {s' : State} {l : List Action} {job : Job} {n : Nat} {news : List (News Job)}
    (g : Goes m m' s' l) (f : Same Fixed m0 m) (r : m.rounds ≤ m0.rounds + n)
    (h : OdoDrive.Sdhci.newsOf m.words job = news) : Does m0 m' (s', l, news) job n :=
  ⟨f.trans g.fixed, g.shows, g.listed, by rw [news_congr g.told]; exact h, by rw [g.rounds]; exact r⟩

/-- Shows that words of some kind are as they were, through any number of writes to others. -/
macro "same" : tactic =>
  `(tactic| (repeat' first
    | exact Same.rfl
    | refine Same.finish ?_ _ (by simp [Fixed, Told, Loaned, Own]) (by simp [Fixed, Told, Loaned, Own])
    | refine Same.put ?_ _ _ _ _ (by intro j hj; simp only [Fixed, Told, Loaned, Own] at hj; first | omega | (simp; omega))
    | refine Same.set ?_ _ _ (by simp [Fixed, Told, Loaned, Own])))

theorem lists {m : M} {e : UInt64} {l l' : List Action} (h : Draft m e.toNat l) (hl : l = l') :
    Listed (finish m e) l' := hl ▸ h.finish

theorem draft_write {m : M} {p r v : UInt64} {l : List Action} {e : Nat} (h : Draft m p.toNat l)
    {hp : p.toNat + 3 ≤ 1432} (he : e = p.toNat + 3) (hr : r.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) :
    Draft (write m p r v hp) e (l ++ [.write r.toNat v.toNat]) := he ▸ h.write hr hv

theorem draft_read {m : M} {p r : UInt64} {l : List Action} {e : Nat} (h : Draft m p.toNat l)
    {hp : p.toNat + 3 ≤ 1432} (he : e = p.toNat + 3) (hr : r.toNat < 2 ^ 32) :
    Draft (read m p r hp) e (l ++ [.read r.toNat]) := he ▸ h.read hr

theorem draft (m : M) : Draft m (640 : UInt64).toNat [] := draft_nil m

theorem Draft.w {m : M} {p : UInt64} {l : List Action} (h : Draft m p.toNat l) (r v e : UInt64)
    (hp : p.toNat + 3 ≤ 1432) (he : e.toNat = p.toNat + 3) (hr : r.toNat < 2 ^ 32) (hv : v.toNat < 2 ^ 32) :
    Draft (Sdhci.write m p r v hp) e.toNat (l ++ [.write r.toNat v.toNat]) := draft_write h he hr hv

theorem Draft.r {m : M} {p : UInt64} {l : List Action} (h : Draft m p.toNat l) (r e : UInt64)
    (hp : p.toNat + 3 ≤ 1432) (he : e.toNat = p.toNat + 3) (hr : r.toNat < 2 ^ 32) :
    Draft (Sdhci.read m p r hp) e.toNat (l ++ [.read r.toNat]) := draft_read h he hr

/-- Shows what list was written, one action after the other. What is left is that the list is the one wanted,
and that values have room which are not plain numbers. -/
macro "listing" : tactic =>
  `(tactic| (
    apply lists
    repeat' first
      | exact draft_nil _
      | with_reducible refine' draft_write ?_ (by first | rfl | (simp; done) | (simp; omega)) (by decide) ?_
      | with_reducible refine' draft_read ?_ (by first | rfl | (simp; done) | (simp; omega)) (by decide)
      | with_reducible refine' Draft.set ?_ _ _ (by decide)
      | decide))

/-- Shows a new state word by word. -/
macro "state" h:term : tactic =>
  `(tactic| (
    refine shows_of $h (by same) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | exact (Shows.same_loan $h (by same)).trans rfl
      | (simp [write, read, Shows.few $h, Shows.lent $h, Shows.now $h, Shows.due $h, Shows.wake $h, Shows.rest $h,
          Shows.next $h, Shows.seen $h, Shows.identity $h, Shows.number $h, Shows.address $h, Shows.csdLow $h,
          Shows.csdHigh $h, Shows.written $h, Shows.fetched $h, Shows.quick $h, Shows.phase $h, OdoDrive.Sdhci.moment]; done)
      | rfl
      | skip))

theorem quiet_goes (h : Shows m s) : Goes m (quiet m) s [] := by
  unfold quiet
  exact ⟨by same, by same, by state h, (draft_nil m).finish, rfl⟩

theorem again_goes (h : Shows m s) : Goes m (again m) (OdoDrive.Sdhci.again s).1 [] := by
  unfold again quiet soon wake
  exact ⟨by same, by same, by unfold OdoDrive.Sdhci.again OdoDrive.Sdhci.still; state h, by listing, rfl⟩

theorem begin_goes (h : Shows m s) : Goes m (begin m) (OdoDrive.Sdhci.begin s).1 (OdoDrive.Sdhci.begin s).2.1 := by
  unfold begin soon phase wake OdoDrive.Sdhci.begin
  exact ⟨by same, by same, by state h, by listing; rfl, rfl⟩

theorem soonest_shows (h : Shows m s) (wait : UInt64) :
    Shows (soonest m wait) { s with wake := s.soon wait.toNat } := by
  obtain ⟨t, ht⟩ : ∃ t, t = if m.words 20 < later (m.words 19) wait then m.words 20 else later (m.words 19) wait :=
    ⟨_, rfl⟩
  have e : t.toNat = s.soon wait.toNat := by
    have l : (later (m.words 19) wait).toNat = OdoDrive.Sdhci.later s.now wait.toNat := by simp [h.now]
    rw [ht, OdoDrive.Sdhci.State.soon, ← l, ← h.due]
    split <;> rename_i c <;> rw [UInt64.lt_iff_toNat_lt] at c <;> omega
  have w : soonest m wait = m.set 21 t (by decide) := by rw [ht]; rfl
  rw [w]
  state h
  simp [e]

theorem ask_goes (h : Shows m s) (r : UInt64) (hr : r.toNat < 2 ^ 32) : Goes m (ask m r) s [.read r.toNat] := by
  unfold ask
  exact ⟨by same, by same, by state h, lists (draft_read (draft_nil m) rfl hr) rfl, rfl⟩

theorem working_iff (h : Shows m s) : (m.words 18 - 16 < 5 ∨ m.words 18 = 43) ↔ s.phase.working = true := by
  rw [h.phase]
  cases s.phase with
  | sent stage => cases stage <;> decide
  | _ => decide

theorem doubt (w : UInt64) : (w = 0 ↔ writtenOf w.toNat = .nothing) ∧ (2 ≤ w ↔ writtenOf w.toNat = .doubtful) := by
  rw [← UInt64.toNat_inj, UInt64.le_iff_toNat_le]
  simp only [UInt64.reduceToNat]
  unfold writtenOf
  split
  · next h => simp [h]
  · next h => simp [h]
  · next h h' =>
    have h : w.toNat ≠ 0 := h
    have h' : w.toNat ≠ 1 := h'
    simp; omega

theorem writing_iff (h : Shows m s) : m.words 33 = 2 ↔ s.writing = true := by
  unfold OdoDrive.Sdhci.State.writing
  rw [← h.loan, ← UInt64.toNat_inj]
  unfold loanOf
  dsimp only [UInt64.reduceToNat]
  generalize (m.words 33).toNat = n
  match n with
  | 0 | 1 | 2 | _ + 3 => simp

theorem fail_does (h : Shows m s) (h0 : m.words 41 = 0) (job : Job) :
    Does m (fail m) (OdoDrive.Sdhci.fail s) job 0 := by
  have hw := working_iff h
  have hd := (doubt (m.words 30)).1
  rw [h.written] at hd
  unfold fail OdoDrive.Sdhci.fail
  have hl := writing_iff h
  simp only [Mem.get_eq, UInt64.reduceToNat]
  have hx : (m.words 30 = 0 ∧ m.words 33 ≠ 2) ↔ (s.written = .nothing ∧ s.writing = false) := by
    rw [hd, ne_eq, hl, Bool.not_eq_true]
  by_cases hn : s.written = .nothing ∧ s.writing = false <;> by_cases hk : s.phase.working = true
  all_goals
    simp only [hw, hx, hn, hk, and_self, ite_true, ite_false, Bool.false_eq_true]
    try unfold news
    refine Goes.after (begin_goes (by state h; all_goals simp [h.written, hn])) (by same) (by simp) ?_
    simp [OdoDrive.Sdhci.newsOf, h0, h.next]

/-- A command of the start goes out after what is already in the list. -/
theorem issue_goes (h : Shows m s) {place stage signal argument command : UInt64} {l : List Action}
    {to : Stage} (d : Draft m place.toNat l) (hp : place.toNat + 9 ≤ 1432) (hs : stage = word (.sent to))
    (h1 : signal.toNat < 2 ^ 32) (h2 : argument.toNat < 2 ^ 32) (h3 : command.toNat < 2 ^ 32) :
    Goes m (issue m place stage signal argument command hp) { s with phase := .sent to, wake := s.due }
      (l ++ [.write 0x38 signal.toNat, .write 0x08 argument.toNat, .write 0x0e command.toNat]) := by
  have hl := d.place.1
  have e3 : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 1432) (by simp; omega)
  have e6 : (place + 6).toNat = place.toNat + 6 := toNat_add_of_le (z := 1432) (by simp; omega)
  have e9 : (place + 9).toNat = place.toNat + 9 := toNat_add_of_le (z := 1432) (by simp; omega)
  unfold issue phase wake
  subst hs
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · same
  · same
  · have h' : Shows ((m.set 18 (word (.sent to)) (by decide)).set 21 (m.get 20 (by decide)) (by decide))
        { s with phase := .sent to, wake := s.due } := by state h
    exact h'.through (by same) (by same)
  · have d0 := (d.set 18 (word (.sent to)) (hi := by decide) (by decide)).set 21 (m.get 20 (by decide)) (hi := by decide) (by decide)
    have d1 := d0.w 0x38 signal (place + 3) (by omega) e3 (by decide) h1
    have d2 := d1.w 0x08 argument (place + 6) (by omega) (by omega) (by decide) h2
    have d3 := d2.w 0x0e command (place + 9) (by omega) (by omega) (by decide) h3
    exact lists d3 (by simp)

/-! ## Values -/

theorem control_eq (m : M) : (control m).toNat = OdoDrive.Sdhci.control (configOf m.words) := by
  by_cases h : m.words 12 = 1 <;> simp [control, OdoDrive.Sdhci.control, configOf, h]

theorem slow_eq (h : Shows m s) : (slow m).toNat = OdoDrive.Sdhci.slow (configOf m.words) := by
  have := h.shaped.2.2.1
  unfold slow OdoDrive.Sdhci.slow configOf
  simp only [Mem.get_eq, UInt64.reduceToNat, UInt64.toNat_div, UInt64.toNat_add, UInt64.toNat_mul]
  omega

theorem full_eq (h : Shows m s) : (full m).toNat = OdoDrive.Sdhci.full (configOf m.words) s.quick := by
  have := h.shaped.2.2.1
  rw [← h.quick]
  by_cases hq : m.words 32 = 1 <;>
    simp [full, OdoDrive.Sdhci.full, configOf, hq, UInt64.toNat_div, UInt64.toNat_add] <;> omega

theorem address_eq (h : Shows m s) : (address m).toNat = s.address / 65536 % 65536 * 65536 ∧
    (address m).toNat < 2 ^ 32 := by
  rw [← h.address]
  unfold address
  simp only [Mem.get_eq, UInt64.reduceToNat, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_mul]
  omega

/-- What Host Control 1 gets with four wires. -/
theorem wires_eq (h : Shows m s) : (control m + 2 + if m.words 32 = 1 then 4 else 0).toNat =
    OdoDrive.Sdhci.control (configOf m.words) + 2 + (if s.quick then 4 else 0) ∧
    OdoDrive.Sdhci.control (configOf m.words) ≤ 24 := by
  rw [← control_eq m, ← h.quick]
  have c' : (control m).toNat ≤ 24 := by unfold control; split <;> decide
  refine ⟨?_, c'⟩
  by_cases hq : m.words 32 = 1 <;> simp [hq] <;> omega

theorem speed_goes (h : Shows m s) : Goes m (speedUp m) (OdoDrive.Sdhci.speedUp (configOf m.words) s [.write 0x30 0x33]).1
    (OdoDrive.Sdhci.speedUp (configOf m.words) s [.write 0x30 0x33]).2.1 := by
  obtain ⟨w, c⟩ := wires_eq h
  obtain ⟨d, d'⟩ := divided_toNat (full m)
  rw [full_eq h] at d d'
  have k : (divided (full m) + 1).toNat = OdoDrive.Sdhci.divided (OdoDrive.Sdhci.full (configOf m.words) s.quick) + 1 := by
    rw [UInt64.toNat_add, d]; simp; omega
  unfold speedUp clear soon phase wake OdoDrive.Sdhci.speedUp
  refine ⟨by same, by same, by state h, ?_, rfl⟩
  have d0 := ((draft m).set 18 14 (hi := by decide) (by decide)).set 21 (later (m.get 19 (by decide)) 100)
    (hi := by decide) (by decide)
  have d1 := d0.w 0x30 0x33 643 (by decide) rfl (by decide) (by decide)
  have d2 := d1.w 0x2c 0 646 (by decide) rfl (by decide) (by decide)
  have d3 := d2.w 0x28 (control m + 2 + if m.words 32 = 1 then 4 else 0) 649 (by decide) rfl (by decide)
    (by rw [w]; split <;> omega)
  have d4 := d3.w 0x2c (divided (full m) + 1) 652 (by decide) rfl (by decide) (by omega)
  have d5 := d4.r 0x2c 655 (by decide) rfl (by decide)
  rw [w, k] at d5
  exact d5.finish

theorem hearing_goes (h : Shows m s) (to : Phase) (r : UInt64) (hr : r.toNat < 2 ^ 32) :
    Goes m (hearing m (word to) r) (OdoDrive.Sdhci.hearing s to r.toNat).1
      (OdoDrive.Sdhci.hearing s to r.toNat).2.1 := by
  unfold hearing clear phase OdoDrive.Sdhci.hearing
  refine ⟨by same, by same, by state h, ?_, rfl⟩
  exact ((((draft m).set 18 (word to) (hi := by decide) (by decide)).w 0x30 0x33 643 (by decide) rfl (by decide)
    (by decide)).r r 646 (by decide) rfl hr).finish

/-- `issue` after the status was cleared, and maybe more. -/
theorem issued (h : Shows m s) {m1 : M} (hm : Same Fixed m m1 ∧ Same Told m m1 ∧ Same Own m m1 ∧ m1.rounds = m.rounds)
    {place stage signal argument command : UInt64} {before : List Action} {to : Stage}
    (d : Draft m1 place.toNat (before ++ to.setup)) (hp : place.toNat + 9 ≤ 1432) (hs : stage = word (.sent to))
    (h1 : signal.toNat = 2 ^ to.awaits) (h2 : argument.toNat = OdoDrive.Sdhci.argumentOf s to)
    (h3 : command.toNat = to.command) (h4 : argument.toNat < 2 ^ 32) :
    Goes m (issue m1 place stage signal argument command hp) (OdoDrive.Sdhci.issue s to before).1
      (OdoDrive.Sdhci.issue s to before).2.1 := by
  have g := issue_goes (h.through hm.1 hm.2.2.1) d hp hs (by rw [h1]; cases to <;> decide) h4
    (by rw [h3]; cases to <;> decide)
  refine ⟨hm.1.trans g.fixed, hm.2.1.trans g.told, g.shows, ?_, g.rounds.trans hm.2.2.2⟩
  have := g.listed
  rw [h1, h2, h3] at this
  exact this

theorem arrived_goes (h : Shows m s) {stage : Stage} (hp : s.phase = .sent stage) :
    Goes m (arrived m (m.words 18)) (OdoDrive.Sdhci.arrived (configOf m.words) s stage).1
      (OdoDrive.Sdhci.arrived (configOf m.words) s stage).2.1 := by
  have a := address_eq h
  have cleared : Same Fixed m (clear m) ∧ Same Told m (clear m) ∧ Same Own m (clear m) ∧ (clear m).rounds = m.rounds := by
    unfold clear; exact ⟨by same, by same, by same, rfl⟩
  have d : Draft (clear m) (643 : UInt64).toNat [OdoDrive.Sdhci.clear] :=
    (draft m).w 0x30 0x33 643 (by decide) rfl (by decide) (by decide)
  rw [h.phase, hp]
  cases stage with
  | go => exact issued h cleared (to := .probe) d (by decide) rfl rfl rfl rfl (by decide)
  | probe => exact hearing_goes h .probed 0x10 (by decide)
  | app => exact issued h cleared (to := .power) d (by decide) rfl rfl rfl rfl (by decide)
  | power => exact hearing_goes h .powered 0x10 (by decide)
  | identify => exact hearing_goes h .identified 0x10 (by decide)
  | address => exact hearing_goes h .addressed 0x10 (by decide)
  | size => exact hearing_goes h .sized 0x14 (by decide)
  | select => exact issued h cleared (to := .appWires) d (by decide) rfl rfl a.1 rfl a.2
  | appWires => exact issued h cleared (to := .wires) d (by decide) rfl rfl rfl rfl (by decide)
  | status => exact hearing_goes h .judged 0x10 (by decide)
  | speed =>
    show Goes m (finish (read (clear (phase (m.set 31 0 (by decide)) 12)) 643 0x20 (by decide)) 646) _ _
    unfold clear phase OdoDrive.Sdhci.arrived
    exact ⟨by same, by same, by state h, by listing; rfl, rfl⟩
  | wires =>
    have c := control_eq m
    have c' : (control m).toNat ≤ 24 := by unfold control; split <;> decide
    have w : (control m + 2).toNat = OdoDrive.Sdhci.control (configOf m.words) + 2 := by
      rw [UInt64.toNat_add, c]; simp; omega
    show Goes m (if m.words 16 = 1 then _ else speedUp m) _ _
    unfold OdoDrive.Sdhci.arrived
    have hf : (configOf m.words).fast = true ↔ m.words 16 = 1 := by simp [configOf]
    simp only [hf]
    split
    · refine issued h (m1 := write (write (write (write (clear m) 643 0x28 (control m + 2) (by decide)) 646 0x04 64
        (by decide)) 649 0x06 1 (by decide)) 652 0x0c 0x10 (by decide)) ?_ (to := .speed) ?_ (by decide) rfl rfl rfl rfl (by decide)
      · unfold clear; exact ⟨by same, by same, by same, rfl⟩
      · have d1 := d.w 0x28 (control m + 2) 646 (by decide) rfl (by decide) (by omega)
        have d2 := d1.w 0x04 64 649 (by decide) rfl (by decide) (by decide)
        have d3 := d2.w 0x06 1 652 (by decide) rfl (by decide) (by decide)
        have d4 := d3.w 0x0c 0x10 655 (by decide) rfl (by decide) (by decide)
        rw [w] at d4
        exact d4
    · exact speed_goes h

theorem flushed_does (h : Shows m s) (job : Job) :
    Does m (flushed m) (OdoDrive.Sdhci.flushed s) job 0 := by
  have hd := (doubt (m.words 30)).2
  rw [h.written] at hd
  unfold flushed phase wake news OdoDrive.Sdhci.flushed
  simp only [Mem.get_eq, UInt64.reduceToNat, hd]
  by_cases hw : s.written = .doubtful
  all_goals
    simp only [hw, ite_true, ite_false]
    refine ⟨by same, by state h, ?_, ?_, Nat.le_refl _⟩
    · listing; rfl
    · simp [OdoDrive.Sdhci.newsOf, write, h.next]

end OdoDrive.Core.Sdhci
