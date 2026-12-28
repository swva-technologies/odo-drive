-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Refinement.Hears

/-!
# The SD card driver's core is the driver

The theorems about the calls that are linked. `step_keeps` says that one call does what `OdoDrive.Sdhci.call`
says, on any content of the memory, and `call_is_steps` that this is what the driver of the promises does.
-/

set_option linter.unusedSimpArgs false

namespace OdoDrive.Core.Sdhci

open OdoDrive.Sdhci (spans Config State Phase Stage Answer Job configOf stateIn holds callOf phaseOf Shaped stepped blocksIn)

variable {m : M} {s : State}

theorem number_small (p : Phase) : p.number < 27 ∨ 32 ≤ p.number ∧ p.number < 46 := by
  cases p with
  | sent stage => cases stage <;> decide
  | _ => decide

theorem phaseOf_known {n : Nat} (h : n < 27 ∨ 32 ≤ n ∧ n < 46) : (phaseOf n).isSome = true := by
  have all : ∀ n, n < 46 → n < 27 ∨ 32 ≤ n ∧ n < 46 → (phaseOf n).isSome = true := by decide
  exact all n (by omega) h

theorem phaseOf_none {n : Nat} (h : ¬ (n < 27 ∨ 32 ≤ n ∧ n < 46)) : phaseOf n = none := by
  cases e : phaseOf n with
  | none => rfl
  | some p => exact absurd (phaseOf_some e ▸ number_small p) h

theorem callOf_none {w : Nat → UInt64} {what a b count now : UInt64} (h : ¬ what ≤ 4) :
    callOf w what a b count now = none := by
  rw [UInt64.le_iff_toNat_le] at h
  simp only [UInt64.reduceToNat] at h
  unfold callOf
  simp only
  split <;> first | rfl | omega

/-- What the memory has after a call. -/
theorem step_does (h : Shows m s) {what a b count now : UInt64} {x : OdoDrive.Sdhci.Call}
    (hx : callOf m.words what a b count now = some x) :
    let m' := step m what a b count now
    let answer := OdoDrive.Sdhci.call (configOf m.words) s x
    m'.words 40 = 1 ∧ configOf m'.words = configOf m.words ∧ Shows m' answer.1 ∧
      OdoDrive.Core.Actions.Listed m' answer.2.1 ∧ OdoDrive.Sdhci.newsOf m'.words x.job = answer.2.2 ∧
      m'.rounds ≤ m.rounds + 18560 := by
  have hwhat : what ≤ 4 := Decidable.byContradiction fun c => by rw [callOf_none c] at hx; cases hx
  have phase : m.words 18 < 27 ∨ 32 ≤ m.words 18 ∧ m.words 18 < 46 := by
    have := number_small s.phase
    rw [← word_eq, ← h.phase] at this
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    exact this
  have cond : (m.words 18 < 27 ∨ 32 ≤ m.words 18 ∧ m.words 18 < 46) ∧ what ≤ 4 ∧ m.words 8 ≤ 15 ∧ m.words 13 ≤ 128 ∧
      m.words 15 ≤ 800 ∧ m.words 17 ≤ 8 ∧ m.words 35 ≤ 65535 ∧ m.words 36 ≤ 128 := by
    simp only [UInt64.le_iff_toNat_le (b := 15), UInt64.le_iff_toNat_le (b := 128), UInt64.le_iff_toNat_le (b := 800),
      UInt64.le_iff_toNat_le (b := 8), UInt64.le_iff_toNat_le (b := 65535)]
    exact ⟨phase, hwhat, h.shaped⟩
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = (m.set 40 1 (by decide)).set 41 0 (by decide) := ⟨_, rfl⟩
  have w1 : ∀ j, j ≠ 40 → j ≠ 41 → m1.words j = m.words j := fun j a b => by subst hm1; simp [a, b]
  have sh : Shaped m1.words := by
    unfold Shaped
    rw [w1 _ (by decide) (by decide), w1 _ (by decide) (by decide), w1 _ (by decide) (by decide),
      w1 _ (by decide) (by decide), w1 _ (by decide) (by decide), w1 _ (by decide) (by decide)]
    exact h.shaped
  have c1 : configOf m1.words = configOf m.words := by
    unfold configOf
    have b1 := h.shaped.1
    have b2 := h.shaped.2.2.2.1
    rw [w1 8 (by decide) (by decide), w1 9 (by decide) (by decide), w1 10 (by decide) (by decide),
      w1 11 (by decide) (by decide), w1 12 (by decide) (by decide), w1 13 (by decide) (by decide),
      w1 14 (by decide) (by decide), w1 15 (by decide) (by decide), w1 16 (by decide) (by decide),
      w1 17 (by decide) (by decide), w1 47 (by decide) (by decide), w1 54 (by decide) (by decide), w1 55 (by decide) (by decide), w1 64 (by decide) (by decide), w1 65 (by decide) (by decide),
      spans_congr (w := m.words) fun j _ _ => w1 j (by omega) (by omega)]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [w1 _ (by omega) (by omega)]
  have t : Shows m1 s := by
    refine ⟨sh, by rw [w1 _ (by decide) (by decide)]; exact h.phase, ?_⟩
    refine Eq.trans ?_ h.state
    unfold stateIn
    rw [w1 19 (by decide) (by decide), w1 20 (by decide) (by decide), w1 21 (by decide) (by decide),
      w1 22 (by decide) (by decide), w1 23 (by decide) (by decide), w1 24 (by decide) (by decide),
      w1 25 (by decide) (by decide), w1 26 (by decide) (by decide), w1 27 (by decide) (by decide),
      w1 28 (by decide) (by decide), w1 29 (by decide) (by decide), w1 30 (by decide) (by decide),
      w1 31 (by decide) (by decide), w1 32 (by decide) (by decide), w1 37 (by decide) (by decide),
      w1 38 (by decide) (by decide), w1 39 (by decide) (by decide),
      loan_congr h.lent fun j hj => w1 j (by omega) (by omega)]
  have h41 : m1.words 41 = 0 := by subst hm1; simp
  have h40 : m1.words 40 = 1 := by subst hm1; simp
  have r1 : m1.rounds = m.rounds := by subst hm1; rfl
  have h17 : (m1.get 17 (by decide)).toNat ≤ 8 := sh.2.2.2.1
  have h36 : (m1.get 36 (by decide)).toNat ≤ 128 := sh.2.2.2.2.2
  have h8 : (m1.get 8 (by decide)).toNat ≤ 15 := sh.1
  have h13 : (m1.get 13 (by decide)).toNat ≤ 128 := sh.2.1
  -- Any of the three does what the call says.
  have done : ∀ {m' : M} {answer : Answer} {job : Job} {n : Nat}, Does m1 m' answer job n → n ≤ 18560 →
      m'.words 40 = 1 ∧ configOf m'.words = configOf m.words ∧ Shows m' answer.1 ∧
      OdoDrive.Core.Actions.Listed m' answer.2.1 ∧ OdoDrive.Sdhci.newsOf m'.words job = answer.2.2 ∧
      m'.rounds ≤ m.rounds + 18560 := fun d hn =>
    ⟨(d.fixed 40 (by simp [Fixed])).trans h40, (config_congr sh d.fixed).trans c1, d.shows, d.listed, d.news, by
      have := d.rounds; omega⟩
  have run : step m what a b count now = if what = 1 then hear m1 (m1.words 18) a b h17 h36
      else if what = 0 then tick m1 (m1.words 18) now
      else submit m1 (m1.words 18) (what - 1) a b count now h8 h13 := by
    rw [w1 18 (by decide) (by decide)]
    subst hm1
    unfold step
    simp only
    exact dite_eq_left cond
  have buffers : spans m1.words 384 count.toNat = spans m.words 384 count.toNat :=
    spans_congr fun j _ _ => w1 j (by omega) (by omega)
  simp only
  rw [run, ← c1]
  rw [← c1] at done
  have cases4 : what = 0 ∨ what = 1 ∨ what = 2 ∨ what = 3 ∨ what = 4 := by
    simp only [← UInt64.toNat_inj, UInt64.le_iff_toNat_le] at hwhat ⊢
    simp only [UInt64.reduceToNat] at hwhat ⊢; omega
  rcases cases4 with e | e | e | e | e <;> subst e <;>
    simp only [callOf, UInt64.reduceToNat, Option.some.injEq] at hx <;> subst hx
  · exact done (tick_does t h41 now _) (by decide)
  · exact done (hear_does t h41 a b _ h17 h36) (by decide)
  · rw [← buffers]; exact done (submit_does (kind := 1) (first := a) (count := b) (n := count) (now := now) t (.inl rfl) h8 h13) (by decide)
  · rw [← buffers]; exact done (submit_does (kind := 2) (first := a) (count := b) (n := count) (now := now) t (.inr (.inl rfl)) h8 h13) (by decide)
  · exact done (submit_does (kind := 3) (first := a) (count := b) (n := count) (now := now) t (.inr (.inr rfl)) h8 h13) (by decide)

/-- What the Rust part reads after a call. -/
def told (m : M) (job : Job) : Option (Config × State × List Action × List (News Job)) :=
  if m.words 40 = 1 then
    match holds m.words, OdoDrive.Actions.listIn 1432 m.words with
    | some (c, s), some l => some (c, s, l, OdoDrive.Sdhci.newsOf m.words job)
    | _, _ => none
  else none

/-- A call as a core. Its input is what the memory holds, and the five numbers. -/
def stepper : Core Unit ((Nat → UInt64) × UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (Option (Config × State × List Action × List (News Job))) where
  specification _ i := stepped i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2
  running _ i := told (step ⟨i.1, 0⟩ i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2)
    (((callOf i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2).map (·.job)).getD .flush)
  rounds _ i := (step ⟨i.1, 0⟩ i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2).rounds
  budget _ := 18560

/-- If the memory is not a driver's, or the call is none, the core says so. -/
theorem step_refuses {what a b count now : UInt64} (h : stepped m.words what a b count now = none) :
    (step m what a b count now).words 40 = 0 ∧ (step m what a b count now).rounds = m.rounds := by
  unfold step
  simp only
  split
  · next c =>
    exfalso
    have sh : Shaped m.words := by
      have := c.2.2
      simp only [UInt64.le_iff_toNat_le] at this
      exact this
    have ph : (phaseOf (m.words 18).toNat).isSome = true := phaseOf_known (by
      have := c.1
      simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at this
      exact this)
    have w : what.toNat ≤ 4 := UInt64.le_iff_toNat_le.mp c.2.1
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ph
    have hh : holds m.words = some (configOf m.words, stateIn m.words p) := by
      unfold holds; rw [ite_eq_left sh, hp]; rfl
    have hx : (callOf m.words what a b count now).isSome = true := by
      unfold callOf; simp only
      have : what.toNat = 0 ∨ what.toNat = 1 ∨ what.toNat = 2 ∨ what.toNat = 3 ∨ what.toNat = 4 := by omega
      rcases this with e | e | e | e | e <;> rw [e] <;> rfl
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hx
    unfold stepped at h
    rw [hh, hx] at h; cases h
  · exact ⟨by simp, rfl⟩

/-- **A call keeps the promises of a core:** on any content of the memory. -/
theorem stepper_keeps : stepper.Promise := by
  have both : ∀ (words : Nat → UInt64) (what a b count now : UInt64),
      told (step ⟨words, 0⟩ what a b count now) (((callOf words what a b count now).map (·.job)).getD .flush) =
        stepped words what a b count now ∧ (step ⟨words, 0⟩ what a b count now).rounds ≤ 18560 := by
    intro words what a b count now
    obtain ⟨m, hm⟩ : ∃ m : M, m = ⟨words, 0⟩ := ⟨_, rfl⟩
    have hw : m.words = words := by rw [hm]
    have hr : m.rounds = 0 := by rw [hm]
    rw [← hm, ← hw]
    cases e : stepped m.words what a b count now with
    | none =>
      obtain ⟨n1, n2⟩ := step_refuses e
      refine ⟨?_, by rw [n2, hr]; decide⟩
      unfold told; rw [n1]; rfl
    | some y =>
      unfold stepped at e
      split at e
      · next c s x hh hx =>
        cases e
        have shape : Shaped m.words := by
          unfold holds at hh
          split at hh
          · assumption
          · cases hh
        have t : Shows m s ∧ c = configOf m.words := by
          unfold holds at hh
          rw [ite_eq_left shape] at hh
          obtain ⟨p, hp, hh⟩ := Option.map_eq_some_iff.mp hh
          cases hh
          exact ⟨⟨shape, UInt64.toNat_inj.mp (by rw [word_eq]; exact (phaseOf_some hp).symm), rfl⟩, rfl⟩
        obtain ⟨t, rfl⟩ := t
        obtain ⟨d1, d2, d3, d4, d5, d6⟩ := step_does t hx
        refine ⟨?_, by rw [hr] at d6; simpa using d6⟩
        unfold told
        have l := d4.read
        simp only [UInt64.reduceToNat] at l
        rw [ite_eq_left d1, d3.holds, l, hx]
        simp only [Option.map_some, Option.getD_some]
        rw [d5, d2]
      · cases e
  exact ⟨fun _ i => (both ..).1, fun _ i => (both ..).2⟩

/-- How many blocks, as a core. -/
def counter : Core Unit (Nat → UInt64) Nat where
  specification _ words := blocksIn words
  running _ words := ((blocks ⟨words, 0⟩).words 45).toNat
  rounds _ words := (blocks ⟨words, 0⟩).rounds
  budget _ := 0

theorem counter_keeps : counter.Promise where
  equal _ words := by
    show ((blocks ⟨words, 0⟩).words 45).toNat = blocksIn words
    obtain ⟨m, hm⟩ : ∃ m : M, m = ⟨words, 0⟩ := ⟨_, rfl⟩
    have hw : m.words = words := by rw [hm]
    rw [← hm, ← hw]
    unfold blocks blocksIn
    simp only [Mem.words_set, UInt64.reduceToNat, ite_true]
    show (if m.words 18 - 15 < 6 ∨ m.words 18 = 43 then capacity m else 0).toNat = _
    cases e : phaseOf (m.words 18).toNat with
    | none =>
      have no : ¬ (m.words 18 - 15 < 6 ∨ m.words 18 = 43) := by
        intro c
        have : (m.words 18).toNat < 27 ∨ 32 ≤ (m.words 18).toNat ∧ (m.words 18).toNat < 46 := by
          have t := (m.words 18).toNat_lt
          rcases c with c | c
          · rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub] at c; simp at c; omega
          · rw [c]; decide
        have := phaseOf_known this
        rw [e] at this; cases this
      rw [ite_eq_right no]; rfl
    | some p =>
      have w : m.words 18 = word p := UInt64.toNat_inj.mp (by rw [word_eq, phaseOf_some e])
      have cap := (capacity_csd m).1
      have r : (m.words 18 - 15 < 6 ∨ m.words 18 = 43) ↔ p = .ready ∨ p.working = true := by
        rw [w]
        cases p with
        | sent stage => cases stage <;> decide
        | _ => decide
      simp only [r]
      unfold OdoDrive.Sdhci.capacityOf OdoDrive.Sdhci.ready
      show _ = ((if p = .ready ∨ p.working = true then some _ else none).bind _).getD 0
      split
      · exact cap
      · rfl
  bounded _ _ := Nat.le_refl _

/-- What the slot has to give the card, as a core. -/
def supplier : Core Unit (Nat → UInt64) Nat where
  specification _ words := OdoDrive.Sdhci.supplyIn words
  running _ words := ((supply ⟨words, 0⟩).words 46).toNat
  rounds _ words := (supply ⟨words, 0⟩).rounds
  budget _ := 0

theorem supplier_keeps : supplier.Promise where
  equal _ words := by
    show ((supply ⟨words, 0⟩).words 46).toNat = OdoDrive.Sdhci.supplyIn words
    obtain ⟨m, hm⟩ : ∃ m : M, m = ⟨words, 0⟩ := ⟨_, rfl⟩
    have hw : m.words = words := by rw [hm]
    rw [← hm, ← hw]
    unfold supply OdoDrive.Sdhci.supplyIn
    simp only [Mem.words_set, UInt64.reduceToNat, ite_true]
    show (if m.words 47 = 1 ∧ (m.words 18 < 27 ∨ 32 ≤ m.words 18 ∧ m.words 18 < 46) then
        if m.words 18 ≤ 2 ∨ m.words 18 = 21 then (0 : UInt64) else if 2 ≤ m.words 38 then 2 else 1
      else 1).toNat = _
    have known : (m.words 18 < 27 ∨ 32 ≤ m.words 18 ∧ m.words 18 < 46) ↔
        ((m.words 18).toNat < 27 ∨ 32 ≤ (m.words 18).toNat ∧ (m.words 18).toNat < 46) := by
      simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; exact Iff.rfl
    cases e : phaseOf (m.words 18).toNat with
    | none =>
      have no : ¬ (m.words 18 < 27 ∨ 32 ≤ m.words 18 ∧ m.words 18 < 46) := by
        intro c
        have := phaseOf_known (known.mp c)
        rw [e] at this; cases this
      rw [ite_eq_right (fun c : m.words 47 = 1 ∧ _ => no c.2)]; rfl
    | some p =>
      have w : m.words 18 = word p := UInt64.toNat_inj.mp (by rw [word_eq, phaseOf_some e])
      have yes : m.words 18 < 27 ∨ 32 ≤ m.words 18 ∧ m.words 18 < 46 :=
        known.mpr (by rw [← phaseOf_some e]; exact number_small p)
      have b : (configOf m.words).low = true ↔ m.words 47 = 1 := by simp [configOf]
      have l : 2 ≤ m.words 38 ↔ (stateIn m.words p).level = .low := (levels _).2
      have r : (m.words 18 ≤ 2 ∨ m.words 18 = 21) ↔ p = .off ∨ p = .reset ∨ p = .slowClock ∨ p = .cut := by
        rw [w]
        cases p with
        | sent stage => cases stage <;> decide
        | _ => decide
      have q : (stateIn m.words p).phase = p := rfl
      simp only [yes, and_true, r, l]
      unfold OdoDrive.Sdhci.supplyOf
      simp only [b, q]
      by_cases c : m.words 47 = 1
      · simp only [c, ite_true]
        by_cases d : (stateIn m.words p).level = .low <;> simp only [d, ite_true, ite_false] <;> cases p <;> simp
      · simp only [c, ite_false]; rfl
  bounded _ _ := Nat.le_refl _

/-! ## A call is what the driver does -/

/-- **A call is one step of the driver, or two:** a request comes with the time, and the step for the time asks
for nothing and tells nothing. So every promise about the driver is about what the calls answer. -/
theorem call_is_steps (c : Config) (s : State) (x : OdoDrive.Sdhci.Call) :
    match x with
    | .time now => OdoDrive.Sdhci.call c s x = OdoDrive.Sdhci.step c s (.time now)
    | .register r v => OdoDrive.Sdhci.call c s x = OdoDrive.Sdhci.step c s (.register r v)
    | .ask now job =>
      OdoDrive.Sdhci.call c s x = OdoDrive.Sdhci.step c s (.submit job) ∨
        OdoDrive.Sdhci.step c s (.time now) = ((OdoDrive.Sdhci.step c s (.time now)).1, [], []) ∧
          OdoDrive.Sdhci.call c s x = OdoDrive.Sdhci.step c (OdoDrive.Sdhci.step c s (.time now)).1 (.submit job) := by
  cases x with
  | time | register => rfl
  | ask now job =>
    by_cases h : s.phase = .ready
    · have t : OdoDrive.Sdhci.step c s (.time now) = ({ s with now := max now s.now }, [], []) := by
        show OdoDrive.Sdhci.tick _ _ = _
        unfold OdoDrive.Sdhci.tick
        rw [ite_eq_right (by simp [h]), ite_eq_left (show ({ s with now := max now s.now } : State).phase = _ from h)]
        rfl
      refine .inr ⟨by rw [t], ?_⟩
      rw [t]
      unfold OdoDrive.Sdhci.call
      simp only
      rw [ite_eq_left h]
    · refine .inl ?_
      unfold OdoDrive.Sdhci.call
      simp only
      rw [ite_eq_right h]

end OdoDrive.Core.Sdhci
