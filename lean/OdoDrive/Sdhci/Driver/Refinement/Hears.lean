-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Refinement.Requests

/-!
# The SD card driver's core: what it hears

One theorem for each register whose value the driver waits for, and one for the time.
-/

set_option linter.unusedSimpArgs false

namespace OdoDrive.Core.Sdhci

open OdoDrive.Sdhci (Config State Phase Stage Answer Job configOf)

variable {m : M} {s : State}

/-- A step without news, after writes that say nothing of the configuration or the news. -/
theorem Goes.quietly {m0 m' : M} {s' : State} {l : List Action} {job : Job} {n : Nat} (g : Goes m m' s' l)
    (f : Same Fixed m0 m) (t : Same Told m0 m) (r : m.rounds = m0.rounds) (h : m0.words 41 = 0) :
    Does m0 m' (s', l, []) job n :=
  g.after f (by omega) (by rw [news_congr t]; simp [OdoDrive.Sdhci.newsOf, h])

/-- Nothing happens. -/
theorem nothing (h : Shows m s) (h0 : m.words 41 = 0) (job : Job) (n : Nat) :
    Does m (quiet m) (OdoDrive.Sdhci.still s) job n := (quiet_goes h).does h0

theorem waits (h : Shows m s) (h0 : m.words 41 = 0) (job : Job) (n : Nat) :
    Does m (again m) (OdoDrive.Sdhci.again s) job n := (again_goes h).does h0

theorem fails (h : Shows m s) (h0 : m.words 41 = 0) (job : Job) (n : Nat) :
    Does m (fail m) (OdoDrive.Sdhci.fail s) job n :=
  (fail_does h h0 job).later (a := 0) Same.rfl (Nat.le_refl _) (by omega)

theorem hear_reset (h : Shows m s) (h0 : m.words 41 = 0) (v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) 0x2f v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s 0x2f v.toNat) job 128 := by
  rw [h.phase]
  unfold OdoDrive.Sdhci.hear
  cases hp : s.phase
  case reset =>
    show Does m (if set v 1 then again m else setUp m h17) (if bit v.toNat 0 then _ else _) _ _
    rw [set_eq 0 rfl]
    split
    · exact waits h h0 job _
    · exact (setUp_does h h0 job h17).later (a := 0) Same.rfl (Nat.le_refl _) (by decide)
  case sent stage => cases stage <;> exact nothing h h0 job _
  all_goals exact nothing h h0 job _

theorem settled_goes (h : Shows m s) : Goes m (settled m) (OdoDrive.Sdhci.settled (configOf m.words) s).1
    (OdoDrive.Sdhci.settled (configOf m.words) s).2.1 := by
  obtain ⟨d, d'⟩ := divided_toNat (slow m)
  rw [slow_eq h] at d d'
  have k : (divided (slow m) + 5).toNat =
      OdoDrive.Sdhci.divided (OdoDrive.Sdhci.slow (configOf m.words)) + 5 := by
    rw [UInt64.toNat_add, d]; simp; omega
  have t : Shows (soon (phase m 3) (m.get 22 (by decide)))
      { s with phase := .settle, wake := OdoDrive.Sdhci.later s.now s.rest } := by
    unfold soon phase wake; state h
  have w := (draft (soon (phase m 3) (m.get 22 (by decide)))).w 0x2c (divided (slow m) + 5) 643 (by decide) rfl
    (by decide) (by omega)
  rw [k] at w
  exact Goes.since (m := soon (phase m 3) (m.get 22 (by decide)))
    ⟨by same, by same, t.through (by same) (by same), w.finish, rfl⟩
    (by unfold soon phase wake; same) (by unfold soon phase wake; same) rfl

theorem opened_goes (h : Shows m s) {m1 : M} {place : UInt64} {before : List Action} (d : Draft m1 place.toNat before)
    (hm : Same Fixed m m1 ∧ Same Told m m1 ∧ Same Own m m1 ∧ m1.rounds = m.rounds) (hp : place.toNat ≤ 1000) :
    Goes m (opened m1 place hp) (OdoDrive.Sdhci.finish s before).1 (OdoDrive.Sdhci.finish s before).2.1 := by
  have k : ∀ n : UInt64, n.toNat ≤ 6 → (place + n).toNat = place.toNat + n.toNat := fun n hn =>
    toNat_add_of_le (z := 1432) (by simp; omega)
  have k3 := k 3 (by decide); have k6 := k 6 (by decide)
  simp only [UInt64.reduceToNat] at k3 k6
  have low := d.place.1
  have h1 := h.through hm.1 hm.2.2.1
  have t : Shows (wake (phase m1 15) never) { s with phase := .ready, wake := OdoDrive.Sdhci.never } := by
    unfold phase wake; state h1
  have d0 : Draft (wake (phase m1 15) never) place.toNat before := by
    unfold phase wake; exact (d.set _ _ (by decide)).set _ _ (by decide)
  have d1 := d0.w 0x04 512 (place + 3) (by omega) k3 (by decide) (by decide)
  have d2 := d1.w 0x38 2 (place + 6) (by omega) (by omega) (by decide) (by decide)
  exact Goes.since (m := wake (phase m1 15) never)
    ⟨by same, by same, t.through (by same) (by same), lists d2 (List.append_assoc ..), rfl⟩
    (hm.1.trans (by unfold phase wake; same)) (hm.2.1.trans (by unfold phase wake; same)) hm.2.2.2

theorem hear_clock (h : Shows m s) (h0 : m.words 41 = 0) (v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) 0x2c v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s 0x2c v.toNat) job 128 := by
  rw [h.phase]
  unfold OdoDrive.Sdhci.hear
  cases hp : s.phase
  case slowClock =>
    show Does m (if set v 2 then (if m.words 47 = 1 then _ else settled m) else again m)
      (if bit v.toNat 1 then (if (configOf m.words).low = true then _ else _) else _) _ _
    have b : (configOf m.words).low = true ↔ m.words 47 = 1 := by simp [configOf]
    simp only [set_eq (v := v) (p := 2) 1 rfl, b]
    split
    · split
      · have t : Shows (soon (phase m 21) 50000)
            { s with phase := .cut, wake := OdoDrive.Sdhci.later s.now 50000 } := by
          unfold soon phase wake; state h
        exact (quiet_goes t).quietly (by unfold soon phase wake; same) (by unfold soon phase wake; same) rfl h0
      · exact (settled_goes h).does h0
    · exact waits h h0 job _
  case lift =>
    show Does m (if set v 2 then settled m else again m) (if bit v.toNat 1 then _ else _) _ _
    rw [set_eq 1 rfl]
    split
    · exact (settled_goes h).does h0
    · exact waits h h0 job _
  case fastClock =>
    show Does m (if set v 2 then (if 2 ≤ m.words 38 ∧ 2 ≤ speed m then _ else _) else again m)
      (if bit v.toNat 1 then _ else _) _ _
    obtain ⟨e, l⟩ := speed_eq h
    have b : (2 ≤ m.words 38 ∧ 2 ≤ speed m) ↔ OdoDrive.Sdhci.tunes s = true := by
      unfold OdoDrive.Sdhci.tunes
      rw [low_iff h, UInt64.le_iff_toNat_le (b := speed m), e, decide_eq_true_eq]; exact Iff.rfl
    obtain ⟨d, d'⟩ := divided_toNat (full m)
    rw [full_eq h] at d d'
    have k : (divided (full m) + 5).toNat =
        OdoDrive.Sdhci.divided (OdoDrive.Sdhci.full (configOf m.words) s.speed) + 5 := by
      rw [UInt64.toNat_add, d]; simp; omega
    simp only [set_eq (v := v) (p := 2) 1 rfl, b]
    split
    · split
      · obtain ⟨o, o'⟩ := mode_eq h
        have ko : (0x40 + control2 m).toNat = 0x40 + OdoDrive.Sdhci.control2 s := by
          rw [UInt64.toNat_add, o]; simp only [UInt64.reduceToNat]; omega
        have t : Shows (m.set 31 0 (by decide)) { s with fetched := 0 } := by state h
        have w := ((draft (m.set 31 0 (by decide))).w 0x2c (divided (full m) + 5) 643 (by decide) rfl
          (by decide) (by omega)).w 0x3e (0x40 + control2 m) 646 (by decide) rfl (by decide) (by omega)
        rw [k, ko] at w
        exact ((fetched t (to := .tune) (argument := 0) (command := 0x133a) w ⟨by same, by same, by same, rfl⟩ (by decide) (.inr rfl) rfl rfl rfl
          (by decide)).since (m0 := m) (by same) (by same) rfl).does h0
      · have w := (draft m).w 0x2c (divided (full m) + 5) 643 (by decide) rfl (by decide) (by omega)
        rw [k] at w
        exact (opened_goes h w ⟨by same, by same, by same, rfl⟩ (by decide)).does h0
    · exact waits h h0 job _
  case sent stage => cases stage <;> exact nothing h h0 job _
  all_goals exact nothing h h0 job _

/-- The bit that a command waits for. -/
theorem awaits_eq (v : UInt64) (stage : Stage) :
    set v (if word (.sent stage) = 39 then 2 else if word (.sent stage) = 42 ∨ word (.sent stage) = 45 then 32
      else 1) = bit v.toNat stage.awaits := by
  cases stage
  case select => exact set_eq 1 rfl
  case speed => exact set_eq 5 rfl
  case tune => exact set_eq 5 rfl
  all_goals exact set_eq 0 rfl

theorem hear_status (h : Shows m s) (h0 : m.words 41 = 0) (v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) 0x30 v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s 0x30 v.toNat) job 128 := by
  unfold OdoDrive.Sdhci.hear
  cases hp : s.phase
  case sent stage =>
    have big : (32 : UInt64) ≤ m.words 18 := by rw [h.phase, hp]; cases stage <;> decide
    have aw := awaits_eq v stage
    rw [← hp, ← h.phase] at aw
    show Does m (if 32 ≤ m.words 18 then _ else _) (if bit v.toNat 15 then _ else if bit v.toNat stage.awaits then _ else _) _ _
    rw [ite_eq_left big, set_eq 15 rfl, aw]
    split
    · exact fails h h0 job _
    · split
      · have a := (arrived_goes h hp).does (job := job) (n := 128) h0
        have e : (OdoDrive.Sdhci.arrived (configOf m.words) s stage).2.2 = [] := by
          cases stage <;> try rfl
          unfold OdoDrive.Sdhci.arrived
          simp only; split <;> rfl
        rw [← e] at a
        exact a
      · exact nothing h h0 job _
  case drained =>
    rw [h.phase, hp]
    show Does m (if set v 0x8000 then _ else if set v 2 then _ else _)
      (if bit v.toNat 15 then _ else if bit v.toNat 1 then _ else _) _ _
    rw [set_eq 15 rfl, set_eq 1 rfl]
    split
    · exact fails h h0 job _
    · split
      · show Does m (if m.words 32 = 1 then _ else if speed m ≤ 1 then _ else _) _ _ _
        obtain ⟨e, l⟩ := speed_eq h
        have b : s.quick = true ↔ m.words 32 = 1 := by rw [← h.quick, decide_eq_true_eq]
        have b' : speed m ≤ 1 ↔ s.speed ≤ 1 := by rw [UInt64.le_iff_toNat_le, e]; exact Iff.rfl
        simp only [b, b']
        split
        · exact (speed_goes h).does h0
        · split
          · have t := speed_shows h 0 (by decide)
            rw [hp] at t
            exact ((speed_goes t).since (m0 := m) (by same) (by same) rfl).does h0
          · next c =>
            have n : (speed m - 1).toNat = s.speed - 1 := by
              rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega)), e]; rfl
            have t := speed_shows h (speed m - 1) (by omega)
            rw [hp, n] at t
            have a := argument_speed (speed m - 1) (by omega)
            rw [n] at a
            have w := (draft (m.set 37 (speed m - 1) (by decide))).w 0x30 0x33 643 (by decide) rfl (by decide) (by decide)
            exact ((fetched t (to := .speed) (command := 0x063a) w ⟨by same, by same, by same, rfl⟩ (by decide) (.inl rfl)
              rfl a.1 rfl a.2).since (m0 := m) (by same) (by same) rfl).does h0
      · exact nothing h h0 job _
  case moving =>
    rw [h.phase, hp]
    show Does m (if set v 0x8000 then _ else if set v 2 then (if m.words 33 = 2 then _ else _) else _)
      (if bit v.toNat 15 then _ else if bit v.toNat 1 then _ else _) _ _
    rw [set_eq 15 rfl, set_eq 1 rfl]
    split
    · exact fails h h0 job _
    · split
      · obtain ⟨k1, k2, k3⟩ := loan_kind h
        have t : Shows (phase m 18) { s with phase := .checking } := by unfold phase; state h
        have t' : Shows (phase m 17) { s with phase := .busy } := by unfold phase; state h
        have f : ∀ p, Same Fixed m (phase m p) ∧ Same Told m (phase m p) := fun p => by
          unfold phase; exact ⟨by same, by same⟩
        have other : Does m (ask (phase m 18) 0x1c) ({ s with phase := .checking }, [.read 0x1c], []) job 128 :=
          (ask_goes t 0x1c (by decide)).quietly (f 18).1 (f 18).2 rfl h0
        have pick : ∀ a b : Answer, (match s.loan with
            | some (.write ..) => a
            | _ => b) = if m.words 33 = 2 then a else b := by
          intro a b
          by_cases hk : m.words 33 = 2
          · rw [ite_eq_left hk, k2 hk]
          · rw [ite_eq_right hk]
            by_cases hk1 : m.words 33 = 1
            · rw [k1 hk1]
            · rcases k3 hk1 hk with e | e <;> rw [e]
        refine Eq.mpr (congrArg (fun x => Does m _ x job 128) (pick _ _)) ?_
        by_cases hk : m.words 33 = 2
        · rw [ite_eq_left hk, ite_eq_left hk]
          exact (ask_goes t' 0x24 (by decide)).quietly (f 17).1 (f 17).2 rfl h0
        · rw [ite_eq_right hk, ite_eq_right hk]; exact other
      · exact nothing h h0 job _
  all_goals
    rw [h.phase, hp]
    exact nothing h h0 job _

theorem complains_eq (v : UInt64) : complains v = OdoDrive.Sdhci.complains v.toNat := by
  unfold complains OdoDrive.Sdhci.complains
  rw [set_eq 30 rfl, set_eq 29 rfl, set_eq 26 rfl, set_eq 23 rfl, set_eq 22 rfl, set_eq 21 rfl, set_eq 20 rfl, set_eq 19 rfl]

theorem toEnd_eq (h : Shows m s) : toEnd m = s.toEnd := by
  obtain ⟨k1, k2, k3⟩ := loan_kind h
  obtain ⟨cap, -⟩ := capacity_eq h
  have ends : (m.words 35 ≤ capacity m ∧ m.words 34 = capacity m - m.words 35) ↔
      (m.words 34).toNat + (m.words 35).toNat = (OdoDrive.Sdhci.blocks s.csd).getD 0 := by
    rw [← cap, ← UInt64.toNat_inj, UInt64.le_iff_toNat_le]
    constructor
    · intro ⟨h1, h2⟩
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)] at h2; omega
    · intro e
      have h1 : (m.words 35).toNat ≤ (capacity m).toNat := by omega
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)]; omega
  unfold toEnd OdoDrive.Sdhci.State.toEnd
  simp only [Mem.get_eq, UInt64.reduceToNat]
  by_cases h1 : m.words 33 = 1
  · rw [k1 h1]; simp [h1, ends]
  by_cases h2 : m.words 33 = 2
  · rw [k2 h2]; simp [h2, ends]
  rcases k3 h1 h2 with e | e <;> rw [e] <;> simp [h1, h2]

theorem strays_eq (h : Shows m s) (v : UInt64) : strays m v = OdoDrive.Sdhci.strays s v.toNat := by
  unfold strays OdoDrive.Sdhci.strays
  rw [set_eq 31 rfl, toEnd_eq h]

theorem low_half (v : UInt64) : (v % 4294967296).toNat = v.toNat % 2 ^ 32 := UInt64.toNat_mod ..

theorem hear_response (h : Shows m s) (h0 : m.words 41 = 0) (v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) 0x10 v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s 0x10 v.toNat) job 128 := by
  rw [h.phase]
  unfold OdoDrive.Sdhci.hear
  have me : Same Fixed m m ∧ Same Told m m ∧ Same Own m m ∧ m.rounds = m.rounds := ⟨Same.rfl, Same.rfl, Same.rfl, rfl⟩
  cases hp : s.phase
  case probed =>
    show Does m (if v % 4096 = 0x1aa then _ else _) (if v.toNat % 4096 = 0x1aa then _ else _) _ _
    have e : v % 4096 = 0x1aa ↔ v.toNat % 4096 = 0x1aa := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod]; exact Iff.rfl
    simp only [e]
    split
    · exact (issued h me (to := .app) (before := []) (draft m) (by decide) rfl rfl rfl rfl (by decide)).does h0
    · exact fails h h0 job _
  case powered =>
    show Does m (if set v 0x80000000 then (if set v 0x40000000 then
        (if m.words 38 = 1 ∧ set v 0x1000000 then _ else _) else _) else _)
      (if bit v.toNat 31 then (if bit v.toNat 30 then _ else _) else _) _ _
    simp only [set_eq (v := v) (p := 0x80000000) 31 rfl, set_eq (v := v) (p := 0x40000000) 30 rfl,
      set_eq (v := v) (p := 0x1000000) 24 rfl, asking_iff h]
    split
    · split
      · by_cases c : s.level = .asking ∧ bit v.toNat 24
        · rw [ite_eq_left c, ite_eq_left c]
          exact (issued h me (to := .lower) (before := []) (stage := 44) (signal := 1) (argument := 0) (command := 0x0b1a)
            (draft m) (by decide) rfl rfl rfl rfl (by decide)).does h0
        · rw [ite_eq_right c, ite_eq_right c]
          exact (issued h me (to := .identify) (before := []) (stage := 36) (signal := 1) (argument := 0)
            (command := 0x0209) (draft m) (by decide) rfl rfl rfl rfl (by decide)).does h0
      · exact fails h h0 job _
    · have t : Shows (soon (phase m 6) 5000)
          { s with phase := .powering, wake := OdoDrive.Sdhci.later s.now 5000 } := by
        unfold soon phase wake; state h
      exact (quiet_goes t).quietly (by unfold soon phase wake; same) (by unfold soon phase wake; same) rfl h0
  case identified =>
    have t : Shows (phase (m.set 24 (v % 4294967296) (by decide)) 8)
        { s with phase := .identity, seen := v.toNat % 2 ^ 32 } := by
      unfold phase; state h
    exact (ask_goes t 0x14 (by decide)).quietly (by unfold phase; same) (by unfold phase; same) rfl h0
  case addressed =>
    have t : Shows (m.set 27 (v % 4294967296) (by decide)) { s with address := v.toNat % 2 ^ 32 } := by state h
    have a := address_eq t
    exact (issued t ⟨Same.rfl, Same.rfl, Same.rfl, rfl⟩ (to := .size) (before := []) (draft _) (by decide) rfl rfl a.1 rfl
      a.2).quietly (by same) (by same) rfl h0
  case judged =>
    show Does m (if complains v then _ else if v / 512 % 16 = 4 ∧ set v 256 then _ else _)
      (if OdoDrive.Sdhci.complains v.toNat then _ else if v.toNat / 512 % 16 = 4 ∧ bit v.toNat 8 then _ else _) _ _
    have e : v / 512 % 16 = 4 ↔ v.toNat / 512 % 16 = 4 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; exact Iff.rfl
    simp only [complains_eq, e, set_eq (v := v) (p := 256) 8 rfl]
    split
    · exact fails h h0 job _
    · split
      · exact (flushed_does h job).later (a := 0) Same.rfl (Nat.le_refl _) (by decide)
      · have t : Shows (phase m 20) { s with phase := .programming } := by unfold phase; state h
        exact (quiet_goes (soonest_shows t 1000)).quietly (by unfold soonest phase wake; same)
          (by unfold soonest phase wake; same) rfl h0
  case sent stage => cases stage <;> exact nothing h h0 job _
  all_goals exact nothing h h0 job _

theorem served_iff (h : Shows m s) : m.words 29 / 4194304 % 4 = 1 ↔ (OdoDrive.Sdhci.blocks s.csd).isSome = true := by
  have l := (m.words 28).toNat_lt
  have c : s.csd = 2 ^ 40 * (m.words 28).toNat + 2 ^ 104 * (m.words 29).toNat := by
    rw [h.csdLow, h.csdHigh]; rfl
  rw [c]
  unfold OdoDrive.Sdhci.blocks bits
  have e : m.words 29 / 4194304 % 4 = 1 ↔
      (2 ^ 40 * (m.words 28).toNat + 2 ^ 104 * (m.words 29).toNat) / 2 ^ 126 % 2 ^ 2 = 1 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; simp only [UInt64.reduceToNat]; omega
  rw [e]
  split <;> simp_all

theorem hear_response3 (h : Shows m s) (h0 : m.words 41 = 0) (v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) 0x1c v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s 0x1c v.toNat) job 128 := by
  rw [h.phase]
  unfold OdoDrive.Sdhci.hear
  cases hp : s.phase
  case checking =>
    show Does m (if complains v || strays m v then _ else _)
      (if OdoDrive.Sdhci.complains v.toNat || OdoDrive.Sdhci.strays s v.toNat then _ else _) _ _
    rw [complains_eq, strays_eq h]
    split
    · exact fails h h0 job _
    · exact succeed_does h h0 job h36
  case capacity =>
    obtain ⟨m1, hm1⟩ : ∃ m1, m1 = m.set 29 (v % 16777216) (by decide) := ⟨_, rfl⟩
    have e : (v % 16777216).toNat = v.toNat % 2 ^ 24 := UInt64.toNat_mod ..
    obtain ⟨s1, hs1⟩ : ∃ s1 : State, s1 = { s with phase := .capacity, csdHigh := v.toNat % 2 ^ 24 } := ⟨_, rfl⟩
    have t : Shows m1 s1 := by
      have t : Shows m1 { s with csdHigh := v.toNat % 2 ^ 24 } := by subst hm1; state h
      rw [hp] at t; rw [hs1]; exact t
    have f : Same Fixed m m1 ∧ Same Told m m1 ∧ m1.rounds = m.rounds := by subst hm1; exact ⟨by same, by same, rfl⟩
    have h1 : m1.words 41 = 0 := (f.2.1 41 (by simp [Told])).trans h0
    have sv := served_iff t
    show Does m (let m := m.set 29 (v % 16777216) (by decide)
      if m.words 29 / 4194304 % 4 = 1 then issue m 640 39 2 (address m) 0x071b (by decide) else fail m)
      (let s : State := { s with phase := .capacity, csdHigh := v.toNat % 2 ^ 24 }
       if (OdoDrive.Sdhci.blocks s.csd).isSome then OdoDrive.Sdhci.issue s .select [] else OdoDrive.Sdhci.fail s) _ _
    simp only
    rw [← hm1, ← hs1]
    simp only [sv]
    split
    · have a := address_eq t
      exact (issued t ⟨Same.rfl, Same.rfl, Same.rfl, rfl⟩ (to := .select) (before := []) (stage := 39) (signal := 2)
        (command := 0x071b) (draft _) (by decide) rfl rfl a.1 rfl a.2).quietly f.1 f.2.1 f.2.2 h0
    · exact (fails t h1 job 128).later (a := 0) (n := 128) f.1 (Nat.le_of_eq f.2.2) (by decide)
  case sent stage => cases stage <;> exact nothing h h0 job _
  all_goals exact nothing h h0 job _

theorem hear_response1 (h : Shows m s) (h0 : m.words 41 = 0) (v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) 0x14 v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s 0x14 v.toNat) job 128 := by
  rw [h.phase]
  unfold OdoDrive.Sdhci.hear
  cases hp : s.phase
  case identity =>
    obtain ⟨who, hw⟩ : ∃ who, who = m.words 24 % 4294967296 + 4294967296 * (v % 4294967296) := ⟨_, rfl⟩
    have e : who.toNat = OdoDrive.wide s.seen (v.toNat % 2 ^ 32) := by
      rw [hw, ← h.seen, UInt64.toNat_add, UInt64.toNat_mul, low_half, low_half]
      unfold OdoDrive.wide; simp only [UInt64.reduceToNat]; omega
    obtain ⟨m1, hm1⟩ : ∃ m1, m1 = if who = m.words 25 then m
      else (m.set 26 (m.words 26 + 1) (by decide)).set 25 who (by decide) := ⟨_, rfl⟩
    have same_iff : who = m.words 25 ↔ OdoDrive.wide s.seen (v.toNat % 2 ^ 32) = s.identity := by
      rw [← e, ← h.identity]; exact UInt64.toNat_inj.symm
    have t : Shows m1 { s with
        identity := OdoDrive.wide s.seen (v.toNat % 2 ^ 32)
        number := if OdoDrive.wide s.seen (v.toNat % 2 ^ 32) = s.identity then s.number
          else (s.number + 1) % 2 ^ 64 } := by
      subst hm1
      by_cases c : who = m.words 25
      · have c' := same_iff.mp c
        rw [ite_eq_left c, ite_eq_left c', c']; exact h
      · rw [ite_eq_right c, ite_eq_right (mt same_iff.mpr c)]
        state h
        all_goals simp [e, h.number]
    have f : Same Fixed m m1 ∧ Same Told m m1 ∧ m1.rounds = m.rounds := by
      subst hm1; split <;> exact ⟨by same, by same, rfl⟩
    have g := (issued t ⟨Same.rfl, Same.rfl, Same.rfl, rfl⟩ (to := .address) (before := []) (place := 640) (stage := 37)
      (signal := 1) (argument := 0) (command := 0x031a) (draft _) (by decide) rfl rfl rfl rfl
      (by decide)).quietly (job := job) (n := 128) f.1 f.2.1 f.2.2 h0
    subst hm1; subst hw
    exact g
  case sized =>
    have t : Shows (phase (m.set 28 (v % 4294967296) (by decide)) 11)
        { s with phase := .capacity, csdLow := v.toNat % 2 ^ 32 } := by
      unfold phase; state h
    exact (ask_goes t 0x1c (by decide)).quietly (by unfold phase; same) (by unfold phase; same) rfl h0
  case sent stage => cases stage <;> exact nothing h h0 job _
  all_goals exact nothing h h0 job _

theorem hear_present (h : Shows m s) (h0 : m.words 41 = 0) (v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) 0x24 v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s 0x24 v.toNat) job 128 := by
  show Does m (hearLines m (m.words 18) v) (OdoDrive.Sdhci.hearLines s v.toNat) job 128
  rw [h.phase]
  unfold OdoDrive.Sdhci.hearLines
  cases hp : s.phase
  case busy =>
    show Does m (if set v 0x100000 then _ else _) (if bit v.toNat 20 then _ else _) _ _
    rw [set_eq 20 rfl]
    split
    · have t : Shows (wake (phase m 18) (m.get 20 (by decide))) { s with phase := .checking, wake := s.due } := by
        unfold phase wake; state h
      exact (ask_goes t 0x1c (by decide)).quietly (by unfold phase wake; same) (by unfold phase wake; same) rfl h0
    · have t := soonest_shows h 100
      rw [hp] at t
      exact (quiet_goes t).quietly (m0 := m) (by unfold soonest wake; same)
        (by unfold soonest wake; same) rfl h0
  case dropping =>
    show Does m (if v / 0x100000 % 16 = 0 then _ else _) (if v.toNat / 2 ^ 20 % 16 = 0 then _ else _) _ _
    have e : v / 0x100000 % 16 = 0 ↔ v.toNat / 2 ^ 20 % 16 = 0 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; exact Iff.rfl
    simp only [e]
    split
    · have t : Shows (soon (((phase m 24).set 38 2 (by decide)).set 37 0 (by decide)) 10000)
          { s with phase := .lowering, level := .low, speed := 0, wake := OdoDrive.Sdhci.later s.now 10000 } := by
        unfold soon phase wake; state h
      have w := (draft (soon (((phase m 24).set 38 2 (by decide)).set 37 0 (by decide)) 10000)).w 0x3e 8 643 (by decide)
        rfl (by decide) (by decide)
      exact Goes.quietly ⟨by same, by same, t.through (by same) (by same), w.finish, rfl⟩
        (by unfold soon phase wake; same) (by unfold soon phase wake; same) rfl h0
    · exact fails h h0 job _
  case rising =>
    show Does m (if v / 0x100000 % 16 = 15 then _ else _) (if v.toNat / 2 ^ 20 % 16 = 15 then _ else _) _ _
    have e : v / 0x100000 % 16 = 15 ↔ v.toNat / 2 ^ 20 % 16 = 15 := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.toNat_div]; exact Iff.rfl
    simp only [e]
    split
    · exact (issued h ⟨Same.rfl, Same.rfl, Same.rfl, rfl⟩ (to := .identify) (before := []) (stage := 36) (signal := 1)
        (argument := 0) (command := 0x0209) (draft m) (by decide) rfl rfl rfl rfl (by decide)).does h0
    · exact fails h h0 job _
  case sent stage => cases stage <;> exact nothing h h0 job _
  all_goals exact nothing h h0 job _

theorem hear_control2 (h : Shows m s) (h0 : m.words 41 = 0) (v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) 0x3e v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s 0x3e v.toNat) job 128 := by
  show Does m (hearLevel m (m.words 18) v) (OdoDrive.Sdhci.hearLevel (configOf m.words) s v.toNat) job 128
  rw [h.phase]
  unfold OdoDrive.Sdhci.hearLevel
  cases hp : s.phase
  case lowering =>
    show Does m (if set v 8 then _ else _) (if bit v.toNat 3 then _ else _) _ _
    rw [set_eq 3 rfl]
    split
    · obtain ⟨d, d'⟩ := divided_toNat (slow m)
      rw [slow_eq h] at d d'
      have k : (divided (slow m) + 5).toNat =
          OdoDrive.Sdhci.divided (OdoDrive.Sdhci.slow (configOf m.words)) + 5 := by
        rw [UInt64.toNat_add, d]; simp; omega
      have t : Shows (soon (phase m 25) 1000)
          { s with phase := .rising, wake := OdoDrive.Sdhci.later s.now 1000 } := by
        unfold soon phase wake; state h
      have w := (draft (soon (phase m 25) 1000)).w 0x2c (divided (slow m) + 5) 643 (by decide)
        rfl (by decide) (by omega)
      rw [k] at w
      exact Goes.quietly ⟨by same, by same, t.through (by same) (by same), w.finish, rfl⟩
        (by unfold soon phase wake; same) (by unfold soon phase wake; same) rfl h0
    · exact fails h h0 job _
  case tuned =>
    show Does m (if set v 64 then (if m.words 31 < 39 then _ else _) else if set v 128 then _ else _)
      (if bit v.toNat 6 then _ else if bit v.toNat 7 then _ else _) _ _
    have e : m.words 31 < 39 ↔ s.fetched < 39 := by rw [← h.fetched, UInt64.lt_iff_toNat_lt]; exact Iff.rfl
    simp only [set_eq (v := v) (p := 64) 6 rfl, set_eq (v := v) (p := 128) 7 rfl, e]
    split
    · split
      · next c =>
        have n : (m.words 31 + 1).toNat = s.fetched + 1 := by
          rw [UInt64.toNat_add, h.fetched]; simp; omega
        have t : Shows (m.set 31 (m.words 31 + 1) (by decide)) { s with phase := .tuned, fetched := s.fetched + 1 } := by
          rw [← hp]; state h
          all_goals simp [n]
        exact ((fetched t (to := .tune) (argument := 0) (command := 0x133a) (draft _) ⟨Same.rfl, Same.rfl, Same.rfl, rfl⟩
          (by decide) (.inr rfl) rfl rfl rfl (by decide)).since (m0 := m) (by same) (by same) rfl).does h0
      · exact fails h h0 job _
    · split
      · exact (opened_goes h (draft m) ⟨Same.rfl, Same.rfl, Same.rfl, rfl⟩ (by decide)).does h0
      · exact fails h h0 job _
  case sent stage => cases stage <;> exact nothing h h0 job _
  all_goals exact nothing h h0 job _

theorem hear_data (h : Shows m s) (h0 : m.words 41 = 0) (v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) 0x20 v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s 0x20 v.toNat) job 128 := by
  rw [h.phase]
  unfold OdoDrive.Sdhci.hear
  cases hp : s.phase
  case drain =>
    obtain ⟨m1, hm1⟩ : ∃ m1, m1 = if m.words 31 = 4 then m.set 32 (if v % 16 = speed m then 1 else 0) (by decide)
      else m := ⟨_, rfl⟩
    have e4 : m.words 31 = 4 ↔ s.fetched = 4 := by rw [← h.fetched, ← UInt64.toNat_inj]; exact Iff.rfl
    have e15 : 15 ≤ m.words 31 ↔ 15 ≤ s.fetched := by rw [← h.fetched, UInt64.le_iff_toNat_le]; exact Iff.rfl
    have e1 : v % 16 = speed m ↔ v.toNat % 16 = s.speed := by
      rw [← UInt64.toNat_inj, UInt64.toNat_mod, (speed_eq h).1]; exact Iff.rfl
    obtain ⟨quick, hq⟩ : ∃ quick, quick = if s.fetched = 4 then decide (v.toNat % 16 = s.speed) else s.quick := ⟨_, rfl⟩
    have t : Shows m1 { s with quick } := by
      subst hm1; subst hq
      simp only [e4]
      split
      · simp only [e1]
        by_cases c : v.toNat % 16 = s.speed <;> simp only [c, ite_true, ite_false, decide_true, decide_false] <;> state h
      · exact h
    have f : Same Fixed m m1 ∧ Same Told m m1 ∧ m1.rounds = m.rounds := by
      subst hm1; split <;> exact ⟨by same, by same, rfl⟩
    have w20 : m1.words 20 = m1.words 20 := rfl
    have w31 : m1.words 31 = m.words 31 := by subst hm1; split <;> simp
    show Does m (if 15 ≤ m.words 31 then ask (wake (phase (if m.words 31 = 4 then m.set 32 (if v % 16 = speed m then 1 else 0)
        (by decide) else m) 13) ((if m.words 31 = 4 then m.set 32 (if v % 16 = speed m then 1 else 0) (by decide) else m).get
        20 (by decide))) 0x30 else ask ((if m.words 31 = 4 then m.set 32 (if v % 16 = speed m then 1 else 0) (by decide)
        else m).set 31 (m.words 31 + 1) (by decide)) 0x20)
      (let quick := if s.fetched = 4 then decide (v.toNat % 16 = s.speed) else s.quick
       if 15 ≤ s.fetched then ({ s with phase := .drained, wake := s.due, quick := s.quick }, [.read 0x30], [])
        else ({ s with phase := .drain, fetched := s.fetched + 1, quick }, [.read 0x20], [])) _ _
    rw [← hm1]
    simp only [e15]
    rw [← hq]
    split
    · next c =>
      have q : quick = s.quick := by rw [hq, ite_eq_right (by omega)]
      rw [q] at t
      have t' : Shows (wake (phase m1 13) (m1.get 20 (by decide)))
          { s with phase := .drained, wake := s.due, quick := s.quick } := by
        unfold phase wake; state t
      exact (ask_goes t' 0x30 (by decide)).quietly (f.1.trans (by unfold phase wake; same))
        (f.2.1.trans (by unfold phase wake; same)) f.2.2 h0
    · next c =>
      have big : (m.words 31 + 1).toNat = s.fetched + 1 := by
        rw [UInt64.toNat_add, h.fetched]; simp; omega
      have t' : Shows (m1.set 31 (m.words 31 + 1) (by decide)) { s with phase := .drain, fetched := s.fetched + 1, quick } := by
        rw [hp] at t
        state t
        all_goals simp [big]
      exact (ask_goes t' 0x20 (by decide)).quietly (f.1.trans (by same)) (f.2.1.trans (by same)) f.2.2 h0
  case sent stage => cases stage <;> exact nothing h h0 job _
  all_goals exact nothing h h0 job _

/-- The register that a phase waits for. -/
theorem asks_eq (p : Phase) (h : p ≠ .off ∧ p ≠ .reset ∧ p ≠ .settle ∧ p ≠ .powering ∧ p ≠ .programming ∧ p ≠ .ready ∧ p ≠ .cut) :
    (asks (word p)).toNat = p.asks ∧ (asks (word p)).toNat < 2 ^ 32 := by
  cases p with
  | sent stage => cases stage <;> decide
  | _ => first | decide | simp at h

theorem timed_does (h : Shows m s) (h0 : m.words 41 = 0) {time : UInt64} (e : time.toNat = s.now) (job : Job) :
    Does m (timed m (m.words 18) time) (OdoDrive.Sdhci.tick s) job 128 := by
  have a := address_eq h
  have me : Same Fixed m m ∧ Same Told m m ∧ Same Own m m ∧ m.rounds = m.rounds := ⟨Same.rfl, Same.rfl, Same.rfl, rfl⟩
  have late : m.words 20 ≤ time ↔ s.due ≤ s.now := by rw [UInt64.le_iff_toNat_le, h.due, e]
  have woken : m.words 21 ≤ time ↔ s.wake ≤ s.now := by rw [UInt64.le_iff_toNat_le, h.wake, e]
  have asking : ∀ p : Phase, (p ≠ .off ∧ p ≠ .reset ∧ p ≠ .settle ∧ p ≠ .powering ∧ p ≠ .programming ∧ p ≠ .ready ∧ p ≠ .cut) →
      Does m (if m.words 20 ≤ time then fail m else ask m (asks (word p)))
        (if s.due ≤ s.now then OdoDrive.Sdhci.fail s else OdoDrive.Sdhci.ask s p.asks) job 128 := by
    intro p hp
    obtain ⟨a1, a2⟩ := asks_eq p hp
    simp only [late]
    split
    · exact fails h h0 job _
    · rw [← a1]; exact (ask_goes h _ a2).does h0
  have pause : ∀ {m' : M} {x : Answer}, Does m m' x job 128 →
      Does m (if m.words 20 ≤ time then fail m else if m.words 21 ≤ time then m' else quiet m)
        (if s.due ≤ s.now then OdoDrive.Sdhci.fail s else if s.wake ≤ s.now then x else OdoDrive.Sdhci.still s) job
        128 := by
    intro m' x d
    simp only [late, woken]
    split
    · exact fails h h0 job _
    · split
      · exact d
      · exact nothing h h0 job _
  rw [h.phase]
  unfold OdoDrive.Sdhci.tick
  cases hp : s.phase
  case off => exact (begin_goes h).does h0
  case ready => exact nothing h h0 job _
  case reset => exact (ask_goes h 0x2f (by decide)).does h0
  case settle =>
    exact pause ((issued h me (to := .go) (before := []) (stage := 32) (signal := 1) (argument := 0) (command := 0)
      (draft m) (by decide) rfl rfl rfl rfl (by decide)).does h0)
  case powering =>
    exact pause ((issued h me (to := .app) (before := []) (stage := 34) (signal := 1) (argument := 0)
      (command := 0x371a) (draft m) (by decide) rfl rfl rfl rfl (by decide)).does h0)
  case programming =>
    exact pause ((issued h me (to := .status) (before := []) (stage := 43) (signal := 1) (argument := address m)
      (command := 0x0d1a) (draft m) (by decide) rfl rfl a.1 rfl a.2).does h0)
  case cut =>
    have t : Shows (soon (phase m 22) 10000)
        { s with phase := .lift, wake := OdoDrive.Sdhci.later s.now 10000 } := by
      unfold soon phase wake; state h
    have w := (draft (soon (phase m 22) 10000)).w 0x29 0x0f 643 (by decide) rfl (by decide) (by decide)
    exact pause (Goes.quietly ⟨by same, by same, t.through (by same) (by same), w.finish, rfl⟩
      (by unfold soon phase wake; same) (by unfold soon phase wake; same) rfl h0)
  case lift => exact pause ((ask_goes h 0x2c (by decide)).does h0)
  case dropping => exact pause ((ask_goes h 0x24 (by decide)).does h0)
  case lowering => exact pause ((ask_goes h 0x3e (by decide)).does h0)
  case rising => exact pause ((ask_goes h 0x24 (by decide)).does h0)
  case sent stage => cases stage <;> exact asking (.sent _) (by decide)
  all_goals exact asking _ (by decide)

/-- **What the driver does when it hears the time.** -/
theorem tick_does (h : Shows m s) (h0 : m.words 41 = 0) (now : UInt64) (job : Job) :
    Does m (tick m (m.words 18) now) (OdoDrive.Sdhci.tick { s with now := max now.toNat s.now }) job 128 := by
  obtain ⟨time, ht⟩ : ∃ time, time = if m.get 19 (by decide) < now then now else m.get 19 (by decide) := ⟨_, rfl⟩
  have e : time.toNat = max now.toNat s.now := by
    have w : (m.get 19 (by decide)).toNat = s.now := h.now
    rw [ht]
    split
    · next c => rw [UInt64.lt_iff_toNat_lt, w] at c; omega
    · next c => rw [UInt64.lt_iff_toNat_lt, w] at c; rw [w]; omega
  unfold tick
  simp only
  rw [← ht, ← e]
  have t : Shows (m.set 19 time (by decide)) { s with now := time.toNat } := by state h
  have d := timed_does t (by simpa using h0) rfl job
  rw [show (m.set 19 time (by decide)).words 18 = m.words 18 by simp] at d
  exact d.later (a := 0) (by same) (Nat.le_refl _) (by decide)

/-- **What the driver hears,** whatever register and value it is told. -/
theorem hear_does (h : Shows m s) (h0 : m.words 41 = 0) (register v : UInt64) (job : Job)
    (h17 : (m.get 17 (by decide)).toNat ≤ 8) (h36 : (m.get 36 (by decide)).toNat ≤ 128) :
    Does m (hear m (m.words 18) register v h17 h36)
      (OdoDrive.Sdhci.hear (configOf m.words) s register.toNat v.toNat) job 128 := by
  by_cases c1 : register = 0x30
  · subst c1; exact hear_status h h0 v job h17 h36
  by_cases c2 : register = 0x10
  · subst c2; exact hear_response h h0 v job h17 h36
  by_cases c3 : register = 0x1c
  · subst c3; exact hear_response3 h h0 v job h17 h36
  by_cases c4 : register = 0x24
  · subst c4; exact hear_present h h0 v job h17 h36
  by_cases c5 : register = 0x14
  · subst c5; exact hear_response1 h h0 v job h17 h36
  by_cases c6 : register = 0x20
  · subst c6; exact hear_data h h0 v job h17 h36
  by_cases c7 : register = 0x2f
  · subst c7; exact hear_reset h h0 v job h17 h36
  by_cases c8 : register = 0x2c
  · subst c8; exact hear_clock h h0 v job h17 h36
  by_cases c9 : register = 0x3e
  · subst c9; exact hear_control2 h h0 v job h17 h36
  have no : OdoDrive.Sdhci.hear (configOf m.words) s register.toNat v.toNat = OdoDrive.Sdhci.still s := by
    unfold OdoDrive.Sdhci.hear
    rw [ite_eq_right (c := register.toNat = OdoDrive.Sdhci.softwareReset) (fun e => c7 (UInt64.toNat_inj.mp e)), ite_eq_right (c := register.toNat = OdoDrive.Sdhci.clockControl) (fun e => c8 (UInt64.toNat_inj.mp e)),
      ite_eq_right (c := register.toNat = OdoDrive.Sdhci.status) (fun e => c1 (UInt64.toNat_inj.mp e)), ite_eq_right (c := register.toNat = OdoDrive.Sdhci.response) (fun e => c2 (UInt64.toNat_inj.mp e)),
      ite_eq_right (c := register.toNat = OdoDrive.Sdhci.response1) (fun e => c5 (UInt64.toNat_inj.mp e)), ite_eq_right (c := register.toNat = OdoDrive.Sdhci.response3) (fun e => c3 (UInt64.toNat_inj.mp e)),
      ite_eq_right (c := register.toNat = OdoDrive.Sdhci.dataPort) (fun e => c6 (UInt64.toNat_inj.mp e)), ite_eq_right (c := register.toNat = OdoDrive.Sdhci.present) (fun e => c4 (UInt64.toNat_inj.mp e)),
      ite_eq_right (c := register.toNat = OdoDrive.Sdhci.hostControl2) (fun e => c9 (UInt64.toNat_inj.mp e))]
  rw [no]
  unfold hear
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5, ite_eq_right c6,
    ite_eq_right c7, ite_eq_right c8, ite_eq_right c9]
  exact nothing h h0 job _

end OdoDrive.Core.Sdhci
