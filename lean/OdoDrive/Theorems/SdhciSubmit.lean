-- SPDX-License-Identifier: MIT
import OdoDrive.Theorems.SdhciJobs

/-!
# What the SD card driver does when it takes a request

A request is taken only when the card is ready, so nothing else is under way. Its buffers were looked at
(`taken`), which is where every address and length in the table comes from.
-/

namespace OdoDrive.Sdhci

/-! ## What was looked at -/

/-- What holds of the buffers of a request that was taken. -/
structure Fit (c : Config) (job : Job) : Prop where
  /-- Each can be named by a descriptor. -/
  named : ∀ b ∈ job.buffers, Named c b
  /-- Each lies in one part of the memory for buffers. -/
  inside : ∀ b ∈ job.buffers, ∃ r ∈ c.memory.grant.buffers, b.Within r
  /-- They share nothing. -/
  apart : job.buffers.Pairwise Span.Apart
  /-- They hold whole blocks. -/
  whole : job.Whole

theorem usable_inside {c : Config} {b : Span} (h : usable c b = true) :
    ∃ r ∈ c.memory.grant.buffers, b.Within r := by
  simp only [usable, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, r, hr, h1, h2⟩ := h
  exact ⟨r, hr, .inr ⟨h1, h2⟩⟩

theorem usable_named {c : Config} (valid : c.Valid) {b : Span} (h : usable c b = true) : Named c b := by
  simp only [usable, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, -⟩, r, hr, h3, h4⟩ := h
  refine ⟨.inr ⟨r, hr, .inr ⟨h3, h4⟩⟩, ⟨h1, h2⟩, ?_⟩
  have hb := valid.memory.reached r (.tail _ hr)
  cases hw : c.wide with
  | false =>
    rw [valid.short hw] at hb
    simp only [Bool.false_eq_true, ite_false]; omega
  | true =>
    have : 2 ^ c.memory.addressBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) valid.memory.bits.2
    simp only [ite_true]; omega

/-- What it means that blocks can be moved. -/
theorem movable_fits {c : Config} (valid : c.Valid) {s : State} {first count : Nat} {buffers : List Span}
    (h : movable c s first count buffers = true) :
    1 ≤ count ∧ first + count ≤ capacityOf s ∧ buffers ≠ [] ∧ buffers.length ≤ c.entries ∧
      (∀ b ∈ buffers, Named c b) ∧ (∀ b ∈ buffers, ∃ r ∈ c.memory.grant.buffers, b.Within r) ∧
      buffers.Pairwise Span.Apart ∧ (buffers.map (·.length)).sum = 512 * count := by
  simp only [movable, together, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  refine ⟨h1, h3, ?_, h4, fun b hb => usable_named valid (h5 b hb), fun b hb => usable_inside (h5 b hb), h6, h7⟩
  rintro rfl
  simp at h7; omega

theorem taken_ready {c : Config} {s : State} {job : Job} (h : taken c s job = true) : s.phase = .ready := by
  cases job <;> simp [taken] at h <;> first | exact h.1.1 | exact h.1

theorem taken_fits {c : Config} (valid : c.Valid) {s : State} {job : Job} (h : taken c s job = true) :
    Fit c job := by
  cases job with
  | flush => exact ⟨by simp [Job.buffers], by simp [Job.buffers], .nil, trivial⟩
  | _ first count buffers =>
    simp only [taken, Bool.and_eq_true] at h
    obtain ⟨-, -, -, -, h1, h2, h3, h4⟩ := movable_fits valid h.2
    exact ⟨h1, h2, h3, h4⟩

/-- A card whose capacity is not zero is ready, and says how many blocks it has. -/
theorem capacity_known {s : State} (h : 1 ≤ capacityOf s) :
    ∃ csd, ready s = some csd ∧ blocks csd = some (capacityOf s) := by
  unfold capacityOf at h ⊢
  cases hr : ready s with
  | none => rw [hr] at h; cases h
  | some csd =>
    rw [hr] at h
    cases hb : blocks csd with
    | none => simp [hb] at h
    | some n => exact ⟨csd, rfl, by simp [hb]⟩

/-! ## What is sent -/

theorem register_past {t : Trace} {r' v' r v : Nat} (h : r' ≠ softwareReset ∧ r' ≠ r ∧ r' ≠ command) :
    Register (.write r' v' :: t) r v ↔ Register t r v := by
  rw [register_write h.1, ite_eq_right h.2.1, ite_eq_right fun e => h.2.2 e.1]

/-- What the trace holds before the command that moves blocks. -/
def before (c : Config) (first count mode : Nat) (buffers : List Span) (t : Trace) : Trace :=
  .write transferMode mode :: .write argument first :: .write blockCount count ::
    .write tableHigh (c.memory.grant.rings.start / 2 ^ 32) ::
    .write tableLow (c.memory.grant.rings.start % 2 ^ 32) ::
    .store c.memory.grant.rings.start (table c.wide buffers) 0 :: t

theorem move_trace (c : Config) (first count mode code : Nat) (buffers : List Span) (t : Trace) :
    added (move c first count mode code buffers) ++ t =
      .write command code :: before c first count mode buffers t := by
  unfold move
  rw [List.cons_append, added_cons, added_append, (care_events c buffers).2]
  rfl

theorem before_registers (c : Config) (first count mode : Nat) (buffers : List Span) (t : Trace) :
    let b := before c first count mode buffers t
    Register b argument first ∧ Register b blockCount count ∧ (∀ v, Register b transferMode v → v = mode) := by
  refine ⟨?_, ?_, fun v h => (register_same (by decide)).mp h⟩
  · exact (register_other (by decide)).mpr ((register_same (by decide)).mpr rfl)
  · exact (register_past (by decide)).mpr ((register_past (by decide)).mpr
      ((register_same (by decide)).mpr rfl))

theorem before_aimed {c : Config} {first count mode : Nat} {buffers : List Span} {t : Trace} (w : Wired c t) :
    Wired c (before c first count mode buffers t) ∧ Aimed c (before c first count mode buffers t) := by
  have k : ∀ r v, r = hostControl ∨ r = hostControl2 →
      Register (before c first count mode buffers t) r v → Register t r v := by
    rintro r v (rfl | rfl) h
    all_goals
      exact register_store.mp ((register_other (by decide)).mp ((register_other (by decide)).mp
        ((register_other (by decide)).mp ((register_other (by decide)).mp
          ((register_other (by decide)).mp h)))))
  have h1 : ∀ v, _ := fun v h => w.1 v (k _ v (.inl rfl) h)
  have h2 : ∀ v, _ := fun v h => w.2 v (k _ v (.inr rfl) h)
  refine ⟨⟨h1, h2⟩, h1, h2, fun v h => ?_, fun v h => ?_⟩
  · exact (register_same (by decide)).mp ((register_past (by decide)).mp ((register_past (by decide)).mp
      ((register_past (by decide)).mp ((register_past (by decide)).mp h))))
  · exact (register_same (by decide)).mp ((register_past (by decide)).mp ((register_past (by decide)).mp
      ((register_past (by decide)).mp h)))

/-- The command goes out with a table that names nothing but the request's buffers. -/
theorem move_kept {c : Config} {first count mode code : Nat} {buffers : List Span} {t : Trace}
    (named : ∀ b ∈ buffers, Named c b) (h0 : buffers ≠ []) (hl : buffers.length ≤ c.entries)
    (w : Wired c t) (k : t.Kept (allows c)) :
    (added (move c first count mode code buffers) ++ t).Kept (allows c) := by
  have e := entries_stored (t := t) (last := 0) h0 hl named
  have other : ∀ r v (t : Trace), r ≠ command → allows c (.write r v) t := fun _ _ _ h h' => absurd h' h
  rw [move_trace]
  refine ⟨fun _ _ => .inr ⟨(before_aimed w).2, buffers.length, ?_⟩, other _ _ _ (by decide), other _ _ _ (by decide),
    other _ _ _ (by decide), other _ _ _ (by decide), other _ _ _ (by decide), ⟨rfl, _, h0, hl, rfl, named⟩, k⟩
  have no : ∀ r v a ws l, Event.write r v ≠ .store a ws l := by intros; simp
  exact entries_kept (no _ _) (entries_kept (no _ _) (entries_kept (no _ _)
    (entries_kept (no _ _) (entries_kept (no _ _) e))))

theorem move_traced {c : Config} {first count mode code : Nat} {buffers : List Span} {t0 t : Trace}
    (hc : bit code 5 = true) (w : Wired c t) (hclear : Cleared t) (ht : t0 <:+ t) :
    Traced c .moving t0 (added (move c first count mode code buffers) ++ t) := by
  rw [move_trace]
  have hb : t <:+ before c first count mode buffers t := ⟨[_, _, _, _, _, _], rfl⟩
  have cl : Cleared (before c first count mode buffers t) := by
    unfold before
    exact Cleared.cons (by intro v h; cases h) <| Cleared.cons (by intro v h; cases h) <|
      Cleared.cons (by intro v h; cases h) <| Cleared.cons (by intro v h; cases h) <|
      Cleared.cons (by intro v h; cases h) <| Cleared.cons (by intro v h; cases h) hclear
  refine ⟨(ht.trans hb).trans (List.suffix_cons _ _), fun _ _ => ?_, by simp, by simp,
    fun _ => ⟨[], code, _, rfl, hc, noCommand_nil, cl, ht.trans hb⟩, by simp⟩
  have w' := (before_aimed (first := first) (count := count) (mode := mode) (buffers := buffers) w).1
  exact ⟨fun v h => w'.1 v ((register_other (by decide)).mp h),
    fun v h => w'.2 v ((register_other (by decide)).mp h)⟩

theorem move_asks (c : Config) (first count mode code : Nat) (buffers : List Span) :
    ∀ a ∈ move c first count mode code buffers, a.asks = false := by
  intro a ha
  unfold move at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · obtain ⟨b, rfl⟩ := mem_care ha; rfl
  · simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A command that moves blocks goes out after this trace, for this request. -/
def Ordered (v : Nat) (t : Trace) (job : Job) : Prop :=
  ∃ first count, bits v 8 6 ∈ [18, 25] ∧ Register t argument first ∧ Register t blockCount count ∧
    (∀ mode, Register t transferMode mode → bit mode 1) ∧
    ((bits v 8 6 = 18 ∧ ∃ buffers, job = .read first count buffers) ∨
      (bits v 8 6 = 25 ∧ ∃ buffers, job = .write first count buffers))

/-- What the driver does when it takes a request. -/
structure Takes (c : Config) (s : State) (t : Trace) (job : Job) (answer : Answer) : Prop where
  /-- It is lent the buffers. -/
  loan : answer.1.loan = some job
  /-- The next request has another ticket. -/
  next : answer.1.next = s.next + 1
  /-- It has not forgotten the time. -/
  now : answer.1.now = s.now
  /-- The request has a limit. -/
  due : answer.1.due = later s.now c.limit
  /-- It is open. -/
  working : answer.1.phase.working = true
  /-- Its state is as it should be. -/
  sane : Sane answer.1
  /-- It says so. -/
  news : answer.2.2 = [.accepted s.next job]
  /-- The trace holds what it has to. -/
  traced : ∀ t0, t0 <:+ t → Traced c answer.1.phase t0 (added answer.2.1 ++ t)
  /-- The rules are kept. -/
  kept : t.Kept (allows c) → (added answer.2.1 ++ t).Kept (allows c)
  /-- Only the last action asks. -/
  asks : ∀ a ∈ answer.2.1.dropLast, a.asks = false
  /-- The one new command that moves blocks is for this request. -/
  commands : ∀ v t1, .write command v :: t1 <:+ added answer.2.1 ++ t → .write command v :: t1 <:+ t ∨
    bits v 8 6 ∈ allowed ∧ (bits v 8 6 ∈ moves → t <:+ t1 ∧ Ordered v t1 job)

theorem submit_takes {c : Config} (valid : c.Valid) {s : State} {t : Trace} {job : Job}
    (h : Traced c s.phase [] t) (ht : taken c s job = true) : Takes c s t job (submit c s job) := by
  have hp := taken_ready ht
  have fit := taken_fits valid ht
  have w := h.wired (by rw [hp]; decide) (by rw [hp]; decide)
  have cl := h.cleared (by simp [hp])
  -- Blocks: both directions are alike.
  have moved : ∀ first count buffers mode code, job.buffers = buffers → job ≠ .flush →
      movable c s first count buffers = true → bit code 5 = true → bits code 8 6 ∈ allowed →
      Ordered code (before c first count mode buffers t) job →
      Takes c s t job ({ s with
          next := s.next + 1, loan := some job, due := later s.now c.limit
          wake := later s.now c.limit, phase := .moving }, move c first count mode code buffers,
        [.accepted (s.next + 1 - 1) job]) := by
    intro first count buffers mode code hj hf hm hc ha ho
    obtain ⟨-, -, h0, hl, hn, -, -, -⟩ := movable_fits valid hm
    refine ⟨rfl, rfl, rfl, rfl, rfl, sane_moving (.inl rfl) rfl hf fit.whole, rfl,
      fun t0 h0 => move_traced hc w cl h0, move_kept hn h0 hl w,
      fun a ha => move_asks _ _ _ _ _ _ a (List.dropLast_subset _ ha), ?_⟩
    intro v t1 hv
    rw [move_trace] at hv
    rcases List.suffix_cons_iff.mp hv with e | hv
    · cases e
      exact .inr ⟨ha, fun _ => ⟨⟨[_, _, _, _, _, _], rfl⟩, ho⟩⟩
    · refine .inl ?_
      unfold before at hv
      iterate 6
        rcases List.suffix_cons_iff.mp hv with e | hv
        · cases e
      exact hv
  unfold submit
  rw [ite_eq_left ht]
  cases job with
  | read first count buffers =>
    simp only [taken, Bool.and_eq_true] at ht
    refine moved _ _ _ 0x37 0x123a rfl (by simp) ht.2 (by decide) (by decide) ?_
    have r := before_registers c first count 0x37 buffers t
    exact ⟨first, count, by decide, r.1, r.2.1, fun m hm => by rw [r.2.2 m hm]; decide, .inl ⟨by decide, _, rfl⟩⟩
  | write first count buffers =>
    simp only [taken, Bool.and_eq_true] at ht
    refine moved _ _ _ 0x27 0x193a rfl (by simp) ht.2 (by decide) (by decide) ?_
    have r := before_registers c first count 0x27 buffers t
    exact ⟨first, count, by decide, r.1, r.2.1, fun m hm => by rw [r.2.2 m hm]; decide, .inr ⟨by decide, _, rfl⟩⟩
  | flush =>
    have d := fun t0 (h0 : t0 <:+ t) => did_issue (c := c)
      { s with next := s.next + 1, loan := some .flush, due := later s.now c.limit, wake := later s.now c.limit }
      .status [] (by simp) (by simp) h0 w
    have d0 := d [] (List.nil_suffix)
    refine ⟨rfl, rfl, rfl, rfl, rfl, sane_flush (.inl rfl) rfl, rfl, fun t0 h0 => (d t0 h0).traced, d0.kept,
      d0.asks, fun v t1 hv => ?_⟩
    rcases d0.commands v t1 hv with hv | hv
    · exact .inl hv
    · exact .inr ⟨hv.1, fun h => absurd h hv.2⟩

end OdoDrive.Sdhci
