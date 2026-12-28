-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Theorems.Careful
import OdoDrive.Sdhci.Driver.Theorems.Paced

/-!
# The promises of the SD card driver

`driver_keeps` proves every promise in `Driver.Promise`, and `card_keeps` those in `Sdhci.Card.Promise`, for
the driver that `OdoDrive.Sdhci.Driver.Spec` describes. `transferAddresses_in_driverRegion` is the main theorem.

They follow from one statement about everything that can happen (`Inv`). It holds at the start, and each
call keeps it: `Inv.goes` for what the driver hears and for the time, `Inv.takes` for a request.
-/

namespace OdoDrive.Sdhci

/-! ## Tickets -/

theorem mem_tickets {f : News Job → Option Nat} {said : List (Said Job)} {k : Nat} :
    k ∈ tickets f said ↔ ∃ x ∈ said, f x.news = some k := by simp [tickets]

theorem tickets_append (f : News Job → Option Nat) (a b : List (Said Job)) :
    tickets f (a ++ b) = tickets f a ++ tickets f b := by simp [tickets]

theorem took_mem {said : List (Said Job)} {t : Trace} {n k : Nat} {q : Job}
    (h : ⟨t, n, .accepted k q⟩ ∈ said) : k ∈ tickets took said := mem_tickets.mpr ⟨_, h, rfl⟩

/-- A ticket was given out once. -/
theorem took_once {said : List (Said Job)} (h : (tickets took said).Pairwise (· > ·)) {t t' : Trace}
    {n n' k : Nat} {q q' : Job} (h1 : ⟨t, n, .accepted k q⟩ ∈ said) (h2 : ⟨t', n', .accepted k q'⟩ ∈ said) :
    t = t' ∧ n = n' ∧ q = q' := by
  induction said with
  | nil => cases h1
  | cons x said ih =>
    have h' : (tickets took said).Pairwise (· > ·) := by
      rw [show x :: said = [x] ++ said from rfl, tickets_append] at h
      exact (List.pairwise_append.mp h).2.1
    have apart : ∀ t n q t' n' q', x = ⟨t, n, .accepted k q⟩ → ⟨t', n', .accepted k q'⟩ ∈ said → False := by
      rintro t n q t' n' q' rfl hm
      have := (List.pairwise_cons.mp (show (k :: tickets took said).Pairwise (· > ·) from h)).1 k (took_mem hm)
      exact Nat.lt_irrefl _ this
    rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
    · rw [← e1] at e2; cases e2; exact ⟨rfl, rfl, rfl⟩
    · exact (apart _ _ _ _ _ _ e1.symm h2).elim
    · exact (apart _ _ _ _ _ _ e2.symm h1).elim
    · exact ih h' h1 h2

/-- Of two requests, the one that was taken later has the higher ticket. -/
theorem took_later {said later middle earlier : List (Said Job)} (h : (tickets took said).Pairwise (· > ·))
    {t t' : Trace} {n n' k k' : Nat} {q q' : Job}
    (hs : said = later ++ ⟨t, n, .accepted k q⟩ :: middle ++ ⟨t', n', .accepted k' q'⟩ :: earlier) :
    k' < k ∧ k ∈ tickets took said ∧ k' ∈ tickets took said := by
  subst hs
  refine ⟨?_, mem_tickets.mpr ⟨⟨t, n, .accepted k q⟩, by simp, rfl⟩,
    mem_tickets.mpr ⟨⟨t', n', .accepted k' q'⟩, by simp, rfl⟩⟩
  rw [List.append_assoc, tickets_append] at h
  exact (List.pairwise_cons.mp (show (k :: tickets took _).Pairwise (· > ·) from (List.pairwise_append.mp h).2.1)).1
    k' (mem_tickets.mpr ⟨⟨t', n', .accepted k' q'⟩, by simp, rfl⟩)

/-! ## What holds at every moment -/

theorem Commanded.more {said more : List (Said Job)} {t t1 t2 : Trace} (h : Commanded said t)
    (hs : t <:+ t1) (hn : ∀ x ∈ more, x.trace = t1)
    (hc : ∀ v t', .write command v :: t' <:+ t2 → .write command v :: t' <:+ t ∨
      bits v 24 6 ∈ allowed ∧ bits v 24 6 ∉ moves) : Commanded (more ++ said) t2 := by
  intro v t' ht
  rcases hc v t' ht with ht | ht
  · refine ⟨(h v t' ht).1, fun hm => ?_⟩
    obtain ⟨k, job, t0, time, h1, h2, h3, h4⟩ := (h v t' ht).2 hm
    refine ⟨k, job, t0, time, h1, List.mem_append_right _ h2, h3, fun x hx moved e => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · rw [hn x hx]; exact ((List.suffix_cons _ _).trans ht).trans hs
    · exact h4 x hx moved e
  · exact ⟨ht.1, fun hm => absurd hm ht.2⟩

/-- A step that takes no request keeps all of it. `t` is the trace before, `t1` the one with what the driver
was just told. -/
theorem Inv.goes {c : Config} {s : State} {t t1 : Trace} {time : Nat} {said : List (Said Job)}
    {answer : Answer} (inv : Inv c s t time said) (fate : Fate s answer) (hs : t <:+ t1)
    (did : ∀ t0, Traced c s.phase t0 t → Traced c s.phase t0 t1 ∧ Did c t0 t1 answer)
    (kept : t1.Kept (allows c)) (told : ∀ v t', .write command v :: t' <:+ t1 → .write command v :: t' <:+ t)
    (reset : s.phase = .reset → ∀ k, .returned k ∈ answer.2.2 → ∀ t0, ResetSent t0 t → Shown c t0 t1) :
    Inv c answer.1 (added answer.2.1 ++ t1) time (fresh t1 time answer.2.2 ++ said) := by
  have d := (did _ inv.traced).2
  have comm : Commanded (fresh t1 time answer.2.2 ++ said) (added answer.2.1 ++ t1) :=
    inv.commands.more hs (by simp [fresh]) fun v t' h =>
      (d.commands v t' h).imp (told v t') id
  -- The ticket of a request whose buffers are lent, and what it stands for.
  have one : ∀ job, s.loan = some job → s.next - 1 ∈ tickets took said := fun job hj => by
    obtain ⟨t0, n, h, -⟩ := inv.loan job hj; exact took_mem h
  have its : ∀ job, s.loan = some job → ∀ t0 n q, ⟨t0, n, .accepted (s.next - 1) q⟩ ∈ said →
      q = job ∧ Traced c s.phase t0 t := fun job hj t0 n q h => by
    obtain ⟨t0', n', h', ht, -⟩ := inv.loan job hj
    obtain ⟨rfl, -, rfl⟩ := took_once inv.order h h'
    exact ⟨rfl, ht⟩
  cases fate with
  | quiet s' actions hl hn ht hw hd hsane =>
    refine ⟨ht.trans inv.now, hsane, d.traced, d.kept kept, inv.order, by rw [hn]; exact inv.below, ?_, ?_,
      inv.ends, inv.gives, inv.fit, inv.real, inv.most, comm⟩
    · intro job hj
      obtain ⟨t0, n, h1, h2, h3, h4, h5⟩ := inv.loan job (hl.symm.trans hj)
      rw [hn, hw]
      exact ⟨t0, n, h1, (did _ h2).2.traced, fun h => (hd h).trans (h3 h), h4, h5⟩
    · rw [hn, hl, hw]; exact inv.closed
  | failed s' actions hw hl hn ht hp hsane =>
    have hw' : s'.phase.working = false := by rw [hp]; rfl
    obtain ⟨job, hj⟩ := inv.sane.lent hw
    obtain ⟨t0, n, h1, h2, h3, h4, h5⟩ := inv.loan job hj
    have e1 : tickets took (fresh t1 time [.finished (s.next - 1) none] ++ said) = tickets took said := rfl
    have e2 : tickets ended (fresh t1 time [.finished (s.next - 1) none] ++ said) =
        (s.next - 1) :: tickets ended said := rfl
    have e3 : tickets gave (fresh t1 time [.finished (s.next - 1) none] ++ said) = tickets gave said := rfl
    refine ⟨ht.trans inv.now, hsane, d.traced, d.kept kept, by rw [e1]; exact inv.order,
      by rw [e1, hn]; exact inv.below, ?_, ?_, ?_, by rw [e1, e3]; exact inv.gives, ?_, ?_, ?_, comm⟩
    · intro job' hj'
      cases hj.symm.trans (hl.symm.trans hj')
      rw [hn, hw', e3]
      exact ⟨t0, n, List.mem_append_right _ h1, (did _ h2).2.traced, by simp, by simp, h5⟩
    · rw [e1, e2, e3, hn, hl, hw']
      intro k hk
      rcases inv.closed k hk with ⟨a, b⟩ | ⟨a, b, -⟩
      · exact .inl ⟨.tail _ a, b⟩
      · exact .inr ⟨a, b, fun _ => by rw [b]; exact .head _⟩
    · rw [e1, e2]
      refine ⟨List.nodup_cons.mpr ⟨h4 hw, inv.ends.1⟩, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact one job hj
      · exact inv.ends.2 k hk
    · intro t0 n k q h
      rcases List.mem_append.mp h with h | h
      · simp [fresh] at h
      · exact inv.fit t0 n k q h
    · intro t0 n k q x h hx hk
      have h : _ ∈ said := (List.mem_append.mp h).resolve_left (by simp [fresh])
      rcases List.mem_append.mp hx with hx | hx
      · simp [fresh] at hx; subst hx; simp at hk
      · exact inv.real t0 n k q x h hx hk
    · intro t0 n k q x m h hx hk
      have h : _ ∈ said := (List.mem_append.mp h).resolve_left (by simp [fresh])
      rcases List.mem_append.mp hx with hx | hx
      · simp [fresh] at hx; subst hx; simp at hk
      · exact inv.most t0 n k q x m h hx hk
  | over s' actions moved job hw hj hl hn ht hp hm hb hsane =>
    obtain ⟨t0, n, h1, h2, h3, h4, h5⟩ := inv.loan job hj
    have e1 : tickets took (fresh t1 time [.finished (s.next - 1) moved, .returned (s.next - 1)] ++ said) =
        tickets took said := rfl
    have e2 : tickets ended (fresh t1 time [.finished (s.next - 1) moved, .returned (s.next - 1)] ++ said) =
        (s.next - 1) :: tickets ended said := rfl
    have e3 : tickets gave (fresh t1 time [.finished (s.next - 1) moved, .returned (s.next - 1)] ++ said) =
        (s.next - 1) :: tickets gave said := rfl
    have new : ∀ x ∈ fresh t1 time [.finished (s.next - 1) moved, .returned (s.next - 1)], x.trace = t1 ∧
        (x.news = .finished (s.next - 1) moved ∨ x.news = .returned (s.next - 1)) := by
      simp [fresh]
    refine ⟨ht.trans inv.now, hsane, d.traced, d.kept kept, by rw [e1]; exact inv.order,
      by rw [e1, hn]; exact inv.below, by simp [hl], ?_, ?_, ?_, ?_, ?_, ?_, comm⟩
    · rw [e1, e2, e3]
      intro k hk
      rcases inv.closed k hk with ⟨a, b⟩ | ⟨-, b, -⟩
      · exact .inl ⟨.tail _ a, .tail _ b⟩
      · exact .inl (by rw [b]; exact ⟨.head _, .head _⟩)
    · rw [e1, e2]
      refine ⟨List.nodup_cons.mpr ⟨h4 hw, inv.ends.1⟩, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact one job hj
      · exact inv.ends.2 k hk
    · rw [e1, e3]
      refine ⟨List.nodup_cons.mpr ⟨h5, inv.gives.1⟩, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact one job hj
      · exact inv.gives.2 k hk
    · intro t0 n k q h
      rcases List.mem_append.mp h with h | h
      · simp [fresh] at h
      · exact inv.fit t0 n k q h
    · intro t0 n k q x h hx hk b hbq
      have h : _ ∈ said := (List.mem_append.mp h).resolve_left (by simp [fresh])
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨r, hx⟩ := new x hx
        have : k = s.next - 1 := by
          rcases hx with hx | hx <;> rw [hx] at hk <;> simp at hk <;> first | exact hk.symm | exact hk.1.symm
        subst this
        obtain ⟨rfl, htr⟩ := its job hj _ _ _ h
        rcases hb with hb | hb
        · rw [hb] at hbq; cases hbq
        · rw [r]; exact (did _ htr).1.shown (.inr hb) b
      · exact inv.real t0 n k q x h hx hk b hbq
    · intro t0 n k q x m h hx hk
      have h : _ ∈ said := (List.mem_append.mp h).resolve_left (by simp [fresh])
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨-, hx⟩ := new x hx
        rcases hx with hx | hx
        · rw [hx] at hk
          injection hk with e e'
          subst e
          obtain ⟨rfl, -⟩ := its job hj _ _ _ h
          exact hm m e'
        · rw [hx] at hk; cases hk
      · exact inv.most t0 n k q x m h hx hk
  | released s' actions job hr hj hl hn ht hp hsane =>
    obtain ⟨t0, n, h1, h2, h3, h4, h5⟩ := inv.loan job hj
    have e1 : tickets took (fresh t1 time [.returned (s.next - 1)] ++ said) = tickets took said := rfl
    have e2 : tickets ended (fresh t1 time [.returned (s.next - 1)] ++ said) = tickets ended said := rfl
    have e3 : tickets gave (fresh t1 time [.returned (s.next - 1)] ++ said) =
        (s.next - 1) :: tickets gave said := rfl
    refine ⟨ht.trans inv.now, hsane, d.traced, d.kept kept, by rw [e1]; exact inv.order,
      by rw [e1, hn]; exact inv.below, by simp [hl], ?_, by rw [e1, e2]; exact inv.ends, ?_, ?_, ?_, ?_, comm⟩
    · rw [e1, e2, e3]
      intro k hk
      rcases inv.closed k hk with ⟨a, b⟩ | ⟨-, b, a⟩
      · exact .inl ⟨a, .tail _ b⟩
      · exact .inl ⟨a (by rw [hr]; rfl), by rw [b]; exact .head _⟩
    · rw [e1, e3]
      refine ⟨List.nodup_cons.mpr ⟨h5, inv.gives.1⟩, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact one job hj
      · exact inv.gives.2 k hk
    · intro t0 n k q h
      rcases List.mem_append.mp h with h | h
      · simp [fresh] at h
      · exact inv.fit t0 n k q h
    · intro t0 n k q x h hx hk b hbq
      have h : _ ∈ said := (List.mem_append.mp h).resolve_left (by simp [fresh])
      rcases List.mem_append.mp hx with hx | hx
      · simp [fresh] at hx; subst hx
        have : k = s.next - 1 := by simp at hk; exact hk.symm
        subst this
        obtain ⟨rfl, htr⟩ := its job hj _ _ _ h
        exact reset hr _ (.head _) _ (htr.reset hr) b
      · exact inv.real t0 n k q x h hx hk b hbq
    · intro t0 n k q x m h hx hk
      have h : _ ∈ said := (List.mem_append.mp h).resolve_left (by simp [fresh])
      rcases List.mem_append.mp hx with hx | hx
      · simp [fresh] at hx; subst hx; cases hk
      · exact inv.most t0 n k q x m h hx hk

/-- So does a request that is taken. -/
theorem Inv.takes {c : Config} {s : State} {t : Trace} {time : Nat} {said : List (Said Job)} {job : Job}
    {answer : Answer} (inv : Inv c s t time said) (hp : s.phase = .ready) (hf : Fit c job)
    (takes : Takes c s t job answer) :
    Inv c answer.1 (added answer.2.1 ++ t) time (fresh t time answer.2.2 ++ said) := by
  have idle : s.loan = none := inv.sane.idle (by rw [hp]; rfl) (by rw [hp]; decide)
  have e1 : tickets took (fresh t time answer.2.2 ++ said) = s.next :: tickets took said := by
    rw [takes.news]; rfl
  have e2 : tickets ended (fresh t time answer.2.2 ++ said) = tickets ended said := by rw [takes.news]; rfl
  have e3 : tickets gave (fresh t time answer.2.2 ++ said) = tickets gave said := by rw [takes.news]; rfl
  have fresh_mem : ∀ x, x ∈ fresh t time answer.2.2 ++ said ↔ x = ⟨t, time, .accepted s.next job⟩ ∨ x ∈ said := by
    intro x; rw [takes.news]; simp [fresh]
  have new : s.next ∉ tickets took said := fun h => Nat.lt_irrefl _ (inv.below _ h)
  have hn : answer.1.next - 1 = s.next := by rw [takes.next]; rfl
  refine ⟨takes.now.trans inv.now, takes.sane, takes.traced _ List.nil_suffix, takes.kept inv.kept, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact List.pairwise_cons.mpr ⟨fun k hk => inv.below k hk, inv.order⟩
  · rw [e1, takes.next]
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (inv.below k hk)
  · intro job' hj
    cases takes.loan.symm.trans hj
    rw [hn, e2, e3]
    exact ⟨t, time, (fresh_mem _).mpr (.inl rfl), takes.traced t (List.suffix_refl _),
      fun _ => by rw [takes.due, inv.now], fun _ h => new (inv.ends.2 _ h), fun h => new (inv.gives.2 _ h)⟩
  · rw [e1, e2, e3, hn]
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact .inr ⟨by rw [takes.loan]; simp, rfl, fun h => by rw [takes.working] at h; cases h⟩
    · rcases inv.closed k hk with h | h
      · exact .inl h
      · exact absurd idle h.1
  · rw [e1, e2]; exact ⟨inv.ends.1, fun k hk => .tail _ (inv.ends.2 k hk)⟩
  · rw [e1, e3]; exact ⟨inv.gives.1, fun k hk => .tail _ (inv.gives.2 k hk)⟩
  · intro t0 n k q h
    rcases (fresh_mem _).mp h with h | h
    · cases h; exact hf
    · exact inv.fit t0 n k q h
  · intro t0 n k q x h hx hk
    rcases (fresh_mem _).mp hx with rfl | hx
    · simp at hk
    rcases (fresh_mem _).mp h with h | h
    · cases h
      refine absurd ?_ new
      rcases hk with hk | ⟨m, hk⟩
      · exact inv.gives.2 _ (mem_tickets.mpr ⟨x, hx, by rw [hk]; rfl⟩)
      · exact inv.ends.2 _ (mem_tickets.mpr ⟨x, hx, by rw [hk]; rfl⟩)
    · exact inv.real t0 n k q x h hx hk
  · intro t0 n k q x m h hx hk
    rcases (fresh_mem _).mp hx with rfl | hx
    · simp at hk
    rcases (fresh_mem _).mp h with h | h
    · cases h
      exact absurd (inv.ends.2 _ (mem_tickets.mpr ⟨x, hx, by rw [hk]; rfl⟩)) new
    · exact inv.most t0 n k q x m h hx hk
  · intro v t1 hv
    rcases takes.commands v t1 hv with hv | hv
    · refine ⟨(inv.commands v t1 hv).1, fun hm => ?_⟩
      obtain ⟨k, job', t0, n, h1, h2, h3, h4⟩ := (inv.commands v t1 hv).2 hm
      refine ⟨k, job', t0, n, h1, (fresh_mem _).mpr (.inr h2), h3, fun x hx moved e => ?_⟩
      rcases (fresh_mem _).mp hx with rfl | hx
      · cases e
      · exact h4 x hx moved e
    · refine ⟨hv.1, fun hm => ⟨s.next, job, t, time, (hv.2 hm).2, (fresh_mem _).mpr (.inl rfl), (hv.2 hm).1,
        fun x hx moved e => ?_⟩⟩
      rcases (fresh_mem _).mp hx with rfl | hx
      · cases e
      · exact absurd (inv.ends.2 _ (mem_tickets.mpr ⟨x, hx, by rw [e]; rfl⟩)) new

/-- And one that is refused. -/
theorem Inv.refuses {c : Config} {s : State} {t : Trace} {time : Nat} {said : List (Said Job)} (job : Job)
    (inv : Inv c s t time said) : Inv c s t time (fresh t time [.refused job] ++ said) := by
  have hm : ∀ x, x ∈ fresh t time [.refused job] ++ said ↔ x = ⟨t, time, .refused job⟩ ∨ x ∈ said := by
    intro x; simp [fresh]
  refine ⟨inv.now, inv.sane, inv.traced, inv.kept, inv.order, inv.below, fun j hj => ?_, inv.closed, inv.ends,
    inv.gives, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t0, n, h, h'⟩ := inv.loan j hj
    exact ⟨t0, n, (hm _).mpr (.inr h), h'⟩
  · intro t0 n k q h
    exact inv.fit t0 n k q (((hm _).mp h).resolve_left (by simp))
  · intro t0 n k q x h hx hk
    rcases (hm _).mp hx with rfl | hx
    · simp at hk
    · exact inv.real t0 n k q x (((hm _).mp h).resolve_left (by simp)) hx hk
  · intro t0 n k q x m h hx hk
    rcases (hm _).mp hx with rfl | hx
    · cases hk
    · exact inv.most t0 n k q x m (((hm _).mp h).resolve_left (by simp)) hx hk
  · intro v t1 hv
    refine ⟨(inv.commands v t1 hv).1, fun h => ?_⟩
    obtain ⟨k, job', t0, n, h1, h2, h3, h4⟩ := (inv.commands v t1 hv).2 h
    refine ⟨k, job', t0, n, h1, (hm _).mpr (.inr h2), h3, fun x hx moved e => ?_⟩
    rcases (hm _).mp hx with rfl | hx
    · cases e
    · exact h4 x hx moved e

/-- Time passes. -/
theorem Inv.later {c : Config} {s : State} {t : Trace} {time : Nat} {said : List (Said Job)} (n : Nat)
    (inv : Inv c s t time said) : Inv c { s with now := max n s.now } t (max n time) said :=
  ⟨by simp only [inv.now], ⟨inv.sane.moving, inv.sane.asking, inv.sane.idle, inv.sane.whole⟩, inv.traced,
    inv.kept, inv.order, inv.below, inv.loan, inv.closed, inv.ends, inv.gives, inv.fit, inv.real, inv.most,
    inv.commands⟩

theorem hear_gives {c : Config} {s : State} {r v k : Nat} (hp : s.phase = .reset)
    (h : .returned k ∈ (hear c s r v).2.2) : r = clockControl ∧ ¬ bit v 24 := by
  by_cases hr : r = clockControl
  · refine ⟨hr, fun hb => ?_⟩
    simp [hear, hr, hp, hb, again, still] at h
  · simp only [hear, hearLines, hearLevel, hr, hp, ite_false] at h
    repeat' split at h
    all_goals simp [still] at h

theorem tick_gives {c : Config} {s : State} {k : Nat} : ¬ .returned k ∈ (tick c s).2.2 := by
  unfold tick
  repeat' split
  all_goals simp [begin, still, ask, fail, issue]
  all_goals split <;> simp

/-- An answer that says nothing. -/
theorem same_said {t : Trace} {time : Nat} {said : List (Said Job)} : fresh t time [] ++ said = said := rfl

/-- Every call keeps it. -/
theorem Inv.next {c : Config} (valid : c.Valid) {h : History card.driver}
    (inv : Inv c h.state h.trace h.time h.said) (i : Input Job) :
    Inv c (h.next (d := card.driver) c i).state (h.next (d := card.driver) c i).trace
      (h.next (d := card.driver) c i).time (h.next (d := card.driver) c i).said ∧
    ∀ a ∈ (step c h.state i).2.1.dropLast, a.asks = false := by
  obtain ⟨s, t, time, (said : List (Said Job))⟩ := h
  cases i with
  | submit job =>
    show Inv c (submit c s job).1 (added (submit c s job).2.1 ++ t) time
      (fresh t time (submit c s job).2.2 ++ said) ∧ ∀ a ∈ (submit c s job).2.1.dropLast, _
    cases ht : taken c s job with
    | true =>
      have takes := submit_takes valid inv.traced ht
      exact ⟨inv.takes (taken_ready ht) (taken_fits valid ht) takes, takes.asks⟩
    | false =>
      have e : submit c s job = (s, [], [.refused job]) := by simp [submit, ht]; rfl
      rw [e]
      exact ⟨inv.refuses job, by simp⟩
  | register r v =>
    refine ⟨?_, (hear_did r v inv.traced).asks⟩
    refine inv.goes (hear_fate inv.sane r v) (List.suffix_cons _ _)
      (fun t0 h => ⟨h.heard r v, hear_did r v h⟩) ⟨trivial, inv.kept⟩ (fun x t' h => ?_) fun hp k hk t0 hr => ?_
    · rcases List.suffix_cons_iff.mp h with e | h
      · cases e
      · exact h
    · obtain ⟨rfl, hv⟩ := hear_gives hp hk
      exact shown_reset hv hr
  | words a ws first =>
    have nothing : ∀ t0, Traced c s.phase t0 t → Traced c s.phase t0 (.load a ws first :: t) :=
      fun t0 h => h.loaded a ws first
    refine ⟨?_, by simp [step, still]⟩
    refine inv.goes (answer := still s) (fate_still inv.sane rfl rfl rfl rfl rfl) (List.suffix_cons _ _)
      (fun t0 h => ⟨nothing t0 h, did_nothing (.inl rfl) (nothing t0 h)⟩) ⟨trivial, inv.kept⟩ (fun x t' h => ?_)
      fun _ k hk => by simp [still] at hk
    rcases List.suffix_cons_iff.mp h with e | h
    · cases e
    · exact h
  | time n =>
    have inv := inv.later n
    exact ⟨inv.goes (tick_fate inv.sane).1 (List.suffix_refl _) (fun t0 h => ⟨h, tick_did h⟩) inv.kept
      (fun _ _ => id) (fun _ k hk => absurd hk tick_gives), (tick_did inv.traced).asks⟩

/-- **It holds of everything that can happen.** -/
theorem always {c : Config} (valid : c.Valid) {h : History card.driver}
    (happens : card.driver.Happens c h) : Inv c h.state h.trace h.time h.said := by
  induction happens with
  | start registers _ =>
    refine ⟨rfl, sane_idle rfl rfl, ⟨List.nil_suffix, fun h => absurd rfl h, ?_, ?_, ?_, ?_⟩,
      ⟨trivial, trivial, trivial, trivial⟩, .nil, ?_, ?_, ?_, ⟨.nil, ?_⟩, ⟨.nil, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; rcases h with h | h | h | h | h <;> cases h
    · intro h; cases h
    · intro h; rcases h with h | h <;> cases h
    · intro k hk; cases hk
    · intro job hj; cases hj
    · intro k hk; cases hk
    · intro k hk; cases hk
    · intro k hk; cases hk
    · intro _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
    · intro _ _ _ _ _ _ h; cases h
    · intro v t1 h
      have := h.subset (.head _)
      simp [card, Card.driver, capabilities] at this
  | next i _ inv => exact (inv.next valid i).1

/-- **Nothing is written under the controller's eyes,** at any time. -/
theorem always_kempt {c : Config} (valid : c.Valid) {h : History card.driver} (happens : card.driver.Happens c h) :
    Kempt c h.state h.trace := by
  induction happens with
  | start registers _ =>
    refine ⟨⟨trivial, trivial, trivial, trivial⟩, fun _ _ => ?_⟩
    have all : ∀ l : List Nat, (hardware c.reach).Away [] → (hardware c.reach).Away (l.map fun r => .read r (registers r)) := fun l none => by
      induction l with
      | nil => exact none
      | cons r l ih => exact away_read ih
    refine all _ fun p f => ?_
    generalize ht : ([] : Trace) = t at f
    induction f with
    | begins b => subst ht; obtain ⟨_, _, _, _, _, _, e, -⟩ := b; cases e
    | moves _ _ ih => exact ih ht
    | stays => cases ht
  | @next h i before ih =>
    have tr := (always valid before).traced
    cases i with
    | submit job => exact ih.submits job
    | register r v => exact ih.hears tr r v
    | words a ws first =>
      refine ⟨⟨trivial, ih.careful⟩, fun h1 h2 => ?_⟩
      exact Hardware.away_next (fun p b => by obtain ⟨_, e, -⟩ := begins_with b; cases e) fun p f => absurd f (ih.away h1 h2 p)
    | time n => exact Kempt.ticks (c := c) (s := { h.state with now := max n (State.now h.state) }) ⟨ih.careful, ih.away⟩

/-! ## When it asks to be called -/

theorem step_in_time (c : Config) (s : State) (i : Input Job) (h : s.InTime) : (step c s i).1.InTime := by
  have soon : ∀ wait, s.soon wait ≤ s.due := fun _ => Nat.min_le_right _ _
  have failed : ∀ s : State, (fail s).1.InTime := fun _ e => by cases e
  have issued : ∀ (s : State) stage before, (issue s stage before).1.InTime := fun s _ _ _ => Nat.le_refl s.due
  have told : ∀ n, State.InTime { s with now := n } := fun _ => h
  cases i with
  | submit job =>
    show (submit c s job).1.InTime
    unfold submit
    split
    · cases job <;> exact fun _ => Nat.le_refl _
    · exact h
  | words => exact h
  | time n =>
    show (tick c _).1.InTime
    unfold tick
    repeat' split
    all_goals first
      | exact fun e => absurd (show Phase.working .lift = true from e) (by decide)
      | with_reducible exact failed _
      | with_reducible exact issued _ _ _
      | exact told _
      | exact failed _
      | exact issued _ _ _
      | (intro e; cases e)
  | register r v =>
    show (hear c s r v).1.InTime
    have reached : ∀ stage, s.phase = .sent stage → (arrived c s stage).1.InTime := by
      intro stage hp
      cases stage with
      | status => exact fun _ => h (by rw [hp]; rfl)
      | wires =>
        unfold arrived
        dsimp only
        split
        · intro e; cases e
        · exact issued _ _ _
      | go | app | select | appWires => exact issued _ _ _
      | lower => exact fun e => absurd (show Phase.working .dropping = true from e) (by decide)
      | _ => intro e; cases e
    have succeeded : (succeed c s).1.InTime := by
      unfold succeed
      split
      · intro e; cases e
      · intro e; cases e
      · exact failed _
    have stays : (still s).1.InTime := h
    have waits : s.phase.working = false → (again s).1.InTime := fun hw e => by
      rw [show (again s).1.phase = s.phase from rfl, hw] at e; cases e
    have lines : (hearLines s v).1.InTime := by
      unfold hearLines
      repeat' split
      all_goals first
        | with_reducible exact failed _
        | with_reducible exact issued _ _ _
        | (intro e; cases e; done)
        | with_reducible exact stays
        | (intro _; simp only [still]; with_reducible exact soon _)
        | exact fun _ => Nat.le_refl s.due
    have level : (hearLevel c s v).1.InTime := by
      unfold hearLevel
      repeat' split
      all_goals first
        | with_reducible exact failed _
        | with_reducible exact issued _ _ _
        | with_reducible exact stays
        | (intro e; cases e; done)
    unfold hear
    repeat' first
      | with_reducible exact lines
      | with_reducible exact level
      | split
      | dsimp only
    all_goals first
      | exact reached _ (by assumption)
      | exact succeeded
      | with_reducible exact issued _ _ _
      | with_reducible exact failed _
      | exact waits (by simp only [*]; rfl)
      | (intro e; simp only [speedUp, setUp, settled, finish, still, flushed, Phase.working, Bool.false_eq_true] at e; done)
      | with_reducible exact stays
      | (intro _; simp only [still]; with_reducible exact soon _)
      | (intro _; (try dsimp only); with_reducible exact Nat.le_refl _)
      | exact fun _ => h (by simp only [*]; rfl)
      | (intro e; simp [*, Phase.working] at e; done)

theorem always_in_time {c : Config} {h : History card.driver} (happens : card.driver.Happens c h) :
    State.InTime h.state := by
  induction happens with
  | start => intro e; cases e
  | next i _ inv => exact step_in_time c _ i inv

/-! ## What a flush says -/

/-- A write that fails leaves a doubt, whether or not anything was written before it. -/
theorem failed_write_doubted {s : State} (h : s.writing = true) : (fail s).1.written = .doubtful := by
  simp [fail, begin, h]

/-- Only a flush ends a doubt. -/
theorem doubt_stays (c : Config) (s : State) (i : Input Job) (h : s.written = .doubtful) :
    (step c s i).1.written = .doubtful ∨ s.phase = .judged := by
  have failed : ∀ s : State, s.written = .doubtful → (fail s).1.written = .doubtful := fun _ h => by
    simp [fail, begin, h]
  cases i with
  | submit job =>
    refine .inl ?_
    show (submit c s job).1.written = _
    unfold submit
    split
    · cases job <;> exact h
    · exact h
  | words => exact .inl h
  | time n =>
    refine .inl ?_
    show (tick c _).1.written = _
    unfold tick
    repeat' split
    all_goals first
      | exact h
      | exact failed _ h
  | register r v =>
    by_cases hp : s.phase = .judged
    · exact .inr hp
    refine .inl ?_
    show (hear c s r v).1.written = _
    have reached : ∀ stage, (arrived c s stage).1.written = .doubtful := by
      intro stage
      cases stage with
      | wires => unfold arrived; dsimp only; split <;> exact h
      | _ => exact h
    have succeeded : (succeed c s).1.written = .doubtful := by
      unfold succeed
      split
      · exact h
      · simp [h]
      · exact failed _ h
    have lines : (hearLines s v).1.written = .doubtful := by
      unfold hearLines
      repeat' split
      all_goals first
        | exact h
        | exact failed _ h
    have level : (hearLevel c s v).1.written = .doubtful := by
      unfold hearLevel
      repeat' split
      all_goals first
        | exact h
        | exact failed _ h
    unfold hear
    repeat' first
      | with_reducible exact lines
      | with_reducible exact level
      | split
      | dsimp only
    all_goals first
      | exact reached _
      | exact succeeded
      | contradiction
      | exact h
      | exact failed _ h

/-- **A flush does not succeed in doubt.** -/
theorem doubtful_flush_fails {s : State} (h : s.written = .doubtful) :
    (flushed s).2.2 = [.finished (s.next - 1) none, .returned (s.next - 1)] := by
  simp [flushed, h]

/-! ## Work -/

/-- **A chain of questions ends.** Each answer that leads to another question brings the driver nearer to the
point where it waits, so the caller gets control back after at most 23 of them, whatever the answers are. -/
theorem questions_end (c : Config) (s : State) (r v : Nat) : Nearer s (hear c s r v) ∧ s.patience ≤ 23 := by
  refine ⟨?_, by unfold State.patience; split <;> omega⟩
  have silent : ∀ answer : Answer, (∀ a ∈ answer.2.1, a.asks = false) → Nearer s answer := fun _ h ⟨a, ha, e⟩ => by
    rw [h a ha] at e; cases e
  have reached : ∀ stage, s.phase = .sent stage → Nearer s (arrived c s stage) := by
    intro stage hp
    have sends : ∀ next actions, (∀ a ∈ actions, a.asks = false) → Nearer s (issue s next actions) :=
      fun next actions h => silent _ (by
        intro a ha
        simp only [issue, List.append_assoc, List.mem_append] at ha
        rcases ha with ha | ha | ha
        · exact h a ha
        · cases next <;> simp [Stage.setup] at ha
          all_goals rcases ha with rfl | rfl | rfl <;> rfl
        · simp at ha; rcases ha with rfl | rfl | rfl <;> simp)
    cases stage with
    | wires =>
      unfold arrived
      dsimp only
      split
      · intro _; simp [State.patience, speedUp, hp]
      · exact silent _ (by simp [issue, Stage.setup, clear])
    | lower => exact silent _ (by simp [arrived, clear])
    | go | app | select | appWires => exact sends _ _ (by simp [clear])
    | _ => intro _; simp [arrived, State.patience, hearing, hp]
  have succeeded : s.phase = .checking → Nearer s (succeed c s) := by
    intro hp
    unfold succeed
    split
    · exact silent _ (by intro a ha; rcases List.mem_cons.mp ha with rfl | ha
                         · rfl
                         · obtain ⟨b, rfl⟩ := mem_care ha; rfl)
    · exact silent _ (by simp [clear])
    · intro _; simp [State.patience, fail, begin, hp]
  have lines : Nearer s (hearLines s v) := by
    unfold hearLines
    repeat' split
    all_goals first
      | (refine silent _ ?_; simp [still, issue, Stage.setup]; done)
      | (intro _; simp [State.patience, fail, begin, *]; done)
  have level : Nearer s (hearLevel c s v) := by
    unfold hearLevel
    repeat' split
    all_goals first
      | (refine silent _ ?_; simp [still, issue, Stage.setup, finish]; done)
      | (intro _; simp [State.patience, fail, begin, *]; done)
  unfold hear
  repeat' first
    | with_reducible exact lines
    | with_reducible exact level
    | exact reached _ (by assumption)
    | exact succeeded (by assumption)
    | split
    | dsimp only
  all_goals first
    | (refine silent _ ?_; simp [still, again, issue, Stage.setup, flushed, settled, finish, clear]; done)
    | (intro _; simp [State.patience, fail, begin, setUp, speedUp, *]; done)
    | (intro _; simp only [State.patience, *]; omega)

/-! ## What the slot gives the card -/

/-- Whether a phase is one in which the card is without power, if that can be cut. -/
theorem supply_off {c : Config} {s : State} (hc : c.low = true) :
    supplyOf c s = .off ↔ s.phase = .off ∨ s.phase = .reset ∨ s.phase = .slowClock ∨ s.phase = .cut := by
  unfold supplyOf
  rw [ite_eq_left hc]
  cases s.phase <;> simp <;> split <;> simp

/-- Signals at 1.8 volts stay there until a reset. -/
theorem level_stays (c : Config) (s : State) (i : Input Job) (h : s.level = .low) (hp : s.phase ≠ .reset) :
    (step c s i).1.level = .low := by
  cases i with
  | submit job =>
    show (submit c s job).1.level = _
    unfold submit
    split
    · cases job <;> exact h
    · exact h
  | words => exact h
  | time n =>
    show (tick c _).1.level = _
    unfold tick
    repeat' split
    all_goals exact h
  | register r v =>
    show (hear c s r v).1.level = _
    have reached : ∀ stage, (arrived c s stage).1.level = .low := by
      intro stage
      cases stage with
      | wires => unfold arrived; dsimp only; split <;> exact h
      | _ => exact h
    have succeeded : (succeed c s).1.level = .low := by
      unfold succeed
      split <;> exact h
    have lines : (hearLines s v).1.level = .low := by
      unfold hearLines
      repeat' split
      all_goals first
        | exact h
        | rfl
    have level : (hearLevel c s v).1.level = .low := by
      unfold hearLevel
      repeat' split
      all_goals exact h
    unfold hear
    repeat' first
      | with_reducible exact lines
      | with_reducible exact level
      | split
      | dsimp only
    all_goals first
      | contradiction
      | exact reached _
      | exact succeeded
      | exact h

/-- Without the time, a card stays without power. -/
theorem off_stays {c : Config} {s : State} (hc : c.low = true) (r v : Nat)
    (h : s.phase = .off ∨ s.phase = .reset ∨ s.phase = .slowClock ∨ s.phase = .cut) :
    (hear c s r v).1.phase = .off ∨ (hear c s r v).1.phase = .reset ∨ (hear c s r v).1.phase = .slowClock ∨
      (hear c s r v).1.phase = .cut := by
  rcases h with h | h | h | h <;>
    · simp only [hear, hearLines, hearLevel, h, hc, ite_true]
      repeat' split
      all_goals simp [again, still, setUp, h]

/-! ## The promises -/

theorem accepted_eq (h : History card.driver) : h.accepted = tickets took h.said := by
  unfold History.accepted tickets; congr 1; funext x; cases x.news <;> rfl

theorem finished_eq (h : History card.driver) : h.finished = tickets ended h.said := by
  unfold History.finished tickets; congr 1; funext x; cases x.news <;> rfl

theorem returned_eq (h : History card.driver) : h.returned = tickets gave h.said := by
  unfold History.returned tickets; congr 1; funext x; cases x.news <;> rfl

/-- **The main theorem.** Whatever the caller, the controller and the card do, and at every moment: every
address and length that the SD card driver gave its controller lies in the memory that the driver was given
for it. -/
theorem transferAddresses_in_driverRegion {c : Config} (valid : c.Valid) {h : History card.driver}
    (happens : card.driver.Happens c h) : ∀ t, t <:+ h.trace → (hardware c.reach).Confined c.memory.grant t :=
  (rules c valid).confined (always valid happens).kept

/-- News that starts nothing answers no request. -/
theorem fate_answers {s : State} {answer : Answer} (h : Fate s answer) :
    answer.2.2.filterMap News.answer = [] := by cases h <;> rfl

theorem submit_answers (c : Config) (s : State) (job : Job) :
    (submit c s job).2.2.filterMap News.answer = [job] := by
  unfold submit
  split
  · cases job <;> rfl
  · rfl

/-- A request whose time is over ends when the driver is called. -/
theorem ended_late {c : Config} {s : State} (h : Sane s) (hw : s.phase.working = true) (hd : s.due ≤ s.now) (t : Trace)
    (time : Nat) : s.next - 1 ∈ tickets ended (fresh t time (tick c s).2.2) := by
  rw [(tick_fate h).2 hw hd]; exact .head _

/-- **Every promise of `Driver.Promise` is kept.** -/
theorem driver_keeps : card.driver.Promise where
  confined _ _ v h := transferAddresses_in_driverRegion v h
  stores_inside c _ v h _ _ _ := (rules c v).stores_inside (always v h).kept
  handed_last _ _ _ _ _ _ _ _ _ _ _ _ ho := ho.elim
  stores_free _ _ v h _ _ _ _ hs := Hardware.stores_free (always_kempt v h).careful hs
  writes_known _ _ v h _ _ hs := Hardware.writes_known (always_kempt v h).careful hs
  lines_apart _ _ _ _ _ _ _ _ _ _ _ _ _ hw := hw.elim
  asks_last _ _ i v h := ((always v h).next v i).2
  answers c h i v happens := by
    have inv := always v happens
    cases i with
    | submit job => exact submit_answers c h.state job
    | register r x => exact fate_answers (hear_fate inv.sane r x)
    | words a ws f => rfl
    | time n => exact fate_answers (tick_fate (inv.later n).sane).1
  accepts_inside c h k q t n v happens ha := by
    have inv := always v happens
    have fit := inv.fit _ _ _ _ ha
    refine ⟨fit.inside, fit.apart, fun k' q' t' n' ha' hk h1 h2 => ?_⟩
    rw [returned_eq] at h1 h2
    have e1 := ((inv.closed k (took_mem ha)).resolve_left fun h => h1 h.2).2.1
    have e2 := ((inv.closed k' (took_mem ha')).resolve_left fun h => h2 h.2).2.1
    exact absurd (e2.trans e1.symm) hk
  tickets_differ c h v happens := by
    rw [accepted_eq]
    exact (always v happens).order.imp fun h => Nat.ne_of_gt h
  finishes_once c h v happens := by rw [finished_eq, accepted_eq]; exact (always v happens).ends
  returns_once c h v happens := by rw [returned_eq, accepted_eq]; exact (always v happens).gives
  returned_when_done c h k q t n t' n' v happens ha hr :=
    (always v happens).real t n k q _ ha hr (.inl rfl)
  success_is_real c h k q t n t' n' moved v happens ha hr :=
    ⟨(always v happens).most t n k q _ moved ha hr rfl, (always v happens).real t n k q _ ha hr (.inr ⟨_, rfl⟩)⟩
  ends c h k q t n most time v happens ha hl ht := by
    have inv := always v happens
    cases hl
    rw [finished_eq]
    have e : (h.next (d := card.driver) c (.time time)).said =
      fresh h.trace (max time h.time) (tick c { h.state with now := max time (State.now h.state) }).2.2 ++
        (show List (Said Job) from h.said) :=
      rfl
    rw [e, tickets_append]
    rcases inv.closed k (took_mem ha) with a | ⟨a, b, d⟩
    · exact List.mem_append_right _ a.1
    · cases hw : (State.phase h.state).working with
      | false => exact List.mem_append_right _ (d hw)
      | true =>
        obtain ⟨job, hj⟩ := inv.sane.lent hw
        obtain ⟨t0, n0, h1, -, h3, -⟩ := inv.loan job hj
        subst b
        obtain ⟨-, rfl, -⟩ := took_once inv.order ha h1
        refine List.mem_append_left _ (ended_late (c := c) (inv.later time).sane hw ?_ _ _)
        · show State.due h.state ≤ max time (State.now h.state)
          have : State.due h.state ≤ n + c.limit := by rw [h3 hw]; exact Nat.min_le_left _ _
          exact Nat.le_trans this (Nat.le_trans ht (Nat.le_max_left _ _))

/-- **And every promise of `Card.Promise`.** -/
theorem card_keeps : card.Promise where
  outside_refused c h job k v happens hk := by
    have ht : taken c h.state job = true := by
      cases ht : taken c h.state job with
      | true => rfl
      | false =>
        have e : (card.step c h.state (.submit job)).2.2 = [.refused job] := by
          show (submit c h.state job).2.2 = _
          simp [submit, ht]
        rw [e] at hk; simp at hk
    cases job with
    | flush => trivial
    | _ first count buffers =>
      simp only [taken, Bool.and_eq_true] at ht
      obtain ⟨h1, h2, -, -, -, -, -, h3⟩ := movable_fits v ht.2
      obtain ⟨csd, h4, h5⟩ := capacity_known (s := h.state) (by omega)
      exact ⟨csd, _, h4, h5, h1, h2, h3⟩
  commands_inside c h v happens x t hx := by
    obtain ⟨h1, h2⟩ := (always v happens).commands x t hx
    refine ⟨h1, fun hm => ?_⟩
    obtain ⟨k, job, t', time, ⟨first, count, hb, o1, room, o2, o3, o4⟩, h3, h4, h5⟩ := h2 hm
    refine ⟨first, count, _, job, k, t', time, o1, o2, by unfold bits; omega, ?_, h3, h4, fun s hs moved => h5 s hs moved, ?_⟩
    · rw [ite_eq_right (by simp at hb; omega)]
      exact ⟨by unfold bits; omega, o3⟩
    · rcases o4 with ⟨o, buffers, rfl⟩ | ⟨o, buffers, rfl⟩ <;> rw [o] <;> simp
  writes_paced c h i v happens := (paced_step v.clock.1 (always_fast v.clock.1 happens) i).1
  flush_waits c h k k' first count buffers later middle earlier t n t' n' s moved v happens hs _ _ := by
    have inv := always v happens
    rw [finished_eq]
    obtain ⟨less, hk, hk'⟩ := took_later inv.order hs
    rcases inv.closed k' hk' with a | ⟨-, b, -⟩
    · exact a.1
    · have := inv.below k hk; omega
  wakes_in_time c h k job t n v happens ha hf := by
    have inv := always v happens
    rw [finished_eq] at hf
    rcases inv.closed k (took_mem ha) with a | ⟨a, b, d⟩
    · exact (hf a.1).elim
    · cases hw : (State.phase h.state).working with
      | false => exact (hf (d hw)).elim
      | true =>
        obtain ⟨q, hq⟩ := inv.sane.lent hw
        obtain ⟨t0, n0, h1, -, h3, -⟩ := inv.loan q hq
        subst b
        obtain ⟨-, rfl, -⟩ := took_once inv.order ha h1
        refine Nat.le_trans (always_in_time happens hw) ?_
        rw [h3 hw]; exact Nat.min_le_left _ _
  supply_fixed c s h := by simp [card, supplyOf, h]
  supply_cut c s i h := by
    show supplyOf c (step c s i).1 ≠ .high
    replace h : supplyOf c s = .low := h
    have hc : c.low = true := by
      cases hc : c.low with
      | true => rfl
      | false => simp [supplyOf, hc] at h
    have hl : State.level s = .low := by
      unfold supplyOf at h
      rw [ite_eq_left hc] at h
      split at h
      iterate 4 cases h
      split at h
      · assumption
      · cases h
    have hp : State.phase s ≠ .reset := by
      intro e
      rw [(supply_off hc).mpr (.inr (.inl e))] at h; cases h
    have := level_stays c s i hl hp
    unfold supplyOf
    rw [ite_eq_left hc, ite_eq_left this]
    split <;> simp
  supply_seen c s i h hn := by
    replace h : supplyOf c s = .off := h
    replace hn : supplyOf c (step c s i).1 ≠ .off := hn
    have hc : c.low = true := by
      cases hc : c.low with
      | true => rfl
      | false => simp [supplyOf, hc] at h
    cases i with
    | time now => exact ⟨now, rfl⟩
    | words => exact absurd h hn
    | register r v =>
      exact absurd ((supply_off hc).mpr (off_stays hc r v ((supply_off hc).mp h))) hn
    | submit job =>
      refine absurd ?_ hn
      have : taken c s job = false := by
        cases ht : taken c s job with
        | false => rfl
        | true => have := (supply_off hc).mp h; simp [taken_ready ht] at this
      show supplyOf c (submit c s job).1 = .off
      simpa [submit, this] using h

end OdoDrive.Sdhci
