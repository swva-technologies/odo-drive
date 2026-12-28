-- SPDX-License-Identifier: MIT
import OdoDrive.Rng200.Driver.Spec

/-!
# The promises of the driver of the random number generator

`Good` says all that is known between two steps. Every step keeps it, and the promises follow from it.
-/

namespace OdoDrive.Rng200

open Plain (question)

/-! ## Words in a row -/

/-- No two neighbors are the same. -/
def Varied (l : List Nat) : Prop := ∀ a b before after, l = before ++ a :: b :: after → a ≠ b

theorem varied_nil : Varied [] := fun _ _ before _ h => by cases before <;> cases h

/-- One more word that is not the last one again. -/
theorem Varied.more {l : List Nat} (h : Varied l) {v : Nat} (d : l.getLast? ≠ some v) : Varied (l ++ [v]) := by
  intro a b before after e
  rcases List.eq_nil_or_concat after with x | ⟨after, y, x⟩
  · subst x
    have e : l ++ [v] = (before ++ [a]) ++ [b] := by simpa using e
    obtain ⟨e1, e2⟩ := List.append_inj' e rfl
    cases e2
    intro x
    exact d (by rw [e1, x]; simp)
  · subst x
    have e : l ++ [v] = (before ++ a :: b :: after) ++ [y] := by simpa using e
    exact h a b before after (List.append_inj' e rfl).1

/-! ## What is known between two steps -/

/-- The register of a question. -/
def register (asking : Nat) : Option Nat :=
  if asking = 1 then some control else if asking = 2 then some queueReset else if asking = 3 then some sourceReset
  else if asking = 4 ∨ asking = 8 then some status else if asking = 5 then some made else if asking = 6 then some count
  else if asking = 7 then some data else none

/-- What is known of a chip that is on. The words that were taken since its start are some that nobody gets, those that are given out next, and the one that is held
back. -/
structure Sane (s : State) (h : Health) : Prop where
  /-- It has not said that it is bad. -/
  on : h.on = true
  /-- The driver knows whether the source is past its begin. -/
  warm : s.warm = true → h.warm = true
  /-- No word came twice in a row. -/
  varied : Varied h.words
  /-- Which words are which. -/
  words : ∃ others, h.words = others ++ s.got ++ s.held.toList ∧ skipped ≤ others.length + s.skip
  /-- Words are kept only when enough were thrown away, and one that is held back has come before them. -/
  got : s.skip ≠ 0 ∨ s.held = none → s.got = []
  /-- The first word is held back at once. -/
  first : s.held = none → h.words = []

/-- **All that is known.** -/
structure Good (h : Plain.History source.driver) : Prop where
  /-- What the driver asked for. -/
  asked : h.asked = register h.state.asking
  /-- The question belongs to the phase. -/
  phase : h.state.asking ≤ 8 ∧ h.state.phase ≤ 2 ∧ (1 ≤ h.state.asking ∧ h.state.asking ≤ 3 → h.state.phase = unborn) ∧ (4 ≤ h.state.asking → h.state.phase = up)
  /-- The wish of the caller. -/
  request : h.request = none ∧ h.state.asking = 0 ∨ h.request = some h.state.room
  /-- The time. -/
  now : h.state.now = h.now
  /-- What `control` has beside the lowest bit. -/
  speed : h.state.speed % 2 = 0
  /-- The words that were given, those that are next and the one that is held back are the chip's, each from another reading. -/
  once : (h.said.flatMap News.words ++ h.state.got ++ h.state.held.toList).Sublist (drawn h.trace)
  /-- A chip that is on. -/
  sane : h.state.phase = up → Sane h.state (health h.trace)
  /-- Words are taken only from a source that is past its begin. -/
  warm : 6 ≤ h.state.asking → h.state.warm = true
  /-- How many words there are. -/
  room : (h.state.asking < 7 → h.state.got = []) ∧ (h.state.asking = 7 → h.state.got.length + h.state.left < min most h.state.room) ∧
    (h.state.asking = 8 → h.state.got.length ≤ min most h.state.room ∧ h.state.held ≠ none)
  /-- When the chip last did something. -/
  since : h.state.phase = up → ∃ e, (h.state.since, e) ∈ h.log ∧ ∃ v, e = Event.read data v ∨ e = Event.write control v
  /-- So many questions were asked. -/
  reads : h.reads ≤ 20 ∧ (h.state.asking = 1 → h.reads = 0) ∧ (h.state.asking = 2 → h.reads ≤ 1) ∧ (h.state.asking = 3 → h.reads ≤ 2) ∧
    (h.state.asking = 4 → h.reads = 0) ∧ (h.state.asking = 5 → h.reads ≤ 1) ∧ (h.state.asking = 6 → h.reads ≤ 2) ∧
    (h.state.asking = 7 → h.reads + h.state.left ≤ 18) ∧ (h.state.asking = 8 → h.reads ≤ 19)
  /-- When the driver wants to be called. -/
  wake : h.state.asking = 0 → h.request ≠ none → h.state.wake ≤ h.now + patience

/-! ## One step -/

/-- Settles questions about numbers that are written out. -/
macro "numbers" : tactic => `(tactic| first | decide | exact of_decide_eq_true rfl | (dsimp only; decide) | (simp; done) | (dsimp only; omega))

theorem next_call {h : Plain.History source.driver} {now room : Nat} {s : State} {a : List Action} {n : List News}
    (e : call { h.state with now, room } = (s, a, n)) : h.next () (.call now room) =
      ⟨s, ((a.filterMap Action.event).map (now, ·)).reverse ++ h.log, now, question a, some room, 0, h.said ++ n⟩ := by
  unfold Plain.History.next
  have : (source.driver.step () h.state (.call now room)) = (s, a, n) := e
  rw [this]

theorem next_value {h : Plain.History source.driver} {r v : Nat} {s : State} {a : List Action} {n : List News}
    (e : value h.state v = (s, a, n)) : h.next () (.value r v) =
      ⟨s, ((a.filterMap Action.event).map (h.now, ·)).reverse ++ (h.now, Event.read r v) :: h.log, h.now, question a, h.request, h.reads + 1, h.said ++ n⟩ := by
  unfold Plain.History.next
  have : (source.driver.step () h.state (.value r v)) = (s, a, n) := e
  rw [this]

/-- **A start, whatever was before.** -/
theorem restart_good {s : State} {again reads : Nat} {news : List News} {log : List (Nat × Event)} {said : List News} (sp : s.speed % 2 = 0) (hr : reads ≤ 20)
    (hn : news = [] ∨ news = [.failed]) (on : (said.flatMap News.words).Sublist (drawn (log.map (·.2)))) :
    Good ⟨(restart s again news).1, (((restart s again news).2.1.filterMap Action.event).map (s.now, ·)).reverse ++ log, s.now, question (restart s again news).2.1, some s.room, reads,
      said ++ news⟩ := by
  have nw : (said ++ news).flatMap News.words = said.flatMap News.words := by rcases hn with rfl | rfl <;> simp [News.words]
  exact {
    asked := rfl
    phase := ⟨by numbers, by numbers, fun x => absurd x.1 (by numbers), fun x => absurd x (by numbers)⟩
    request := .inr rfl
    now := rfl
    speed := sp
    once := by
      show ((said ++ news).flatMap News.words ++ [] ++ []).Sublist _
      rw [nw, List.append_nil, List.append_nil]; exact on
    sane := fun _ => {
      on := by
        show bit (s.speed + 1) 0 = true
        unfold bit; rw [Nat.testBit_zero, decide_eq_true_eq]; omega
      warm := nofun
      varied := varied_nil
      words := ⟨[], rfl, by numbers⟩
      got := fun _ => rfl
      first := fun _ => rfl }
    warm := fun x => absurd x (by numbers)
    room := ⟨fun _ => rfl, nofun, nofun⟩
    since := fun _ => ⟨_, .head _, _, .inr rfl⟩
    reads := ⟨hr, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
    wake := fun _ _ => by show s.now + 500 ≤ s.now + 1000000; omega }

/-- The chip failed. -/
theorem fail_good {s : State} {reads : Nat} {log : List (Nat × Event)} {said : List News} (sp : s.speed % 2 = 0) (hr : reads ≤ 20)
    (on : (said.flatMap News.words).Sublist (drawn (log.map (·.2)))) :
    Good ⟨(fail s).1, (((fail s).2.1.filterMap Action.event).map (s.now, ·)).reverse ++ log, s.now, question (fail s).2.1, some s.room, reads, said ++ (fail s).2.2⟩ := by
  unfold fail
  split
  · exact restart_good sp hr (.inr rfl) on
  · exact {
      asked := rfl
      phase := ⟨by numbers, by numbers, fun x => absurd x.1 (by numbers), fun x => absurd x (by numbers)⟩
      request := .inr rfl
      now := rfl
      speed := sp
      once := by
        show ((said ++ [News.failed]).flatMap News.words ++ [] ++ []).Sublist _
        rw [List.append_nil, List.append_nil, List.flatMap_append, show [News.failed].flatMap News.words = [] from rfl, List.append_nil]; exact on
      sane := nofun
      warm := fun x => absurd x (by numbers)
      room := ⟨fun _ => rfl, nofun, nofun⟩
      since := nofun
      reads := ⟨hr, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
      wake := fun _ _ => Nat.min_le_right _ _ }

/-- What was given is the chip's. -/
theorem Good.given {h : Plain.History source.driver} (g : Good h) : (h.said.flatMap News.words).Sublist (drawn h.trace) :=
  .trans ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)) g.once

theorem drawn_more (r v : Nat) (t : Trace) : (drawn t).Sublist (drawn (.read r v :: t)) := by
  show (drawn t).Sublist (if r = data then drawn t ++ [v] else drawn t)
  split
  · exact List.sublist_append_left _ _
  · exact .refl _

/-- Another question or none, without news. -/
theorem quiet_good {h : Plain.History source.driver} (g : Good h) {s : State} {r v : Nat} (hq : h.request = some h.state.room)
    (nd : r ≠ data) (nc : r ≠ status)
    (as : s.asking ≤ 6) (ph : s.phase = h.state.phase ∧ (1 ≤ s.asking ∧ s.asking ≤ 3 → s.phase = unborn) ∧ (4 ≤ s.asking → s.phase = up))
    (same : s.now = h.state.now ∧ s.room = h.state.room ∧ s.got = h.state.got ∧ s.held = h.state.held ∧ s.skip = h.state.skip ∧ s.since = h.state.since)
    (sp : s.speed % 2 = 0) (ls : h.state.asking < 7)
    (wm : s.warm = true → h.state.warm = true ∨ r = made ∧ 16 < v) (w6 : s.asking = 6 → s.warm = true)
    (hr : h.reads + 1 ≤ 20 ∧ (s.asking ≠ 1) ∧ (s.asking = 2 → h.reads ≤ 0) ∧ (s.asking = 3 → h.reads ≤ 1) ∧
      (s.asking ≠ 4) ∧ (s.asking = 5 → h.reads ≤ 0) ∧ (s.asking = 6 → h.reads ≤ 1))
    (wk : s.asking = 0 → s.wake ≤ s.now + patience) :
    Good ⟨s, (h.now, .read r v) :: h.log, h.now, register s.asking, h.request, h.reads + 1, h.said⟩ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := same
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hr
  have hh : health (Event.read r v :: h.trace) = if r = made then { health h.trace with warm := (health h.trace).warm || (health h.trace).on && decide (16 < v) }
      else health h.trace := by
    show (if r = status then _ else if r = made then _ else if r = data ∧ _ then _ else _) = _
    have x : ¬ (r = data ∧ (health h.trace).warm = true) := fun x => nd x.1
    simp only [nc, x, ite_false]
  exact {
    asked := rfl
    phase := ⟨by dsimp only; omega, by dsimp only; rw [ph.1]; exact g.phase.2.1, ph.2.1, ph.2.2⟩
    request := .inr (by rw [hq, s2])
    now := by dsimp only; rw [s1]; exact g.now
    speed := sp
    once := by
      show (_ ++ s.got ++ s.held.toList).Sublist _
      rw [s3, s4]; exact g.once.trans (drawn_more r v h.trace)
    sane := fun x => by
      have k := g.sane (ph.1.symm.trans x)
      show Sane s (health (.read r v :: h.trace))
      rw [hh]
      refine ⟨?_, fun y => ?_, ?_, ?_, by rw [s3, s4, s5]; exact k.got, by rw [s4]; split <;> exact k.first⟩
      · split <;> exact k.on
      · rcases wm y with z | ⟨z1, z2⟩
        · have := k.warm z
          split
          · simp [this]
          · exact this
        · rw [ite_eq_left z1]; simp [k.on, z2]
      · split <;> exact k.varied
      · rw [s3, s4, s5]; split <;> exact k.words
    warm := fun x => w6 (by dsimp only at x; omega)
    room := ⟨fun _ => by dsimp only; rw [s3]; exact g.room.1 ls, fun x => by dsimp only at x; omega, fun x => by dsimp only at x; omega⟩
    since := fun x => by
      obtain ⟨e, h1, h2⟩ := g.since (ph.1.symm.trans x)
      exact ⟨e, by dsimp only; rw [s6]; exact .tail _ h1, h2⟩
    reads := by dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
    wake := fun x _ => by dsimp only; rw [← g.now, ← s1]; exact wk x }

theorem Good.free {h : Plain.History source.driver} (g : Good h) (t : h.asked = none) : h.state.asking = 0 := by
  have a := g.asked.symm.trans t
  have := g.phase.1
  unfold register at a
  repeat' split at a
  all_goals first | omega | cases a

theorem call_good {h : Plain.History source.driver} (g : Good h) (now room : Nat) (t : h.asked = none) : Good (h.next () (.call now room)) := by
  have a0 := g.free t
  have gt : h.state.got = [] := g.room.1 (by omega)
  rcases show h.state.phase = 0 ∨ h.state.phase = 1 ∨ h.state.phase = 2 by have := g.phase.2.1; omega with p | p | p
  · have e : call { h.state with now, room } = ({ h.state with now, room, asking := 1 }, [.read control], []) := by simp [call, p]
    rw [next_call e]
    exact {
      asked := rfl
      phase := ⟨by numbers, g.phase.2.1, fun _ => p, fun x => absurd x (by numbers)⟩
      request := .inr rfl
      now := rfl
      speed := g.speed
      once := by rw [List.append_nil]; exact g.once
      sane := fun x => absurd (p.symm.trans x) (by numbers)
      warm := fun x => absurd x (by numbers)
      room := ⟨fun _ => gt, nofun, nofun⟩
      since := fun x => absurd (p.symm.trans x) (by numbers)
      reads := ⟨by numbers, fun _ => rfl, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
      wake := nofun }
  · have e : call { h.state with now, room } = ({ h.state with now, room, asking := 4 }, [.read status], []) := by simp [call, p, down]
    rw [next_call e]
    have k := g.sane p
    exact {
      asked := rfl
      phase := ⟨by numbers, g.phase.2.1, fun x => absurd x.2 (by numbers), fun _ => p⟩
      request := .inr rfl
      now := rfl
      speed := g.speed
      once := by rw [List.append_nil]; exact g.once
      sane := fun _ => ⟨k.on, k.warm, k.varied, k.words, k.got, k.first⟩
      warm := fun x => absurd x (by numbers)
      room := ⟨fun _ => gt, nofun, nofun⟩
      since := fun _ => g.since p
      reads := ⟨by numbers, nofun, nofun, nofun, fun _ => rfl, nofun, nofun, nofun, nofun⟩
      wake := nofun }
  · by_cases x : h.state.again ≤ now
    · have e : call { h.state with now, room } = restart { h.state with now, room } (now + patience) [] := by simp [call, p, x]
      rw [next_call (e.trans rfl)]
      exact restart_good (s := { h.state with now, room }) g.speed (Nat.zero_le _) (.inl rfl) g.given
    · have e : call { h.state with now, room } = ({ h.state with now, room, asking := 0, wake := min h.state.again (now + patience) }, [], []) := by
        simp [call, p, x]
      rw [next_call e]
      exact {
        asked := rfl
        phase := ⟨by numbers, g.phase.2.1, fun x => absurd x.1 (by numbers), fun x => absurd x (by numbers)⟩
        request := .inr rfl
        now := rfl
        speed := g.speed
        once := by rw [List.append_nil]; exact g.once
        sane := fun x => absurd (p.symm.trans x) (by numbers)
        warm := fun x => absurd x (by numbers)
        room := ⟨fun _ => gt, nofun, nofun⟩
        since := fun x => absurd (p.symm.trans x) (by numbers)
        reads := ⟨by numbers, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
        wake := fun _ _ => Nat.min_le_right _ _ }

theorem above_even (low v : Nat) (h : 1 ≤ low) : above low v % 2 = 0 := by
  unfold above
  rw [show low = low - 1 + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
  exact Nat.mul_mod_left _ _

/-- What an answer finds. -/
theorem Good.answered {h : Plain.History source.driver} (g : Good h) {r : Nat} (t : h.asked = some r) :
    1 ≤ h.state.asking ∧ h.request = some h.state.room := by
  have a := g.asked.symm.trans t
  rcases g.request with x | x
  · rw [x.2] at a; cases a
  · refine ⟨Nat.pos_of_ne_zero fun y => ?_, x⟩
    rw [y] at a; cases a

/-- The chip failed, by an answer. -/
theorem fail_value {h : Plain.History source.driver} (g : Good h) {r v : Nat} {s : State} (hq : h.request = some h.state.room) (hr : h.reads < 20)
    (same : s.now = h.state.now ∧ s.room = h.state.room ∧ s.speed = h.state.speed) (e : value h.state v = fail s) : Good (h.next () (.value r v)) := by
  have x := fail_good (s := s) (reads := h.reads + 1) (log := (h.now, Event.read r v) :: h.log) (said := h.said) (by rw [same.2.2]; exact g.speed) hr
    (g.given.trans (drawn_more r v h.trace))
  rw [next_value (e.trans rfl), hq]
  rw [same.1, same.2.1, g.now] at x
  exact x

theorem keep_same (s : State) (v : Nat) : (keep s v).now = s.now ∧ (keep s v).room = s.room ∧ (keep s v).since = s.since ∧ (keep s v).warm = s.warm ∧
    (keep s v).speed = s.speed ∧ (keep s v).left = s.left ∧ (keep s v).phase = s.phase ∧ (keep s v).held = some v ∧ (keep s v).got.length ≤ s.got.length + 1 := by
  unfold keep
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _⟩

/-- The word that was held back goes to those that are given out, or away. -/
theorem keep_words {s : State} (v : Nat) (g : s.skip ≠ 0 ∨ s.held = none → s.got = []) :
    ((keep s v).skip ≠ 0 ∨ (keep s v).held = none → (keep s v).got = []) ∧
      ∃ gone, s.got ++ s.held.toList = gone ++ (keep s v).got ∧ s.skip ≤ gone.length + (keep s v).skip := by
  unfold keep
  split
  · next h => exact ⟨fun _ => g (.inr h), [], by simp [h], by simp⟩
  · next w h =>
    split
    · next z => exact ⟨fun x => absurd x (by simp [z]), [], by simp [h], by simp [z]⟩
    · next z =>
      refine ⟨fun _ => g (.inl z), [w], ?_, ?_⟩
      · simp [h, g (.inl z)]
      · show s.skip ≤ 1 + (s.skip - 1); omega

/-- A word was taken. -/
theorem word_good {h : Plain.History source.driver} (g : Good h) {v : Nat} (a : h.state.asking = 7) (d : h.state.held ≠ some v) {s : State}
    (e : s = { keep h.state v with asking := 8, since := h.state.now } ∧ h.state.left = 0 ∨ s = { keep h.state v with left := h.state.left - 1 } ∧ h.state.left ≠ 0) :
    Good ⟨s, (h.now, .read data v) :: h.log, h.now, register s.asking, h.request, h.reads + 1, h.said⟩ := by
  have p := g.phase.2.2.2 (by omega)
  have k := g.sane p
  have wm := g.warm (by omega)
  have hw := k.warm wm
  have hq : h.request = some h.state.room := (g.answered (r := data) (by rw [g.asked, a]; rfl)).2
  obtain ⟨k1, gone, k2, k3⟩ := keep_words v k.got
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := keep_same h.state v
  have rm := g.room.2.1 a
  have rd := g.reads.2.2.2.2.2.2.2.1 a
  have as : (s.asking = 8 ∧ h.state.left = 0 ∨ s.asking = 7 ∧ h.state.left ≠ 0 ∧ s.left = h.state.left - 1) := by
    rcases e with ⟨rfl, x⟩ | ⟨rfl, x⟩
    · exact .inl ⟨rfl, x⟩
    · refine .inr ⟨?_, x, rfl⟩
      show (keep h.state v).asking = 7
      rw [← a]; unfold keep; split
      · rfl
      · split <;> rfl
  have same : s.now = h.state.now ∧ s.room = h.state.room ∧ (s.since = h.state.since ∨ s.since = h.now) ∧ s.warm = h.state.warm ∧ s.speed = h.state.speed ∧ s.phase = up ∧ s.held = some v ∧
      s.got = (keep h.state v).got ∧ s.skip = (keep h.state v).skip := by
    rcases e with ⟨rfl, x⟩ | ⟨rfl, x⟩
    · exact ⟨s1, s2, .inr g.now, s4, s5, s7.trans p, s8, rfl, rfl⟩
    · exact ⟨s1, s2, .inl s3, s4, s5, s7.trans p, s8, rfl, rfl⟩
  clear e
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := same
  have hh : health (Event.read data v :: h.trace) = { health h.trace with words := (health h.trace).words ++ [v] } := by
    show (if data = status then _ else if data = made then _ else if data = data ∧ _ then _ else _) = _
    simp [hw, data, status, made]
  exact {
    asked := rfl
    phase := ⟨by dsimp only; omega, by dsimp only; rw [t6]; decide, fun x => by dsimp only at x; omega, fun _ => t6⟩
    request := .inr (by rw [hq, t2])
    now := by dsimp only; rw [t1]; exact g.now
    speed := by dsimp only; rw [t5]; exact g.speed
    once := by
      show (h.said.flatMap News.words ++ s.got ++ s.held.toList).Sublist (drawn h.trace ++ [v])
      rw [t7, t8]
      refine .append ?_ (.refl _)
      refine .trans (.append_left ?_ _) (by have := g.once; rwa [List.append_assoc] at this)
      rw [k2]; exact List.sublist_append_right _ _
    sane := fun _ => by
      show Sane s (health (.read data v :: h.trace))
      rw [hh]
      obtain ⟨others, w1, w2⟩ := k.words
      have l : (health h.trace).words.getLast? ≠ some v := by
        cases x : h.state.held with
        | none => rw [k.first x]; nofun
        | some w => 
          rw [w1, show h.state.held.toList = [w] by rw [x]; rfl]
          intro y; simp at y; exact d (by rw [x, y])
      refine ⟨k.on, fun _ => hw, k.varied.more l, ⟨others ++ gone, ?_, ?_⟩, by rw [t7, t8, t9]; intro x; exact k1 (by rw [s8]; exact x), by rw [t7]; nofun⟩
      · show (health h.trace).words ++ [v] = _
        rw [w1, List.append_assoc others, k2, t7, t8]; simp
      · rw [t9, List.length_append]; omega
    warm := fun _ => by dsimp only; rw [t4]; exact wm
    room := ⟨fun x => by dsimp only at x; omega, fun x => by dsimp only at x ⊢; rw [t8, t2]; omega, fun x => by dsimp only at x ⊢; rw [t8, t2, t7]; exact ⟨by omega, nofun⟩⟩
    since := fun _ => by
      obtain ⟨e, h1, h2⟩ := g.since p
      rcases t3 with t3 | t3
      · exact ⟨e, by dsimp only; rw [t3]; exact .tail _ h1, h2⟩
      · exact ⟨_, by dsimp only; rw [t3]; exact .head _, v, .inl rfl⟩
    reads := by dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
    wake := fun x => by dsimp only at x; omega }

/-- So many words are there, and some of them are to be read. -/
def counted (s : State) (there : Nat) : State :=
  { s with asking := 7, left := min (min there most) s.room - 1, more := decide (min (min there most) s.room < there), got := [] }

theorem value_good {h : Plain.History source.driver} (g : Good h) {r : Nat} (v : Nat) (t : h.asked = some r) : Good (h.next () (.value r v)) := by
  obtain ⟨a1, hq⟩ := g.answered t
  have a := g.asked.symm.trans t
  have rd := g.reads
  have ph := g.phase
  have ls : h.state.asking < 7 → h.state.got = [] := g.room.1
  rcases show h.state.asking = 1 ∨ h.state.asking = 2 ∨ h.state.asking = 3 ∨ h.state.asking = 4 ∨ h.state.asking = 5 ∨ h.state.asking = 6 ∨ h.state.asking = 7 ∨
    h.state.asking = 8 by omega with e | e | e | e | e | e | e | e
  · rw [e] at a
    have a : control = r := Option.some.inj a
    subst a
    have p := ph.2.2.1 (by omega)
    have q : value h.state v = ({ h.state with asking := 2, speed := above 13 v }, [.read queueReset], []) := by unfold value; rw [ite_eq_left e]
    rw [next_value q, List.append_nil]
    exact quiet_good g (s := { h.state with asking := 2, speed := above 13 v }) hq (by decide) (by decide) (by numbers)
      ⟨rfl, fun _ => p, fun x => absurd x (by numbers)⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (above_even 13 v (by decide)) (by omega) .inl nofun
      ⟨by omega, nofun, fun _ => by omega, nofun, nofun, nofun, nofun⟩ nofun
  · rw [e] at a
    have a : queueReset = r := Option.some.inj a
    subst a
    have p := ph.2.2.1 (by omega)
    have q : value h.state v = ({ h.state with asking := 3, queue := above 1 v }, [.read sourceReset], []) := by
      unfold value; rw [ite_eq_right (by omega), ite_eq_left e]
    rw [next_value q, List.append_nil]
    exact quiet_good g (s := { h.state with asking := 3, queue := above 1 v }) hq (by decide) (by decide) (by numbers)
      ⟨rfl, fun _ => p, fun x => absurd x (by numbers)⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ g.speed (by omega) .inl nofun
      ⟨by omega, nofun, nofun, fun _ => by omega, nofun, nofun, nofun⟩ nofun
  · rw [e] at a
    have a : sourceReset = r := Option.some.inj a
    subst a
    have q : value h.state v = restart { h.state with source := above 1 v } 0 [] := by
      unfold value; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e]
    have x := restart_good (s := { h.state with source := above 1 v }) (again := 0) (reads := h.reads + 1) (log := (h.now, Event.read sourceReset v) :: h.log)
      (said := h.said) g.speed (by omega) (.inl rfl) (g.given.trans (drawn_more _ v h.trace))
    rw [next_value (q.trans rfl), hq, ← g.now]
    rw [← g.now] at x
    exact x
  · rw [e] at a
    have a : status = r := Option.some.inj a
    subst a
    have p := ph.2.2.2 (by omega)
    by_cases b : Bad v
    · exact fail_value g hq (by omega) ⟨rfl, rfl, rfl⟩ (by
        unfold value; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e, ite_eq_left b])
    have hh : health (Event.read status v :: h.trace) = health h.trace := by
      show (if status = status then if Bad v then _ else _ else _) = _
      rw [ite_eq_left rfl, ite_eq_right b]
    have k := g.sane p
    have done : ∀ n, n = 5 ∨ n = 6 ∧ h.state.warm = true → Good ⟨{ h.state with asking := n }, (h.now, .read status v) :: h.log, h.now, register n, h.request, h.reads + 1, h.said⟩ := by
      intro n hn
      exact {
        asked := rfl
        phase := ⟨by dsimp only; omega, ph.2.1, fun x => by dsimp only at x; omega, fun _ => p⟩
        request := .inr hq
        now := g.now
        speed := g.speed
        once := g.once.trans (drawn_more _ v h.trace)
        sane := fun _ => by
          show Sane _ (health (.read status v :: h.trace))
          rw [hh]; exact ⟨k.on, k.warm, k.varied, k.words, k.got, k.first⟩
        warm := fun x => by dsimp only at x ⊢; exact (hn.resolve_left (by omega)).2
        room := ⟨fun _ => ls (by omega), fun x => by dsimp only at x; omega, fun x => by dsimp only at x; omega⟩
        since := fun _ => by
          obtain ⟨e, h1, h2⟩ := g.since p
          exact ⟨e, .tail _ h1, h2⟩
        reads := by dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega
        wake := fun x => by dsimp only at x; omega }
    by_cases w : h.state.warm = true
    · have q : value h.state v = ({ h.state with asking := 6 }, [.read count], []) := by
        unfold value; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e, ite_eq_right b, ite_eq_left w]
      rw [next_value q, List.append_nil]
      exact done 6 (.inr ⟨rfl, w⟩)
    · have q : value h.state v = ({ h.state with asking := 5 }, [.read made], []) := by
        unfold value; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e, ite_eq_right b, ite_eq_right w]
      rw [next_value q, List.append_nil]
      exact done 5 (.inl rfl)
  · rw [e] at a
    have a : made = r := Option.some.inj a
    subst a
    have p := ph.2.2.2 (by omega)
    have q : value h.state v = if 16 < v then ({ h.state with asking := 6, warm := true }, [.read count], [])
        else if h.state.since + patience ≤ h.state.now then fail h.state else rest h.state := by
      unfold value; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e]
    by_cases x : 16 < v
    · rw [ite_eq_left x] at q
      rw [next_value q, List.append_nil]
      exact quiet_good g (s := { h.state with asking := 6, warm := true }) hq (by decide) (by decide) (by numbers)
        ⟨rfl, fun x => absurd x.2 (by numbers), fun _ => p⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ g.speed (by omega) (fun _ => .inr ⟨rfl, x⟩) (fun _ => rfl)
        ⟨by omega, nofun, nofun, nofun, nofun, nofun, fun _ => by omega⟩ nofun
    · rw [ite_eq_right x] at q
      by_cases y : h.state.since + patience ≤ h.state.now
      · rw [ite_eq_left y] at q
        exact fail_value g hq (by omega) ⟨rfl, rfl, rfl⟩ q
      · rw [ite_eq_right y] at q
        rw [next_value (q.trans rfl), List.append_nil]
        exact quiet_good g (s := { h.state with asking := 0, wake := h.state.now + filling }) hq (by decide) (by decide) (by numbers)
          ⟨rfl, fun x => absurd x.1 (by numbers), fun x => absurd x (by numbers)⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ g.speed (by omega) .inl nofun
          ⟨by omega, nofun, nofun, nofun, nofun, nofun, nofun⟩ (fun _ => Nat.add_le_add_left (by decide) _)
  · rw [e] at a
    have a : count = r := Option.some.inj a
    subst a
    have p := ph.2.2.2 (by omega)
    have resting : value h.state v = rest h.state → Good (h.next () (.value count v)) := by
      intro q
      rw [next_value (q.trans rfl), List.append_nil]
      exact quiet_good g (s := { h.state with asking := 0, wake := h.state.now + filling }) hq (by decide) (by decide) (by numbers)
        ⟨rfl, fun x => absurd x.1 (by numbers), fun x => absurd x (by numbers)⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ g.speed (by omega) .inl nofun
        ⟨by omega, nofun, nofun, nofun, nofun, nofun, nofun⟩ (fun _ => Nat.add_le_add_left (by decide) _)
    have q : value h.state v = if bits v 0 8 = 0 then if h.state.since + patience ≤ h.state.now then fail h.state else rest h.state
        else if h.state.room = 0 then rest h.state
        else (counted h.state (bits v 0 8), [.read data], []) := by
      unfold value
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e]
      rfl
    by_cases x : bits v 0 8 = 0
    · rw [ite_eq_left x] at q
      by_cases y : h.state.since + patience ≤ h.state.now
      · rw [ite_eq_left y] at q
        exact fail_value g hq (by omega) ⟨rfl, rfl, rfl⟩ q
      · rw [ite_eq_right y] at q; exact resting q
    rw [ite_eq_right x] at q
    by_cases y : h.state.room = 0
    · rw [ite_eq_left y] at q; exact resting q
    rw [ite_eq_right y] at q
    rw [next_value q, List.append_nil]
    have k := g.sane p
    have gt := ls (by omega)
    have o := g.once
    rw [gt] at o
    exact {
      asked := rfl
      phase := ⟨by numbers, ph.2.1, fun x => absurd x.2 (by numbers), fun _ => p⟩
      request := .inr hq
      now := g.now
      speed := g.speed
      once := o.trans (drawn_more _ v h.trace)
      sane := fun _ => ⟨k.on, k.warm, k.varied, by have := k.words; rw [gt] at this; exact this, fun _ => rfl, k.first⟩
      warm := fun _ => g.warm (by omega)
      room := ⟨fun x => absurd x (by numbers), fun _ => by show 0 + (min (min (bits v 0 8) 16) h.state.room - 1) < min 16 h.state.room; omega, nofun⟩
      since := fun _ => by
        obtain ⟨e, h1, h2⟩ := g.since p
        exact ⟨e, .tail _ h1, h2⟩
      reads := ⟨by dsimp only; omega, nofun, nofun, nofun, nofun, nofun, nofun,
        fun _ => by show h.reads + 1 + (min (min _ 16) _ - 1) ≤ 18; omega, nofun⟩
      wake := nofun }
  · rw [e] at a
    have a : data = r := Option.some.inj a
    subst a
    have q : value h.state v = if h.state.held = some v then fail h.state
        else if (keep h.state v).left = 0 then ({ keep h.state v with asking := 8, since := (keep h.state v).now }, [.read status], [])
          else ({ keep h.state v with left := (keep h.state v).left - 1 }, [.read data], []) := by
      unfold value
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e]
      rfl
    by_cases d : h.state.held = some v
    · rw [ite_eq_left d] at q
      exact fail_value g hq (by omega) ⟨rfl, rfl, rfl⟩ q
    rw [ite_eq_right d, (keep_same h.state v).2.2.2.2.2.1, (keep_same h.state v).1] at q
    by_cases l : h.state.left = 0
    · rw [ite_eq_left l] at q
      rw [next_value q, List.append_nil]
      exact word_good g e d (.inl ⟨rfl, l⟩)
    · rw [ite_eq_right l] at q
      have w := word_good g e d (.inr ⟨rfl, l⟩)
      rw [next_value q, List.append_nil]
      have as : (keep h.state v).asking = 7 := by
        rw [← e]; unfold keep; split
        · rfl
        · split <;> rfl
      rw [show register ({ keep h.state v with left := h.state.left - 1 } : State).asking = some data by show register (keep h.state v).asking = _; rw [as]; rfl] at w
      exact w
  · rw [e] at a
    have a : status = r := Option.some.inj a
    subst a
    have p := ph.2.2.2 (by omega)
    by_cases b : Bad v
    · exact fail_value g hq (by omega) ⟨rfl, rfl, rfl⟩ (by
        unfold value
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left e, ite_eq_left b])
    have hh : health (Event.read status v :: h.trace) = health h.trace := by
      show (if status = status then if Bad v then _ else _ else _) = _
      rw [ite_eq_left rfl, ite_eq_right b]
    have k := g.sane p
    have q : value h.state v = ({ h.state with asking := 0, got := [], wake := if h.state.more then h.state.now else h.state.now + filling }, [],
        [.given h.state.got]) := by
      unfold value
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_left e, ite_eq_right b]
    rw [next_value q]
    exact {
      asked := rfl
      phase := ⟨by numbers, ph.2.1, fun x => absurd x.1 (by numbers), fun x => absurd x (by numbers)⟩
      request := .inr hq
      now := g.now
      speed := g.speed
      once := by
        show ((h.said ++ [News.given h.state.got]).flatMap News.words ++ [] ++ h.state.held.toList).Sublist _
        rw [List.append_nil, List.flatMap_append, show [News.given h.state.got].flatMap News.words = h.state.got from List.append_nil _]
        exact g.once.trans (drawn_more _ v h.trace)
      sane := fun _ => by
        show Sane _ (health (.read status v :: h.trace))
        rw [hh]
        obtain ⟨others, w1, w2⟩ := k.words
        exact ⟨k.on, k.warm, k.varied, ⟨others ++ h.state.got, by rw [w1, List.append_nil], by rw [List.length_append]; dsimp only; omega⟩, fun _ => rfl, k.first⟩
      warm := fun x => absurd x (by numbers)
      room := ⟨fun _ => rfl, nofun, nofun⟩
      since := fun _ => by
        obtain ⟨e, h1, h2⟩ := g.since p
        exact ⟨e, .tail _ h1, h2⟩
      reads := ⟨by dsimp only; omega, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
      wake := fun _ _ => by
        show (if h.state.more = true then h.state.now else h.state.now + 500) ≤ h.now + 1000000
        have := g.now
        split <;> omega }

/-- **Everything that can happen is good.** -/
theorem good {h : Plain.History source.driver} (hh : source.driver.Happens () h) : Good h := by
  induction hh with
  | start => exact {
      asked := rfl
      phase := ⟨Nat.zero_le _, Nat.zero_le _, fun _ => rfl, nofun⟩
      request := .inl ⟨rfl, rfl⟩
      now := rfl
      speed := rfl
      once := .slnil
      sane := nofun
      warm := nofun
      room := ⟨fun _ => rfl, nofun, nofun⟩
      since := nofun
      reads := ⟨Nat.zero_le _, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
      wake := fun _ _ => Nat.zero_le _ }
  | next i _ t ih => cases i with
    | call now q => exact call_good ih now q t
    | value r v => exact value_good ih v t

/-! ## The promises -/

/-- What the driver may do. -/
def Allowed (a : Action) : Prop := (∃ r ∈ registers, a = .read r) ∨ ∃ r ∈ registers, ∃ v, a = .write r v

/-- Some allowed actions, and only the last one asks. -/
def Proper (l : List Action) : Prop := (∀ a ∈ l, Allowed a) ∧ ∀ a ∈ l.dropLast, a.asks = false

theorem proper_read {r : Nat} (h : r ∈ registers) : Proper [.read r] := ⟨fun _ hy => List.mem_singleton.mp hy ▸ .inl ⟨r, h, rfl⟩, nofun⟩
theorem proper_none : Proper [] := ⟨nofun, nofun⟩

theorem starting_proper (s : State) : Proper (starting s) := by
  have w : ∀ a ∈ starting s, ∃ r ∈ registers, ∃ v, a = .write r v := by
    intro a ha
    simp only [starting, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, _, rfl⟩
  refine ⟨fun a ha => .inr (w a ha), fun a ha => ?_⟩
  obtain ⟨_, _, _, rfl⟩ := w a ((List.dropLast_sublist _).subset ha)
  rfl

theorem fail_proper (s : State) : Proper (fail s).2.1 := by
  unfold fail
  split
  · exact starting_proper s
  · exact proper_none

theorem call_proper (s : State) : Proper (call s).2.1 := by
  unfold call
  repeat' split
  · exact proper_read (by decide)
  · exact starting_proper s
  · exact proper_none
  · exact proper_read (by decide)

theorem fetch_proper (s : State) (there : Nat) : Proper (fetch s there).2.1 := by
  unfold fetch
  repeat' split
  · exact fail_proper _
  · exact proper_none
  · exact proper_none
  · exact proper_read (by decide)

theorem take_proper (s : State) (v : Nat) : Proper (take s v).2.1 := by
  unfold take
  dsimp only
  repeat' split
  · exact fail_proper _
  · exact proper_read (by decide)
  · exact proper_read (by decide)

theorem value_proper (s : State) (v : Nat) : Proper (value s v).2.1 := by
  unfold value
  repeat' split
  all_goals first
    | exact proper_read (by decide)
    | exact fail_proper _
    | exact proper_none
    | exact starting_proper _
    | exact fetch_proper _ _
    | exact take_proper _ _

/-- **The driver keeps what every driver of a device without memory promises.** -/
theorem driver_keeps : source.driver.Promise where
  registers_only _ h i _ _ _ := by cases i with
    | call now q => exact (call_proper _).1
    | value r v => exact (value_proper _ v).1
  asks_last _ h i _ _ _ := by cases i with
    | call now q => exact (call_proper _).2
    | value r v => exact (value_proper _ v).2
  ends _ _ _ hh := (good hh).reads.1

theorem call_quiet (s : State) : (call s).2.2 = [] := by
  unfold call
  repeat' split
  all_goals rfl

theorem fail_tells (s : State) : (fail s).2.2 = [.failed] := by
  unfold fail
  split <;> rfl

/-- Words are given by one answer only. -/
theorem value_gives {s : State} {v : Nat} {ws : List Nat} (h : .given ws ∈ (value s v).2.2) : s.asking = 8 ∧ ¬ Bad v ∧ ws = s.got := by
  have f : ∀ s : State, News.given ws ∉ (fail s).2.2 := fun s => by rw [fail_tells]; simp
  have f6 : ∀ there, News.given ws ∉ (fetch s there).2.2 := fun there => by
    unfold fetch
    repeat' split
    · exact f _
    all_goals simp [rest]
  have f7 : News.given ws ∉ (take s v).2.2 := by
    unfold take
    dsimp only
    repeat' split
    · exact f _
    all_goals simp
  unfold value at h
  repeat' split at h
  all_goals first
    | exact absurd h (f _)
    | exact absurd h (f6 _)
    | exact absurd h f7
    | (cases h; done)
    | skip
  all_goals
    rw [List.mem_singleton] at h
    cases h
    exact ⟨by assumption, by assumption, rfl⟩

/-- **The driver keeps what a random number generator promises.** -/
theorem source_keeps : source.Promise where
  once _ hh := (good hh).given
  tested h i ws hh t m := by
    cases i with
    | call now q =>
      have m : News.given ws ∈ (call _).2.2 := m
      rw [call_quiet] at m; cases m
    | value r v =>
      obtain ⟨a, b, rfl⟩ := value_gives (s := h.state) (v := v) m
      have g := good hh
      have as : some status = some r := by
        have := g.asked.symm.trans t
        rw [a] at this; exact this
      cases as
      have p := g.phase.2.2.2 (by omega)
      have k := g.sane p
      refine ⟨⟨v, rfl, t, b⟩, k.on, k.warm (g.warm (by omega)), ?_, k.varied⟩
      obtain ⟨others, w1, w2⟩ := k.words
      by_cases z : h.state.skip = 0
      · obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (g.room.2.2 a).2
        have ho : skipped ≤ others.length := by omega
        rw [w1, hw, List.append_assoc, List.drop_append_of_le_length ho, ← List.append_assoc]
        show List.Sublist _ (List.dropLast (_ ++ [w]))
        rw [List.dropLast_concat]
        exact List.sublist_append_right _ _
      · rw [k.got (.inl z)]; exact List.nil_sublist _
  fits h i ws q hh t m hq := by
    cases i with
    | call now q =>
      have m : News.given ws ∈ (call _).2.2 := m
      rw [call_quiet] at m; cases m
    | value r v =>
      obtain ⟨a, b, rfl⟩ := value_gives (s := h.state) (v := v) m
      have g := good hh
      have hq : h.request = some q := hq
      rw [(g.answered t).2] at hq
      cases hq
      exact Nat.le_trans (g.room.2.2 a).1 (Nat.min_le_right _ _)
  believed h v hh t b := by
    have g := good hh
    have a := g.asked.symm.trans t
    have a8 := g.phase.1
    show (value h.state v).2.2 = _
    have c : h.state.asking = 4 ∨ h.state.asking = 8 := by
      unfold register at a
      repeat' split at a
      all_goals first | assumption | (exact absurd (Option.some.inj a) (by decide)) | cases a
    unfold value
    rcases c with c | c <;> simp only [c, b, Nat.reduceEqDiff, ite_true, ite_false] <;> exact fail_tells _
  silence h v hh t z old := by
    have g := good hh
    have a := g.asked.symm.trans t
    show (value h.state v).2.2 = _
    have c : h.state.asking = 6 := by
      unfold register at a
      repeat' split at a
      all_goals first | assumption | (exact absurd (Option.some.inj a) (by decide)) | cases a
    obtain ⟨e, h1, h2⟩ := g.since (g.phase.2.2.2 (by omega))
    have := old _ e h1 h2
    rw [← g.now] at this
    unfold value fetch
    simp only [c, z, this, Nat.reduceEqDiff, ite_true, ite_false]
    exact fail_tells _
  tireless h hh t r := (good hh).wake ((good hh).free t) r

end OdoDrive.Rng200
