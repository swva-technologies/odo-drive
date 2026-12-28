-- SPDX-License-Identifier: MIT
import OdoDrive.Pl011.Driver.Spec

/-!
# The promises of the driver of a serial port

`Good` says all that is known between two steps. Every step keeps it (`good_next`), and the promises follow from it.
-/

namespace OdoDrive.Pl011

open Plain (question)

variable {c : Config}

/-! ## What is right about one thing that happened -/

/-- This happened rightly after the rest: a character was written where there is room, or taken where there is one, or the line changed while the port was off. -/
def Right (c : Config) (n : Nat) (e : Event) (log : List (Nat × Event)) : Prop :=
  match e with
  | .write r v =>
    (r = data → 0 < space c.depth (log.map (·.2)) ∧ v < 256 ∧ SetUp c (log.map (·.2))) ∧
      (r = whole ∨ r = fraction ∨ r = shape → ∃ n' later before, log = later ++ (n', .write control 0) :: before ∧
        (∀ x v, (x, .write control v) ∉ later) ∧ n' + c.settle ≤ n)
  | .read r _ => r = data → ∃ f t', log.map (·.2) = .read flags f :: t' ∧ ¬ bit f 4 ∧ SetUp c (log.map (·.2))
  | _ => True

/-- Everything happened rightly. -/
def AllRight (c : Config) : List (Nat × Event) → Prop
  | [] => True
  | (n, e) :: log => Right c n e log ∧ AllRight c log

theorem AllRight.at_ {log : List (Nat × Event)} (h : AllRight c log) {n : Nat} {e : Event} {t : List (Nat × Event)} (s : ((n, e) :: t) <:+ log) :
    Right c n e t := by
  induction log with
  | nil => simp at s
  | cons x log ih =>
    rcases List.suffix_cons_iff.mp s with s | s
    · cases s; exact h.1
    · exact ih h.2 s

theorem AllRight.trace {log : List (Nat × Event)} (h : AllRight c log) {e : Event} {t : Trace} (s : (e :: t) <:+ log.map (·.2)) :
    ∃ n l, l.map (·.2) = t ∧ Right c n e l := by
  induction log with
  | nil => simp at s
  | cons x log ih =>
    rcases List.suffix_cons_iff.mp s with s | s
    · obtain ⟨n, e'⟩ := x
      cases s; exact ⟨n, log, rfl, h.1⟩
    · exact ih h.2 s

/-! ## What is known between two steps -/

/-- The register of a question. -/
def register (asking : Nat) : Option Nat :=
  if asking = 1 ∨ asking = 2 then some flags else if asking = 3 then some data else if asking = 4 then some happened else none

/-- The port has said that no more characters are there, or the driver wants to be called at once. -/
def Looked (s : State) (t : Trace) : Prop := (∃ f, seen t = some f ∧ bit f 4) ∨ s.wake ≤ s.now

/-- **All that is known.** -/
structure Good (c : Config) (h : Plain.History line.driver) : Prop where
  /-- What the driver asked for. -/
  asked : h.asked = register h.state.asking
  /-- The question belongs to the phase. -/
  phase : h.state.asking ≤ 4 ∧ h.state.phase ≤ 3 ∧ (h.state.asking = 1 → h.state.phase = draining) ∧ (2 ≤ h.state.asking → h.state.phase = running)
  /-- Nothing happened before the first call. -/
  born : h.state.phase = unborn ∧ h.state.asking = 0 ∧ h.log = [] ∧ h.reads = 0 ∨ h.state.phase ≠ unborn ∧ h.request = some h.state.offer
  /-- The time. -/
  now : h.state.now = h.now
  /-- How the port is set up. -/
  running : h.state.phase = running → SetUp c h.trace ∧ last levels h.trace = some 0x10 ∧
    last interrupts h.trace = some (if h.state.waits then both else receiving)
  /-- The port has just said that there is a character. -/
  there : h.state.asking = 3 → ∃ f t, h.trace = .read flags f :: t ∧ ¬ bit f 4
  /-- It has said that there is none. -/
  looked : h.state.asking = 4 → Looked h.state h.trace
  /-- So many questions were asked. -/
  reads : h.reads ≤ 130 ∧ (h.state.asking = 1 → h.reads = 0) ∧ (h.state.asking = 2 → h.reads + 2 * h.state.left + 2 ≤ 130) ∧
    (h.state.asking = 3 → h.reads + 2 * h.state.left + 3 ≤ 130) ∧ (h.state.asking = 4 → h.reads < 130)
  /-- The port may go on with what firmware left for so long after the first call. -/
  draining : h.state.phase = draining → ∃ n e, h.log.getLast? = some (n, e) ∧ h.state.until_ = n + c.drain
  /-- The port was switched off, and nothing was done since. -/
  settling : h.state.phase = settling → ∃ n before, h.log = (n, .write control 0) :: before ∧ h.state.until_ = n + c.settle
  /-- Everything was right. -/
  right : AllRight c h.log

/-- Settles questions about numbers that are written out. -/
macro "numbers" : tactic => `(tactic| first | decide | (dsimp only; decide) | (simp; done) | (dsimp only; omega))

/-- Settles that something else happened. -/
macro "tells" : tactic => `(tactic| (intro x v hx; simp +decide only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, Event.write.injEq, false_and, and_false, or_false] at hx))

/-! ## One step -/

theorem next_call {h : Plain.History line.driver} {now : Nat} {q : Offer} {s : State} {a : List Action} {n : List News}
    (e : call c { h.state with now, offer := q } = (s, a, n)) : h.next c (.call now q) =
      ⟨s, ((a.filterMap Action.event).map (now, ·)).reverse ++ h.log, now, question a, some q, 0, h.said ++ n⟩ := by
  unfold Plain.History.next
  have : (line.driver.step c h.state (.call now q)) = (s, a, n) := e
  rw [this]

theorem next_value {h : Plain.History line.driver} {r v : Nat} {s : State} {a : List Action} {n : List News}
    (e : value c h.state v = (s, a, n)) : h.next c (.value r v) =
      ⟨s, ((a.filterMap Action.event).map (h.now, ·)).reverse ++ (h.now, Event.read r v) :: h.log, h.now, question a, h.request, h.reads + 1, h.said ++ n⟩ := by
  unfold Plain.History.next
  have : (line.driver.step c h.state (.value r v)) = (s, a, n) := e
  rw [this]

/-! ### The end of a call -/

/-- What the actions of `finish` add to the log. -/
def added (now : Nat) (bytes : List Nat) (log : List (Nat × Event)) : List (Nat × Event) :=
  (bytes.map fun b => (now, Event.write data (b % 256))).reverse ++ log

theorem added_cons (now b : Nat) (bytes : List Nat) (log : List (Nat × Event)) :
    added now (b :: bytes) log = added now bytes ((now, Event.write data (b % 256)) :: log) := by
  simp [added]

/-- Bytes for which there is room are written rightly, and nothing else changes. -/
theorem added_right (now : Nat) (bytes : List Nat) (log : List (Nat × Event)) (r : AllRight c log) (s : SetUp c (log.map (·.2)))
    (room : bytes.length ≤ space c.depth (log.map (·.2))) :
    AllRight c (added now bytes log) ∧ (∀ r, r ≠ data → last r ((added now bytes log).map (·.2)) = last r (log.map (·.2))) ∧
      seen ((added now bytes log).map (·.2)) = seen (log.map (·.2)) := by
  induction bytes generalizing log with
  | nil => exact ⟨r, fun _ _ => rfl, rfl⟩
  | cons b bytes ih =>
    rw [added_cons]
    simp only [List.length_cons] at room
    have l : ∀ r, r ≠ data → last r (((now, Event.write data (b % 256)) :: log).map (·.2)) = last r (log.map (·.2)) := fun r hr => by
      simp only [List.map_cons, last]; exact ite_eq_right (fun e => hr e.symm)
    obtain ⟨h1, h2, h3⟩ := ih ((now, Event.write data (b % 256)) :: log)
      ⟨⟨fun _ => ⟨by omega, Nat.mod_lt _ (by decide), s⟩, by simp [data, whole, fraction, shape]⟩, r⟩
      ⟨(l _ (by decide)).trans s.1, (l _ (by decide)).trans s.2.1, (l _ (by decide)).trans s.2.2.1, (l _ (by decide)).trans s.2.2.2.1,
        (l _ (by decide)).trans s.2.2.2.2⟩
      (by simp only [List.map_cons, space, ite_true]; omega)
    exact ⟨h1, fun r hr => (h2 r hr).trans (l r hr), h3⟩

/-- What the driver does with the interrupts at the end of a call. -/
def switch (now : Nat) (was is_ : Bool) : List (Nat × Event) := if is_ = was then [] else [(now, .write interrupts (if is_ then both else receiving))]

/-- Whether bytes are left. -/
def lefts (s : State) (room : Nat) : Bool := s.offer.more || decide (min room s.offer.bytes.length < s.offer.bytes.length)

theorem finish_log (s : State) (room now : Nat) (log : List (Nat × Event)) :
    (((finish c s room).2.1.filterMap Action.event).map (now, ·)).reverse ++ log =
      switch now s.waits (lefts s room) ++ added now (s.offer.bytes.take (min room s.offer.bytes.length)) log := by
  have e : ∀ l : List Nat, ((l.map fun b => Action.write data (b % 256)).filterMap Action.event).map (now, ·) =
      l.map fun b => (now, Event.write data (b % 256)) := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih => simpa [Action.event] using ih
  unfold finish switch added lefts
  simp only [List.filterMap_append, List.map_append, List.reverse_append, e, List.append_assoc]
  split <;> rfl

theorem finish_question (s : State) (room : Nat) : question (finish c s room).2.1 = none := by
  unfold question
  split
  · next r e =>
    have := List.mem_of_getLast? e
    unfold finish at this
    simp only [List.mem_append, List.mem_map] at this
    rcases this with ⟨_, _, x⟩ | x
    · cases x
    · split at x <;> simp at x
  · rfl

theorem setUp_congr {t t' : Trace} (h : ∀ r, r ≠ data → r ≠ interrupts → last r t' = last r t) (s : SetUp c t) : SetUp c t' :=
  ⟨(h _ (by decide) (by decide)).trans s.1, (h _ (by decide) (by decide)).trans s.2.1, (h _ (by decide) (by decide)).trans s.2.2.1,
    (h _ (by decide) (by decide)).trans s.2.2.2.1, (h _ (by decide) (by decide)).trans s.2.2.2.2⟩

/-- **The end of a call keeps everything,** if there is as much room as it takes there to be. -/
theorem finish_good {s : State} {log : List (Nat × Event)} {room reads : Nat} {said : List News} (hp : s.phase = running) (su : SetUp c (log.map (·.2)))
    (lv : last levels (log.map (·.2)) = some 0x10) (li : last interrupts (log.map (·.2)) = some (if s.waits then both else receiving))
    (hr : reads ≤ 130) (ok : AllRight c log) (sp : room ≤ space c.depth (log.map (·.2))) :
    let h : Plain.History line.driver := ⟨(finish c s room).1, switch s.now s.waits (lefts s room) ++ added s.now (s.offer.bytes.take (min room s.offer.bytes.length)) log,
      s.now, none, some s.offer, reads, said⟩
    Good c h ∧ last interrupts h.trace = some (if lefts s room then both else receiving) ∧ seen h.trace = seen (log.map (·.2)) := by
  obtain ⟨a1, a2, a3⟩ := added_right (c := c) s.now (s.offer.bytes.take (min room s.offer.bytes.length)) log ok su (by rw [List.length_take]; omega)
  generalize added s.now (s.offer.bytes.take (min room s.offer.bytes.length)) log = l at a1 a2 a3
  have w : (finish c s room).1.waits = lefts s room := rfl
  have p : (finish c s room).1.phase = 3 := hp
  have k : AllRight c (switch s.now s.waits (lefts s room) ++ l) ∧
      (∀ r, r ≠ data → r ≠ interrupts → last r ((switch s.now s.waits (lefts s room) ++ l).map (·.2)) = last r (log.map (·.2))) ∧
      last interrupts ((switch s.now s.waits (lefts s room) ++ l).map (·.2)) = some (if lefts s room then both else receiving) ∧
      seen ((switch s.now s.waits (lefts s room) ++ l).map (·.2)) = seen (log.map (·.2)) := by
    unfold switch
    split
    · next e => exact ⟨a1, fun r h1 _ => a2 r h1, by rw [e, ← li]; exact a2 _ (by decide), a3⟩
    · refine ⟨⟨by simp [Right, data, interrupts, whole, fraction, shape], a1⟩, fun r h1 h2 => ?_, ?_, a3⟩
      · refine Eq.trans ?_ (a2 r h1)
        simp only [List.cons_append, List.nil_append, List.map_cons, last]; exact ite_eq_right (fun e => h2 e.symm)
      · simp [last]
  obtain ⟨k1, k2, k3, k4⟩ := k
  refine ⟨?_, k3, k4⟩
  exact {
    asked := rfl
    phase := ⟨Nat.zero_le _, Nat.le_of_eq p, nofun, fun _ => p⟩
    born := .inr ⟨by rw [p]; decide, rfl⟩
    now := rfl
    running := fun _ => ⟨setUp_congr k2 su, (k2 _ (by decide) (by decide)).trans lv, by rw [w]; exact k3⟩
    there := nofun
    looked := nofun
    reads := ⟨hr, nofun, nofun, nofun, nofun⟩
    draining := fun e => by rw [p] at e; cases e
    settling := fun e => by rw [p] at e; cases e
    right := k1 }

/-! ### Each step -/

/-- The end of a call after an answer. `log` has the answer already. -/
theorem finish_value {h : Plain.History line.driver} (g : Good c h) {r v room : Nat} {s : State} (hp : h.state.phase = running) (sp : s.phase = running)
    (so : s.offer = h.state.offer) (sn : s.now = h.state.now) (sw : s.waits = h.state.waits) (hr : h.reads < 130)
    (ri : Right c h.now (.read r v) h.log) (ro : room ≤ space c.depth (Event.read r v :: h.trace))
    (e : value c h.state v = finish c s room) : Good c (h.next c (.value r v)) ∧
      last interrupts (h.next c (.value r v)).trace = some (if lefts s room then both else receiving) ∧
      seen (h.next c (.value r v)).trace = seen (.read r v :: h.trace) := by
  obtain ⟨g1, g2, g3⟩ := g.running hp
  have hq : h.request = some s.offer := by
    rcases g.born with b | b
    · rw [hp] at b; cases b.1
    · rw [so]; exact b.2
  have n := next_value (r := r) (a := (finish c s room).2.1) (n := (finish c s room).2.2) (e.trans rfl)
  rw [finish_question, finish_log, hq, ← g.now, ← sn] at n
  rw [n]
  have t : ((s.now, Event.read r v) :: h.log).map (·.2) = .read r v :: h.trace := rfl
  have x := finish_good (c := c) (s := s) (log := (s.now, .read r v) :: h.log) (room := room) (reads := h.reads + 1) (said := h.said ++ (finish c s room).2.2) sp
    (by rw [t]; exact g1) (by rw [t]; exact g2) (by rw [t, sw]; exact g3) hr ⟨by rw [sn, g.now]; exact ri, g.right⟩ (by rw [t]; exact ro)
  exact x

/-- What `Right` says of most events. -/
theorem right_other {n : Nat} {log : List (Nat × Event)} {r v : Nat} (h : r ≠ data ∧ r ≠ whole ∧ r ≠ fraction ∧ r ≠ shape) :
    Right c n (.write r v) log ∧ Right c n (.read r v) log :=
  ⟨⟨fun e => absurd e h.1, fun e => by rcases e with e | e | e <;> simp_all⟩, fun e => absurd e h.1⟩

theorem call_good {h : Plain.History line.driver} (g : Good c h) (now : Nat) (q : Offer) (t : h.asked = none) : Good c (h.next c (.call now q)) := by
  have a0 : h.state.asking = 0 := by
    have := g.asked.symm.trans t
    unfold register at this
    have := g.phase.1
    rcases show h.state.asking = 0 ∨ h.state.asking = 1 ∨ h.state.asking = 2 ∨ h.state.asking = 3 ∨ h.state.asking = 4 by omega with e | e | e | e | e <;> simp_all
  have p3 := g.phase.2.1
  rcases show h.state.phase = 0 ∨ h.state.phase = 1 ∨ h.state.phase = 2 ∨ h.state.phase = 3 by omega with p | p | p | p
  · -- The first call.
    have l : h.log = [] := g.born.elim (·.2.2.1) (absurd p ·.1)
    have e : call c { h.state with now, offer := q } = ({ h.state with now, offer := q, phase := draining, asking := 1, until_ := now + c.drain },
      [.write interrupts 0, .read flags], []) := by simp [call, p]
    rw [next_call e, l]
    exact {
      asked := rfl
      phase := ⟨by numbers, by numbers, fun _ => rfl, fun x => absurd x (by numbers)⟩
      born := .inr ⟨by numbers, rfl⟩
      now := rfl
      running := nofun
      there := nofun
      looked := nofun
      reads := ⟨by numbers, fun _ => rfl, nofun, nofun, nofun⟩
      draining := fun _ => ⟨now, _, rfl, rfl⟩
      settling := nofun
      right := ⟨(right_other (by decide)).1, trivial⟩ }
  · have e : call c { h.state with now, offer := q } = ({ h.state with now, offer := q, asking := 1 }, [.read flags], []) := by simp [call, p]
    rw [next_call e]
    exact {
      asked := rfl
      phase := ⟨by numbers, g.phase.2.1, fun _ => p, fun x => absurd x (by numbers)⟩
      born := .inr ⟨by show h.state.phase ≠ _; rw [p]; decide, rfl⟩
      now := rfl
      running := fun x => absurd (p.symm.trans x) (by numbers)
      there := nofun
      looked := nofun
      reads := ⟨by numbers, fun _ => rfl, nofun, nofun, nofun⟩
      draining := g.draining
      settling := g.settling
      right := g.right }
  · obtain ⟨n, before, l, u⟩ := g.settling p
    by_cases x : h.state.until_ ≤ now
    · have e : call c { h.state with now, offer := q } = ({ h.state with now, offer := q, phase := running, asking := 0, waits := false, wake := now },
        setting c, []) := by simp [call, p, x]
      rw [next_call e]
      have w : ∀ later : List (Nat × Event), (∀ x v, (x, Event.write control v) ∉ later) → ∃ n' later' before', later ++ h.log = later' ++ (n', Event.write control 0) :: before' ∧
          (∀ x v, (x, Event.write control v) ∉ later') ∧ n' + c.settle ≤ now := fun later hl => ⟨n, later, before, by rw [l], hl, by rw [← u]; exact x⟩
      exact {
        asked := rfl
        phase := ⟨by numbers, by numbers, nofun, fun _ => rfl⟩
        born := .inr ⟨by numbers, rfl⟩
        now := rfl
        running := fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
        there := nofun
        looked := nofun
        reads := ⟨by numbers, nofun, nofun, nofun, nofun⟩
        draining := nofun
        settling := nofun
        right := ⟨(right_other (by decide)).1, (right_other (by decide)).1, (right_other (by decide)).1, (right_other (by decide)).1,
          ⟨nofun, fun _ => w [(now, .write fraction c.fraction), (now, .write whole c.whole), (now, .write dma 0), (now, .write shape 0)] (by tells)⟩,
          ⟨nofun, fun _ => w [(now, .write whole c.whole), (now, .write dma 0), (now, .write shape 0)] (by tells)⟩,
          ⟨nofun, fun _ => w [(now, .write dma 0), (now, .write shape 0)] (by tells)⟩, (right_other (by decide)).1, ⟨nofun, fun _ => w [] (by simp)⟩, g.right⟩ }
    · have e : call c { h.state with now, offer := q } = ({ h.state with now, offer := q, asking := 0, wake := h.state.until_ }, [], []) := by simp [call, p, x]
      rw [next_call e]
      exact {
        asked := rfl
        phase := ⟨by numbers, g.phase.2.1, nofun, fun x => absurd x (by numbers)⟩
        born := .inr ⟨by show h.state.phase ≠ _; rw [p]; decide, rfl⟩
        now := rfl
        running := fun x => absurd (p.symm.trans x) (by numbers)
        there := nofun
        looked := nofun
        reads := ⟨by numbers, nofun, nofun, nofun, nofun⟩
        draining := g.draining
        settling := g.settling
        right := g.right }
  · have e : call c { h.state with now, offer := q } = ({ h.state with now, offer := q, asking := 2, left := most }, [.write clear 0x7d0, .read flags], []) := by
      simp [call, p, draining]
    rw [next_call e]
    obtain ⟨g1, g2, g3⟩ := g.running p
    exact {
      asked := rfl
      phase := ⟨by numbers, g.phase.2.1, nofun, fun _ => p⟩
      born := .inr ⟨by show h.state.phase ≠ _; rw [p]; decide, rfl⟩
      now := rfl
      running := fun _ => ⟨g1, g2, g3⟩
      there := nofun
      looked := nofun
      reads := ⟨by numbers, nofun, fun _ => by numbers, nofun, nofun⟩
      draining := fun x => absurd (p.symm.trans x) (by numbers)
      settling := fun x => absurd (p.symm.trans x) (by numbers)
      right := ⟨(right_other (by decide)).1, g.right⟩ }

/-- An answer that ends a call, with `finish`. -/
structure Finishes (c : Config) (h : Plain.History line.driver) (r v : Nat) (s : State) (room : Nat) : Prop where
  /-- It does. -/
  is_ : value c h.state v = finish c s room
  /-- Nothing that counts has changed before. -/
  same : s.phase = running ∧ s.offer = h.state.offer ∧ s.now = h.state.now ∧ s.waits = h.state.waits
  /-- Questions are left. -/
  reads : h.reads < 130
  /-- The answer came rightly. -/
  right : Right c h.now (.read r v) h.log
  /-- There is room. -/
  room : room ≤ space c.depth (Event.read r v :: h.trace)
  /-- The driver has looked for characters. -/
  looked : Looked s (.read r v :: h.trace)

/-- What an answer leads to once the port is set up. -/
theorem value_running {h : Plain.History line.driver} (g : Good c h) {r : Nat} (v : Nat) (t : h.asked = some r) (p : h.state.phase = running) :
    (h.state.asking = 2 ∧ r = flags ∧ ¬ bit v 4 ∧ 0 < h.state.left ∧
      value c h.state v = ({ h.state with asking := 3, left := h.state.left - 1 }, [.read data], [])) ∨
    (h.state.asking = 3 ∧ r = data ∧ value c h.state v = ({ h.state with asking := 2 }, [.read flags], [.heard (heard v)])) ∨
    (h.state.asking = 2 ∧ r = flags ∧ ∃ wake, value c h.state v = ({ h.state with wake, asking := 4 }, [.read happened], []) ∧
      Looked { h.state with wake } (.read r v :: h.trace)) ∨
    (r ≠ data ∧ ∃ s room, Finishes c h r v s room) := by
  have a := g.asked.symm.trans t
  have a4 := g.phase.1
  have a1 := g.phase.2.2.1
  obtain ⟨-, r1, r2, r3, r4⟩ := g.reads
  rcases show h.state.asking = 0 ∨ h.state.asking = 1 ∨ h.state.asking = 2 ∨ h.state.asking = 3 ∨ h.state.asking = 4 by omega with e | e | e | e | e
  · rw [e] at a; cases a
  · exact absurd (p.symm.trans (a1 e)) (by decide)
  · rw [e] at a
    have a : flags = r := Option.some.inj a
    subst a
    have ot : Right c h.now (.read flags v) h.log := (right_other (by decide)).2
    by_cases x : ¬ bit v 4 ∧ 0 < h.state.left
    · refine .inl ⟨e, rfl, x.1, x.2, ?_⟩
      unfold value
      rw [ite_eq_right (by rw [e]; decide), ite_eq_left e, ite_eq_left x]
    · have lo : Looked { h.state with wake := if bit v 4 then never else h.state.now } (.read flags v :: h.trace) := by
        by_cases y : bit v 4 = true
        · exact .inl ⟨v, rfl, y⟩
        · refine .inr ?_
          show (if bit v 4 = true then _ else _) ≤ h.state.now
          rw [ite_eq_right y]; exact Nat.le_refl _
      have u : value c h.state v = if h.state.offer.bytes.length = 0 then finish c { h.state with wake := if bit v 4 then never else h.state.now } 0
          else if bit v 7 then finish c { h.state with wake := if bit v 4 then never else h.state.now } c.depth
          else ({ h.state with wake := if bit v 4 then never else h.state.now, asking := 4 }, [.read happened], []) := by
        unfold value
        rw [ite_eq_right (by rw [e]; decide), ite_eq_left e, ite_eq_right x]
      by_cases y : h.state.offer.bytes.length = 0
      · rw [ite_eq_left y] at u
        exact .inr (.inr (.inr ⟨by decide, _, _, ⟨u, ⟨p, rfl, rfl, rfl⟩, by have := r2 e; omega, ot, Nat.zero_le _, lo⟩⟩))
      · rw [ite_eq_right y] at u
        by_cases z : bit v 7 = true
        · rw [ite_eq_left z] at u
          exact .inr (.inr (.inr ⟨by decide, _, _, ⟨u, ⟨p, rfl, rfl, rfl⟩, by have := r2 e; omega, ot, by simp [space, z], lo⟩⟩))
        · rw [ite_eq_right z] at u
          exact .inr (.inr (.inl ⟨e, rfl, _, u, lo⟩))
  · rw [e] at a
    have a : data = r := Option.some.inj a
    refine .inr (.inl ⟨e, a.symm, ?_⟩)
    unfold value
    rw [ite_eq_right (by rw [e]; decide), ite_eq_right (by rw [e]; decide), ite_eq_left e]
  · rw [e] at a
    have a : happened = r := Option.some.inj a
    subst a
    refine .inr (.inr (.inr ⟨by decide, h.state, if bit v 5 then c.depth - c.depth / 8 else 0, ⟨?_, ⟨p, rfl, rfl, rfl⟩, r4 e, (right_other (by decide)).2, ?_, g.looked e⟩⟩))
    · unfold value
      rw [ite_eq_right (by rw [e]; decide), ite_eq_right (by rw [e]; decide), ite_eq_right (by rw [e]; decide), ite_eq_left e]
    · obtain ⟨-, lv, -⟩ := g.running p
      by_cases z : bit v 5 = true
      · simp [space, z, lv, bits, happened, flags]
      · rw [ite_eq_right z]; exact Nat.zero_le _

theorem value_good {h : Plain.History line.driver} (g : Good c h) {r : Nat} (v : Nat) (t : h.asked = some r) : Good c (h.next c (.value r v)) := by
  have a := g.asked.symm.trans t
  have hq : h.request = some h.state.offer := by
    rcases g.born with b | b
    · rw [b.2.1] at a; cases a
    · exact b.2
  have hu : h.state.phase ≠ unborn := by
    rcases g.born with b | b
    · rw [b.2.1] at a; cases a
    · exact b.1
  by_cases p : h.state.phase = running
  · have rn := g.running p
    have nd : h.state.phase ≠ draining ∧ h.state.phase ≠ settling := by rw [p]; decide
    obtain ⟨-, r1, r2, r3, r4⟩ := g.reads
    rcases value_running g v t p with ⟨a1, rfl, a3, a4, e⟩ | ⟨a1, rfl, e⟩ | ⟨a1, rfl, wake, e, lo⟩ | ⟨-, s, room, f⟩
    · rw [next_value e]
      have := r2 a1
      exact {
        asked := rfl
        phase := ⟨by numbers, g.phase.2.1, nofun, fun _ => p⟩
        born := .inr ⟨hu, hq⟩
        now := g.now
        running := fun _ => rn
        there := fun _ => ⟨v, h.trace, rfl, a3⟩
        looked := nofun
        reads := ⟨by dsimp only; omega, nofun, nofun, fun _ => by dsimp only; omega, nofun⟩
        draining := fun x => absurd x nd.1
        settling := fun x => absurd x nd.2
        right := ⟨(right_other (by decide)).2, g.right⟩ }
    · rw [next_value e]
      have := r3 a1
      obtain ⟨f, t', h1, h2⟩ := g.there a1
      exact {
        asked := rfl
        phase := ⟨by numbers, g.phase.2.1, nofun, fun _ => p⟩
        born := .inr ⟨hu, hq⟩
        now := g.now
        running := fun _ => rn
        there := nofun
        looked := nofun
        reads := ⟨by dsimp only; omega, nofun, fun _ => by dsimp only; omega, nofun, nofun⟩
        draining := fun x => absurd x nd.1
        settling := fun x => absurd x nd.2
        right := ⟨fun _ => ⟨f, t', h1, h2, rn.1⟩, g.right⟩ }
    · rw [next_value e]
      have := r2 a1
      exact {
        asked := rfl
        phase := ⟨by numbers, g.phase.2.1, nofun, fun _ => p⟩
        born := .inr ⟨hu, hq⟩
        now := g.now
        running := fun _ => rn
        there := nofun
        looked := fun _ => lo
        reads := ⟨by dsimp only; omega, nofun, nofun, nofun, fun _ => by dsimp only; omega⟩
        draining := fun x => absurd x nd.1
        settling := fun x => absurd x nd.2
        right := ⟨(right_other (by decide)).2, g.right⟩ }
    · exact (finish_value g p f.same.1 f.same.2.1 f.same.2.2.1 f.same.2.2.2 f.reads f.right f.room f.is_).1
  · have a1 : h.state.asking = 1 := by
      have := g.phase
      have a0 : h.state.asking ≠ 0 := fun x => by rw [x] at a; cases a
      have := mt this.2.2.2 p
      omega
    have pd := g.phase.2.2.1 a1
    rw [a1] at a
    have a : flags = r := Option.some.inj a
    subst a
    have r0 := g.reads.2.1 a1
    by_cases x : ¬ bit v 3 ∨ h.state.until_ ≤ h.state.now
    · have e : value c h.state v = ({ h.state with phase := settling, asking := 0, until_ := h.state.now + c.settle, wake := h.state.now + c.settle },
          [.write control 0], []) := by
        unfold value; rw [ite_eq_left a1, ite_eq_left x]
      rw [next_value e]
      exact {
        asked := rfl
        phase := ⟨by numbers, by numbers, nofun, fun x => absurd x (by numbers)⟩
        born := .inr ⟨by numbers, hq⟩
        now := g.now
        running := nofun
        there := nofun
        looked := nofun
        reads := ⟨by dsimp only; omega, nofun, nofun, nofun, nofun⟩
        draining := nofun
        settling := fun _ => ⟨h.now, _, rfl, by dsimp only; rw [g.now]⟩
        right := ⟨(right_other (by decide)).1, (right_other (by decide)).2, g.right⟩ }
    · have e : value c h.state v = ({ h.state with asking := 0, wake := min h.state.until_ (h.state.now + c.settle) }, [], []) := by
        unfold value; rw [ite_eq_left a1, ite_eq_right x]
      rw [next_value e]
      exact {
        asked := rfl
        phase := ⟨by numbers, g.phase.2.1, nofun, fun x => absurd x (by numbers)⟩
        born := .inr ⟨hu, hq⟩
        now := g.now
        running := fun x => absurd x p
        there := nofun
        looked := nofun
        reads := ⟨by dsimp only; omega, nofun, nofun, nofun, nofun⟩
        draining := fun _ => by
          obtain ⟨n, e, h1, h2⟩ := g.draining pd
          exact ⟨n, e, by show ((h.now, Event.read flags v) :: h.log).getLast? = _; rw [List.getLast?_cons, h1]; rfl, h2⟩
        settling := fun x => absurd (pd.symm.trans x) (by numbers)
        right := ⟨(right_other (by decide)).2, g.right⟩ }

/-- **Everything that can happen is good.** -/
theorem good {h : Plain.History line.driver} (hh : line.driver.Happens c h) : Good c h := by
  induction hh with
  | start => exact {
      asked := rfl
      phase := ⟨Nat.zero_le _, Nat.zero_le _, nofun, nofun⟩
      born := .inl ⟨rfl, rfl, rfl, rfl⟩
      now := rfl
      running := nofun
      there := nofun
      looked := nofun
      reads := ⟨Nat.zero_le _, nofun, nofun, nofun, nofun⟩
      draining := nofun
      settling := nofun
      right := trivial }
  | next i _ t ih => cases i with
    | call now q => exact call_good ih now q t
    | value r v => exact value_good ih v t

/-! ## The promises -/

/-- What the driver may do. -/
def Allowed (a : Action) : Prop := (∃ r ∈ registers, a = .read r) ∨ ∃ r ∈ registers, ∃ v, a = .write r v

theorem allowed_write {r v : Nat} (h : r ∈ registers) : Allowed (.write r v) := .inr ⟨r, h, v, rfl⟩
theorem allowed_read {r : Nat} (h : r ∈ registers) : Allowed (.read r) := .inl ⟨r, h, rfl⟩

/-- Some allowed actions, and only the last one asks. -/
def Proper (l : List Action) : Prop := (∀ a ∈ l, Allowed a) ∧ ∀ a ∈ l.dropLast, a.asks = false

theorem finish_proper (s : State) (room : Nat) : Proper (finish c s room).2.1 := by
  have w : ∀ a ∈ (finish c s room).2.1, ∃ r ∈ registers, ∃ v, a = .write r v := by
    intro a ha
    unfold finish at ha
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with ⟨b, _, rfl⟩ | ha
    · exact ⟨data, by decide, _, rfl⟩
    · split at ha
      · cases ha
      · rw [List.mem_singleton] at ha; exact ⟨interrupts, by decide, _, ha⟩
  refine ⟨fun a ha => .inr (w a ha), fun a ha => ?_⟩
  obtain ⟨_, _, _, rfl⟩ := w a ((List.dropLast_sublist _).subset ha)
  rfl

theorem proper_two {a b : Action} (ha : Allowed a) (hb : Allowed b) (x : a.asks = false) : Proper [a, b] := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact ha
    · exact hb
  · simp only [List.dropLast, List.mem_singleton] at hy
    rw [hy]; exact x

theorem proper_one {a : Action} (ha : Allowed a) : Proper [a] := ⟨fun _ hy => List.mem_singleton.mp hy ▸ ha, nofun⟩

theorem proper_none : Proper [] := ⟨nofun, nofun⟩

theorem setting_proper (c : Config) : Proper (setting c) := by
  have w : ∀ a ∈ setting c, ∃ r ∈ registers, ∃ v, a = .write r v := by
    intro a ha
    simp only [setting, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, _, rfl⟩
  refine ⟨fun a ha => .inr (w a ha), fun a ha => ?_⟩
  obtain ⟨_, _, _, rfl⟩ := w a ((List.dropLast_sublist _).subset ha)
  rfl

theorem step_proper (s : State) (i : Told Offer) : Proper (step c s i).2.1 := by
  cases i with
  | call now q =>
    unfold step call
    dsimp only
    repeat' split
    · exact proper_two (allowed_write (by decide)) (allowed_read (by decide)) rfl
    · exact proper_one (allowed_read (by decide))
    · exact setting_proper c
    · exact proper_none
    · exact proper_two (allowed_write (by decide)) (allowed_read (by decide)) rfl
  | value r v =>
    unfold step value
    dsimp only
    split
    · split
      · exact proper_one (allowed_write (by decide))
      · exact proper_none
    split
    · split
      · exact proper_one (allowed_read (by decide))
      split
      · exact finish_proper _ _
      split
      · exact finish_proper _ _
      · exact proper_one (allowed_read (by decide))
    split
    · exact proper_one (allowed_read (by decide))
    split
    · exact finish_proper _ _
    · exact proper_none

/-- **The driver keeps what every driver of a device without memory promises.** -/
theorem driver_keeps : line.driver.Promise where
  registers_only _ h i _ _ _ := (step_proper h.state i).1
  asks_last _ h i _ _ _ := (step_proper h.state i).2
  ends _ _ _ hh := (good hh).reads.1

theorem sends_finish (s : State) (room : Nat) : sends (finish c s room).2.1 = (s.offer.bytes.take (min room s.offer.bytes.length)).map (· % 256) := by
  have e : ∀ l : List Nat, sends (l.map fun b => .write data (b % 256)) = l.map (· % 256) := fun l => by
    induction l with
    | nil => rfl
    | cons b l ih => unfold sends at ih ⊢; simp [ih]
  have a : ∀ l l' : List Action, sends (l ++ l') = sends l ++ sends l' := fun _ _ => List.filterMap_append
  unfold finish
  dsimp only
  rw [a, e]
  split
  · exact List.append_nil _
  · exact List.append_nil _

/-- What a call does that finds the driver as it is after a whole call. -/
theorem call_news (s : State) : (call c s).2.2 = [] ∧ sends (call c s).2.1 = [] := by
  unfold call
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- What an answer does: no news, a character, or the end of a call. -/
theorem value_kinds {h : Plain.History line.driver} (g : Good c h) {r : Nat} (v : Nat) (t : h.asked = some r) :
    (r ≠ data ∧ (value c h.state v).2.2 = [] ∧ sends (value c h.state v).2.1 = [] ∧
      ((h.next c (.value r v)).asked = none → h.state.phase ≠ running) ∧ ∀ w, .write clear w ∉ (value c h.state v).2.1) ∨
    (r = data ∧ (value c h.state v).2.2 = [.heard (heard v)] ∧ (value c h.state v).2.1 = [.read flags] ∧ h.state.phase = running) ∨
    (r ≠ data ∧ h.state.phase = running ∧ ∃ s room, Finishes c h r v s room) := by
  by_cases p : h.state.phase = running
  · rcases value_running g v t p with ⟨a1, rfl, a3, a4, e⟩ | ⟨a1, rfl, e⟩ | ⟨a1, rfl, wake, e, lo⟩ | ⟨nd, f⟩
    · rw [next_value e, e]; exact .inl ⟨by decide, rfl, rfl, nofun, by simp⟩
    · rw [e]; exact .inr (.inl ⟨rfl, rfl, rfl, p⟩)
    · rw [next_value e, e]; exact .inl ⟨by decide, rfl, rfl, nofun, by simp⟩
    · exact .inr (.inr ⟨nd, p, f⟩)
  · have a := g.asked.symm.trans t
    have a1 : h.state.asking = 1 := by
      have := g.phase
      have a0 : h.state.asking ≠ 0 := fun x => by rw [x] at a; cases a
      have := mt this.2.2.2 p
      omega
    rw [a1] at a
    have a : flags = r := Option.some.inj a
    refine .inl ⟨by rw [← a]; decide, ?_, ?_, fun _ => p, ?_⟩ <;> unfold value <;> rw [ite_eq_left a1] <;> split <;> simp [sends, data, control, clear]

theorem next_asked {h : Plain.History line.driver} (i : Told Offer) : (h.next c i).asked = question (step c h.state i).2.1 := rfl
theorem next_state {h : Plain.History line.driver} (i : Told Offer) : (h.next c i).state = (step c h.state i).1 := rfl

theorem no_clear (s : State) (room w : Nat) : .write clear w ∉ (finish c s room).2.1 := by
  unfold finish
  simp only [List.mem_append, List.mem_map]
  rintro (⟨_, _, x⟩ | x)
  · simp [data, clear] at x
  · split at x <;> simp [interrupts, clear] at x

/-- All that is known when a call ends after an answer. -/
theorem ends_right {h : Plain.History line.driver} (g : Good c h) {r v room : Nat} {s : State} (f : Finishes c h r v s room) (p : h.state.phase = running) :
    last interrupts (h.next c (.value r v)).trace = some (if lefts s room then both else receiving) ∧ Looked (h.next c (.value r v)).state (h.next c (.value r v)).trace ∧
      (h.next c (.value r v)).request = some s.offer ∧ (h.next c (.value r v)).now = s.now ∧ (lefts s room = true → (h.next c (.value r v)).state.wake ≤ s.now + c.refill) := by
  obtain ⟨x1, x2, x3⟩ := finish_value g p f.same.1 f.same.2.1 f.same.2.2.1 f.same.2.2.2 f.reads f.right f.room f.is_
  have st : (h.next c (.value r v)).state = (finish c s room).1 := (next_state _).trans (congrArg (·.1) f.is_)
  have wk : (finish c s room).1.wake ≤ s.wake := by
    unfold finish; dsimp only; split
    · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  refine ⟨x2, ?_, ?_, ?_, fun l => ?_⟩
  · unfold Looked
    rw [x3, st]
    exact f.looked.imp id (fun y => Nat.le_trans wk y)
  · rcases x1.born with b | b
    · have := x1.phase
      rw [st] at b; have q : (finish c s room).1.phase = running := f.same.1
      rw [q] at b; cases b.1
    · rw [b.2, st]; rfl
  · rw [← x1.now, st]; rfl
  · rw [st]
    show (if lefts s room = true then min s.wake (s.now + c.refill) else s.wake) ≤ _
    rw [ite_eq_left l]; exact Nat.min_le_right _ _

/-- What a call may write to `clear`. -/
theorem call_kinds (s : State) : ((call c s).2.1 = [.write clear 0x7d0, .read flags] ∧ s.phase ≠ settling) ∨
    (call c s = ({ s with phase := running, asking := 0, waits := false, wake := s.now }, setting c, []) ∧ s.phase = settling) ∨
    (s.phase ≠ running ∧ ∀ v, .write clear v ∉ (call c s).2.1) := by
  unfold call
  split
  · next p => exact .inr (.inr ⟨by rw [p]; decide, by simp [interrupts, clear]⟩)
  split
  · next p => exact .inr (.inr ⟨by rw [p]; decide, by simp⟩)
  split
  · next p =>
    split
    · exact .inr (.inl ⟨rfl, p⟩)
    · exact .inr (.inr ⟨by rw [p]; decide, by simp⟩)
  · next p => exact .inl ⟨rfl, p⟩

theorem phases {h : Plain.History line.driver} (g : Good c h) :
    h.state.phase = unborn ∨ h.state.phase = draining ∨ h.state.phase = settling ∨ h.state.phase = running := by
  have := g.phase.2.1
  show _ = 0 ∨ _ = 1 ∨ _ = 2 ∨ _ = 3
  omega

/-- A port that is set up stays so. -/
theorem stays {h : Plain.History line.driver} (i : Told Offer) (p : h.state.phase = running) (t : h.Takes i) (g : Good c h) :
    (h.next c i).state.phase = running := by
  rw [next_state]
  cases i with
  | call now q =>
    show (call c _).1.phase = _
    simp only [call, p, draining, unborn, settling, running, Nat.reduceEqDiff, ite_false]
  | value r v =>
    show (value c h.state v).1.phase = _
    rcases value_running g v t p with ⟨-, -, -, -, e⟩ | ⟨-, -, e⟩ | ⟨-, -, _, e, -⟩ | ⟨-, s, room, f⟩
    · rw [e]; exact p
    · rw [e]; exact p
    · rw [e]; exact p
    · rw [f.is_]; exact f.same.1

/-- **The driver keeps what a serial port promises.** -/
theorem line_keeps : line.Promise where
  room c h _ hh v t s := by
    obtain ⟨n, l, rfl, r⟩ := (good hh).right.trace s
    exact r.1 rfl
  sent c h i _ hh t := by
    cases i with
    | call now q =>
      show sends (call c _).2.1 = _
      have e : (line.step c h.state (.call now q)).2.2 = [] := (call_news _).1
      rw [e, (call_news _).2]; rfl
    | value r v =>
      rw [show line.step c h.state (.value r v) = value c h.state v from rfl]
      dsimp only
      rcases value_kinds (good hh) v t with ⟨-, e1, e2, -⟩ | ⟨-, e1, e2, -⟩ | ⟨-, p, s, room, f⟩
      · rw [e1, e2]; split <;> rfl
      · rw [e1, e2]; split <;> rfl
      · rw [(ends_right (good hh) f p).2.2.1, f.is_]
        exact sends_finish s room
  sent_once c h i n _ hh t m := by
    cases i with
    | call now q => rw [show (line.step c h.state (.call now q)).2.2 = [] from (call_news _).1] at m; cases m
    | value r v =>
      have m : News.sent n ∈ (value c h.state v).2.2 := m
      rcases value_kinds (good hh) v t with ⟨-, e1, -⟩ | ⟨-, e1, -⟩ | ⟨-, p, s, room, f⟩
      · rw [e1] at m; cases m
      · rw [e1] at m; simp at m
      · have e : (value c h.state v).2.2 = [.sent (min room s.offer.bytes.length)] := congrArg (·.2.2) f.is_
        rw [e, List.mem_singleton] at m
        cases m
        refine ⟨e, ?_, fun q hq => ?_⟩
        · rw [next_asked]; exact (congrArg (question ·.2.1) f.is_).trans (finish_question s room)
        · rw [(ends_right (good hh) f p).2.2.1] at hq
          cases hq; exact Nat.min_le_right _ _
  heard c h i _ hh t := by
    cases i with
    | call now q => rw [show (line.step c h.state (.call now q)).2.2 = [] from (call_news _).1]; rfl
    | value r v =>
      show came (value c h.state v).2.2 = if r = data then _ else _
      rcases value_kinds (good hh) v t with ⟨nd, e1, -⟩ | ⟨rfl, e1, -⟩ | ⟨nd, p, s, room, f⟩
      · rw [e1, ite_eq_right nd]; rfl
      · rw [e1, ite_eq_left rfl]; rfl
      · rw [f.is_, ite_eq_right nd]; rfl
  there c h _ hh v t s := by
    obtain ⟨n, l, rfl, r⟩ := (good hh).right.trace s
    exact r rfl
  attentive c h i _ hh t e p := by
    have p : h.state.phase = running := of_decide_eq_true p
    cases i with
    | call now q =>
      rw [next_asked] at e
      unfold step call at e
      simp [p, question, unborn, draining, settling, running] at e
    | value r v =>
      rcases value_kinds (good hh) v t with ⟨-, -, -, e3, -⟩ | ⟨-, -, e2, -⟩ | ⟨-, p, s, room, f⟩
      · exact absurd p (e3 e)
      · rw [next_asked] at e; rw [show (step c h.state (.value r v)).2.1 = _ from e2] at e; cases e
      · have x := ends_right (good hh) f p
        refine x.2.1.imp id fun y => ?_
        have := x.2.2.2.1; have := (good (hh.next (.value r v) t)).now; rw [← this]; exact y
  looks_after c h i v _ hh t m := by
    cases i with
    | call now q =>
      have m : Action.write clear v ∈ (call c { h.state with now, offer := q }).2.1 := m
      rcases call_kinds (c := c) { h.state with now, offer := q } with ⟨e, x⟩ | ⟨e, p⟩ | ⟨p, x⟩
      · rw [e] at m
        simp only [List.mem_cons, List.not_mem_nil, or_false, Action.write.injEq, true_and, reduceCtorEq] at m
        refine .inl ⟨?_, by rw [m]; decide⟩
        rw [next_asked]
        show question (call c _).2.1 = _
        rw [e]; rfl
      · refine .inr ⟨by show decide (h.state.phase = running) = false; rw [show h.state.phase = settling from p]; rfl, ?_⟩
        show (call c { h.state with now, offer := q }).1.wake ≤ now
        rw [e]; exact Nat.le_refl _
      · exact absurd m (x v)
    | value r w =>
      have m : Action.write clear v ∈ (value c h.state w).2.1 := m
      rcases value_kinds (good hh) w t with ⟨-, -, -, -, e⟩ | ⟨-, -, e2, -⟩ | ⟨-, p, s, room, f⟩
      · exact absurd m (e v)
      · rw [e2] at m; simp at m
      · rw [f.is_] at m; exact absurd m (no_clear s room v)
  interrupts c h i q _ hh t e p hq := by
    have p : h.state.phase = running := of_decide_eq_true p
    cases i with
    | call now q =>
      rw [next_asked] at e
      unfold step call at e
      simp [p, question, unborn, draining, settling, running] at e
    | value r v =>
      rcases value_kinds (good hh) v t with ⟨-, -, -, e3, -⟩ | ⟨-, -, e2, -⟩ | ⟨-, p, s, room, f⟩
      · exact absurd p (e3 e)
      · rw [next_asked] at e; rw [show (step c h.state (.value r v)).2.1 = _ from e2] at e; cases e
      · obtain ⟨x1, -, x3, x4, x5⟩ := ends_right (good hh) f p
        have hq := Option.some.inj (hq.symm.trans x3)
        subst hq
        have tk : taken (line.step c h.state (.value r v)).2.2 = min room s.offer.bytes.length := by
          show taken (value c h.state v).2.2 = _
          rw [f.is_]; rfl
        have l : (s.offer.more = true ∨ taken (line.step c h.state (.value r v)).2.2 < s.offer.bytes.length) ↔ lefts s room = true := by
          rw [tk]; simp [lefts]
        intro left
        refine ⟨fun y => ?_, fun y => ?_⟩
        · have y := l.mp y
          rw [x1, x4, ite_eq_left y]; exact ⟨rfl, x5 y⟩
        · rw [x1, ite_eq_right (mt l.mpr y)]
  settled c h _ hh n r v t s hr := by
    exact ((good hh).right.at_ s).2 hr
  soon c h h' h'' n e n' q' n'' q'' _ hh t hl fine h1 h2 k1 t' k2 := by
    have g := good hh
    -- The first of the two calls.
    have first : ∀ h', line.driver.Calls c h n' q' h' → line.driver.Happens c h' ∧
        (h'.state.phase = running ∨ h'.state.phase = settling ∧ h'.state.asking = 0 ∧ h'.state.until_ ≤ n' + c.settle ∨
          h'.state.asking = 1 ∧ h'.state.until_ ≤ n' ∧ h'.state.now = n') := by
      intro h' k
      induction k with
      | call =>
        refine ⟨hh.next _ t, ?_⟩
        rw [next_state]
        show (call c _).1.phase = _ ∨ (call c _).1.phase = _ ∧ _ ∨ _
        rcases phases g with p | p | p | p
        · rcases g.born with b | b
          · rw [b.2.2.1] at hl; cases hl
          · exact absurd p b.1
        · obtain ⟨m, e', x1, x2⟩ := g.draining p
          rw [x1] at hl; cases hl
          refine .inr (.inr ?_)
          show (call c _).1.asking = 1 ∧ (call c _).1.until_ ≤ n' ∧ (call c _).1.now = n'
          simp only [call, p, draining, unborn, Nat.reduceEqDiff, ite_true, ite_false, true_and, and_true]
          rw [x2]; exact h1
        · obtain ⟨m, b, x1, x2⟩ := g.settling p
          have := fine _ (by rw [x1]; exact .head _)
          by_cases y : h.state.until_ ≤ n'
          · refine .inl ?_
            simp only [call, p, y, draining, unborn, settling, Nat.reduceEqDiff, ite_true, ite_false]
          · refine .inr (.inl ?_)
            show (call c _).1.phase = _ ∧ (call c _).1.asking = 0 ∧ (call c _).1.until_ ≤ _
            simp only [call, p, y, draining, unborn, settling, Nat.reduceEqDiff, ite_true, ite_false, true_and]
            dsimp only at this; omega
        · exact .inl (stays (.call n' q') p t g)
      | @value h1 r v _ a ih =>
        obtain ⟨hh1, x⟩ := ih
        refine ⟨hh1.next _ a, ?_⟩
        rcases x with x | ⟨-, x, -⟩ | ⟨x1, x2, x3⟩
        · exact .inl (stays (.value r v) x a (good hh1))
        · have := (good hh1).asked.symm.trans a
          rw [x] at this; cases this
        · refine .inr (.inl ?_)
          rw [next_state]
          show (value c h1.state v).1.phase = _ ∧ (value c h1.state v).1.asking = 0 ∧ (value c h1.state v).1.until_ ≤ _
          unfold value
          rw [ite_eq_left x1, ite_eq_left (.inr (by rw [x3]; exact x2))]
          exact ⟨rfl, rfl, by dsimp only; rw [x3]; exact Nat.le_refl _⟩
    obtain ⟨hh', x⟩ := first h' k1
    -- The second one.
    have x : (h'.next c (.call n'' q'')).state.phase = running := by
      rcases x with x | ⟨x1, -, x3⟩ | ⟨x, -⟩
      · exact stays (.call n'' q'') x t' (good hh')
      · rw [next_state]
        show (call c _).1.phase = _
        have y : h'.state.until_ ≤ n'' := by omega
        simp only [call, x1, y, draining, unborn, settling, Nat.reduceEqDiff, ite_true, ite_false]
      · have := (good hh').asked.symm.trans t'
        rw [x] at this; cases this
    have last : ∀ h'', line.driver.Calls c h' n'' q'' h'' → line.driver.Happens c h'' ∧ h''.state.phase = running := by
      intro h'' k
      induction k with
      | call => exact ⟨hh'.next _ t', x⟩
      | value r v _ a ih => exact ⟨ih.1.next _ a, stays (.value r v) ih.2 a (good ih.1)⟩
    exact decide_eq_true (last h'' k2).2

end OdoDrive.Pl011
