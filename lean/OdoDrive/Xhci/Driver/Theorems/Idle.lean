-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Careful

/-!
# The xHCI driver gives a slot back only when its endpoints are idle

`Sound` is the promise, said of the one place in the memory where a command can stand. `Rested` ties it to the driver's state:
which endpoints may be at work, and which command is in the ring. This stands apart from the other facts, and uses them.
-/

namespace OdoDrive.Xhci

variable {c : Config} {s s' : State} {t t' : Trace} {time : Nat} {loans : Loans Work}

/-- There may be a Disable Slot for this slot in the command ring. -/
def Closes (c : Config) (t : Trace) (slot : Nat) : Prop :=
  ∃ last, t.Word (c.base + 2060) last ∧ kind last = 10 ∧ bits last 24 8 = slot

/-- No slot is given back that has an endpoint at work. -/
def Sound (c : Config) (t : Trace) : Prop := ∀ slot e, 1 ≤ slot → Closes c t slot → ¬ Busy t slot e

/-- So it was at every moment. -/
abbrev Sounds (c : Config) (t : Trace) : Prop := t.Kept fun e t => Sound c (e :: t)

theorem Sounds.now (h : Sounds c t) : Sound c t := by
  cases t with
  | nil => exact fun _ _ _ _ b => b
  | cons e t => exact h.1

/-! ## What changes nothing -/

/-- An event that rings no endpoint's bell, and does not touch the command. -/
def Plain (c : Config) : Event → Prop
  | .store a ws _ => a + 4 * ws.length ≤ c.base + 2048 ∨ c.base + 2064 ≤ a
  | .write r _ => ∀ slot, 1 ≤ slot → r ≠ doorbell slot
  | _ => True

theorem closes_plain {e : Event} (h : Plain c e) (slot : Nat) : Closes c (e :: t) slot ↔ Closes c t slot := by
  unfold Closes
  cases e with
  | store a ws l =>
    have : c.base + 2060 < a ∨ a + 4 * ws.length ≤ c.base + 2060 := by simp only [Plain] at h; omega
    simp only [Trace.word_apart this]
  | _ => rfl

theorem busy_plain {e : Event} (h : Plain c e) {slot n : Nat} (hs : 1 ≤ slot) (b : Busy (e :: t) slot n) : Busy t slot n := by
  rcases b with ⟨v, rfl, -⟩ | b
  · exact absurd rfl (h slot hs)
  · exact b.1

theorem since_plain {e : Event} (h : Plain c e) {slot n : Nat} (hs : 1 ≤ slot) (b : RungSince (e :: t) (c.base + 2048) slot n) :
    RungSince t (c.base + 2048) slot n := by
  obtain ⟨later, v, before, h1, h2, h3⟩ := b
  cases later with
  | nil => cases h1; exact absurd rfl (h slot hs)
  | cons x later => cases h1; exact ⟨later, v, before, rfl, h2, fun e he => h3 e (.tail _ he)⟩

theorem sounds_plain {e : Event} (h : Plain c e) (k : Sounds c t) : Sounds c (e :: t) :=
  ⟨fun slot n hs w b => k.now slot n hs ((closes_plain h slot).mp w) (busy_plain h hs b), k⟩

/-- Likewise an action. -/
def Plains (c : Config) (a : Action) : Prop := ∀ e, a.event = some e → Plain c e

theorem plains_rest {l : List Action} (h : ∀ a ∈ l, Plains c a) : (Sounds c t → Sounds c (added l ++ t)) ∧
    (∀ slot, Closes c (added l ++ t) slot ↔ Closes c t slot) ∧
      ∀ slot n, 1 ≤ slot → (Busy (added l ++ t) slot n → Busy t slot n) ∧
        (RungSince (added l ++ t) (c.base + 2048) slot n → RungSince t (c.base + 2048) slot n) := by
  induction l generalizing t with
  | nil => exact ⟨id, fun _ => .rfl, fun _ _ _ => ⟨id, id⟩⟩
  | cons a l ih =>
    have ha := h a (.head _)
    have ih := ih (t := a.event.toList ++ t) fun b hb => h b (.tail _ hb)
    rw [added_cons, List.append_assoc]
    unfold Plains at ha
    cases he : a.event with
    | none => rw [he] at ih; exact ih
    | some e =>
      rw [he] at ih
      have ha := ha e he
      exact ⟨fun k => ih.1 (sounds_plain ha k), fun slot => (ih.2.1 slot).trans (closes_plain ha slot),
        fun slot n hs => ⟨fun b => busy_plain ha hs ((ih.2.2 slot n hs).1 b), fun b => since_plain ha hs ((ih.2.2 slot n hs).2 b)⟩⟩

theorem plains_ask {a : Action} (h : ∀ e, a.event = some e → (∀ x ws n, e ≠ .store x ws n) ∧ ∀ r v, e ≠ .write r v) : Plains c a := by
  intro e he
  obtain ⟨h1, h2⟩ := h e he
  cases e with
  | store a b d => exact absurd rfl (h1 a b d)
  | write a b => exact absurd rfl (h2 a b)
  | _ => trivial

theorem plains_read (r : Nat) : Plains c (.read r) := by rintro e ⟨⟩
theorem plains_load (a b n : Nat) : Plains c (.load a b n) := by rintro e ⟨⟩
theorem plains_clean (b : Span) : Plains c (.clean b) := by rintro e ⟨⟩
theorem plains_refresh (b : Span) : Plains c (.refresh b) := by rintro e ⟨⟩
theorem plains_write {r v : Nat} (h : r < 0x3_0004) : Plains c (.write r v) := by
  rintro e ⟨⟩ slot hs; unfold doorbell; omega
theorem plains_store {a n : Nat} {ws : List Nat} (h : a + 4 * ws.length ≤ c.base + 2048 ∨ c.base + 2064 ≤ a) :
    Plains c (.store a ws n) := by rintro e ⟨⟩; exact h

/-! ## The facts -/

/-- An endpoint of a lane may be at work. -/
def State.Works (s : State) (slot lane : Nat) : Prop :=
  (s.lanes (4 * slot + lane)).mode ≠ 0 ∧
    ¬ (s.work = 1 ∧ slot = s.slot ∧ (s.kind = 10 ∨ s.kind = 15 ∧ lane < s.cleared))

/-- The numbers of the endpoints. That of the control endpoint is 1. -/
def Doors (s : State) : Prop := ∀ k, k % 4 ≠ 3 → (s.lanes k).door < 32 ∧
  (k % 4 = 0 → (s.lanes k).mode ≠ 0 → (s.lanes k).mode ≠ 4 → (s.lanes k).door = 1)

/-- What ties the endpoints that may be at work to the driver's state. -/
structure Rested (c : Config) (s : State) (t : Trace) : Prop where
  /-- The promise. -/
  sounds : Sounds c t
  /-- After a reset no endpoint is at work until the controller runs. -/
  quiet : resetting ≤ s.phase → s.phase ≤ starting → ∀ slot e, 1 ≤ slot → ¬ Busy t slot e
  /-- Then only those of open lanes are, and none that was stopped on the way to give its slot back. -/
  busy : s.phase = running → ∀ slot e, 1 ≤ slot → Busy t slot e → ∃ lane, lane < 3 ∧ (s.lanes (4 * slot + lane)).door = e ∧ s.Works slot lane
  /-- A Disable Slot in the ring is one that is still open, or one after which the slot was not used again. -/
  closes : s.phase = starting ∨ s.phase = running → ∀ slot, 1 ≤ slot → Closes c t slot →
    s.work = 1 ∧ s.kind = 10 ∧ s.slot = slot ∨ ∀ lane, lane < 3 → (s.lanes (4 * slot + lane)).mode = 0
  /-- The numbers of the endpoints. -/
  doors : Doors s
  /-- While a command is open, its slot's bells are not rung. -/
  still : s.phase = running → s.work = 1 → 1 ≤ s.slot → ∀ e, ¬ RungSince t (c.base + 2048) s.slot e
  /-- An endpoint that is being stopped is one of an open lane, and the command names it. -/
  stops : s.phase = running → s.work = 1 → s.kind = 15 → s.cleared < 3 ∧ (s.lanes (4 * s.slot + s.cleared)).mode ≠ 0 ∧
    ∃ cycle, cycle ≤ 1 ∧ t.Wrote (c.base + 2060) (last 15 0 cycle + 2 ^ 16 * (s.lanes (4 * s.slot + s.cleared)).door + 2 ^ 24 * s.slot)

theorem Busy.small {slot n : Nat} (h : Busy t slot n) : n < 256 := by
  induction t with
  | nil => exact h.elim
  | cons e t ih =>
    rcases h with ⟨v, -, rfl⟩ | h
    · exact Nat.mod_lt _ (by decide)
    · exact ih h.1

theorem wrote_plains {l : List Action} (h : ∀ a ∈ l, Plains c a) {v : Nat} (w : t.Wrote (c.base + 2060) v) : (added l ++ t).Wrote (c.base + 2060) v := by
  induction l generalizing t with
  | nil => exact w
  | cons a l ih =>
    have ha := h a (.head _)
    rw [added_cons, List.append_assoc]
    refine ih (fun b hb => h b (.tail _ hb)) ?_
    unfold Plains at ha
    cases he : a.event with
    | none => exact w
    | some e =>
      have ha := ha e he
      cases e with
      | store x ws n => simp only [Plain] at ha; exact (wrote_other (by omega)).mpr w
      | _ => exact w

/-- Actions that change nothing here leave the facts as they are. -/
theorem Rested.plains (r : Rested c s t) {l : List Action} (h : ∀ a ∈ l, Plains c a) : Rested c s (added l ++ t) := by
  obtain ⟨h1, h2, h3⟩ := plains_rest (t := t) h
  exact { sounds := h1 r.sounds
          quiet := fun p q slot e hs b => r.quiet p q slot e hs ((h3 slot e hs).1 b)
          busy := fun p slot e hs b => r.busy p slot e hs ((h3 slot e hs).1 b)
          closes := fun p slot hs w => r.closes p slot hs ((h2 slot).mp w)
          doors := r.doors
          still := fun p w hs e b => r.still p w hs e ((h3 _ e hs).2 b)
          stops := fun p w k => by
            obtain ⟨a, b, cy, d, e⟩ := r.stops p w k
            exact ⟨a, b, cy, d, wrote_plains h e⟩ }

/-- Nor does what was heard. -/
theorem Rested.told (r : Rested c s t) {e : Event} (h : (∃ x v, e = .read x v) ∨ ∃ a ws n, e = .load a ws n) : Rested c s (e :: t) := by
  have p : Plain c e := by rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
  have w : ∀ v, t.Wrote (c.base + 2060) v → Trace.Wrote (e :: t) (c.base + 2060) v := by
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact fun _ h => h
  exact { sounds := sounds_plain p r.sounds
          quiet := fun q q' slot e hs b => r.quiet q q' slot e hs (busy_plain p hs b)
          busy := fun q slot e hs b => r.busy q slot e hs (busy_plain p hs b)
          closes := fun q slot hs w => r.closes q slot hs ((closes_plain p slot).mp w)
          doors := r.doors
          still := fun q w hs e b => r.still q w hs e (since_plain p hs b)
          stops := fun q h k => by
            obtain ⟨a, b, cy, d, e⟩ := r.stops q h k
            exact ⟨a, b, cy, d, w _ e⟩ }

theorem Rested.same (r : Rested c s t) (e : s'.phase = s.phase ∧ s'.work = s.work ∧ s'.kind = s.kind ∧ s'.slot = s.slot ∧
    s'.cleared = s.cleared ∧ s'.lanes = s.lanes) : Rested c s' t := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := r
  constructor
  · exact h1
  · rw [e1]; exact h2
  · unfold State.Works at h3 ⊢; rw [e1, e2, e3, e4, e5, e6]; exact h3
  · rw [e1, e2, e3, e4, e6]; exact h4
  · unfold Doors at h5 ⊢; rw [e6]; exact h5
  · rw [e1, e2, e4]; exact h6
  · rw [e1, e2, e3, e4, e5, e6]; exact h7

/-- A controller that is to stand still. -/
theorem Rested.ends (sounds : Sounds c t) (hp : s.phase = halting ∨ s.phase = off)
    (doors : Doors s) : Rested c s t where
  sounds := sounds
  quiet h h' := by rcases hp with e | e <;> rw [e] at h h' <;> first | exact absurd h (by decide) | exact absurd h' (by decide)
  busy h := by rcases hp with e | e <;> rw [e] at h <;> cases h
  closes h := by rcases hp with e | e <;> rw [e] at h <;> rcases h with h | h <;> cases h
  doors := doors
  still h := by rcases hp with e | e <;> rw [e] at h <;> cases h
  stops h := by rcases hp with e | e <;> rw [e] at h <;> cases h

/-- Other lanes or other work, while the controller runs. No lane is closed whose endpoint may be at work. -/
theorem Rested.turns (r : Rested c s t) (hp : s.phase = running) (hp' : s'.phase = running)
    (work : s'.work = 1 → s.work = 1 ∧ s'.kind = s.kind ∧ s'.slot = s.slot ∧ s'.cleared = s.cleared)
    (lanes : ∀ k, k % 4 ≠ 3 → (s.lanes k).mode ≠ 0 → (s'.lanes k).mode ≠ 0 ∧ (s'.lanes k).door = (s.lanes k).door)
    (closes : ∀ slot, 1 ≤ slot → Closes c t slot →
      s'.work = 1 ∧ s'.kind = 10 ∧ s'.slot = slot ∨ ∀ lane, lane < 3 → (s'.lanes (4 * slot + lane)).mode = 0)
    (doors : Doors s') : Rested c s' t where
  sounds := r.sounds
  quiet _ h := by rw [hp'] at h; exact absurd h (by decide)
  busy _ slot e hs b := by
    obtain ⟨lane, h1, h2, h3, h4⟩ := r.busy hp slot e hs b
    obtain ⟨h5, h6⟩ := lanes (4 * slot + lane) (by omega) h3
    refine ⟨lane, h1, h6.trans h2, h5, fun ⟨w, x, y⟩ => h4 ?_⟩
    obtain ⟨w1, w2, w3, w4⟩ := work w
    rw [w2, w4] at y
    exact ⟨w1, x.trans w3, y⟩
  closes _ := closes
  doors := doors
  still _ w := by
    obtain ⟨w1, w2, w3, w4⟩ := work w
    rw [w3]; exact r.still hp w1
  stops _ w k := by
    obtain ⟨w1, w2, w3, w4⟩ := work w
    obtain ⟨a, b, cy, d, e⟩ := r.stops hp w1 (w2 ▸ k)
    obtain ⟨h5, h6⟩ := lanes (4 * s.slot + s.cleared) (by omega) b
    rw [w3, w4]
    exact ⟨a, h5, cy, d, by rw [h6]; exact e⟩

/-- **One lane that was open goes on in another way,** and the work that has a limit may end with it. -/
theorem Rested.lane (r : Rested c s t) (hp : s.phase = running) {key : Nat} {l : Lane} (h0 : (s.lanes key).mode ≠ 0)
    (hl : l.mode ≠ 0 ∧ l.door = (s.lanes key).door) (h4 : (s.lanes key).mode = 4 → l.mode = 4)
    (hs : s'.phase = running ∧ s'.kind = s.kind ∧ s'.slot = s.slot ∧ s'.cleared = s.cleared)
    (hw : s'.work = s.work ∨ s.work ≠ 1 ∧ s'.work ≠ 1) (m : ∀ k, s'.lanes k = if k = key then l else s.lanes k) : Rested c s' t := by
  refine r.turns hp hs.1 (fun w => ⟨by omega, hs.2⟩) (fun k _ h => ?_) (fun slot h1 h2 => ?_) fun k hk => ?_
  · rw [m]; split
    · next e => rw [e]; exact hl
    · exact ⟨h, rfl⟩
  · rcases r.closes (.inr hp) slot h1 h2 with h | h
    · exact .inl ⟨by omega, hs.2.1.trans h.2.1, hs.2.2.1.trans h.2.2⟩
    · refine .inr fun lane h3 => ?_
      rw [m]; split
      · next e => exact absurd (e ▸ h lane h3) h0
      · exact h lane h3
  · rw [m]; split
    · next e =>
      have := r.doors key (e ▸ hk)
      rw [hl.2, e]
      exact ⟨this.1, fun a b d => this.2 a h0 fun x => d (h4 x)⟩
    · exact r.doors k hk

/-- Other work begins or ends that is no command. -/
theorem Rested.works (r : Rested c s t) (hp : s.phase = running) (hs : s'.phase = running ∧ s'.lanes = s.lanes) (hw : s.work ≠ 1 ∧ s'.work ≠ 1) :
    Rested c s' t := by
  refine r.turns hp hs.1 (fun w => absurd w hw.2) (fun k _ h => ?_) (fun slot h1 h2 => ?_) ?_
  · rw [hs.2]; exact ⟨h, rfl⟩
  · rw [hs.2]; exact .inr ((r.closes (.inr hp) slot h1 h2).resolve_left fun h => hw.1 h.1)
  · unfold Doors; rw [hs.2]; exact r.doors

theorem wrote_word {x v w : Nat} (h : t.Wrote x v) (h' : t.Word x w) : w = v := by
  induction t with
  | nil => exact h.elim
  | cons e t ih =>
    cases e with
    | store a ws n =>
      unfold Trace.Wrote at h
      unfold Trace.Word at h'
      split at h
      · next k => rw [ite_eq_left k, h] at h'; exact (Option.some.inj h').symm
      · next k => rw [ite_eq_right k] at h'; exact ih h h'
    | _ => exact ih h h'

/-- What the command ring holds while a command is open. -/
theorem Good.in_ring (g : Good c s t time loans) (z : c.Sizes) (hw : s.work = 1) {slot : Nat} (h : Closes c t slot) : s.kind = 10 ∧ s.slot = slot := by
  obtain ⟨last', h1, h2, h3⟩ := h
  obtain ⟨cy, a, b, d, e, ⟨hc, he⟩, hh⟩ := g.command.2.1 hw
  obtain ⟨-, k2, k3, -⟩ := g.command.1 (.inl hw)
  have := z.slots
  have w := hh 3 _ rfl
  rw [show c.base + 16 * 128 + 4 * 3 = c.base + 2060 by omega] at w
  have kl := kind_last (type := s.kind) (flags := 0) (cycle := cy) (slot := s.slot) (by omega) (by omega) (by omega) he
  rw [wrote_word w h1] at h2 h3
  exact ⟨kl.1.symm.trans h2, kl.2.symm.trans h3⟩

/-- **A command is over that was no Disable Slot.** Lanes that were closed may open with it. -/
theorem Rested.over (r : Rested c s t) (g : Good c s t time loans) (z : c.Sizes) (hp : s.phase = running) (hw : s.work = 1) (hk : s.kind ≠ 10)
    (hs : s'.phase = running ∧ s'.work ≠ 1) (lanes : ∀ k, k % 4 ≠ 3 → (s.lanes k).mode ≠ 0 → s'.lanes k = s.lanes k)
    (doors : Doors s') : Rested c s' t := by
  refine r.turns hp hs.1 (fun w => absurd w hs.2) (fun k h1 h2 => ?_) (fun slot _ h2 => absurd (g.in_ring z hw h2).1 hk) doors
  rw [lanes k h1 h2]; exact ⟨h2, rfl⟩

/-! ## A command is given -/

-- To look into these with a base that nobody knows takes Lean thousands of steps.
attribute [local irreducible] Trace.Word Trace.Wrote

theorem word_fourth {a x y z w n v : Nat} (h : Trace.Word (.store a [x, y, z, w] n :: t) (a + 4 * 3) v) : w = v := by
  have := (Trace.word_stored (k := 3) (by simp)).mp h
  simpa using this

/-- What the command cell holds right after it was written. -/
theorem closes_stored {x y z w n slot : Nat} (h : Closes c (.store (c.base + 2048) [x, y, z, w] n :: t) slot) :
    kind w = 10 ∧ bits w 24 8 = slot := by
  obtain ⟨v, h2, h3, h4⟩ := h
  obtain ⟨a, ha⟩ : ∃ a, a = c.base + 2048 := ⟨_, rfl⟩
  rw [← ha, show c.base + 2060 = a + 4 * 3 by omega] at h2
  rw [word_fourth h2]
  exact ⟨h3, h4⟩

theorem wrote_stored {a x y z w n b : Nat} (h : b = a + 4 * 3) : Trace.Wrote (.store a [x, y, z, w] n :: t) b w := by
  rw [h]; exact wrote_same (k := 3) rfl

theorem plains_contexts (hs : s.kind = 11 ∨ s.kind = 12 ∨ s.kind = 13 → 1 ≤ s.slot) : ∀ a ∈ contexts c s, Plains c a := by
  by_cases hk : s.kind = 11 ∨ s.kind = 12 ∨ s.kind = 13
  · have far : c.base + 4096 ≤ c.input s.slot := by have := hs hk; unfold Config.input; omega
    have st : ∀ {a n : Nat} {ws : List Nat}, c.input s.slot ≤ a → Plains c (.store a ws n) := fun h => plains_store (by omega)
    unfold contexts Config.endpoint
    simp only
    repeat' split
    all_goals
      repeat' (first | exact List.forall_mem_nil _ | exact st (by omega) | (refine List.forall_mem_append.mpr ⟨?_, ?_⟩) | (refine List.forall_mem_cons.mpr ⟨?_, ?_⟩) | split)
  · unfold contexts
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact nofun

/-- **A command is written.** If it is a Disable Slot, no endpoint of the slot is at work any more. -/
theorem rested_send (z : c.Sizes) (sounds : Sounds c t) (hp : s.phase = running) (hk : 9 ≤ s.kind ∧ s.kind ≤ 15) (hc : s.cycle ≤ 1)
    (ht : s.slot ≤ c.slots) (hs : s.kind ≠ 9 → 1 ≤ s.slot)
    (busy : ∀ slot e, 1 ≤ slot → Busy t slot e → ∃ lane, lane < 3 ∧ (s.lanes (4 * slot + lane)).door = e ∧
      (s.lanes (4 * slot + lane)).mode ≠ 0 ∧ ¬ (slot = s.slot ∧ (s.kind = 10 ∨ s.kind = 15 ∧ lane < s.cleared)))
    (doors : Doors s)
    (stops : s.kind = 15 → s.cleared < 3 ∧ (s.lanes (4 * s.slot + s.cleared)).mode ≠ 0) :
    Rested c (send c s).1 (added (send c s).2 ++ t) := by
  have hz := z.slots
  obtain ⟨p1, -, p3⟩ := plains_rest (c := c) (t := t) (plains_contexts (c := c) (s := s) fun h => hs (by omega))
  obtain ⟨p, hsend⟩ : ∃ p, added (send c s).2 ++ t = .write (doorbell 0) 0 ::
      .store (c.base + 2048) [low p, high p, 0, last s.kind 0 s.cycle + 2 ^ 16 * s.target + 2 ^ 24 * s.slot] 3 ::
        .store (c.base + 2064) (link (c.base + 2048) s.cycle) 3 :: (added (contexts c s) ++ t) :=
    ⟨if s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15 then 0 else c.input s.slot, by
      unfold send command; simp only [added_append, List.append_assoc]; rfl⟩
  have kl := kind_last (type := s.kind) (flags := 0) (cycle := s.cycle) (slot := s.slot) (by omega) (by omega) (by omega) (target_small s)
  generalize hx : last s.kind 0 s.cycle + 2 ^ 16 * s.target + 2 ^ 24 * s.slot = x at hsend kl
  rw [hsend]
  generalize added (contexts c s) ++ t = u at p1 p3
  have link_plain : Plain c (.store (c.base + 2064) (link (c.base + 2048) s.cycle) 3) := .inr (Nat.le_refl _)
  have bell_plain : Plain c (.write (doorbell 0) 0) := fun slot h => by unfold doorbell; omega
  have k1 := sounds_plain link_plain (p1 sounds)
  -- What is at work is what was.
  have was : ∀ slot e, 1 ≤ slot → Busy (.store (c.base + 2048) [low p, high p, 0, x] 3 :: .store (c.base + 2064) (link (c.base + 2048) s.cycle) 3 :: u) slot e →
      Busy t slot e := fun slot e h b => by
    rcases b with ⟨_, b, -⟩ | b
    · cases b
    · exact (p3 slot e h).1 (busy_plain link_plain h b.1)
  have now : Sound c (.store (c.base + 2048) [low p, high p, 0, x] 3 :: .store (c.base + 2064) (link (c.base + 2048) s.cycle) 3 :: u) := by
    intro slot e h1 h2 b
    obtain ⟨h3, h4⟩ := closes_stored h2
    obtain ⟨lane, -, -, -, b4⟩ := busy slot e h1 (was slot e h1 b)
    exact b4 ⟨h4.symm.trans kl.2, .inl (kl.1.symm.trans h3)⟩
  exact { sounds := sounds_plain bell_plain ⟨now, k1⟩
          quiet := fun _ h => (by have h : s.phase ≤ starting := h; rw [hp] at h; exact absurd h (by decide))
          busy := fun _ slot e h1 b => by
            obtain ⟨lane, b1, b2, b3, b4⟩ := busy slot e h1 (was slot e h1 (busy_plain bell_plain h1 b))
            exact ⟨lane, b1, b2, b3, fun ⟨_, h⟩ => b4 h⟩
          closes := fun _ slot h1 w => by
            obtain ⟨h3, h4⟩ := closes_stored ((closes_plain bell_plain slot).mp w)
            exact .inl ⟨rfl, kl.1.symm.trans h3, kl.2.symm.trans h4⟩
          doors := doors
          still := fun _ _ h1 e b => by
            have h1 : 1 ≤ s.slot := h1
            obtain ⟨later, v, before, b1, -, b3⟩ := since_plain bell_plain h1 b
            cases later with
            | nil => exact absurd (List.cons.inj b1).1 (by simp)
            | cons y later => exact b3 y (.head _) _ _ (List.cons.inj b1).1.symm
          stops := fun _ _ h15 => by
            have h15 : s.kind = 15 := h15
            obtain ⟨a1, a2⟩ := stops h15
            refine ⟨a1, a2, s.cycle, hc, ?_⟩
            have : s.target = (s.lanes (4 * s.slot + s.cleared)).door := by
              unfold State.target; rw [ite_eq_left h15, Nat.mod_eq_of_lt (show s.cleared < 4 by omega)]; exact Nat.mod_eq_of_lt (doors _ (by omega)).1
            show Trace.Wrote _ _ (last 15 0 s.cycle + 2 ^ 16 * (s.lanes (4 * s.slot + s.cleared)).door + 2 ^ 24 * s.slot)
            rw [← this, ← h15, hx, wrote_write]
            refine wrote_stored ?_
            omega }

/-- **The next step on the way to give a slot back.** All lanes before `cleared` were stopped. -/
theorem rested_closing (z : c.Sizes) (sounds : Sounds c t) (hp : s.phase = running) (hc : s.cycle ≤ 1) (ht : 1 ≤ s.slot ∧ s.slot ≤ c.slots)
    (busy : ∀ slot e, 1 ≤ slot → Busy t slot e → ∃ lane, lane < 3 ∧ (s.lanes (4 * slot + lane)).door = e ∧
      (s.lanes (4 * slot + lane)).mode ≠ 0 ∧ ¬ (slot = s.slot ∧ lane < s.cleared))
    (doors : Doors s) :
    Rested c (closing c s).1 (added (closing c s).2 ++ t) := by
  -- What `unstopped` finds.
  have next : (s.unstopped = 3 ∨ s.unstopped < 3 ∧ (s.lanes (4 * s.slot + s.unstopped)).mode ≠ 0) ∧
      ∀ lane, lane < 3 → s.cleared ≤ lane → (s.lanes (4 * s.slot + lane)).mode ≠ 0 → s.unstopped ≤ lane := by
    unfold State.unstopped
    simp only
    by_cases h0 : s.cleared ≤ 0 ∧ (s.lanes (4 * s.slot + 0)).mode ≠ 0
    · rw [ite_eq_left h0]; exact ⟨.inr ⟨by decide, h0.2⟩, fun _ _ _ _ => Nat.zero_le _⟩
    rw [ite_eq_right h0]
    by_cases h1 : s.cleared ≤ 1 ∧ (s.lanes (4 * s.slot + 1)).mode ≠ 0
    · rw [ite_eq_left h1]; exact ⟨.inr ⟨by decide, h1.2⟩, fun l a b d => by
        rcases (by omega : l = 0 ∨ 1 ≤ l) with rfl | h
        · exact absurd ⟨b, d⟩ h0
        · exact h⟩
    rw [ite_eq_right h1]
    by_cases h2 : s.cleared ≤ 2 ∧ (s.lanes (4 * s.slot + 2)).mode ≠ 0
    · rw [ite_eq_left h2]; exact ⟨.inr ⟨by decide, h2.2⟩, fun l a b d => by
        rcases (by omega : l = 0 ∨ l = 1 ∨ 2 ≤ l) with rfl | rfl | h
        · exact absurd ⟨b, d⟩ h0
        · exact absurd ⟨b, d⟩ h1
        · exact h⟩
    rw [ite_eq_right h2]
    exact ⟨.inl rfl, fun l a b d => by
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
      · exact absurd ⟨b, d⟩ h0
      · exact absurd ⟨b, d⟩ h1
      · exact absurd ⟨b, d⟩ h2⟩
  obtain ⟨n1, n2⟩ := next
  unfold closing
  refine rested_send (s := { s with cleared := s.unstopped, kind := if s.unstopped = 3 then 10 else 15 }) z sounds hp
    (by simp only; split <;> omega) hc ht.2 (fun _ => ht.1) (fun slot e h1 b => ?_) doors fun h => ?_
  · obtain ⟨lane, b1, b2, b3, b4⟩ := busy slot e h1 b
    refine ⟨lane, b1, b2, b3, fun ⟨h2, h3⟩ => ?_⟩
    have h2 : slot = s.slot := h2
    subst h2
    have := n2 lane b1 (Nat.le_of_not_lt fun x => b4 ⟨rfl, x⟩) b3
    simp only at h3
    split at h3 <;> omega
  · simp only at h ⊢
    split at h
    · omega
    · next ne => exact n1.resolve_left ne

/-! ## Before the controller runs -/

theorem quiet_next {e : Event} (h : Plain c e) (q : ∀ slot e, 1 ≤ slot → ¬ Busy t slot e) : ∀ slot n, 1 ≤ slot → ¬ Busy (e :: t) slot n :=
  fun slot n hs b => q slot n hs (busy_plain h hs b)

theorem sound_quiet (q : ∀ slot e, 1 ≤ slot → ¬ Busy t slot e) : Sound c t := fun slot e hs _ => q slot e hs

/-- **A controller that was reset** has no endpoint at work. -/
theorem Rested.sleeps (sounds : Sounds c t) (hp : resetting ≤ s.phase ∧ s.phase ≤ filling) (q : ∀ slot e, 1 ≤ slot → ¬ Busy t slot e) (doors : Doors s) :
    Rested c s t where
  sounds := sounds
  quiet _ _ := q
  busy h := by rw [h] at hp; exact absurd hp.2 (by decide)
  closes h := by rcases h with h | h <;> rw [h] at hp <;> exact absurd hp.2 (by decide)
  doors := doors
  still h := by rw [h] at hp; exact absurd hp.2 (by decide)
  stops h := by rw [h] at hp; exact absurd hp.2 (by decide)

theorem quiet_store (q : ∀ slot e, 1 ≤ slot → ¬ Busy t slot e) {a n : Nat} {ws : List Nat} : ∀ slot e, 1 ≤ slot → ¬ Busy (.store a ws n :: t) slot e := by
  rintro slot e hs (⟨_, b, -⟩ | b)
  · cases b
  · exact q slot e hs b.1

/-- After a step. -/
def Rests (c : Config) (t : Trace) (a : Answer) : Prop := Rested c a.1 (added a.2.1 ++ t)

theorem doors_set {key : Nat} {l : Lane} (d : Doors s) (h : l = .fresh ∨ l.door = (s.lanes key).door ∧ ((s.lanes key).mode ≠ 0 ∧ (s.lanes key).mode ≠ 4 ∨ l.mode = 4)) :
    Doors (s.set key l) := fun k hk => by
  rw [set_lane]; split
  · next e =>
    rcases h with rfl | ⟨h1, h2⟩
    · exact ⟨by decide, fun _ x => absurd rfl x⟩
    · have := d key (e ▸ hk)
      rw [h1, e]; exact ⟨this.1, fun x _ y => this.2 x (h2.resolve_right y).1 (h2.resolve_right y).2⟩
  · exact d k hk

/-- A control transfer that is open has an open lane. -/
def Limited (s : State) : Prop := s.work = 5 ∨ s.work = 6 → (s.lanes (4 * s.slot)).mode ≠ 0 ∧ (s.lanes (4 * s.slot)).mode ≠ 4

theorem Good.limited (g : Good c s t time loans) : Limited s := fun h => by
  rcases h with h | h
  · have := (g.control.1 h).2.1; omega
  · have := (g.settling.1 h).2; omega

theorem doors_giveUp (d : Doors s) (g : Limited s) : Doors (giveUp s).1 := by
  unfold giveUp
  simp only
  repeat' split
  · exact d
  · next h => exact doors_set (s := { s with work := 0 }) d (.inr ⟨rfl, .inl (g (.inl h))⟩)
  · next h => exact doors_set (s := { s with work := 0 }) d (.inr ⟨rfl, .inl (g (.inr h))⟩)
  · exact d

theorem plains_reads {l : List Action} (h : ∀ a ∈ l, (∃ r, a = .read r) ∨ ∃ r v, a = .write r v ∧ r < 0x3_0004) : ∀ a ∈ l, Plains c a := fun a ha => by
  rcases h a ha with ⟨_, rfl⟩ | ⟨_, _, rfl, h⟩
  · exact plains_read _
  · exact plains_write h

/-- **The controller has failed.** -/
theorem rests_fail (r : Rested c s t) (g : Limited s) : Rests c t (fail s) := by
  have d := doors_giveUp r.doors g
  refine .ends ((plains_rest (l := [.write usbCommand 0, .read usbStatus]) ?_).1 r.sounds) (.inl rfl) d
  simp only [List.forall_mem_cons]; exact ⟨plains_write (by decide), plains_read _, nofun⟩

theorem rests_ite {P : Prop} [Decidable P] {a b : Answer} (h : P → Rests c t a) (h' : ¬ P → Rests c t b) : Rests c t (if P then a else b) := by
  split
  · next p => exact h p
  · next p => exact h' p

theorem rests_quiet (r : Rested c s t) : Rests c t (quiet s) := r

theorem rests_again (r : Rested c s t) : Rests c t (again s) := by
  unfold again
  generalize later s.now 1000 = x
  exact r.same (s' := { s with rest := x }) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## What the controller says -/

/-- The driver looks for a Disable Slot in vain where the memory was just filled. -/
theorem blank_closes (z : c.Sizes) (k : Kempt c s t) (hp : s.phase = filling) (hk : ¬ s.step < c.fills) (slot : Nat) : ¬ Closes c t slot := by
  have hz := z.slots
  rintro ⟨v, h1, h2, -⟩
  obtain ⟨a, ha⟩ := word_exists t (c.base + 16 * 128)
  obtain ⟨b, hb⟩ := word_exists t (c.base + 16 * 128 + 4)
  obtain ⟨d, hd⟩ := word_exists t (c.base + 16 * 128 + 8)
  have := k.blank hp 128 (by unfold Config.fills at hk; omega) a b d v ha hb hd (by rwa [show c.base + 16 * 128 + 12 = c.base + 2060 by omega])
  obtain ⟨a', b', d', e'⟩ := initial_dark (c := c) (i := 128) (.inl rfl)
  rw [e'] at this
  simp only [List.cons.injEq, and_true] at this
  rw [this.2.2.2] at h2
  exact absurd h2 (by decide)

/-- The status register was read. -/
theorem Rested.status (z : c.Sizes) (r : Rested c s t) (g : Good c s t' time loans) (k : Kempt c s t) (v : Nat) : Rests c t (status c s v) := by
  have hz := z.slots
  unfold Xhci.status
  have fresh : Doors (s.set s.step .fresh) := doors_set r.doors (.inl rfl)
  split
  · next hp =>
    split
    · simp only
      split
      · exact .ends r.sounds (.inl hp) fresh
      · have gone : ∀ slot e, 1 ≤ slot → ¬ Busy (.write usbCommand 2 :: t) slot e := fun slot e hs b => by
          rcases b with ⟨_, b, -⟩ | b
          · have := (Event.write.inj b).1; unfold usbCommand doorbell at this; omega
          · exact absurd b.2.1 (by decide)
        exact .sleeps ⟨sound_quiet gone, r.sounds⟩ ⟨by simp only; decide, by simp only; decide⟩ gone fresh
    · exact rests_again r
  split
  · next hp =>
    split
    · exact rests_again r
    · exact .sleeps r.sounds ⟨by simp only [ask]; decide, by simp only [ask]; decide⟩ (r.quiet (by rw [hp]; decide) (by rw [hp]; decide)) r.doors
  split
  · next hp =>
    have q := r.quiet (by rw [hp]; decide) (by rw [hp]; decide)
    split
    · refine .sleeps ?_ ⟨by simp only [hp]; decide, by simp only [hp]; decide⟩ ?_ r.doors
      · unfold store4
        have q1 := quiet_store q (a := c.base + 64 * s.step) (ws := initial c (4 * s.step + 0)) (n := 3)
        have q2 := quiet_store q1 (a := c.base + 64 * s.step + 16) (ws := initial c (4 * s.step + 1)) (n := 3)
        have q3 := quiet_store q2 (a := c.base + 64 * s.step + 32) (ws := initial c (4 * s.step + 2)) (n := 3)
        have q4 := quiet_store q3 (a := c.base + 64 * s.step + 48) (ws := initial c (4 * s.step + 3)) (n := 3)
        exact ⟨sound_quiet q4, sound_quiet q3, sound_quiet q2, sound_quiet q1, r.sounds⟩
      · exact quiet_store (quiet_store (quiet_store (quiet_store q)))
    · next hk =>
      -- The registers are written, and none of them is a doorbell of a slot.
      have p : ∀ a ∈ (begin c s).2.1, Plains c a := by
        refine plains_reads ?_
        unfold begin
        simp only [List.forall_mem_cons]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl ⟨_, rfl⟩, nofun⟩ <;> exact .inr ⟨_, _, rfl, by decide⟩
      have none_ := blank_closes z k hp hk
      have fresh := k.fresh.2 (by rw [hp]; decide) (by rw [hp]; decide)
      have hw : s.work = 0 := g.idle (by rw [hp]; decide)
      refine Rested.plains (s := (begin c s).1) ?_ p
      exact { sounds := r.sounds, quiet := fun _ _ => q, busy := nofun, closes := fun _ slot _ h => absurd h (none_ slot), doors := r.doors
              still := nofun, stops := nofun }
  split
  · exact rests_again r
  split
  · next hp =>
    split
    · exact rests_fail r g.limited
    · refine Rested.plains (s := { s with phase := running, batch := events, rest := never }) ?_ ?_
      · rcases hp with hp | hp
        · have q := r.quiet (by rw [hp]; decide) (by rw [hp]; decide)
          have hw : s.work = 0 := g.idle (by rw [hp]; decide)
          exact { sounds := r.sounds, quiet := fun _ _ => q, busy := fun _ slot e h b => absurd b (q slot e h), closes := fun _ => r.closes (.inl hp)
                  doors := r.doors, still := fun _ h => absurd (hw.symm.trans h) (by decide), stops := fun _ h => absurd (hw.symm.trans h) (by decide) }
        · exact r.same ⟨hp.symm, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [List.forall_mem_cons]; exact ⟨plains_write (by decide), plains_write (by decide), plains_load _ _ _, nofun⟩
  · exact rests_quiet r

theorem onward_plains (s : State) (before : List Action) (h : ∀ a ∈ before, Plains c a) :
    ∃ l, onward c s before = (s, l, []) ∧ ∀ a ∈ l, Plains c a := by
  unfold onward
  split
  · exact ⟨_, rfl, h⟩
  · exact ⟨_, rfl, List.forall_mem_append.mpr ⟨h, by simp only [List.forall_mem_cons]; exact ⟨plains_read _, nofun⟩⟩⟩

/-- **A register was read.** -/
theorem Rested.hears (z : c.Sizes) (r : Rested c s t) (g : Good c s t' time loans) (k : Kempt c s t) (ports : ∀ p ∈ c.ports, 1 ≤ p ∧ p ≤ 255)
    (register v : Nat) : Rests c t (heard c s register v) := by
  have hz := z.slots
  unfold heard
  split
  · split
    · next h1 =>
      obtain ⟨-, -, c3, c4, -, -, -⟩ := g.command.1 (.inr h1.2)
      have h11 : s.kind = 11 := by
        obtain ⟨_, _, f⟩ := k.live (.inr h1.1); exact f.clears h1.2
      split
      · exact rests_fail r g.limited
      split
      · refine Rested.plains (s := { s with cleared := s.cleared + 1 }) (r.works h1.1 ⟨h1.1, rfl⟩ ⟨by omega, by simp only; omega⟩) ?_
        have far : c.base + 4096 ≤ c.device s.slot := by unfold Config.device; omega
        unfold store4
        simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
        refine ⟨?_, ?_, ?_, ?_, plains_read _, nofun⟩ <;> exact plains_store (by omega)
      · exact rested_send z r.sounds h1.1 (by omega) g.cycles.1 c3 (fun _ => c4 (by omega)) (fun slot e h b => by
          obtain ⟨lane, b1, b2, b3, -⟩ := r.busy h1.1 slot e h b
          exact ⟨lane, b1, b2, b3, fun x => by omega⟩) r.doors (by omega)
    · exact r.status z g k v
  split
  · split
    · next hp =>
      split
      · exact rests_again r
      · exact .sleeps r.sounds ⟨by simp only [ask]; decide, by simp only [ask]; decide⟩ (r.quiet (by rw [hp]; decide) (by rw [hp]; decide)) r.doors
    · exact rests_quiet r
  split
  · next h1 =>
    have port : c.ports.getD (s.look - 1) 1 ≤ 255 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : c.ports[s.look - 1]? with
      | none => exact (by decide : 1 ≤ 255)
      | some p => exact (ports p (List.mem_of_getElem? h)).2
    have seen : ∀ a ∈ ([.write (portStatus (c.ports.getD (s.look - 1) 1)) (512 + 131072 * bits v 17 7)] : List Action), Plains c a := by
      simp only [List.forall_mem_cons]; exact ⟨plains_write (by unfold portStatus; omega), nofun⟩
    unfold looked
    simp only
    split
    · next h2 =>
      obtain ⟨l, hl, hl'⟩ := onward_plains (c := c) ({ s with work := 0, look := s.look - 1, port := s.look - 1 + 1, status := v % 2 ^ 32 }) _ seen
      simp only [hl]
      refine Rested.plains ?_ hl'
      exact r.works h1.1 ⟨h1.1, rfl⟩ ⟨by omega, show (0 : Nat) ≠ 1 by decide⟩
    · obtain ⟨l, hl, hl'⟩ := onward_plains (c := c) ({ s with look := s.look - 1, port := s.look - 1 + 1, status := v % 2 ^ 32 }) _ seen
      simp only [hl]
      refine Rested.plains ?_ hl'
      exact r.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact rests_quiet r

/-! ## Events -/

theorem rests_transferred (r : Rested c s t) (g : Good c s t' time loans) (hp : s.phase = running) {slot lane : Nat} (h : lane < 3) (entry code left : Nat) :
    Rests c t (transferred c s slot lane entry code left) := by
  have key : ∀ {m : Nat} {w : Nat} {acts : List Action} {news : List (News Work)}, (s.lanes (4 * slot + lane)).mode = 2 ∨ (s.lanes (4 * slot + lane)).mode = 3 →
      m ≠ 0 → (w = s.work ∨ s.work ≠ 1 ∧ w ≠ 1) → (∀ a ∈ acts, Plains c a) →
      Rests c t (({ s with work := w }.set (4 * slot + lane) { s.lanes (4 * slot + lane) with mode := m }), acts, news) := fun {m w acts news} hm h0 hw ha => by
    refine Rested.plains ?_ ha
    exact r.lane (l := { s.lanes (4 * slot + lane) with mode := m }) hp (by omega) ⟨h0, rfl⟩ (by omega) ⟨hp, rfl, rfl, rfl⟩ hw fun _ => rfl
  have share : ∀ a ∈ ([.refresh ⟨(c.place slot lane (s.lanes (4 * slot + lane)).length).start, (s.lanes (4 * slot + lane)).length⟩] : List Action), Plains c a := by simp only [List.forall_mem_cons]; exact ⟨plains_refresh _, nofun⟩
  -- Lane 0 has a request only while that is the work with a limit.
  have free : (s.lanes (4 * slot + lane)).mode = 2 ∨ (s.lanes (4 * slot + lane)).mode = 3 →
      (if lane = 0 then 0 else s.work) = s.work ∨ s.work ≠ 1 ∧ (if lane = 0 then 0 else s.work) ≠ 1 := fun hm => by
    by_cases h0 : lane = 0
    · subst h0
      refine .inr ⟨?_, by simp⟩
      rcases hm with hm | hm
      · have := (g.control.2 slot hm).1; omega
      · have := (g.settling.2 _ hm).1; omega
    · exact .inl (ite_eq_right h0)
  have one : ∀ (P : Prop) [Decidable P], (if P then 1 else 4) ≠ 0 := fun P _ => by split <;> decide
  unfold transferred
  simp only
  refine rests_ite (fun m2 => rests_ite (fun _ => rests_ite (fun h1 => ?_) fun _ => ?_) fun _ => rests_ite (fun _ => ?_) fun _ => ?_)
    fun _ => rests_ite (fun m3 => ?_) fun _ => rests_quiet r
  · refine key (.inl m2) (by decide) (.inr ⟨?_, by decide⟩) share
    obtain ⟨-, rfl⟩ := h1
    have := (g.control.2 slot m2).1; omega
  · exact key (.inl m2) (one _) (free (.inl m2)) share
  · exact key (.inl m2) (one _) (free (.inl m2)) (List.forall_mem_nil _)
  · exact key (.inl m2) (by decide) (free (.inl m2)) (List.forall_mem_nil _)
  · exact key (.inr m3.1) (one _) (free (.inr m3.1)) (List.forall_mem_nil _)

theorem doors_opens {key door : Nat} (d : Doors s) (h : door < 32) (h' : key % 4 = 0 → door = 1) : Doors (s.opens key door) := by
  unfold State.opens
  split
  · exact d
  · intro k hk
    rw [set_lane]; split
    · next e => exact ⟨h, fun x _ _ => h' (e ▸ x)⟩
    · exact d k hk

theorem doors_work (d : Doors s) (w : Nat) : Doors { s with work := w } := d

/-- **A command is over.** `t` is what came before the event that says so. -/
theorem rests_completed (z : c.Sizes) (r : Rested c s t) (g : Good c s t time loans) (hp : s.phase = running) (hw : s.work = 1) {at_ a b d e : Nat}
    (new : New t at_ [a, b, d, e]) (he : wide a b = c.base + 2048) (h1 : kind e = 33) (slot : Nat) :
    Rests c (.load at_ [a, b, d, e] 3 :: t) (completed c s (bits d 24 8) slot) := by
  have hz := z.slots
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := g.command.1 (.inl hw)
  have r' : Rested c s (.load at_ [a, b, d, e] 3 :: t) := r.told (.inr ⟨_, _, _, rfl⟩)
  have over : ∀ {s1 : State}, s.kind ≠ 10 → s1.phase = running → s1.work ≠ 1 → (∀ k, k % 4 ≠ 3 → (s.lanes k).mode ≠ 0 → s1.lanes k = s.lanes k) → Doors s1 →
      Rested c s1 (.load at_ [a, b, d, e] 3 :: t) := fun h10 p w l d' => by
    refine r'.turns hp p (fun x => absurd x w) (fun k h1 h2 => ?_) (fun slot _ h2 => ?_) d'
    · rw [l k h1 h2]; exact ⟨h2, rfl⟩
    · exact absurd (g.in_ring z hw ((closes_plain (c := c) (e := .load at_ [a, b, d, e] 3) trivial slot).mp h2)).1 h10
  unfold completed
  simp only
  by_cases h9 : s.kind = 9
  · rw [ite_eq_left h9]
    split
    · exact over (by omega) hp (by simp) (fun _ _ _ => rfl) r.doors
    split
    · refine over (by omega) hp (by simp [State.set]) (fun k h3 _ => ?_) fun k h3 => ?_
      · rw [set_lane, ite_eq_right (by omega)]
      · rw [set_lane, ite_eq_right (by omega)]; exact r.doors k h3
    · exact rests_fail r' g.limited
  rw [ite_eq_right h9]
  by_cases h10 : s.kind = 10
  · rw [ite_eq_left h10]
    split
    · exact rests_fail r' g.limited
    have m := shut_lanes { s with work := 0 } (4 * s.slot)
    simp only at m
    refine Rested.mk r'.sounds (fun _ h => ?_) (fun _ n x hn b' => ?_) (fun _ n hn w => .inr fun lane hl => ?_) (fun k hk => ?_) (fun _ h => ?_) fun _ h => ?_
    · exact absurd (Nat.le_trans (Nat.le_of_eq hp.symm) h) (by decide)
    · obtain ⟨lane, b1, b2, b3, b4⟩ := r'.busy hp n x hn b'
      have ne : n ≠ s.slot := fun x => b4 ⟨hw, x, .inl h10⟩
      have e' : 4 * n + lane < 4 * s.slot ∨ 4 * s.slot + 3 < 4 * n + lane := by omega
      refine ⟨lane, b1, ?_, ?_, fun x => ?_⟩
      · rw [m, ite_eq_right (by omega)]; exact b2
      · rw [m, ite_eq_right (by omega)]; exact b3
      · exact absurd (show (0 : Nat) = 1 from x.1) (by decide)
    · have := (g.in_ring z hw ((closes_plain (c := c) (e := .load at_ [a, b, d, e] 3) trivial n).mp w)).2
      rw [m, ite_eq_left (by omega)]
    · rw [m]; split
      · exact ⟨(r.doors k hk).1, fun _ x => absurd rfl x⟩
      · exact r.doors k hk
    · exact absurd (show (0 : Nat) = 1 from h) (by decide)
    · exact absurd (show (0 : Nat) = 1 from h) (by decide)
  rw [ite_eq_right h10]
  by_cases h15 : s.kind = 15
  · rw [ite_eq_left h15]
    split
    · next hc =>
      have s1 := k4 (by omega)
      obtain ⟨t1, t2, cy, t3, t4⟩ := r.stops hp hw h15
      have small := (r.doors (4 * s.slot + s.cleared) (by omega)).1
      -- The event says that this endpoint does not work any more.
      have halts : Halts (.load at_ [a, b, d, e] 3) t s.slot (s.lanes (4 * s.slot + s.cleared)).door := by
        have at' : about [a, b, d, e] = c.base + 2048 := he
        have x := kind_last (type := 15) (flags := 0) (cycle := cy) (slot := s.slot) (by omega) (by omega) (by omega) small
        refine ⟨[a, b, d, e], _, ⟨at_, rfl, new⟩, h1, by simpa [code] using hc, ?_, x.1, x.2, ?_, ?_⟩
        · rw [at', Nat.add_assoc]; exact t4
        · unfold bits last; omega
        · rw [at']; exact r.still hp hw s1 _
      refine rested_closing (s := { s with cleared := s.cleared + 1 }) z r'.sounds hp g.cycles.1 ⟨s1, k3⟩ (fun n x hn b' => ?_) r.doors
      obtain ⟨lane, b1, b2, b3, b4⟩ := r'.busy hp n x hn b'
      refine ⟨lane, b1, b2, b3, fun ⟨h3, h4⟩ => ?_⟩
      have h3 : n = s.slot := h3
      have h4 : lane < s.cleared + 1 := h4
      subst h3
      have e' : lane = s.cleared := by
        have : ¬ lane < s.cleared := fun x => b4 ⟨hw, rfl, .inr ⟨h15, x⟩⟩
        omega
      subst e'
      rcases b' with ⟨_, b', -⟩ | b'
      · cases b'
      · exact b'.2.2 (b2 ▸ halts)
    · exact rests_fail r' g.limited
  rw [ite_eq_right h15]
  have shut := k6
  by_cases ok : bits d 24 8 = 1
  rotate_left
  · rw [ite_eq_left ok]
    by_cases h11 : s.kind = 11
    · rw [ite_eq_left h11]
      refine over h10 hp (by simp [State.set]) (fun k _ h => ?_) ?_
      · rw [set_lane]; split
        · next x => exact absurd (x ▸ k6 h11) h
        · rfl
      exact doors_set (s := { s with work := 0 }) r.doors (.inr ⟨rfl, .inr rfl⟩)
    · rw [ite_eq_right h11]
      exact over h10 hp (by simp) (fun _ _ _ => rfl) r.doors
  rw [ite_eq_right (by omega)]
  by_cases h11 : s.kind = 11
  · rw [ite_eq_left h11]
    have ol := opens_lanes { s with work := 0 } (4 * s.slot) 1
    have w : (State.opens { s with work := 0 } (4 * s.slot) 1).work = 0 := (opens_rest ..).1
    refine over h10 (settled_opens.trans hp) (by simp only [w]; decide) (fun k _ h => ?_) (doors_opens r.doors (by decide) fun _ => rfl)
    rcases ol k with x | ⟨rfl, -⟩
    · exact x
    · exact absurd (k6 h11) h
  rw [ite_eq_right h11]
  by_cases h12 : s.kind = 12
  · rw [ite_eq_left h12]
    obtain ⟨q1, q2⟩ := k5 h12
    have ol := opens_lanes { s with work := 0 } (4 * s.slot + 1) s.shape.first.number
    have pl := opens_lanes (State.opens { s with work := 0 } (4 * s.slot + 1) s.shape.first.number) (4 * s.slot + 2) s.shape.second.number
    have w : (State.opens (State.opens { s with work := 0 } (4 * s.slot + 1) s.shape.first.number) (4 * s.slot + 2) s.shape.second.number).work = 0 :=
      (opens_rest ..).1.trans (opens_rest ..).1
    refine over h10 (settled_opens.trans (settled_opens.trans hp)) (by simp only [w]; decide) (fun k _ h => ?_)
      (doors_opens (doors_opens r.doors q1.1.2 (by omega)) (q2.elim (fun q => by omega) fun q => q.1.2) (by omega))
    rcases pl k with y | ⟨rfl, -⟩
    · rcases ol k with x | ⟨rfl, -⟩
      · exact y.trans x
      · exact absurd (k7 h12).1 h
    · exact absurd (k7 h12).2 h
  · rw [ite_eq_right h12]
    exact over h10 hp (by simp) (fun _ _ _ => rfl) r.doors

/-- **The command ring stands still,** and the driver takes the command out of it. -/
theorem rests_stopped (r : Rested c s t) (g : Good c s t' time loans) (hp : s.phase = running) (hw : s.work = 3) :
    Rests c t ({ s with work := 0, cycle := 1 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := 4 },
      [.store (c.base + 2048) [0, 0, 0, 0] 3, .write commandLow (low (c.base + 2048) + 1), .write commandHigh (high (c.base + 2048))], []) := by
  obtain ⟨-, s1, -, m0⟩ := g.command.2.2 hw
  have none_ : ∀ slot, ¬ Closes c (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) slot := fun slot h => absurd (closes_stored h).1 (by decide)
  have was : ∀ slot e, 1 ≤ slot → Busy (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) slot e → Busy t slot e := fun slot e _ b => by
    rcases b with ⟨_, b, -⟩ | b
    · cases b
    · exact b.1
  refine Rested.plains (t := .store (c.base + 2048) [0, 0, 0, 0] 3 :: t) (l := [.write commandLow (low (c.base + 2048) + 1), .write commandHigh (high (c.base + 2048))]) ?_ ?_
  · exact { sounds := ⟨fun slot e _ w => absurd w (none_ slot), r.sounds⟩
            quiet := fun _ h => absurd (Nat.le_trans (Nat.le_of_eq hp.symm) h) (by decide)
            busy := fun _ slot e hs b => by
              obtain ⟨lane, b1, b2, b3, -⟩ := r.busy hp slot e hs (was slot e hs b)
              have : 4 * slot + lane ≠ 4 * s.slot := fun x => b3 (x ▸ m0)
              refine ⟨lane, b1, ?_, ?_, fun x => absurd (show (0 : Nat) = 1 from x.1) (by decide)⟩
              · rw [set_lane, ite_eq_right this]; exact b2
              · rw [set_lane, ite_eq_right this]; exact b3
            closes := fun _ slot _ w => absurd w (none_ slot)
            doors := doors_set (s := { s with work := 0, cycle := 1 }) r.doors (.inr ⟨rfl, .inr rfl⟩)
            still := fun _ h => absurd (show (0 : Nat) = 1 from h) (by decide), stops := fun _ h => absurd (show (0 : Nat) = 1 from h) (by decide) }
  · simp only [List.forall_mem_cons]; exact ⟨plains_write (by decide), plains_write (by decide), nofun⟩

/-- **Whatever event comes.** -/
theorem rests_event (z : c.Sizes) (r : Rested c s t) (g : Good c s t time loans) (hp : s.phase = running) {at_ a b d e : Nat} (new : New t at_ [a, b, d, e]) :
    Rests c (.load at_ [a, b, d, e] 3 :: t) (event c s a b d e) := by
  have r' : Rested c s (.load at_ [a, b, d, e] 3 :: t) := r.told (.inr ⟨_, _, _, rfl⟩)
  unfold event
  simp only
  split
  · split
    · next h => exact rests_transferred r' g hp (by omega) ..
    · exact rests_quiet r'
  split
  · next h1 =>
    split
    · next hw =>
      split
      · next he =>
        split
        · exact rests_fail r' g.limited
        · exact rests_completed z r g hp hw new he h1 _
      · exact rests_quiet r'
    split
    · next hw => exact rests_stopped r' g hp hw.1
    · exact rests_quiet r'
  split
  · exact rests_quiet (r'.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
  split
  · exact rests_fail r' g.limited
  · exact rests_quiet r'

theorem onward_append (s : State) (before more : List Action) : onward c s (before ++ more) =
    ((onward c s more).1, before ++ (onward c s more).2.1, []) := by
  unfold onward; split <;> simp

/-- **An event was read,** or something that was not asked for. -/
theorem Rested.loadeds (z : c.Sizes) (r : Rested c s t) (g : Good c s t time loans) (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap)
    (at_ first : Nat) (words : List Nat) : Rests c (.load at_ words first :: t) (loaded c s at_ words first) := by
  have r' : Rested c s (.load at_ words first :: t) := r.told (.inr ⟨_, _, _, rfl⟩)
  have fails := rests_fail r' g.limited
  unfold loaded
  split
  · exact rests_quiet r'
  split
  · exact fails
  next h h0 =>
  have hr : s.phase = running := Decidable.not_not.mp h0
  have tr := tu (.inr hr)
  split
  rotate_left
  · exact fails
  next a b d e =>
  split
  · exact fails
  next h3 =>
  obtain ⟨h1, rfl⟩ : at_ = c.event s.turn ∧ first = 3 := by
    constructor <;> (refine Decidable.byContradiction fun x => h3 ?_)
    · exact .inl x
    · exact .inr (.inl x)
  clear h3
  split
  · obtain ⟨l, hl, hl'⟩ := onward_plains (c := c) s [] nofun
    rw [hl]; exact r'.plains hl'
  next h4 =>
  have new : New t at_ [a, b, d, e] := h1 ▸ tr.new (Decidable.not_not.mp h4)
  have w := rests_event z r g hr new
  generalize event c s a b d e = x at w
  obtain ⟨s1, actions, news⟩ := x
  simp only
  split
  · exact w
  have deq : ∀ v w, ∀ a ∈ ([.write dequeueLow v, .write dequeueHigh w] : List Action), Plains c a := fun v w => by
    simp only [List.forall_mem_cons]; exact ⟨plains_write (by decide), plains_write (by decide), nofun⟩
  split
  · obtain ⟨l, hl, hl'⟩ := onward_plains (c := c) ({ s1 with turn := (s1.turn + 1) % events, lap := if (s1.turn + 1) % events = 0 then 1 - s1.lap else s1.lap, batch := s1.batch - 1, rest := s1.now })
      [.write dequeueLow (low (c.event ((s1.turn + 1) % events)) + 8), .write dequeueHigh (high (c.event ((s1.turn + 1) % events)))] (deq _ _)
    rw [onward_append, hl]
    unfold Rests
    simp only [List.append_assoc, added_append]
    refine Rested.plains ?_ hl'
    exact w.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold Rests
    simp only [List.append_assoc, added_append]
    rw [← List.append_assoc, ← added_append]
    refine Rested.plains ?_ (List.forall_mem_append.mpr ⟨deq _ _, by simp only [List.forall_mem_cons]; exact ⟨plains_load _ _ _, nofun⟩⟩)
    exact w.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Time, and what the caller wants -/

theorem Rested.polls (r : Rested c s t) : Rests c t (poll s) := by
  unfold poll ask
  generalize later s.now 1000 = x
  split
  · refine .ends ((plains_rest (l := [.write usbCommand 0, .read usbStatus]) ?_).1 r.sounds) (.inl rfl) r.doors
    simp only [List.forall_mem_cons]; exact ⟨plains_write (by decide), plains_read _, nofun⟩
  split
  · exact Rested.plains (l := [.read usbCommand]) (r.same (s' := { s with rest := x }) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by
      simp only [List.forall_mem_cons]; exact ⟨plains_read _, nofun⟩)
  · exact Rested.plains (l := [.read usbStatus]) (r.same (s' := { s with rest := if s.phase = running then never else x }) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (by
      simp only [List.forall_mem_cons]; exact ⟨plains_read _, nofun⟩)

theorem rested_giveUp (r : Rested c s t) (g : Limited s) (hp : s.phase = running) (hw : s.work ≠ 1) : Rested c (giveUp s).1 t := by
  have key : ∀ m, m ≠ 0 → s.work = 5 ∨ s.work = 6 → Rested c ({ s with work := 0 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := m }) t := fun m h0 h =>
    have l := g h
    r.lane (l := { s.lanes (4 * s.slot) with mode := m }) hp l.1 ⟨h0, rfl⟩ (fun x => absurd x l.2) ⟨hp, rfl, rfl, rfl⟩ (.inr ⟨hw, show (0 : Nat) ≠ 1 by decide⟩) fun _ => rfl
  have none_ : Rested c { s with work := 0 } t := r.works hp ⟨hp, rfl⟩ ⟨hw, show (0 : Nat) ≠ 1 by decide⟩
  unfold giveUp
  simp only
  split
  · exact none_
  split
  · next h => exact key 5 (by decide) (.inl h)
  split
  · next h => exact key 4 (by decide) (.inr h)
  · exact none_

/-- **It is later now.** -/
theorem Rested.ticks (r : Rested c s t) (g : Good c s t' time loans) (now : Nat) : Rests c t (tick c s now) := by
  have r' : Rested c { s with now := max now s.now } t := r.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have runs : s.work ≠ 0 → s.phase = running := fun h => Decidable.byContradiction fun e => h (g.idle e)
  unfold tick
  simp only
  split
  · exact r'.polls
  next h0 =>
  have hr := runs fun h => h0 (.inl h)
  split
  · next h1 =>
    have p : ∀ a ∈ ([.write commandLow (low (c.base + 2048) + 4 + (1 - s.cycle)), .write commandHigh (high (c.base + 2048))] : List Action), Plains c a := by
      simp only [List.forall_mem_cons]; exact ⟨plains_write (by decide), plains_write (by decide), nofun⟩
    refine Rested.plains ?_ p
    refine r.turns hr hr (fun x => absurd x (show (3 : Nat) ≠ 1 by decide)) (fun k _ h => ⟨h, rfl⟩) (fun slot h2 h3 => ?_) r.doors
    exact .inr ((r.closes (.inr hr) slot h2 h3).resolve_left fun x => by omega)
  split
  · exact rests_fail r' g.limited
  · next h1 h2 =>
    exact (rested_giveUp r' g.limited hr (by simp only; omega)).polls

/-- **A bell of an endpoint is rung.** Its lane is open, and no command for its slot. -/
theorem Rested.rings (r : Rested c s t) (hp : s.phase = running) {slot lane : Nat} (h : 1 ≤ slot ∧ lane < 3) (hm : (s.lanes (4 * slot + lane)).mode ≠ 0)
    (hw : ¬ (s.work = 1 ∧ s.slot = slot)) {v : Nat} (hv : v = (s.lanes (4 * slot + lane)).door) : Rested c s (.write (doorbell slot) v :: t) := by
  have small := (r.doors (4 * slot + lane) (by omega)).1
  have closes : ∀ n, Closes c (.write (doorbell slot) v :: t) n → Closes c t n := fun n ⟨x, x1, x2⟩ => ⟨x, word_write.mp x1, x2⟩
  have busy : ∀ n e, Busy (.write (doorbell slot) v :: t) n e → n = slot ∧ e = v ∨ Busy t n e := fun n e b => by
    rcases b with ⟨w, b, b'⟩ | b
    · obtain ⟨b1, rfl⟩ := Event.write.inj b
      exact .inl ⟨by unfold doorbell at b1; omega, by omega⟩
    · exact .inr b.1
  exact { sounds := by
            refine ⟨fun n e hn w b => ?_, r.sounds⟩
            rcases busy n e b with ⟨rfl, -⟩ | b
            · rcases r.closes (.inr hp) n hn (closes n w) with x | x
              · exact hw ⟨x.1, x.2.2⟩
              · exact hm (x lane h.2)
            · exact r.sounds.now n e hn (closes n w) b
          quiet := fun _ h => absurd (Nat.le_trans (Nat.le_of_eq hp.symm) h) (by decide)
          busy := fun _ n e hn b => by
            rcases busy n e b with ⟨rfl, rfl⟩ | b
            · exact ⟨lane, h.2, hv.symm, hm, fun x => hw ⟨x.1, x.2.1.symm⟩⟩
            · exact r.busy hp n e hn b
          closes := fun p n hn w => r.closes p n hn (closes n w)
          doors := r.doors
          still := fun _ w hs e b => by
            obtain ⟨later, x, before, b1, b2, b3⟩ := b
            cases later with
            | nil =>
              have := (Event.write.inj (List.cons.inj b1).1).1
              exact hw ⟨w, by unfold doorbell at this; omega⟩
            | cons y later => exact r.still hp w hs e ⟨later, x, before, (List.cons.inj b1).2, b2, fun e he => b3 e (.tail _ he)⟩
          stops := fun p w k => by
            obtain ⟨a, b, cy, d, e⟩ := r.stops p w k
            exact ⟨a, b, cy, d, wrote_write.mpr e⟩ }

/-- **The caller wants something.** -/
theorem Rested.submits (z : c.Sizes) (r : Rested c s t) (g : Good c s t' time loans) (ports : ∀ p ∈ c.ports, 1 ≤ p ∧ p ≤ 255) (q : Work) :
    Rests c t (submit c s q) := by
  have hz := z.slots
  have refused : Rests c t (s, [], [.refused q]) := r
  unfold submit
  simp only
  split
  · exact refused
  next hr =>
  have hp : s.phase = running := Decidable.byContradiction fun x => hr (.inl x)
  split
  · next kind slot shape =>
    split
    rotate_left
    · exact refused
    next h =>
    obtain ⟨hw, -, ok⟩ := h
    split
    · exact r.same (s' := { s with serial := s.serial + 1 }) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    split
    · next h11 =>
      refine Rested.plains ?_ (?_ : ∀ a ∈ ([_] : List Action), Plains c a)
      · exact r.works hp ⟨hp, rfl⟩ ⟨by omega, show (2 : Nat) ≠ 1 by decide⟩
      simp only [List.forall_mem_cons]; exact ⟨plains_read _, nofun⟩
    · next h11 =>
      have facts : (9 ≤ kind ∧ kind ≤ 13) ∧ slot ≤ c.slots ∧ (kind ≠ 9 → 1 ≤ slot) := by
        by_cases h9 : kind = 9
        · rw [ite_eq_left h9] at ok
          exact ⟨by omega, by omega, fun h => by omega⟩
        · rw [ite_eq_right h9] at ok
          exact ⟨by omega, by omega, fun h => by omega⟩
      obtain ⟨f1, f2, f3⟩ := facts
      by_cases h10 : kind = 10
      · rw [ite_eq_left h10]
        exact rested_closing (s := opened c s 1 kind slot shape) z r.sounds hp g.cycles.1 ⟨f3 (by omega), f2⟩ (fun n e hn b => by
          obtain ⟨lane, b1, b2, b3, -⟩ := r.busy hp n e hn b
          exact ⟨lane, b1, b2, b3, fun x => absurd x.2 (Nat.not_lt_zero _)⟩) r.doors
      rw [ite_eq_right h10]
      refine rested_send (s := opened c s 1 kind slot shape) z r.sounds hp ⟨f1.1, Nat.le_succ_of_le (Nat.le_succ_of_le f1.2)⟩ g.cycles.1 f2 f3 (fun n e hn b => ?_) r.doors fun h => ?_
      · obtain ⟨lane, b1, b2, b3, -⟩ := r.busy hp n e hn b
        refine ⟨lane, b1, b2, b3, fun x => x.2.elim h10 fun y => ?_⟩
        have : kind = 15 := y.1
        omega
      · have : kind = 15 := h
        omega
  · next place =>
    split
    · next h =>
      refine Rested.plains ?_ (?_ : ∀ a ∈ ([_] : List Action), Plains c a)
      · exact r.works hp ⟨hp, rfl⟩ ⟨by omega, show (4 : Nat) ≠ 1 by decide⟩
      simp only [List.forall_mem_cons]
      have p := ports (c.ports.getD place 1) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.2]; exact List.getElem_mem h.2)
      exact ⟨plains_write (by unfold portStatus; omega), nofun⟩
    · exact refused
  · next slot lane setup data =>
    -- The lane gets a request, the ring its entries, and then the bell is rung.
    have go : ∀ {s1 : State} {acts : List Action} {v : Nat} {news : List (News Work)}, (1 ≤ slot ∧ slot ≤ c.slots ∧ lane < 3 ∧ (s.lanes (4 * slot + lane)).mode = 1 ∧
          ¬ (s.work = 1 ∧ s.slot = slot)) → (∀ a ∈ acts, Plains c a) → (s1.lanes (4 * slot + lane)).mode = 2 ∧ (s1.lanes (4 * slot + lane)).door = (s.lanes (4 * slot + lane)).door →
        v = (s.lanes (4 * slot + lane)).door → s1.phase = s.phase → (s1.work = s.work ∧ s1.kind = s.kind ∧ s1.slot = s.slot ∧ s1.cleared = s.cleared ∨ s.work = 0 ∧ s1.work = 5) →
        (∀ k, k ≠ 4 * slot + lane → s1.lanes k = s.lanes k) → Rests c t (s1, acts ++ [.write (doorbell slot) v], news) := by
      intro s1 acts v news ⟨h1, h2, h3, m1, free⟩ ha ⟨lm, ld⟩ hv e1 e2 e
      have e3 : ∀ k, s1.lanes k = if k = 4 * slot + lane then s1.lanes (4 * slot + lane) else s.lanes k := fun k => by
        split
        · next x => rw [x]
        · next x => exact e k x
      have m1' : (s.lanes (4 * slot + lane)).mode ≠ 0 := by omega
      have r1 : Rested c s1 t := by
        rcases e2 with ⟨w1, w2, w3, w4⟩ | ⟨w1, w2⟩
        · exact r.lane hp m1' ⟨by omega, ld⟩ (by omega) ⟨e1.trans hp, w2, w3, w4⟩ (.inl w1) e3
        · have r0 : Rested c { s with lanes := s1.lanes } t :=
            r.lane hp m1' ⟨by omega, ld⟩ (by omega) ⟨hp, rfl, rfl, rfl⟩ (.inl rfl) e3
          exact r0.works hp ⟨e1.trans hp, rfl⟩ ⟨show s.work ≠ 1 by omega, by omega⟩
      have r2 := (r1.plains ha).rings (e1.trans hp) (slot := slot) (lane := lane) ⟨h1, h3⟩ (by omega)
        (fun x => by rcases e2 with ⟨w1, w2, w3, w4⟩ | ⟨w1, w2⟩
                     · exact free ⟨w1 ▸ x.1, w3 ▸ x.2⟩
                     · omega) (v := v) (by rw [ld]; exact hv)
      unfold Rests
      rw [added_append, List.append_assoc]
      exact r2
    have ring : ∀ {a : Nat} {ws : List Nat}, 1 ≤ slot → c.ring slot lane ≤ a → Plains c (.store a ws 3) := fun h1 h => by
      refine plains_store (.inr ?_)
      unfold Config.ring at h; omega
    split
    · next setup =>
      split
      rotate_left
      · exact refused
      next h =>
      obtain ⟨⟨h1, -⟩, rfl, hw, -⟩ := h
      have same : ∀ l : Lane, l.mode = 2 ∧ l.door = (s.lanes (4 * slot + 0)).door → ((s.set (4 * slot + 0) l).lanes (4 * slot + 0)).mode = 2 ∧
          ((s.set (4 * slot + 0) l).lanes (4 * slot + 0)).door = (s.lanes (4 * slot + 0)).door := fun l h => by rw [set_lane, ite_eq_left rfl]; exact h
      refine go h1 ?_ (same _ ⟨rfl, rfl⟩) ?_ ?_ (.inr ⟨hw, ?_⟩) fun k hk => ite_eq_right hk
      rotate_left 2
      · rfl
      · rfl
      · refine List.forall_mem_cons.mpr ⟨plains_clean _, ?_⟩
        unfold control
        split <;> simp only [List.forall_mem_cons] <;> refine ⟨?_, ?_, ?_, ?_, nofun⟩ <;> exact ring h1.1 (by omega)
      · exact ((r.doors (4 * slot + 0) (by omega)).2 (by omega) (by omega) (by omega)).symm
    · next b =>
      split
      rotate_left
      · exact refused
      next h =>
      obtain ⟨⟨h1, -⟩, -⟩ := h
      have same : ∀ l : Lane, l.mode = 2 ∧ l.door = (s.lanes (4 * slot + lane)).door → ((s.set (4 * slot + lane) l).lanes (4 * slot + lane)).mode = 2 ∧
          ((s.set (4 * slot + lane) l).lanes (4 * slot + lane)).door = (s.lanes (4 * slot + lane)).door := fun l h => by rw [set_lane, ite_eq_left rfl]; exact h
      refine go h1 ?_ (same _ ⟨rfl, rfl⟩) rfl ?_ (.inl ⟨?_, ?_, ?_, ?_⟩) fun k hk => ite_eq_right hk
      rotate_left
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      refine List.forall_mem_cons.mpr ⟨plains_clean _, ?_⟩
      unfold interrupt
      simp only [List.forall_mem_cons]
      refine ⟨?_, ?_, nofun⟩ <;> exact ring h1.1 (by omega)
    · exact refused

/-! ## Always -/

theorem begins_rested (c : Config) (registers : Nat → Nat) : Rested c (start c) (capabilities.map fun r => .read r (registers r)) := by
  have d : Doors (start c) := fun k _ => ⟨by simp only [start, Lane.fresh]; decide, fun _ h => absurd rfl h⟩
  have all : ∀ l : List Nat, Rested c (start c) (l.map fun r => .read r (registers r)) := fun l => by
    induction l with
    | nil => exact .ends trivial (.inr rfl) d
    | cons r l ih => exact ih.told (.inl ⟨_, _, rfl⟩)
  exact all _

/-- What the promise is about shows in the memory. -/
theorem disables_closes (v : c.Valid) {slot : Nat} (k : t.Kept (Allows c)) (h : Disables c.chip t slot) : Closes c t slot := by
  obtain ⟨a, cycle, last, h1, h2, h3, h4⟩ := h
  obtain ⟨⟨j, hj, rfl⟩, -, fill, -⟩ := at_prepared v.sizes k h1
  obtain ⟨u, hu⟩ := word_exists t (c.base + 2048 + 16 * j)
  obtain ⟨w, hw⟩ := word_exists t (c.base + 2048 + 16 * j + 4)
  have j0 : j = 0 := by rcases command_okay fill hj hu hw h2.1 with h | h | h <;> omega
  subst j0
  exact ⟨last, by simpa [Nat.add_assoc] using h2.1, h3, h4⟩

/-- **The facts hold, whatever happens.** -/
theorem Rested.next (z : c.Sizes) {h : History driver} {loans : Loans Work} (r : Rested c h.state h.trace) (inv : Inv c h.state h.trace h.time h.said loans)
    (kr : ∀ e, ((∃ x v, e = .read x v) ∨ ∃ a ws f, e = .load a ws f) → Kempt c { h.state with port := 0 } (e :: h.trace))
    (ports : ∀ p ∈ c.ports, 1 ≤ p ∧ p ≤ 255) (i : Input Work) : Rested c (h.next c i).state (h.next c i).trace := by
  have r0 : Rested c { h.state with port := 0 } h.trace := r.same ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have g : Good c { h.state with port := 0 } h.trace h.time _ := inv.good.waits _ _ _ _ _ _ _ _ _ _
  cases i with
  | submit q => exact r0.submits z g ports q
  | register x v => exact (r0.told (.inl ⟨_, _, rfl⟩)).hears z g (kr _ (.inl ⟨_, _, rfl⟩)) ports x v
  | words a ws f => exact r0.loadeds z g inv.turned a f ws
  | time now => exact r0.ticks g now

end OdoDrive.Xhci
