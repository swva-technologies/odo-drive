-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec
import OdoDrive.Xhci.Driver.Spec

/-!
# What the xHCI driver's lists look like

A list asks at most once, and at its end. Only a request is answered. And after the time was told, no work is open
whose time is over. None of this needs the invariant.
-/

namespace OdoDrive.Xhci

variable {c : Config} {s : State}

/-- These actions ask for nothing. -/
def Mute (l : List Action) : Prop := ∀ a ∈ l, a.asks = false

/-- These ask for one thing at most, at the end. -/
def Asks (l : List Action) : Prop := ∀ a ∈ l.dropLast, a.asks = false

theorem Mute.asks {l : List Action} (h : Mute l) : Asks l := fun a ha => h a (List.dropLast_subset l ha)

theorem Mute.then_ {l : List Action} (h : Mute l) (a : Action) : Asks (l ++ [a]) := by
  unfold Asks; rw [List.dropLast_concat]; exact h

theorem Mute.append {l l' : List Action} (h : Mute l) (h' : Mute l') : Mute (l ++ l') :=
  List.forall_mem_append.mpr ⟨h, h'⟩

/-- No request is answered in this news. -/
def Silent (news : List (News Work)) : Prop := news.filterMap News.answer = []

theorem Silent.append {a b : List (News Work)} (h : Silent a) (h' : Silent b) : Silent (a ++ b) := by
  unfold Silent at *; rw [List.filterMap_append, h, h']; rfl

/-- Shows that a list without a question has none. -/
macro "mute" : tactic => `(tactic| (unfold Mute; simp [Action.asks]))

/-- Shows that a list asks at its end, if at all. -/
macro "asks" : tactic => `(tactic| (unfold Asks; simp [Action.asks]))

theorem silent_closed (k : Nat) (m : Option Nat) : Silent (closed k m) := rfl
theorem silent_nil : Silent [] := rfl

theorem silent_freed (l : Lane) : Silent (freed l) := by unfold freed; split; rfl; split <;> rfl

theorem silent_given_up : Silent (giveUp s).2 := by
  unfold giveUp; simp only []; split; rfl; split; rfl; split <;> rfl

/-- An answer whose list asks at its end, and whose news answers no request. -/
def Tidy (a : Answer) : Prop := Asks a.2.1 ∧ Silent a.2.2

theorem tidy_fails : Tidy (fail s) := ⟨by unfold fail; asks, silent_given_up⟩

theorem mute_store4 {at_ : Nat} {f : Nat → List Nat} : Mute (store4 at_ f) := by unfold store4; mute

theorem tidy_status (v : Nat) : Tidy (status c s v) := by
  unfold status
  split
  · split
    · simp only; split <;> exact ⟨by asks, silent_freed _⟩
    · exact ⟨by unfold again quiet; asks, rfl⟩
  split
  · split
    · exact ⟨by unfold again quiet; asks, rfl⟩
    · exact ⟨by unfold ask; asks, rfl⟩
  split
  · split
    · exact ⟨mute_store4.then_ _, rfl⟩
    · exact ⟨by unfold begin; asks, rfl⟩
  split
  · exact ⟨by unfold again quiet; asks, rfl⟩
  split
  · split
    · exact tidy_fails
    · exact ⟨by asks, rfl⟩
  · exact ⟨by unfold quiet; asks, rfl⟩

theorem mute_endpoint {a slot lane interval type packet cycle : Nat} :
    Mute (c.endpoint a slot lane interval type packet cycle) := by unfold Config.endpoint; mute

theorem mute_send : Mute (send c s).2 := by
  unfold send command
  refine Mute.append ?_ (by mute)
  unfold contexts
  simp only
  split
  · exact (Mute.append (by mute) mute_endpoint).append (by mute)
  split
  · exact mute_endpoint.append (by mute)
  split
  · refine ((Mute.append (by mute) mute_endpoint).append ?_).append (by mute)
    split
    · mute
    · exact mute_endpoint
  · mute

theorem tidy_onward {before : List Action} (h : Mute before) :
    Asks (onward c s before).2.1 ∧ (onward c s before).2.2 = [] := by
  unfold onward; split
  · exact ⟨h.asks, rfl⟩
  · exact ⟨h.then_ _, rfl⟩

theorem tidy_heard (r v : Nat) : Tidy (heard c s r v) := by
  unfold heard
  split
  · split
    · split
      · exact tidy_fails
      split
      · exact ⟨mute_store4.then_ _, rfl⟩
      · exact ⟨mute_send.asks, rfl⟩
    · exact tidy_status v
  split
  · split
    · split
      · exact ⟨by unfold again quiet; asks, rfl⟩
      · exact ⟨by unfold ask; asks, rfl⟩
    · exact ⟨by unfold quiet; asks, rfl⟩
  split
  · unfold looked
    simp only
    refine ⟨(tidy_onward (by mute)).1, ?_⟩
    split <;> rfl
  · exact ⟨by unfold quiet; asks, rfl⟩

/-- What an event gives is a failure, or a list without a question. -/
def Calm (a : Answer) : Prop := (a.1.phase = halting ∧ Asks a.2.1 ∨ Mute a.2.1) ∧ Silent a.2.2

theorem calm_fails : Calm (fail s) := ⟨.inl ⟨rfl, tidy_fails.1⟩, tidy_fails.2⟩

theorem calm_ite {p : Prop} [Decidable p] {a b : Answer} (h : Calm a) (h' : Calm b) : Calm (if p then a else b) := by
  split
  · exact h
  · exact h'

theorem calm_transferred (slot lane entry code left : Nat) : Calm (transferred c s slot lane entry code left) := by
  have m0 : Mute [] := nofun
  unfold transferred
  simp only
  refine calm_ite (calm_ite (calm_ite ?_ ?_) (calm_ite ?_ ?_)) (calm_ite ?_ ?_)
  · exact ⟨.inr (by mute), rfl⟩
  · exact ⟨.inr (by mute), rfl⟩
  all_goals exact ⟨.inr m0, rfl⟩

theorem calm_event (a b d e : Nat) : Calm (event c s a b d e) := by
  have q : ∀ s, Calm (quiet s) := fun s => ⟨.inr (by unfold quiet; mute), rfl⟩
  have m0 : Mute [] := nofun
  unfold event
  simp only
  split
  · split
    · exact calm_transferred ..
    · exact q _
  split
  · split
    · split
      · split
        · exact calm_fails
        unfold completed
        simp only
        split
        · split
          · exact ⟨.inr m0, rfl⟩
          split
          · exact ⟨.inr m0, rfl⟩
          · exact calm_fails
        split
        · split
          · exact calm_fails
          · exact ⟨.inr m0, (((silent_freed _).append (silent_freed _)).append (silent_freed _)).append rfl⟩
        split
        · split
          · exact ⟨.inr mute_send, rfl⟩
          · exact calm_fails
        split
        · exact ⟨.inr m0, rfl⟩
        split
        · exact ⟨.inr m0, rfl⟩
        split
        · exact ⟨.inr m0, rfl⟩
        · exact ⟨.inr m0, rfl⟩
      · exact q _
    split
    · exact ⟨.inr (by mute), rfl⟩
    · exact q _
  split
  · exact q _
  split
  · exact calm_fails
  · exact q _

theorem tidy_loaded (at_ first : Nat) (ws : List Nat) : Tidy (loaded c s at_ ws first) := by
  unfold loaded
  split
  · exact ⟨by unfold quiet; asks, rfl⟩
  split
  · exact tidy_fails
  split
  rotate_left
  · exact tidy_fails
  split
  · exact tidy_fails
  split
  · have h := tidy_onward (c := c) (s := s) (before := []) nofun
    exact ⟨h.1, by rw [h.2]; rfl⟩
  · next a b d e _ _ =>
    have h := calm_event (c := c) (s := s) a b d e
    revert h
    generalize event c s a b d e = x
    intro h
    obtain ⟨s1, actions, news⟩ := x
    simp only
    split
    · exact ⟨h.1.elim (·.2) (·.asks), h.2⟩
    · next hr =>
      have m : Mute actions := h.1.resolve_left fun h => hr (by rw [h.1]; decide)
      split
      · exact ⟨(tidy_onward (m.append (by mute))).1, h.2⟩
      · exact ⟨(m.append (by mute)).then_ _, h.2⟩

theorem tidy_poll : Asks (poll s).2.1 ∧ (poll s).2.2 = [] := by
  unfold poll ask; split
  · exact ⟨by asks, rfl⟩
  split
  · exact ⟨by asks, rfl⟩
  · exact ⟨by asks, rfl⟩

theorem tidy_tick (now : Nat) : Tidy (tick c s now) := by
  unfold tick
  simp only
  split
  · exact ⟨tidy_poll.1, by rw [tidy_poll.2]; rfl⟩
  split
  · exact ⟨by asks, rfl⟩
  split
  · exact tidy_fails
  · exact ⟨tidy_poll.1, silent_given_up⟩

theorem mute_control {a cycle setup : Nat} {data : Option Span} : Mute (control a cycle setup data) := by
  unfold control; split <;> mute

/-- **A request is answered once, and at once.** -/
theorem tidy_submit (q : Work) : Asks (submit c s q).2.1 ∧ (submit c s q).2.2.filterMap News.answer = [q] := by
  have m0 : Asks [] := nofun
  unfold submit
  simp only
  split
  · exact ⟨m0, rfl⟩
  split
  · split
    · split
      · exact ⟨m0, rfl⟩
      split
      · exact ⟨by asks, rfl⟩
      · refine ⟨?_, rfl⟩
        simp only
        split <;> exact mute_send.asks
    · exact ⟨m0, rfl⟩
  · split
    · exact ⟨by asks, rfl⟩
    · exact ⟨m0, rfl⟩
  · split
    · split
      · exact ⟨(Mute.append (l := _ :: _) (List.forall_mem_cons.mpr ⟨rfl, mute_control⟩) (by mute)).asks, rfl⟩
      · exact ⟨m0, rfl⟩
    · split
      · exact ⟨by unfold interrupt; asks, rfl⟩
      · exact ⟨m0, rfl⟩
    · exact ⟨m0, rfl⟩

/-- **After the time was told, no work is open whose time is over.** -/
theorem tick_ends (now : Nat) : (tick c s now).1.now = max now s.now ∧
    ((tick c s now).1.work = 0 ∨ (tick c s now).1.work = 3 ∨ (tick c s now).1.now < (tick c s now).1.due) := by
  have p : ∀ s, (poll s).1.now = s.now ∧ (poll s).1.work = s.work ∧ (poll s).1.due = s.due := by
    intro s; unfold poll ask; split; exact ⟨rfl, rfl, rfl⟩; split <;> exact ⟨rfl, rfl, rfl⟩
  have u : ∀ s : State, (giveUp s).1.now = s.now ∧ (giveUp s).1.work = 0 := by
    intro s; unfold giveUp; simp only []; repeat' split
    all_goals exact ⟨rfl, rfl⟩
  unfold tick
  simp only
  split
  · next h => obtain ⟨p1, p2, p3⟩ := p { s with now := max now s.now }; rw [p1, p2, p3]; exact ⟨rfl, h.imp id .inr⟩
  split
  · exact ⟨rfl, .inr (.inl rfl)⟩
  split
  · exact ⟨(u _).1, .inl (u _).2⟩
  · obtain ⟨p1, p2, -⟩ := p (giveUp { s with now := max now s.now }).1
    rw [p1, p2]; exact ⟨(u _).1, .inl (u _).2⟩

/-! ## Tickets only go up -/

theorem serial_gives_up : (giveUp s).1.serial = s.serial := by
  unfold giveUp; simp only []; repeat' split
  all_goals rfl

theorem serial_fails : (fail s).1.serial = s.serial := serial_gives_up (s := s)

theorem serial_onward {b : List Action} : (onward c s b).1 = s := by unfold onward; split <;> rfl

theorem serial_ite {p : Prop} [Decidable p] {a b : Answer} {k : Nat} (h : a.1.serial = k) (h' : b.1.serial = k) :
    (if p then a else b).1.serial = k := by
  split
  · exact h
  · exact h'

theorem serial_opens {k d : Nat} : (s.opens k d).serial = s.serial := by unfold State.opens; split <;> rfl

theorem serial_transferred (slot lane entry code left : Nat) : (transferred c s slot lane entry code left).1.serial = s.serial := by
  unfold transferred
  simp only
  exact serial_ite (serial_ite (serial_ite rfl rfl) (serial_ite rfl rfl)) (serial_ite rfl rfl)

theorem serial_completed (code slot : Nat) : (completed c s code slot).1.serial = s.serial := by
  unfold completed
  simp only
  exact serial_ite (serial_ite rfl (serial_ite rfl serial_fails)) (serial_ite (serial_ite serial_fails rfl)
    <| serial_ite (serial_ite rfl serial_fails) (serial_ite (by split <;> rfl) (serial_ite serial_opens (serial_ite (serial_opens.trans serial_opens) rfl))))

theorem serial_event (a b d e : Nat) : (event c s a b d e).1.serial = s.serial := by
  unfold event
  simp only
  split
  · split
    · exact serial_transferred ..
    · rfl
  split
  · split
    · split
      · split
        · exact serial_fails
        · exact serial_completed ..
      · rfl
    split <;> rfl
  split
  · rfl
  split
  · exact serial_fails
  · rfl

theorem serial_loaded (at_ first : Nat) (ws : List Nat) : (loaded c s at_ ws first).1.serial = s.serial := by
  unfold loaded
  refine serial_ite rfl (serial_ite serial_fails ?_)
  split
  rotate_left
  · exact serial_fails
  next a b d e =>
  refine serial_ite serial_fails (serial_ite (by rw [serial_onward]) ?_)
  have h := serial_event (c := c) (s := s) a b d e
  revert h
  generalize event c s a b d e = x
  intro h
  simp only
  refine serial_ite h (serial_ite ?_ h)
  rw [serial_onward]; exact h

theorem serial_again : (again s).1.serial = s.serial := by
  unfold again quiet; generalize later s.now 1000 = r; rfl

theorem serial_heard (r v : Nat) : (heard c s r v).1.serial = s.serial := by
  unfold heard
  refine serial_ite (serial_ite (serial_ite serial_fails (serial_ite rfl rfl)) ?_) (serial_ite (serial_ite (serial_ite serial_again rfl) rfl) (serial_ite ?_ rfl))
  · unfold status
    exact serial_ite (serial_ite (by simp only; split <;> rfl) serial_again) (serial_ite (serial_ite serial_again rfl) (serial_ite (serial_ite rfl rfl)
      (serial_ite serial_again (serial_ite (serial_ite serial_fails rfl) rfl))))
  · unfold looked
    simp only
    rw [serial_onward]; split <;> rfl

theorem serial_tick (now : Nat) : (tick c s now).1.serial = s.serial := by
  have p : ∀ s, (poll s).1.serial = s.serial := by intro s; unfold poll ask; split; rfl; split <;> rfl
  unfold tick
  exact serial_ite (p _) (serial_ite rfl (serial_ite serial_fails ((p _).trans serial_gives_up)))

theorem serial_submit (q : Work) : s.serial ≤ (submit c s q).1.serial := by
  unfold submit
  simp only
  repeat' split
  all_goals first | exact Nat.le_refl _ | exact Nat.le_succ _

end OdoDrive.Xhci
