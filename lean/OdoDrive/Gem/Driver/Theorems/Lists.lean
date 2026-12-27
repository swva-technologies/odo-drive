-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec
import OdoDrive.Gem.Driver.Spec

/-!
# What the GEM driver's lists look like

A list asks at most once, and at its end. Only a request is answered. And after the time was told, no frame is being
sent whose time is over. None of this needs the invariant.
-/

namespace OdoDrive.Gem

variable {c : Config} {s : State}

/-- These actions ask for nothing. -/
def Mute (l : List Action) : Prop := ∀ a ∈ l, a.asks = false

/-- These ask for one thing at most, at the end. -/
def Asks (l : List Action) : Prop := ∀ a ∈ l.dropLast, a.asks = false

theorem Mute.append {l l' : List Action} (h : Mute l) (h' : Asks l') : Asks (l ++ l') := by
  unfold Asks
  cases l' with
  | nil => rw [List.append_nil]; exact fun a ha => h a (List.dropLast_subset l ha)
  | cons a l' =>
    rw [List.dropLast_append_of_ne_nil (by simp)]
    exact List.forall_mem_append.mpr ⟨h, h'⟩

/-- No request is answered in this news. -/
def Silent (news : List (News Job)) : Prop := news.filterMap News.answer = []

/-- Shows that a list asks at its end, if at all. -/
macro "asks" : tactic => `(tactic| (unfold Asks; simp [Action.asks]))

/-- Every request in this list has news of one kind, which answers none. -/
theorem silent_map {l : List Nat} {f : Nat → News Job} (h : ∀ k, News.answer (f k) = none) : Silent (l.map f) := by
  unfold Silent
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.filterMap_cons, h]; exact ih

/-- An answer whose list asks at its end, and whose news answers no request. -/
def Tidy (a : Answer) : Prop := Asks a.2.1 ∧ Silent a.2.2

theorem tidy_quiet : Tidy (quiet s) := ⟨by unfold quiet; asks, rfl⟩
theorem tidy_again : Tidy (again s) := tidy_quiet
theorem tidy_ask (r : Nat) : Tidy (ask s r) := ⟨by unfold ask; asks, rfl⟩
theorem tidy_fails : Tidy (fail c s) := ⟨by unfold fail; asks, silent_map fun _ => rfl⟩
theorem tidy_says (talk : Nat) : Tidy (say c s talk) := ⟨by unfold say; asks, rfl⟩
theorem tidy_down : Tidy (down s) := tidy_quiet

theorem tidy_ite {p : Prop} [Decidable p] {a b : Answer} (h : Tidy a) (h' : Tidy b) : Tidy (if p then a else b) := by
  split
  · exact h
  · exact h'

theorem tidy_decided : Tidy (decided c s) := by
  unfold decided
  exact tidy_ite tidy_down ⟨by asks, rfl⟩

theorem tidy_told (v : Nat) : Tidy (told c s v) := by
  have sy : ∀ s talk, Tidy (say c s talk) := fun _ _ => tidy_says _
  have dc : ∀ s, Tidy (decided c s) := fun _ => tidy_decided
  unfold told
  exact tidy_ite tidy_quiet (tidy_ite (tidy_ite tidy_fails tidy_quiet) (tidy_ite (tidy_ite (sy _ _) (tidy_ite (sy _ _)
    (tidy_ite (tidy_ite tidy_down (sy _ _)) (tidy_ite (sy _ _) (tidy_ite (tidy_ite (sy _ _) (dc _)) (tidy_ite (sy _ _) (dc _))))))) tidy_quiet))

theorem tidy_ready (v : Nat) : Tidy (ready c s v) := by
  unfold ready
  refine tidy_ite (tidy_ite tidy_again (tidy_ite (tidy_ask _) (tidy_says _))) (tidy_ite (tidy_ite ⟨by asks, rfl⟩ (tidy_ask _))
    (tidy_ite (tidy_ite ⟨by asks, rfl⟩ ⟨?_, rfl⟩) (tidy_ite (tidy_ite tidy_quiet (tidy_ite (tidy_ask _) ⟨by asks, rfl⟩)) tidy_quiet)))
  unfold Config.lasts
  refine Mute.append ?_ (by asks)
  split <;> simp [Mute, Action.asks]

theorem tidy_halted (v : Nat) : Tidy (halted c s v) := by
  unfold halted
  refine tidy_ite (tidy_ite tidy_again ⟨Mute.append ?_ (by asks), silent_map fun _ => rfl⟩) tidy_quiet
  split <;> simp [Mute, Action.asks]

theorem tidy_rests : Tidy (rests s) := by
  refine ⟨?_, rfl⟩
  unfold rests
  refine Mute.append ?_ ?_
  · split <;> simp [Mute, Action.asks]
  · split <;> asks

theorem tidy_next_receive : Tidy (nextReceive c s) := by
  unfold nextReceive; exact tidy_ite tidy_rests ⟨by asks, rfl⟩

theorem tidy_next_send : Tidy (nextSend c s) := by
  unfold nextSend; exact tidy_ite tidy_next_receive ⟨by asks, rfl⟩

theorem Tidy.after {a : Answer} (h : Tidy a) {before : List Action} {news : List (News Job)} (hb : Mute before) (hn : Silent news) :
    Tidy (a.after before news) := ⟨hb.append h.1, hn⟩

theorem tidy_loaded (at_ first : Nat) (ws : List Nat) : Tidy (loaded c s at_ ws first) := by
  unfold loaded
  split
  · exact tidy_ite tidy_quiet (tidy_ite (tidy_ite tidy_next_receive (tidy_ite tidy_fails (tidy_next_send.after nofun rfl)))
      (tidy_ite (tidy_ite tidy_rests (tidy_next_receive.after (by simp [Mute, Action.asks]) rfl)) tidy_quiet))
  · exact tidy_quiet

theorem tidy_interrupted (v : Nat) : Tidy (interrupted c s v) := by
  unfold interrupted
  refine tidy_ite ⟨by asks, rfl⟩ (tidy_ite (tidy_ite tidy_fails (tidy_next_send.after ?_ rfl)) tidy_quiet)
  split <;> simp [Mute, Action.asks]

theorem tidy_heard (r v : Nat) : Tidy (heard c s r v) := by
  unfold heard
  exact tidy_ite (tidy_ready v) (tidy_ite (tidy_interrupted v) (tidy_ite (tidy_told v)
    (tidy_ite (tidy_ite (tidy_ite (tidy_ask _) tidy_again) tidy_quiet) (tidy_ite (tidy_halted v) tidy_quiet))))

theorem tidy_tick (now : Nat) : Tidy (tick c s now) := by
  unfold tick
  exact tidy_ite tidy_fails (tidy_ite (tidy_ite tidy_fails (tidy_ask _)) (tidy_ask _))

/-- **A request is answered once, and at once.** -/
theorem tidy_submit (q : Job) : Asks (submit c s q).2.1 ∧ (submit c s q).2.2.filterMap News.answer = [q] := by
  have m0 : Asks [] := nofun
  unfold submit
  simp only
  split
  · exact ⟨m0, rfl⟩
  split
  · split
    · exact ⟨by asks, rfl⟩
    · exact ⟨m0, rfl⟩
  · split
    · exact ⟨by asks, rfl⟩
    · exact ⟨m0, rfl⟩

/-- **After the time was told, no frame is being sent whose time is over.** -/
theorem tick_ends (now : Nat) : (tick c s now).1.now = max now s.now ∧ ((tick c s now).1.phase = running →
    (tick c s now).1.sending ≠ 0 → (tick c s now).1.now < ((tick c s now).1.slots (256 + (tick c s now).1.send)).due) := by
  unfold tick
  dsimp only
  split
  · exact ⟨rfl, fun h => absurd (show halting = running from h) (by decide)⟩
  split
  · split
    · exact ⟨rfl, fun h => absurd (show halting = running from h) (by decide)⟩
    · next h =>
      refine ⟨rfl, fun _ h0 => ?_⟩
      exact Nat.lt_of_not_le fun x => h ⟨h0, x⟩
  · next h => exact ⟨rfl, fun x => absurd x h⟩

/-! ## Tickets only go up -/

theorem serial_ite {p : Prop} [Decidable p] {a b : Answer} {k : Nat} (h : a.1.serial = k) (h' : b.1.serial = k) :
    (if p then a else b).1.serial = k := by
  split
  · exact h
  · exact h'

theorem serial_again : (again s).1.serial = s.serial := by
  unfold again quiet; generalize later s.now 1000 = r; rfl

theorem serial_down : (down s).1.serial = s.serial := by
  unfold down quiet; generalize later s.now 100000 = r; rfl

theorem serial_decided : (decided c s).1.serial = s.serial := by unfold decided; exact serial_ite serial_down rfl

theorem serial_say {talk : Nat} : (say c s talk).1.serial = s.serial := by
  unfold say; generalize later s.now 1000 = r; rfl

theorem serial_told (v : Nat) : (told c s v).1.serial = s.serial := by
  have q : (quiet { { s with asked := 0 } with look := later s.now 1000000 }.settled).1.serial = s.serial := by
    generalize later s.now 1000000 = r; rfl
  unfold told
  exact serial_ite rfl (serial_ite (serial_ite rfl q) (serial_ite (serial_ite serial_say (serial_ite serial_say
    (serial_ite (serial_ite serial_down serial_say) (serial_ite serial_say (serial_ite (serial_ite serial_say serial_decided)
      (serial_ite serial_say serial_decided)))))) rfl))

theorem serial_next_receive : (nextReceive c s).1.serial = s.serial := by unfold nextReceive; exact serial_ite rfl rfl
theorem serial_next_send : (nextSend c s).1.serial = s.serial := by unfold nextSend; exact serial_ite serial_next_receive rfl

theorem serial_loaded (at_ first : Nat) (ws : List Nat) : (loaded c s at_ ws first).1.serial = s.serial := by
  unfold loaded
  split
  · exact serial_ite rfl (serial_ite (serial_ite serial_next_receive (serial_ite rfl serial_next_send))
      (serial_ite (serial_ite rfl serial_next_receive) rfl))
  · rfl

theorem serial_heard (r v : Nat) : (heard c s r v).1.serial = s.serial := by
  unfold heard
  refine serial_ite ?_ (serial_ite ?_ (serial_ite (serial_told v) (serial_ite (serial_ite (serial_ite rfl serial_again) rfl)
    (serial_ite ?_ rfl))))
  · unfold ready
    refine serial_ite (serial_ite serial_again (serial_ite rfl serial_say)) (serial_ite (serial_ite rfl rfl) (serial_ite (serial_ite rfl rfl)
      (serial_ite ?_ rfl)))
    generalize later s.now 1000 = w
    exact serial_ite rfl (serial_ite rfl rfl)
  · unfold interrupted
    generalize later s.now 1000000 = w
    exact serial_ite rfl (serial_ite (serial_ite rfl serial_next_send) rfl)
  · unfold halted
    exact serial_ite (serial_ite serial_again rfl) rfl

theorem serial_tick (now : Nat) : (tick c s now).1.serial = s.serial := by
  unfold tick
  exact serial_ite rfl (serial_ite (serial_ite rfl rfl) rfl)

theorem serial_submit (q : Job) : s.serial ≤ (submit c s q).1.serial := by
  unfold submit
  simp only
  repeat' split
  all_goals first | exact Nat.le_refl _ | exact Nat.le_succ _

end OdoDrive.Gem
