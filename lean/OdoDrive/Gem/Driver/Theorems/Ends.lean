-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Theorems.Good

/-!
# A chain of questions ends

An answer of the controller can lead to another question. Here each question gets a rank, and the next one
always has a lower one. So the caller gets control back after a fixed number of steps, whatever the controller says.
-/

namespace OdoDrive.Gem

variable {c : Config} {s : State}

/-- How far a question is from the end, at most. -/
def rank (c : Config) (s : State) (question : Action) : Nat :=
  if s.phase = pointing then
    match question with
    | .read r => if r = status then 2 + (c.queues - s.step) else 1
    | _ => 0
  else if s.phase = filling then 11 + (c.entries - s.step)
  else if s.phase = still then (match question with | .read r => if r = status then 527 else 526 | _ => 0)
  else if s.phase = halting then (match question with | .read r => if r = control then 529 else 528 | _ => 0)
  else if s.phase = running then
    match question with
    | .read r => if r = interrupts then 534 + s.receiving + s.sending else if r = status then 531 else 530
    | .load _ _ first => 532 + s.receiving + s.sending + min first 1
    | _ => 0
  else 0

theorem rank_still (h : s.phase = still) (r : Nat) : rank c s (.read r) = if r = status then 527 else 526 := by
  simp only [rank, h]; rfl

theorem rank_halting (h : s.phase = halting) (r : Nat) : rank c s (.read r) = if r = control then 529 else 528 := by
  simp only [rank, h]; rfl

theorem rank_running (h : s.phase = running) (r : Nat) :
    rank c s (.read r) = if r = interrupts then 534 + s.receiving + s.sending else if r = status then 531 else 530 := by
  simp only [rank, h]; rfl

/-- This input is what the question asked for. -/
def Input.Fits : Input Job → Action → Prop
  | .register r _, .read r' => r = r'
  | .words a _ f, .load a' _ f' => a = a' ∧ f = f'
  | _, _ => False

/-- Every question in an answer has a lower rank. -/
def Below (c : Config) (n : Nat) (a : Answer) : Prop := ∀ q ∈ a.2.1, q.asks = true → rank c a.1 q < n

/-- The controller has no more queues than 8, and the rings no more than 256 descriptors each. -/
structure Few (c : Config) (s : State) : Prop where
  /-- Queues. -/
  queues : c.queues ≤ 8
  /-- Both rings. -/
  entries : c.entries ≤ 514
  /-- Requests to receive. -/
  receiving : s.receiving ≤ 256
  /-- Requests to send. -/
  sending : s.sending ≤ 256

/-- No rank is higher. -/
theorem rank_le (f : Few c s) (q : Action) : rank c s q ≤ 1046 := by
  have := f.queues; have := f.entries; have := f.receiving; have := f.sending
  unfold rank
  repeat' split
  all_goals omega

theorem below_ite {p : Prop} [Decidable p] {n : Nat} {a b : Answer} (h : p → Below c n a) (h' : ¬ p → Below c n b) :
    Below c n (if p then a else b) := by
  split
  · exact h ‹_›
  · exact h' ‹_›

theorem below_quiet {n : Nat} : Below c n (quiet s) := nofun

theorem below_down {n : Nat} : Below c n (down s) := nofun

theorem below_say {n talk : Nat} : Below c n (say c s talk) := by
  unfold say; dsimp only; intro q hq h; simp only [List.mem_singleton] at hq; subst hq; cases h

theorem below_fail {n : Nat} (h : 529 < n) : Below c n (fail c s) := by
  unfold fail; intro q hq ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · cases ha
  · cases ha
  · simp only [rank]; exact h

theorem below_decided {n : Nat} (f : c.entries ≤ 514) (h : 525 < n) : Below c n (decided c s) := by
  unfold decided
  refine below_ite (fun _ => below_quiet) fun _ => ?_
  intro q hq ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · cases ha
  · show 11 + (c.entries - 0) < n; omega

theorem below_told {n : Nat} (f : c.entries ≤ 514) (v : Nat) (h : s.phase = still → 525 < n) (h' : s.phase = running → 529 < n) :
    Below c n (told c s v) := by
  unfold told; dsimp only
  refine below_ite (fun _ => below_quiet) fun _ => ?_
  refine below_ite (fun e => below_ite (fun _ => below_fail (h' e)) fun _ => below_quiet) fun _ => ?_
  refine below_ite (fun e => ?_) fun _ => below_quiet
  repeat' first
    | with_reducible exact below_say
    | with_reducible exact below_down
    | with_reducible exact below_decided f (h e)
    | with_reducible refine below_ite (fun _ => ?_) fun _ => ?_

theorem below_rests {n : Nat} (hp : s.phase = running) (h : 531 < n) : Below c n (rests s) := by
  unfold rests; intro q hq ha
  simp only [List.mem_append] at hq
  rcases hq with hq | hq <;> split at hq <;> simp only [List.mem_singleton, List.not_mem_nil] at hq <;> subst hq
  · cases ha
  · show rank c s.settled _ < n
    have e : rank c s.settled (.read status) = 531 := by simp only [rank, State.settled, hp]; rfl
    rw [e]; exact h

theorem below_load {n a k first : Nat} (hp : s.phase = running) (h : 532 + s.receiving + s.sending + min first 1 < n) :
    Below c n (s, [.load a k first], []) := by
  intro q hq _
  simp only [List.mem_singleton] at hq; subst hq
  simp only [rank, hp]; exact h

theorem below_receive {n : Nat} (hp : s.phase = running) (h : 532 + s.receiving + s.sending < n) : Below c n (nextReceive c s) := by
  unfold nextReceive
  exact below_ite (fun _ => below_rests hp (by omega)) fun _ => below_load hp h

theorem below_send {n : Nat} (hp : s.phase = running) (h : 533 + s.receiving + s.sending < n) : Below c n (nextSend c s) := by
  unfold nextSend
  exact below_ite (fun _ => below_receive hp (by omega)) fun _ => below_load hp (by omega)

theorem Below.after {n : Nat} {a : Answer} {l : List Action} {news : List (News Job)} (h : Below c n a) (hl : ∀ q ∈ l, q.asks = false) :
    Below c n (a.after l news) := by
  intro q hq ha
  rcases List.mem_append.mp hq with hq | hq
  · rw [hl q hq] at ha; cases ha
  · exact h q hq ha

/-- **A chain of questions ends.** The answer to a question leads to one of a lower rank, or to none. So a call has at most 1047
questions, whatever the answers are. -/
theorem questions_end (f : Few c s) {i : Input Job} {q : Action} (h : Input.Fits i q) : Below c (rank c s q) (step c s i) := by
  have := f.queues; have := f.entries
  cases i with
  | submit | time => exact h.elim
  | words a ws first =>
    cases q with
    | load a' n first' =>
      obtain ⟨rfl, rfl⟩ := h
      show Below c _ (loaded c s a ws first)
      unfold loaded
      split
      · refine below_ite (fun _ => below_quiet) fun hp => ?_
        have hp : s.phase = running := by simpa using hp
        have e : rank c s (.load a n first) = 532 + s.receiving + s.sending + min first 1 := by simp only [rank, hp]; rfl
        rw [e]
        refine below_ite (fun h => ?_) fun _ => below_ite (fun h => ?_) fun _ => below_quiet
        · obtain ⟨rfl, h0, -⟩ := h
          refine below_ite (fun _ => below_receive hp (by omega)) fun _ => below_ite (fun _ => below_fail (by omega)) fun _ => ?_
          refine Below.after (below_send hp ?_) nofun
          show 533 + s.receiving + (s.sending - 1) < _; omega
        · obtain ⟨rfl, h0, -⟩ := h
          refine below_ite (fun _ => below_rests hp (by omega)) fun _ => ?_
          refine Below.after (below_receive hp ?_) (by intro q hq; simp only [List.mem_singleton] at hq; subst hq; rfl)
          show 532 + (s.receiving - 1) + s.sending < _; omega
      · exact below_quiet
    | _ => exact h.elim
  | register r v =>
    cases q with
    | read r' =>
      obtain rfl : r = r' := h
      show Below c _ (heard c s r v)
      unfold heard
      refine below_ite (fun e => ?_) fun _ => below_ite (fun e => ?_) fun _ => below_ite (fun e => ?_) fun _ => below_ite (fun e => ?_) fun _ =>
        below_ite (fun e => ?_) fun _ => below_quiet
      all_goals subst e
      · unfold ready
        refine below_ite (fun hp => ?_) fun _ => below_ite (fun hp => ?_) fun _ => below_ite (fun hp => ?_) fun _ => below_ite (fun hp => ?_) fun _ => below_quiet
        · refine below_ite (fun _ => below_quiet) fun _ => below_ite (fun _ => ?_) fun _ => below_say
          intro q hq _; simp only [ask, List.mem_singleton] at hq; subst hq
          show rank c s _ < rank c s _
          rw [rank_still hp, rank_still hp]; decide
        · have e : rank c s (.read status) = 11 + (c.entries - s.step) := by simp only [rank, hp]; rfl
          rw [e]
          refine below_ite (fun hs => ?_) fun hs => ?_
          · intro q hq ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · cases ha
            · have : rank c { s with step := s.step + 1 } (.read status) = 11 + (c.entries - (s.step + 1)) := by simp only [rank, hp]; rfl
              rw [this]; omega
          · intro q hq ha; simp only [ask, List.mem_singleton] at hq; subst hq
            show 2 + (c.queues - 0) < _; omega
        · have e : rank c s (.read status) = 2 + (c.queues - s.step) := by simp only [rank, hp]; rfl
          rw [e]
          refine below_ite (fun hs => ?_) fun hs => ?_
          · intro q hq ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl
            · cases ha
            · cases ha
            · cases ha
            · have : rank c { s with step := s.step + 1 } (.read status) = 2 + (c.queues - (s.step + 1)) := by simp only [rank, hp]; rfl
              rw [this]; omega
          · intro q hq ha
            have : q = .read interrupts := by
              simp only [Config.lasts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with hq | rfl | rfl | rfl | rfl | rfl
              · split at hq
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> cases ha
                · cases hq
              all_goals first | rfl | cases ha
            subst this
            have : rank c { s with step := c.queues + 1 } (.read interrupts) = 1 := by simp only [rank, hp]; rfl
            rw [this]; omega
        · dsimp only
          refine below_ite (fun _ => below_quiet) fun _ => below_ite (fun _ => ?_) fun _ => ?_
          · intro q hq _; simp only [ask, List.mem_singleton] at hq; subst hq
            show rank c (State.settled _) _ < rank c s _
            rw [rank_running hp, rank_running (by exact hp)]; simp [interrupts, management, status]
          · intro q hq ha; simp only [List.mem_singleton] at hq; subst hq; cases ha
      · unfold interrupted
        refine below_ite (fun _ => ?_) fun _ => below_ite (fun hp => ?_) fun _ => below_quiet
        · intro q hq ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> cases ha
        · have e : rank c s (.read interrupts) = 534 + s.receiving + s.sending := by simp only [rank, hp]; rfl
          rw [e]
          refine below_ite (fun _ => below_fail (by omega)) fun _ => Below.after (below_send hp (by omega)) ?_
          intro q hq; split at hq
          · cases hq
          · simp only [List.mem_singleton] at hq; subst hq; rfl
      · refine below_told f.entries v (fun hp => ?_) fun hp => ?_ 
        · rw [rank_still hp]; decide
        · rw [rank_running hp]; simp [interrupts, management, status]
      · refine below_ite (fun hp => below_ite (fun _ => ?_) fun _ => below_quiet) fun _ => below_quiet
        intro q hq _; simp only [ask, List.mem_singleton] at hq; subst hq
        show rank c { s with step := 1 } _ < rank c s _
        rw [rank_halting hp, rank_halting (by exact hp)]; decide
      · unfold halted
        refine below_ite (fun hp => below_ite (fun _ => below_quiet) fun _ => ?_) fun _ => below_quiet
        intro q hq ha
        have : q = .read status := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with (rfl | hq) | rfl
          · cases ha
          · split at hq
            · simp only [List.mem_singleton] at hq; subst hq; cases ha
            · cases hq
          · rfl
        subst this
        have e : rank c s (.read transmitStatus) = 528 := by rw [rank_halting hp.1]; decide
        rw [e]
        have e : ∀ s' : State, s'.phase = still → rank c s' (.read status) = 527 := fun s' h => by simp only [rank, h]; rfl
        rw [e _ rfl]; decide
    | _ => exact h.elim

end OdoDrive.Gem
