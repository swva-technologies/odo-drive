-- SPDX-License-Identifier: MIT
import OdoDrive.Nvme.Driver.Theorems.Lists

/-!
# A chain of questions ends

An answer of the controller can lead to another question. Here each question gets a rank, and the next one
always has a lower one. So the caller gets control back after a fixed number of steps, whatever the controller says.
-/

namespace OdoDrive.Nvme

variable {c : Config} {s : State}

/-- How many requests are open. -/
def taken (c : Config) (s : State) : Nat := (c.keys s s.since).length

theorem taken_le (c : Config) (s : State) : taken c s ≤ c.depth := by
  have := List.length_filter_le (fun key => decide (s.since < (s.slots key).mark)) (List.range c.depth)
  rw [List.length_range] at this; exact this

/-- How far a question is from the end, at most. -/
def rank (c : Config) (s : State) (question : Action) : Nat :=
  if s.phase = running then
    match question with
    | .read _ => 3 + taken c s
    | _ => 2 + taken c s
  else if s.phase = asking then 3 + (8 - s.step)
  else if s.phase = halting then 1
  else 2

/-- **No rank is higher.** -/
theorem rank_le (q : Action) : rank c s q ≤ 11 + c.depth := by
  have := taken_le c s
  unfold rank
  repeat' split
  all_goals omega

/-- This input is what the question asked for. -/
def Input.Fits : Input Job → Action → Prop
  | .register r _, .read r' => r = r'
  | .words a _ f, .load a' _ f' => a = a' ∧ f = f'
  | _, _ => False

/-- Every question in an answer has a lower rank. -/
def Below (c : Config) (n : Nat) (a : Answer) : Prop := ∀ q ∈ a.2.1, q.asks = true → rank c a.1 q < n

theorem below_ite {p : Prop} [Decidable p] {n : Nat} {a b : Answer} (h : p → Below c n a) (h' : ¬ p → Below c n b) :
    Below c n (if p then a else b) := by
  split
  · exact h ‹_›
  · exact h' ‹_›

theorem below_none {n : Nat} {a : Answer} (h : ∀ q ∈ a.2.1, q.asks = false) : Below c n a := fun q hq ha => by
  rw [h q hq] at ha; cases ha

theorem below_quiet {n : Nat} : Below c n (quiet s) := nofun
theorem below_send {n k step : Nat} : Below c n (send c s k step) := below_none (by unfold send Config.heard; split <;> simp [Action.asks])
theorem below_refuse {n found : Nat} : Below c n (refuse s found) := below_none (by simp [refuse, Action.asks])

theorem below_fail {n : Nat} (h : 1 < n) : Below c n (fail c s) := by
  intro q hq ha
  simp only [fail, halt, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · cases ha
  · exact h

/-- One question, in the talk. -/
theorem below_look {n : Nat} {s' : State} (hp : s'.phase = asking) (h : 3 + (8 - s'.step) < n) : Below c n (s', [c.looks s'], []) := by
  intro q hq _
  simp only [List.mem_singleton] at hq
  subst hq
  unfold rank
  rw [ite_eq_right (by rw [hp]; decide), ite_eq_left hp]; exact h

theorem filter_less {p q : Nat → Bool} {a : Nat} (ha : p a = true) (ha' : q a = false) (h : ∀ x, q x = true → p x = true) :
    ∀ l : List Nat, (l.filter q).length ≤ (l.filter p).length ∧ (a ∈ l → (l.filter q).length < (l.filter p).length)
  | [] => ⟨Nat.le_refl _, nofun⟩
  | b :: l => by
    obtain ⟨h1, h2⟩ := filter_less ha ha' h l
    simp only [List.filter_cons]
    constructor
    · split
      · next e => rw [ite_eq_left (h b e)]; simp only [List.length_cons]; omega
      · split <;> (try simp only [List.length_cons]) <;> omega
    · intro m
      rcases List.mem_cons.mp m with rfl | m
      · rw [ite_eq_left ha, ite_eq_right (by rw [ha']; decide)]; simp only [List.length_cons]; omega
      · have := h2 m
        split
        · next e => rw [ite_eq_left (h b e)]; simp only [List.length_cons]; omega
        · split <;> (try simp only [List.length_cons]) <;> omega

/-- One request fewer is open when one is over. -/
theorem taken_less {key head turn : Nat} (hk : key < c.depth) (h : s.Taken key) (x : Slot) :
    taken c { s.put key { x with mark := 0 } with head, turn, owed := 1 } < taken c s := by
  unfold taken Config.keys State.put
  refine (filter_less (a := key) ?_ ?_ ?_ _).2 (List.mem_range.mpr hk)
  · exact decide_eq_true h
  · simp
  · intro y hy
    simp only [decide_eq_true_eq] at hy ⊢
    split at hy
    · exact absurd hy (Nat.not_lt_zero _)
    · exact hy

theorem below_answered {n : Nat} (hp : s.phase = asking) (h : 3 + (8 - s.step) ≤ n) (hs : s.step < 8) (a b : Nat) :
    Below c n (answered c s a b) := by
  unfold answered
  refine below_ite (fun _ => below_quiet) fun _ => below_ite (fun _ => below_fail (by omega)) fun _ => below_ite (fun _ => ?_) fun _ =>
    below_ite (fun _ => below_none (by simp [Action.asks])) fun _ => below_send
  exact below_look (s' := { s with step := s.step + 1 }) hp (by show 3 + (8 - (s.step + 1)) < n; omega)

theorem below_talked {n : Nat} (hp : s.phase = asking) (h : 3 + (8 - s.step) ≤ n) (hs : s.step < 8) (ws : List Nat) :
    Below c n (talked c s ws) := by
  have f : Below c n (fail c s) := below_fail (by omega)
  unfold talked
  refine below_ite (fun _ => ?_) fun _ => below_ite (fun h3 => ?_) fun _ => below_ite (fun _ => ?_) fun _ => ?_
  · split
    · exact below_send
    · exact f
  · split
    · refine below_ite (fun _ => below_refuse) fun _ => ?_
      exact below_look (s' := { s with step := 4, blocks := _, found := _ }) hp (by show 3 + (8 - 4) < n; omega)
    · exact f
  · split
    · exact below_ite (fun _ => below_send) fun _ => below_refuse
    · exact f
  · split
    · exact below_answered hp h hs _ _
    · exact f

theorem below_next {n : Nat} {s' : State} (hp : s'.phase = running) (h : 2 + taken c s' < n) : Below c n (s', [c.next s'], []) := by
  intro q hq _
  simp only [List.mem_singleton] at hq
  subst hq
  unfold rank
  rw [ite_eq_left hp]; exact h

theorem below_completed (hp : s.phase = running) (a b : Nat) : Below c (2 + taken c s) (completed c s a b) := by
  unfold completed
  refine below_ite (fun _ => below_ite (fun _ => below_none (by simp [Action.asks])) fun _ => below_quiet) fun _ => below_ite (fun h => ?_) fun _ =>
    below_fail (by omega)
  intro q hq ha
  rcases List.mem_append.mp hq with hq | hq
  · exfalso
    split at hq
    · simp only [List.mem_singleton] at hq; subst hq; cases ha
    · cases hq
  · have := taken_less (head := c.after s.head) (turn := if s.head + 1 = c.depth then 1 - s.turn else s.turn) h.2.1 h.2.2 (s.slots (bits b 0 16))
    exact below_next (c := c) (n := 2 + taken c s) (s' := { s.put (bits b 0 16) { s.slots (bits b 0 16) with mark := 0 } with
      head := c.after s.head, turn := if s.head + 1 = c.depth then 1 - s.turn else s.turn, owed := 1 }) hp (Nat.add_lt_add_left this 2) q hq ha

/-- **A chain of questions ends.** The answer to a question leads to one of a lower rank, or to none. So a call has at most
`12 + c.depth` questions, whatever the answers are. -/
theorem questions_end (hs : s.phase = asking → s.step < 8) {i : Input Job} {q : Action} (h : Input.Fits i q) :
    Below c (rank c s q) (step c s i) := by
  cases i with
  | submit | time => exact h.elim
  | words a ws first =>
    cases q with
    | load a' n first' =>
      show Below c _ (loaded c s a ws first)
      unfold loaded
      refine below_ite (fun hp => ?_) fun hr => below_ite (fun hp => ?_) fun ha => below_ite (fun hp => ?_) fun _ => below_quiet
      · have e : rank c s (.load a' n first') = 2 + taken c s := by unfold rank; rw [ite_eq_left hp]
        rw [e]
        refine below_ite (fun _ => ?_) fun _ => below_fail (by omega)
        split
        · exact below_completed hp _ _
        · exact below_fail (by omega)
      · have e : rank c s (.load a' n first') = 3 + (8 - s.step) := by unfold rank; rw [ite_eq_right hr, ite_eq_left hp]
        rw [e]
        exact below_ite (fun _ => below_talked hp (Nat.le_refl _) (hs hp) _) fun _ => below_fail (by omega)
      · have e : rank c s (.load a' n first') = 2 := by
          unfold rank; rw [ite_eq_right hr, ite_eq_right ha, ite_eq_right (by rcases hp with h | h <;> rw [h] <;> decide)]
        rw [e]
        exact below_fail (by decide)
    | _ => exact h.elim
  | register r v =>
    cases q with
    | read r' =>
      show Below c _ (heard c s r v)
      unfold heard
      refine below_ite (fun _ => below_quiet) fun _ => below_ite (fun hp => ?_) fun _ => below_ite (fun hp => ?_) fun _ =>
        below_ite (fun hp => ?_) fun _ => below_quiet
      · exact below_ite (fun _ => below_quiet) fun _ => nofun
      · have e : rank c s (.read r') = 2 := by
          unfold rank; rw [ite_eq_right (by rw [hp]; decide), ite_eq_right (by rw [hp]; decide), ite_eq_right (by rw [hp]; decide)]
        rw [e]
        exact below_ite (fun _ => below_fail (by decide)) fun _ => below_ite (fun _ => below_send) fun _ => below_quiet
      · have e : rank c s (.read r') = 3 + taken c s := by unfold rank; rw [ite_eq_left hp]
        rw [e]
        exact below_ite (fun _ => below_fail (by omega)) fun _ => below_next hp (by omega)
    | _ => exact h.elim

end OdoDrive.Nvme
