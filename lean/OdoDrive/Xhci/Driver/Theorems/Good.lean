-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Trace

/-!
# What the xHCI driver knows between two calls

`Good` ties the driver's memory to what happened and to the loans that are open. It has one line for each fact that a
later step uses. The event ring stands apart (`Turned`), because an event is read before the driver acts on it and
counted after.
-/

namespace OdoDrive.Xhci

/-- The driver of the promises. -/
abbrev driver : Driver := host.driver

/-- The first cell of the ring of a lane. -/
def cellOf (slot lane : Nat) : Nat := 256 * slot + 192 + 4 * lane

/-- A lane's loan: the lane has this request, and the entry of its ring that names the buffer was written. -/
structure Lent (c : Config) (t : Trace) (slot lane : Nat) (l : Lane) (x : Loan Work) : Prop where
  /-- There is such a lane. -/
  place : 1 ≤ slot ∧ slot ≤ c.slots ∧ lane < 3
  /-- The ticket is the loan's. -/
  ticket : l.ticket = x.ticket
  /-- It was taken before now. -/
  before : x.trace <:+ t
  /-- Its request. Only the control endpoint has a setup packet. -/
  request : ∃ setup data, x.request = .transfer slot lane setup data ∧ (setup = none ↔ lane ≠ 0) ∧
    match data with
    | none => l.length = 0
    | some b => b.start = (c.share slot lane).start ∧ 1 ≤ b.length ∧ b.length ≤ shareLength lane ∧ l.length = b.length ∧
        Holds c t (cellOf slot lane + if lane = 0 then 1 else 0) [low b.start, high b.start, b.length]

/-- What the lane with this number has to do with the loan of the same number. -/
def Lane.Has (c : Config) (t : Trace) (k : Nat) (l : Lane) (x : Option (Loan Work)) : Prop :=
  if l.mode = 2 then ∃ y, x = some y ∧ y.over = false ∧ Lent c t (k / 4) (k % 4) l y
  else if l.mode = 5 then ∃ y, x = some y ∧ y.over = true ∧ Lent c t (k / 4) (k % 4) l y
  else x = none

theorem has_busy {c : Config} {t : Trace} {k : Nat} {l : Lane} {x : Option (Loan Work)} (h : l.mode = 2) :
    l.Has c t k x ↔ ∃ y, x = some y ∧ y.over = false ∧ Lent c t (k / 4) (k % 4) l y := by
  unfold Lane.Has; rw [ite_eq_left h]

theorem has_dead {c : Config} {t : Trace} {k : Nat} {l : Lane} {x : Option (Loan Work)} (h : l.mode = 5) :
    l.Has c t k x ↔ ∃ y, x = some y ∧ y.over = true ∧ Lent c t (k / 4) (k % 4) l y := by
  unfold Lane.Has; rw [ite_eq_right (by omega), ite_eq_left h]

theorem has_none {c : Config} {t : Trace} {k : Nat} {l : Lane} {x : Option (Loan Work)} (h : l.mode ≠ 2)
    (h' : l.mode ≠ 5) : l.Has c t k x ↔ x = none := by
  unfold Lane.Has; rw [ite_eq_right h, ite_eq_right h']

/-- A request without buffers that is open since before the end of its time. -/
structure Small (c : Config) (ticket due : Nat) (x : Loan Work) : Prop where
  /-- The caller was not told anything yet. -/
  over : x.over = false
  /-- The ticket. -/
  same : x.ticket = ticket
  /-- It has no buffers. -/
  buffers : x.request.buffers = []
  /-- It ends in time. -/
  ends : due ≤ x.time + c.limit

/-- What holds between two calls, but for the event ring. -/
structure Good (c : Config) (s : State) (t : Trace) (time : Nat) (loans : Loans Work) : Prop where
  /-- The driver knows the time. -/
  now : s.now = time
  /-- The rules of the main theorem were kept. -/
  kept : t.Kept (Allows c)
  /-- What the controller said of itself was read. -/
  told : Told c t
  /-- Its ports have numbers of one byte. -/
  ports : ∀ p ∈ c.ports, p ≤ 255
  /-- Cycle bits are bits. -/
  cycles : s.cycle ≤ 1 ∧ ∀ k, (s.lanes k).cycle ≤ 1
  /-- Work is open only while the controller runs. -/
  idle : s.phase ≠ running → s.work = 0
  /-- A controller that is to stand still was told so. -/
  still : s.phase = halting ∨ s.phase = off → ∀ v, Register t usbCommand v → v = 0
  /-- After a reset, its registers hold nothing. -/
  zero : resetting ≤ s.phase → s.phase ≤ filling → ∀ r v, r ≠ usbCommand → Register t r v → v = 0
  /-- Lanes that are closed when the controller stands still stay so, and no other has a request afterwards. -/
  shut : (s.phase = halting → ∀ k, k < s.step → (s.lanes k).mode = 0) ∧
    (s.phase ≠ halting → s.phase ≠ running → ∀ k,
      (s.lanes k).mode ≠ 2 ∧ (s.lanes k).mode ≠ 3 ∧ (s.lanes k).mode ≠ 5)
  /-- The memory is filled from its beginning. -/
  partly : s.phase = filling → s.step ≤ c.fills ∧ FilledTo c t (4 * s.step) ∧
    ∀ j, j < 32 → 160 + j < 4 * s.step → Seen t (c.event j) false
  /-- And then all of it is. -/
  filled : s.phase = starting ∨ s.phase = running → Filled c t
  /-- Commands and resets of ports. -/
  small : if s.work = 1 ∨ s.work = 2 ∨ s.work = 4 then ∃ x, loans 0 = some x ∧ Small c s.ticket s.due x else loans 0 = none
  /-- There is no slot 0. -/
  nowhere : (s.lanes 0).mode = 0
  /-- Transfers. -/
  lanes : ∀ k, 1 ≤ k → (s.lanes k).Has c t k (loans k)
  /-- A control transfer is the work that has a limit. -/
  control : (s.work = 5 → 1 ≤ s.slot ∧ (s.lanes (4 * s.slot)).mode = 2 ∧
      ∀ x, loans (4 * s.slot) = some x → s.due ≤ x.time + c.limit) ∧
    ∀ slot, (s.lanes (4 * slot)).mode = 2 → s.work = 5 ∧ s.slot = slot
  /-- So is one that waits for the device to confirm it. -/
  settling : (s.work = 6 → 1 ≤ s.slot ∧ (s.lanes (4 * s.slot)).mode = 3) ∧
    ∀ k, (s.lanes k).mode = 3 → s.work = 6 ∧ k = 4 * s.slot
  /-- The command that is open is the one in the ring. -/
  command : (s.work = 1 ∨ s.work = 2 → 9 ≤ s.kind ∧ s.kind ≤ 13 ∧ s.slot ≤ c.slots ∧ (s.kind ≠ 9 → 1 ≤ s.slot) ∧
      (s.kind = 12 → s.shape.first.good ∧ (s.shape.second.number = 0 ∨ s.shape.second.good)) ∧
      (s.kind = 11 → (s.lanes (4 * s.slot)).mode = 0) ∧
      (s.kind = 12 → (s.lanes (4 * s.slot + 1)).mode = 0 ∧ (s.lanes (4 * s.slot + 2)).mode = 0)) ∧
    (s.work = 1 → ∃ cycle a b d, cycle ≤ 1 ∧ Holds c t 128 [a, b, d, last s.kind 0 cycle + 2 ^ 24 * s.slot])

/-- The event ring: which events the driver has seen, by their cycle bits. -/
structure Turned (c : Config) (t : Trace) (turn lap : Nat) : Prop where
  /-- There is such an event. -/
  small : turn < 32
  /-- The cycle bit is a bit. -/
  cycle : lap ≤ 1
  /-- Those before it were seen in this round, and the others in the one before. -/
  seen : ∀ j, j < 32 → Seen t (c.event j) (if j < turn then lap = 1 else lap = 0)

/-- What the whole memory of the driver means. -/
structure Inv (c : Config) (s : State) (t : Trace) (time : Nat) (said : List (Said Work)) (loans : Loans Work) :
    Prop where
  /-- Most of it. -/
  good : Good c s t time loans
  /-- The event ring. -/
  turned : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap
  /-- The news. -/
  book : ∃ n, n ≤ 256 * s.serial ∧ Book driver c said n loans

/-! ## News -/

/-- This news follows, and changes the loans in this way. Tickets that are given out are at least `n`. -/
inductive Says (c : Config) (t : Trace) (time : Nat) : Nat → Loans Work → List (News Work) → Nat → Loans Work → Prop where
  /-- Nothing. -/
  | nil {n : Nat} {l : Loans Work} : Says c t time n l [] n l
  /-- A request was taken. -/
  | takes {n n' : Nat} {l l' : Loans Work} {rest : List (News Work)} (key ticket : Nat) (q : Work) : l key = none →
      n ≤ ticket → (∀ s ∈ q.buffers, ∃ b ∈ c.memory.grant.buffers, s.Within b) → q.buffers.Pairwise Span.Apart →
      (∀ j x, l j = some x → ∀ s ∈ q.buffers, ∀ s' ∈ x.request.buffers, s.Apart s') →
      Says c t time (ticket + 1) (l.set key (some ⟨ticket, q, t, time, false⟩)) rest n' l' →
      Says c t time n l (.accepted ticket q :: rest) n' l'
  /-- One was refused. -/
  | refuses {n n' : Nat} {l l' : Loans Work} {rest : List (News Work)} (q : Work) : Says c t time n l rest n' l' →
      Says c t time n l (.refused q :: rest) n' l'
  /-- One is over. -/
  | ends {n n' : Nat} {l l' : Loans Work} {rest : List (News Work)} (key : Nat) (x : Loan Work) (moved : Option Nat) :
      l key = some x → x.over = false →
      (∀ m, moved = some m → m ≤ (x.request.buffers.map (·.length)).sum ∧ x.Free driver t) →
      Says c t time n (l.set key (some { x with over := true })) rest n' l' →
      Says c t time n l (.finished x.ticket moved :: rest) n' l'
  /-- Its buffers come back. -/
  | returns {n n' : Nat} {l l' : Loans Work} {rest : List (News Work)} (key : Nat) (x : Loan Work) :
      l key = some x → x.over = true → x.Free driver t → Says c t time n (l.set key none) rest n' l' →
      Says c t time n l (.returned x.ticket :: rest) n' l'

theorem said_cons {c : Config} {n : Nat} {l : Loans Work} (x : Said Work) (a b : List (Said Work))
    (h : Book driver c (a.reverse ++ x :: b) n l) : Book driver c ((x :: a).reverse ++ b) n l := by
  have e : (x :: a).reverse ++ b = a.reverse ++ x :: b := by simp
  exact e ▸ h

theorem Says.book {c : Config} {t : Trace} {time n n' : Nat} {l l' : Loans Work} {news : List (News Work)}
    (h : Says c t time n l news n' l') {said : List (Said Work)} (b : Book driver c said n l) :
    Book driver c ((news.map fun x => ⟨t, time, x⟩).reverse ++ said) n' l' := by
  induction h generalizing said with
  | nil => exact b
  | takes key ticket q h1 h2 h3 h4 h5 _ ih =>
    exact said_cons _ _ _ (ih (Book.takes (d := driver) key ticket q t time b h1 h2 h3 h4 h5))
  | refuses q _ ih =>
    exact said_cons _ _ _ (ih (Book.refuses (d := driver) q t time b))
  | ends key x moved h1 h2 h3 _ ih =>
    exact said_cons _ _ _ (ih (Book.ends (d := driver) key x moved t time b h1 h2 h3))
  | returns key x h1 h2 h3 _ ih =>
    exact said_cons _ _ _ (ih (Book.returns (d := driver) key x t time b h1 h2 h3))

theorem Says.append {c : Config} {t : Trace} {time n n' n'' : Nat} {l l' l'' : Loans Work} {a b : List (News Work)}
    (h : Says c t time n l a n' l') (h' : Says c t time n' l' b n'' l'') : Says c t time n l (a ++ b) n'' l'' := by
  induction h with
  | nil => exact h'
  | takes key ticket q h1 h2 h3 h4 h5 _ ih => exact .takes key ticket q h1 h2 h3 h4 h5 (ih h')
  | refuses q _ ih => exact .refuses q (ih h')
  | ends key x moved h1 h2 h3 _ ih => exact .ends key x moved h1 h2 h3 (ih h')
  | returns key x h1 h2 h3 _ ih => exact .returns key x h1 h2 h3 (ih h')

theorem Loans.set_set {R : Type} (l : Loans R) (key : Nat) (x y : Option (Loan R)) :
    (l.set key x).set key y = l.set key y := by
  funext k; unfold Loans.set; split <;> rfl

theorem Loans.set_same {R : Type} {l : Loans R} {key : Nat} {x : Option (Loan R)} (h : l key = x) : l.set key x = l := by
  funext k; unfold Loans.set; split
  · next e => rw [e, h]
  · rfl

/-- A request is over, and its buffers come back at once. -/
theorem says_closed {c : Config} {t : Trace} {time n : Nat} {l : Loans Work} {key : Nat} {x : Loan Work}
    {moved : Option Nat} (h : l key = some x) (h1 : x.over = false) (h2 : x.Free driver t)
    (h3 : ∀ m, moved = some m → m ≤ (x.request.buffers.map (·.length)).sum) :
    Says c t time n l (closed x.ticket moved) n (l.set key none) := by
  refine .ends key x moved h h1 (fun m e => ⟨h3 m e, h2⟩) ?_
  refine .returns (x := { x with over := true }) key (Loans.set_self ..) rfl h2 ?_
  rw [Loans.set_set]; exact .nil

/-- A request without buffers has none that could be in use. -/
theorem free_none {x : Loan Work} (h : x.request.buffers = []) (t : Trace) : x.Free driver t := by
  intro s hs
  have : s ∈ x.request.buffers := hs
  rw [h] at this; cases this

/-- The controller has shown right now that it is done with these buffers. -/
theorem free_now {x : Loan Work} {e : Event} {t : Trace} (h : x.trace <:+ t)
    (d : ∀ s ∈ x.request.buffers, hardware.Done e t s) : x.Free driver (e :: t) :=
  fun s hs => ⟨[], e, t, rfl, h, d s hs, nofun⟩

/-! ## What a step gives -/

/-- The step says what follows, and leaves the driver in order. `t` is the trace with what it was told. -/
def Goes (c : Config) (t : Trace) (time n : Nat) (loans : Loans Work) (a : Answer) : Prop :=
  ∃ n' loans', Says c t time n loans a.2.2 n' loans' ∧ (n ≤ 256 * a.1.serial → n' ≤ 256 * a.1.serial) ∧
    Good c a.1 (added a.2.1 ++ t) time loans'

variable {c : Config} {s : State} {t t' : Trace} {time n : Nat} {loans : Loans Work}

theorem Lent.keeps {P : Nat → Prop} {slot lane : Nat} {l l' : Lane} {x : Loan Work} (h : Lent c t slot lane l x)
    (k : Keeps c P t t') (hp : ¬ P (cellOf slot lane + if lane = 0 then 1 else 0))
    (hl : l'.ticket = l.ticket ∧ l'.length = l.length) : Lent c t' slot lane l' x := by
  obtain ⟨setup, data, h1, h2, h3⟩ := h.request
  refine ⟨h.place, hl.1.trans h.ticket, h.before.trans k.more, setup, data, h1, h2, ?_⟩
  cases data with
  | none => exact hl.2.trans h3
  | some b => exact ⟨h3.1, h3.2.1, h3.2.2.1, hl.2.trans h3.2.2.2.1, k.holds _ _ (by simp) hp h3.2.2.2.2⟩

theorem Lane.Has.keeps {P : Nat → Prop} {k : Nat} {l : Lane} {x : Option (Loan Work)} (h : l.Has c t k x)
    (kp : Keeps c P t t') (hp : 1 ≤ k / 4 → k / 4 ≤ c.slots → k % 4 < 3 → ¬ P (cellOf (k / 4) (k % 4) + if k % 4 = 0 then 1 else 0)) :
    l.Has c t' k x := by
  by_cases h2 : l.mode = 2
  · rw [has_busy h2] at h ⊢
    obtain ⟨y, h1, h2', h3⟩ := h; exact ⟨y, h1, h2', h3.keeps kp (hp h3.place.1 h3.place.2.1 h3.place.2.2) ⟨rfl, rfl⟩⟩
  · by_cases h5 : l.mode = 5
    · rw [has_dead h5] at h ⊢
      obtain ⟨y, h1, h2', h3⟩ := h; exact ⟨y, h1, h2', h3.keeps kp (hp h3.place.1 h3.place.2.1 h3.place.2.2) ⟨rfl, rfl⟩⟩
    · rw [has_none h2 h5] at h ⊢; exact h

/-- Cells that no loan needs, and the command ring only when no command is open. -/
def Spare (c : Config) (s : State) (P : Nat → Prop) : Prop :=
  ∀ i, P i → (i = 128 → s.work ≠ 1) ∧ (256 ≤ i → i / 256 ≤ c.slots → i % 256 < 192)

/-- **Nothing but fine actions happened,** in cells that no loan needs. The driver's memory is as it was, but for what
no fact is about. -/
theorem Good.keeps {P : Nat → Prop} (g : Good c s t time loans) (k : Keeps c P t t')
    (hp : Spare c s P) (hr : s.phase = running) : Good c s t' time loans where
  now := g.now
  kept := k.kept g.kept
  told := k.told g.told
  ports := g.ports
  cycles := g.cycles
  idle := g.idle
  still h := by rw [hr] at h; rcases h with h | h <;> cases h
  zero h h' := by rw [hr] at h'; exact absurd h' (by decide)
  shut := g.shut
  partly h := by rw [hr] at h; cases h
  filled h := k.filled _ (g.filled h)
  small := g.small
  nowhere := g.nowhere
  lanes i hi := (g.lanes i hi).keeps k fun h1 h2 h3 hx => by have := (hp _ hx).2; unfold cellOf at this; split at this <;> omega
  control := g.control
  settling := g.settling
  command := ⟨g.command.1, fun h => by
    obtain ⟨cy, a, b, d, h1, h2⟩ := g.command.2 h
    exact ⟨cy, a, b, d, h1, k.holds _ _ (by simp) (fun hx => (hp _ hx).1 rfl h) h2⟩⟩

end OdoDrive.Xhci
