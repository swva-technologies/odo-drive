-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# Requests, tickets and lent buffers, for every driver

Six of the promises in `Driver.Promise` are about the news alone: what was accepted, what ended and which buffers
came back. This file proves them once. `Book` says which news may follow which: a driver keeps loans, each at a
place of its own, takes a request only for an empty place, ends it once, and then gives its buffers back once.
A driver shows that each piece of its news goes on with its book. `Book.promises` gives the rest.
-/

namespace OdoDrive

variable {d : Driver} {c : d.Config}

/-- A request whose buffers are lent. -/
structure Loan (Request : Type) where
  /-- Its ticket. -/
  ticket : Nat
  /-- The request. -/
  request : Request
  /-- What had happened when it was taken. -/
  trace : Trace
  /-- When that was. -/
  time : Nat
  /-- Whether the caller was told that it is over. -/
  over : Bool

/-- The loans of a driver, by their places. -/
abbrev Loans (Request : Type) : Type := Nat → Option (Loan Request)

/-- Something else at one place. -/
def Loans.set {Request : Type} (l : Loans Request) (key : Nat) (x : Option (Loan Request)) : Loans Request :=
  fun k => if k = key then x else l k

theorem Loans.set_self {Request : Type} (l : Loans Request) (key : Nat) (x : Option (Loan Request)) :
    l.set key x key = x := by simp [Loans.set]

theorem Loans.set_other {Request : Type} (l : Loans Request) {key k : Nat} (x : Option (Loan Request))
    (h : k ≠ key) : l.set key x k = l k := by simp [Loans.set, h]

/-- The controller has shown that it is done with the buffers of a loan. -/
def Loan.Free (d : Driver) (c : d.Config) (l : Loan d.Request) (t : Trace) : Prop :=
  ∀ s ∈ d.buffers l.request, (d.hardware c).Released l.trace t s

/-- The news so far is in order, all tickets are below a number, and these loans are open. -/
inductive Book (d : Driver) (c : d.Config) : List (Said d.Request) → Nat → Loans d.Request → Prop where
  /-- At the start. -/
  | empty : Book d c [] 0 fun _ => none
  /-- A request is taken, for an empty place. -/
  | takes {said : List (Said d.Request)} {n : Nat} {loans : Loans d.Request} (key ticket : Nat)
      (q : d.Request) (t : Trace) (time : Nat) : Book d c said n loans → loans key = none → n ≤ ticket →
      (∀ s ∈ d.buffers q, ∃ b ∈ (d.memory c).grant.buffers, s.Within b) →
      (d.buffers q).Pairwise Span.Apart →
      (∀ j l, loans j = some l → ∀ s ∈ d.buffers q, ∀ s' ∈ d.buffers l.request, s.Apart s') →
      Book d c (⟨t, time, .accepted ticket q⟩ :: said) (ticket + 1) (loans.set key (some ⟨ticket, q, t, time, false⟩))
  /-- One is refused. -/
  | refuses {said : List (Said d.Request)} {n : Nat} {loans : Loans d.Request} (q : d.Request) (t : Trace)
      (time : Nat) : Book d c said n loans → Book d c (⟨t, time, .refused q⟩ :: said) n loans
  /-- One is over. -/
  | ends {said : List (Said d.Request)} {n : Nat} {loans : Loans d.Request} (key : Nat) (l : Loan d.Request)
      (moved : Option Nat) (t : Trace) (time : Nat) : Book d c said n loans → loans key = some l → l.over = false →
      (∀ m, moved = some m → m ≤ ((d.buffers l.request).map (·.length)).sum ∧ l.Free d c t) →
      Book d c (⟨t, time, .finished l.ticket moved⟩ :: said) n (loans.set key (some { l with over := true }))
  /-- Its buffers come back. -/
  | returns {said : List (Said d.Request)} {n : Nat} {loans : Loans d.Request} (key : Nat) (l : Loan d.Request)
      (t : Trace) (time : Nat) : Book d c said n loans → loans key = some l → l.over = true → l.Free d c t →
      Book d c (⟨t, time, .returned l.ticket⟩ :: said) n (loans.set key none)

namespace Tickets

variable {Request : Type}

/-- The ticket in the news that a request was taken. -/
def took : News Request → Option Nat
  | .accepted k _ => some k
  | _ => none

/-- That in the news that one is over. -/
def ended : News Request → Option Nat
  | .finished k _ => some k
  | _ => none

/-- That in the news that buffers come back. -/
def gave : News Request → Option Nat
  | .returned k => some k
  | _ => none

/-- The tickets in some news. -/
def all (f : News Request → Option Nat) (said : List (Said Request)) : List Nat :=
  said.filterMap fun x => f x.news

end Tickets

open Tickets

/-- What the book says of what was said. -/
structure Book.Facts (d : Driver) (c : d.Config) (said : List (Said d.Request)) (n : Nat)
    (loans : Loans d.Request) : Prop where
  /-- Tickets are below the number. -/
  below : ∀ k ∈ all took said, k < n
  /-- No two are the same. -/
  once : (all took said).Nodup
  /-- A loan was taken as it says, and is over if it says so. -/
  loan : ∀ key l, loans key = some l → ⟨l.trace, l.time, .accepted l.ticket l.request⟩ ∈ said ∧
    (l.over = true ↔ l.ticket ∈ all ended said) ∧ l.ticket ∉ all gave said
  /-- What was taken is a loan, or closed. -/
  known : ∀ t time k q, ⟨t, time, .accepted k q⟩ ∈ said →
    (∃ key l, loans key = some l ∧ l.ticket = k ∧ l.request = q ∧ l.trace = t ∧ l.time = time) ∨
      k ∈ all ended said ∧ k ∈ all gave said
  /-- Two loans have two tickets. -/
  differ : ∀ i j l l', loans i = some l → loans j = some l' → l.ticket = l'.ticket → i = j
  /-- And share no buffer. -/
  apart : ∀ i j l l', loans i = some l → loans j = some l' → i ≠ j →
    ∀ s ∈ d.buffers l.request, ∀ s' ∈ d.buffers l'.request, s.Apart s'
  /-- Each ended once. -/
  ended : (all ended said).Nodup ∧ ∀ k ∈ all ended said, k ∈ all took said
  /-- Each gave its buffers back once. -/
  gave : (all gave said).Nodup ∧ ∀ k ∈ all gave said, k ∈ all took said
  /-- What was taken was looked at. -/
  inside : ∀ t time k q, ⟨t, time, .accepted k q⟩ ∈ said →
    (∀ s ∈ d.buffers q, ∃ b ∈ (d.memory c).grant.buffers, s.Within b) ∧ (d.buffers q).Pairwise Span.Apart
  /-- Buffers come back only when the controller is done. -/
  back : ∀ t time k q t' time', ⟨t, time, .accepted k q⟩ ∈ said → ⟨t', time', .returned k⟩ ∈ said →
    ∀ s ∈ d.buffers q, (d.hardware c).Released t t' s
  /-- So with success. -/
  real : ∀ t time k q t' time' m, ⟨t, time, .accepted k q⟩ ∈ said → ⟨t', time', .finished k (some m)⟩ ∈ said →
    m ≤ ((d.buffers q).map (·.length)).sum ∧ ∀ s ∈ d.buffers q, (d.hardware c).Released t t' s

namespace Book

theorem mem_all {Request : Type} {f : News Request → Option Nat} {said : List (Said Request)} {k : Nat} :
    k ∈ all f said ↔ ∃ x ∈ said, f x.news = some k := by simp [all]

theorem took_mem {Request : Type} {said : List (Said Request)} {t : Trace} {n k : Nat} {q : Request}
    (h : ⟨t, n, .accepted k q⟩ ∈ said) : k ∈ all took said := mem_all.mpr ⟨_, h, rfl⟩

theorem ended_mem {Request : Type} {said : List (Said Request)} {t : Trace} {n k : Nat} {m : Option Nat}
    (h : ⟨t, n, .finished k m⟩ ∈ said) : k ∈ all Tickets.ended said := mem_all.mpr ⟨_, h, rfl⟩

theorem gave_mem {Request : Type} {said : List (Said Request)} {t : Trace} {n k : Nat}
    (h : ⟨t, n, .returned k⟩ ∈ said) : k ∈ all Tickets.gave said := mem_all.mpr ⟨_, h, rfl⟩

/-- A ticket was given out once. -/
theorem same {Request : Type} {said : List (Said Request)} (h : (all took said).Nodup) {t t' : Trace}
    {n n' k : Nat} {q q' : Request} (h1 : ⟨t, n, .accepted k q⟩ ∈ said) (h2 : ⟨t', n', .accepted k q'⟩ ∈ said) :
    t = t' ∧ n = n' ∧ q = q' := by
  induction said with
  | nil => cases h1
  | cons x said ih =>
    have h' : (all took said).Nodup := by
      unfold all at h ⊢; rw [List.filterMap_cons] at h
      split at h
      · exact h
      · exact (List.nodup_cons.mp h).2
    have apart : ∀ t n q t' n' q', x = ⟨t, n, .accepted k q⟩ → ⟨t', n', .accepted k q'⟩ ∈ said → False := by
      rintro t n q t' n' q' rfl hm
      exact (List.nodup_cons.mp (show (k :: all took said).Nodup from h)).1 (took_mem hm)
    rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
    · rw [← e1] at e2; cases e2; exact ⟨rfl, rfl, rfl⟩
    · exact (apart _ _ _ _ _ _ e1.symm h2).elim
    · exact (apart _ _ _ _ _ _ e2.symm h1).elim
    · exact ih h' h1 h2

variable {said : List (Said d.Request)} {n : Nat} {loans : Loans d.Request}

theorem set_some {loans : Loans d.Request} {key k : Nat} {x : Option (Loan d.Request)} {l : Loan d.Request}
    (h : loans.set key x k = some l) : k = key ∧ x = some l ∨ k ≠ key ∧ loans k = some l := by
  unfold Loans.set at h; split at h
  · exact .inl ⟨‹_›, h⟩
  · exact .inr ⟨‹_›, h⟩

theorem facts (b : Book d c said n loans) : Facts d c said n loans := by
  induction b with
  | empty => constructor <;> simp [all]
  | refuses q t time _ ih =>
    exact { below := ih.below, once := ih.once, differ := ih.differ, apart := ih.apart, ended := ih.ended, gave := ih.gave
            loan := fun k l h => ⟨.tail _ (ih.loan k l h).1, (ih.loan k l h).2⟩
            known := fun _ _ _ _ h => ih.known _ _ _ _ (by simpa using h)
            inside := fun _ _ _ _ h => ih.inside _ _ _ _ (by simpa using h)
            back := fun _ _ _ _ _ _ h h' => ih.back _ _ _ _ _ _ (by simpa using h) (by simpa using h')
            real := fun _ _ _ _ _ _ _ h h' => ih.real _ _ _ _ _ _ _ (by simpa using h) (by simpa using h') }
  | takes key ticket q t time _ free new inside pair apart ih =>
    rename_i said n loans _
    have fresh : ticket ∉ all took said := fun h => Nat.not_le.mpr (ih.below _ h) new
    refine { below := ?_, once := List.nodup_cons.mpr ⟨fresh, ih.once⟩, loan := ?_, known := ?_, differ := ?_, apart := ?_,
             ended := ⟨ih.ended.1, fun k h => .tail _ (ih.ended.2 k h)⟩
             gave := ⟨ih.gave.1, fun k h => .tail _ (ih.gave.2 k h)⟩, inside := ?_, back := ?_, real := ?_ }
    · intro k h
      rcases List.mem_cons.mp (show k ∈ ticket :: all took said from h) with rfl | h
      · omega
      · have := ih.below k h; omega
    · intro k l h
      rcases set_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
        exact ⟨.head _, ⟨nofun, fun h => (fresh (ih.ended.2 _ h)).elim⟩, fun h => fresh (ih.gave.2 _ h)⟩
      · exact ⟨.tail _ (ih.loan k l h).1, (ih.loan k l h).2⟩
    · intro t' time' k q' h
      rcases List.mem_cons.mp h with h | h
      · cases h; exact .inl ⟨key, _, Loans.set_self .., rfl, rfl, rfl, rfl⟩
      · rcases ih.known _ _ _ _ h with ⟨j, l, hl, r⟩ | h
        · refine .inl ⟨j, l, ?_, r⟩
          unfold Loans.set
          rw [ite_eq_right (by rintro rfl; rw [free] at hl; cases hl)]; exact hl
        · exact .inr h
    · intro i j l l' h h' e
      rcases set_some h with ⟨rfl, x⟩ | ⟨-, x⟩ <;> rcases set_some h' with ⟨rfl, y⟩ | ⟨-, y⟩
      · rfl
      · cases x; exact (fresh (by rw [show ticket = l'.ticket from e]; exact took_mem (ih.loan _ _ y).1)).elim
      · cases y; exact (fresh (by rw [show ticket = l.ticket from e.symm]; exact took_mem (ih.loan _ _ x).1)).elim
      · exact ih.differ _ _ _ _ x y e
    · intro i j l l' h h' ne s hs s' hs'
      rcases set_some h with ⟨rfl, x⟩ | ⟨-, x⟩ <;> rcases set_some h' with ⟨rfl, y⟩ | ⟨-, y⟩
      · exact (ne rfl).elim
      · cases x; exact apart _ _ y s hs s' hs'
      · cases y
        have := apart _ _ x s' hs' s hs
        unfold Span.Apart at this ⊢; omega
      · exact ih.apart _ _ _ _ x y ne s hs s' hs'
    · intro t' time' k q' h
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨inside, pair⟩
      · exact ih.inside _ _ _ _ h
    · intro t1 time1 k q1 t2 time2 h h'
      have h' : ⟨t2, time2, .returned k⟩ ∈ said := by simpa using h'
      rcases List.mem_cons.mp h with h | h
      · cases h; exact (fresh (ih.gave.2 _ (gave_mem h'))).elim
      · exact ih.back _ _ _ _ _ _ h h'
    · intro t1 time1 k q1 t2 time2 m h h'
      have h' : ⟨t2, time2, .finished k (some m)⟩ ∈ said := by simpa using h'
      rcases List.mem_cons.mp h with h | h
      · cases h; exact (fresh (ih.ended.2 _ (ended_mem h'))).elim
      · exact ih.real _ _ _ _ _ _ _ h h'
  | ends key l moved t time _ hl over fine ih =>
    rename_i said n loans _
    have was := ih.loan _ _ hl
    have new : l.ticket ∉ all Tickets.ended said := fun h => by rw [was.2.1.mpr h] at over; cases over
    refine { below := ih.below, once := ih.once, loan := ?_, known := ?_, differ := ?_, apart := ?_,
             ended := ⟨List.nodup_cons.mpr ⟨new, ih.ended.1⟩, ?_⟩, gave := ih.gave
             inside := fun _ _ _ _ h => ih.inside _ _ _ _ (by simpa using h)
             back := fun _ _ _ _ _ _ h h' => ih.back _ _ _ _ _ _ (by simpa using h) (by simpa using h'), real := ?_ }
    · intro k l' h
      rcases set_some h with ⟨-, h⟩ | ⟨ne, h⟩
      · cases h; exact ⟨.tail _ was.1, ⟨fun _ => .head _, fun _ => rfl⟩, was.2.2⟩
      · refine ⟨.tail _ (ih.loan k l' h).1, ⟨fun e => .tail _ ((ih.loan k l' h).2.1.mp e), fun e => ?_⟩, (ih.loan k l' h).2.2⟩
        rcases List.mem_cons.mp (show l'.ticket ∈ l.ticket :: all Tickets.ended said from e) with e | e
        · exact (ne (ih.differ _ _ _ _ h hl e)).elim
        · exact (ih.loan k l' h).2.1.mpr e
    · intro t' time' k q' h
      rcases ih.known t' time' k q' (by simpa using h) with ⟨j, l', hl', r⟩ | h
      · by_cases e : j = key
        · subst e; rw [hl] at hl'; cases hl'
          exact .inl ⟨j, _, Loans.set_self .., r⟩
        · exact .inl ⟨j, l', by simp [Loans.set, e, hl'], r⟩
      · exact .inr ⟨.tail _ h.1, h.2⟩
    · intro i j a b h h' e
      rcases set_some h with ⟨rfl, x⟩ | ⟨-, x⟩ <;> rcases set_some h' with ⟨rfl, y⟩ | ⟨-, y⟩
      · rfl
      · cases x; exact ih.differ _ _ _ _ hl y e
      · cases y; exact ih.differ _ _ _ _ x hl e
      · exact ih.differ _ _ _ _ x y e
    · intro i j a b h h' ne
      rcases set_some h with ⟨rfl, x⟩ | ⟨-, x⟩ <;> rcases set_some h' with ⟨rfl, y⟩ | ⟨-, y⟩
      · exact (ne rfl).elim
      · cases x; exact ih.apart _ _ l b hl y ne
      · cases y; exact ih.apart _ _ a l x hl ne
      · exact ih.apart _ _ _ _ x y ne
    · intro k h
      rcases List.mem_cons.mp (show k ∈ l.ticket :: all Tickets.ended said from h) with rfl | h
      · exact took_mem (said := said) was.1
      · exact ih.ended.2 k h
    · intro t1 time1 k q1 t2 time2 m h h'
      have a1 : ⟨t1, time1, .accepted k q1⟩ ∈ said := by simpa using h
      rcases List.mem_cons.mp h' with h' | h'
      · cases h'
        obtain ⟨rfl, -, rfl⟩ := same ih.once was.1 a1
        exact fine m rfl
      · exact ih.real _ _ _ _ _ _ _ a1 h'
  | returns key l t time _ hl over free ih =>
    rename_i said n loans _
    have was := ih.loan _ _ hl
    refine { below := ih.below, once := ih.once, loan := ?_, known := ?_
             differ := ?_, apart := ?_, ended := ih.ended
             gave := ⟨List.nodup_cons.mpr ⟨was.2.2, ih.gave.1⟩, ?_⟩
             inside := fun _ _ _ _ h => ih.inside _ _ _ _ (by simpa using h), back := ?_
             real := fun _ _ _ _ _ _ _ h h' => ih.real _ _ _ _ _ _ _ (by simpa using h) (by simpa using h') }
    · intro k l' h
      rcases set_some h with ⟨-, h⟩ | ⟨ne, h⟩
      · cases h
      · refine ⟨.tail _ (ih.loan k l' h).1, (ih.loan k l' h).2.1, fun e => ?_⟩
        rcases List.mem_cons.mp (show l'.ticket ∈ l.ticket :: all Tickets.gave said from e) with e | e
        · exact ne (ih.differ _ _ _ _ h hl e)
        · exact (ih.loan k l' h).2.2 e
    · intro t' time' k q' h
      rcases ih.known t' time' k q' (by simpa using h) with ⟨j, l', hl', r⟩ | h
      · by_cases e : j = key
        · subst e; rw [hl] at hl'; cases hl'
          rw [← r.1]; exact .inr ⟨was.2.1.mp over, .head _⟩
        · exact .inl ⟨j, l', by simp [Loans.set, e, hl'], r⟩
      · exact .inr ⟨h.1, .tail _ h.2⟩
    · intro i j a b h h' e
      rcases set_some h with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases set_some h' with ⟨-, h'⟩ | ⟨-, h'⟩
      any_goals cases h
      any_goals cases h'
      exact ih.differ _ _ _ _ h h' e
    · intro i j a b h h' ne
      rcases set_some h with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases set_some h' with ⟨-, h'⟩ | ⟨-, h'⟩
      any_goals cases h
      any_goals cases h'
      exact ih.apart _ _ _ _ h h' ne
    · intro k h
      rcases List.mem_cons.mp (show k ∈ l.ticket :: all Tickets.gave said from h) with rfl | h
      · exact took_mem (said := said) was.1
      · exact ih.gave.2 k h
    · intro t1 time1 k q1 t2 time2 h h'
      have a1 : ⟨t1, time1, .accepted k q1⟩ ∈ said := by simpa using h
      rcases List.mem_cons.mp h' with h' | h'
      · cases h'
        obtain ⟨rfl, -, rfl⟩ := same ih.once was.1 a1
        exact free
      · exact ih.back _ _ _ _ _ _ a1 h'

/-- An open request is a loan that is not over. -/
theorem Facts.is_open (f : Facts d c said n loans) {t : Trace} {time k : Nat} {q : d.Request}
    (h : ⟨t, time, .accepted k q⟩ ∈ said) (ho : k ∉ all Tickets.ended said) :
    ∃ key l, loans key = some l ∧ l = ⟨k, q, t, time, false⟩ := by
  rcases f.known _ _ _ _ h with ⟨key, l, hl, h1, h2, h3, h4⟩ | h'
  · refine ⟨key, l, hl, ?_⟩
    have := (f.loan _ _ hl).2.1
    cases l; cases h1; cases h2; cases h3; cases h4
    congr
    exact Bool.eq_false_iff.mpr fun e => ho (this.mp e)
  · exact (ho h'.1).elim

/-- **What a driver that keeps a book promises.** These are seven fields of `Driver.Promise`. -/
theorem promises (d : Driver) (all_ : ∀ c h, d.Valid c → d.Happens c h → ∃ n loans, Book d c h.said n loans) :
    (∀ c h k q t n, d.Valid c → d.Happens c h → h.Accepted k q t n →
      (∀ s ∈ d.buffers q, ∃ b ∈ (d.memory c).grant.buffers, s.Within b) ∧
      (d.buffers q).Pairwise Span.Apart ∧
      ∀ k' q' t' n', h.Accepted k' q' t' n' → k' ≠ k → k ∉ h.returned → k' ∉ h.returned →
        ∀ s ∈ d.buffers q, ∀ s' ∈ d.buffers q', s.Apart s') ∧
    (∀ c h, d.Valid c → d.Happens c h → h.accepted.Nodup) ∧
    (∀ c h, d.Valid c → d.Happens c h → h.finished.Nodup ∧ ∀ k ∈ h.finished, k ∈ h.accepted) ∧
    (∀ c h, d.Valid c → d.Happens c h → h.returned.Nodup ∧ ∀ k ∈ h.returned, k ∈ h.accepted) ∧
    (∀ c h k q t n t' n', d.Valid c → d.Happens c h → h.Accepted k q t n →
      ⟨t', n', .returned k⟩ ∈ h.said → ∀ s ∈ d.buffers q, (d.hardware c).Released t t' s) ∧
    (∀ c h k q t n t' n' moved, d.Valid c → d.Happens c h → h.Accepted k q t n →
      ⟨t', n', .finished k (some moved)⟩ ∈ h.said →
        moved ≤ ((d.buffers q).map (·.length)).sum ∧ ∀ s ∈ d.buffers q, (d.hardware c).Released t t' s) := by
  have f : ∀ c h, d.Valid c → d.Happens c h → ∃ n loans, Facts d c h.said n loans := fun c h v p =>
    let ⟨n, l, b⟩ := all_ c h v p; ⟨n, l, b.facts⟩
  have e1 : ∀ h : History d, h.accepted = all took h.said := fun h => by
    unfold History.accepted all took; congr; funext x; cases x with | mk _ _ n => cases n <;> rfl
  have e2 : ∀ h : History d, h.finished = all Tickets.ended h.said := fun h => by
    unfold History.finished all Tickets.ended; congr; funext x; cases x with | mk _ _ n => cases n <;> rfl
  have e3 : ∀ h : History d, h.returned = all Tickets.gave h.said := fun h => by
    unfold History.returned all Tickets.gave; congr; funext x; cases x with | mk _ _ n => cases n <;> rfl
  simp only [e1, e2, e3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c h k q t n v p ha
    obtain ⟨_, _, f⟩ := f c h v p
    refine ⟨(f.inside _ _ _ _ ha).1, (f.inside _ _ _ _ ha).2, ?_⟩
    intro k' q' t' n' ha' ne hr hr'
    rcases f.known _ _ _ _ ha with ⟨i, l, hl, rfl, rfl, -⟩ | h
    · rcases f.known _ _ _ _ ha' with ⟨j, l', hl', rfl, rfl, -⟩ | h
      · refine f.apart _ _ _ _ hl hl' ?_
        rintro rfl
        rw [hl] at hl'; cases hl'; exact ne rfl
      · exact (hr' h.2).elim
    · exact (hr h.2).elim
  · intro c h v p; obtain ⟨_, _, f⟩ := f c h v p; exact f.once
  · intro c h v p; obtain ⟨_, _, f⟩ := f c h v p; exact f.ended
  · intro c h v p; obtain ⟨_, _, f⟩ := f c h v p; exact f.gave
  · intro c h k q t n t' n' v p ha hr; obtain ⟨_, _, f⟩ := f c h v p; exact f.back _ _ _ _ _ _ ha hr
  · intro c h k q t n t' n' m v p ha hr; obtain ⟨_, _, f⟩ := f c h v p; exact f.real _ _ _ _ _ _ _ ha hr

end Book

/-! ## The news of one call -/

/-- This news follows, and changes the loans in this way. Tickets that are given out are at least `n`. -/
inductive Says (d : Driver) (c : d.Config) (t : Trace) (time : Nat) : Nat → Loans d.Request → List (News d.Request) → Nat → Loans d.Request → Prop where
  /-- Nothing. -/
  | nil {n : Nat} {l : Loans d.Request} : Says d c t time n l [] n l
  /-- A request was taken. -/
  | takes {n n' : Nat} {l l' : Loans d.Request} {rest : List (News d.Request)} (key ticket : Nat) (q : d.Request) : l key = none →
      n ≤ ticket → (∀ s ∈ d.buffers q, ∃ b ∈ (d.memory c).grant.buffers, s.Within b) → (d.buffers q).Pairwise Span.Apart →
      (∀ j x, l j = some x → ∀ s ∈ d.buffers q, ∀ s' ∈ d.buffers x.request, s.Apart s') →
      Says d c t time (ticket + 1) (l.set key (some ⟨ticket, q, t, time, false⟩)) rest n' l' →
      Says d c t time n l (.accepted ticket q :: rest) n' l'
  /-- One was refused. -/
  | refuses {n n' : Nat} {l l' : Loans d.Request} {rest : List (News d.Request)} (q : d.Request) : Says d c t time n l rest n' l' →
      Says d c t time n l (.refused q :: rest) n' l'
  /-- One is over. -/
  | ends {n n' : Nat} {l l' : Loans d.Request} {rest : List (News d.Request)} (key : Nat) (x : Loan d.Request) (moved : Option Nat) :
      l key = some x → x.over = false →
      (∀ m, moved = some m → m ≤ ((d.buffers x.request).map (·.length)).sum ∧ x.Free d c t) →
      Says d c t time n (l.set key (some { x with over := true })) rest n' l' →
      Says d c t time n l (.finished x.ticket moved :: rest) n' l'
  /-- Its buffers come back. -/
  | returns {n n' : Nat} {l l' : Loans d.Request} {rest : List (News d.Request)} (key : Nat) (x : Loan d.Request) :
      l key = some x → x.over = true → x.Free d c t → Says d c t time n (l.set key none) rest n' l' →
      Says d c t time n l (.returned x.ticket :: rest) n' l'

theorem said_cons {c : d.Config} {n : Nat} {l : Loans d.Request} (x : Said d.Request) (a b : List (Said d.Request))
    (h : Book d c (a.reverse ++ x :: b) n l) : Book d c ((x :: a).reverse ++ b) n l := by
  have e : (x :: a).reverse ++ b = a.reverse ++ x :: b := by simp
  exact e ▸ h

theorem Says.book {c : d.Config} {t : Trace} {time n n' : Nat} {l l' : Loans d.Request} {news : List (News d.Request)}
    (h : Says d c t time n l news n' l') {said : List (Said d.Request)} (b : Book d c said n l) :
    Book d c ((news.map fun x => ⟨t, time, x⟩).reverse ++ said) n' l' := by
  induction h generalizing said with
  | nil => exact b
  | takes key ticket q h1 h2 h3 h4 h5 _ ih =>
    exact said_cons _ _ _ (ih (Book.takes key ticket q t time b h1 h2 h3 h4 h5))
  | refuses q _ ih =>
    exact said_cons _ _ _ (ih (Book.refuses q t time b))
  | ends key x moved h1 h2 h3 _ ih =>
    exact said_cons _ _ _ (ih (Book.ends key x moved t time b h1 h2 h3))
  | returns key x h1 h2 h3 _ ih =>
    exact said_cons _ _ _ (ih (Book.returns key x t time b h1 h2 h3))

theorem Says.append {c : d.Config} {t : Trace} {time n n' n'' : Nat} {l l' l'' : Loans d.Request} {a b : List (News d.Request)}
    (h : Says d c t time n l a n' l') (h' : Says d c t time n' l' b n'' l'') : Says d c t time n l (a ++ b) n'' l'' := by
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
theorem says_closed {c : d.Config} {t : Trace} {time n : Nat} {l : Loans d.Request} {key : Nat} {x : Loan d.Request}
    {moved : Option Nat} (h : l key = some x) (h1 : x.over = false) (h2 : x.Free d c t)
    (h3 : ∀ m, moved = some m → m ≤ ((d.buffers x.request).map (·.length)).sum) :
    Says d c t time n l [.finished x.ticket moved, .returned x.ticket] n (l.set key none) := by
  refine .ends key x moved h h1 (fun m e => ⟨h3 m e, h2⟩) ?_
  refine .returns (x := { x with over := true }) key (Loans.set_self ..) rfl h2 ?_
  rw [Loans.set_set]; exact .nil

/-! ## Many requests at once -/

/-- The loans when the requests at these places are over. -/
def Loans.ended {R : Type} (ks : List Nat) (loans : Loans R) : Loans R :=
  fun k => if k ∈ ks then (loans k).map (fun y => { y with over := true }) else loans k

/-- The loans when the buffers of the requests at these places are back. -/
def Loans.cleared {R : Type} (ks : List Nat) (loans : Loans R) : Loans R := fun k => if k ∈ ks then none else loans k

/-- Every request in a list is over. -/
theorem says_over {c : d.Config} {t : Trace} {time n : Nat} (f : Nat → Nat) : ∀ (ks : List Nat) (loans : Loans d.Request), ks.Nodup →
    (∀ k ∈ ks, ∃ y, loans k = some y ∧ y.over = false ∧ f k = y.ticket) →
    Says d c t time n loans (ks.map fun k => .finished (f k) none) n (loans.ended ks)
  | [], loans, _, _ => by unfold Loans.ended; simp only [List.not_mem_nil, ite_false, List.map_nil]; exact .nil
  | k :: ks, loans, nd, h => by
    obtain ⟨y, h1, h2, h3⟩ := h k (.head _)
    obtain ⟨nk, nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, h3]
    refine .ends k y none h1 h2 nofun ?_
    have r := says_over (c := c) (t := t) (time := time) (n := n) f ks (loans.set k (some { y with over := true })) nd fun j hj => by
      obtain ⟨x, hx⟩ := h j (.tail _ hj)
      exact ⟨x, by rw [Loans.set_other _ _ (show j ≠ k from fun e => nk (e ▸ hj))]; exact hx⟩
    refine Eq.mp ?_ r
    congr 1
    funext j
    unfold Loans.ended
    by_cases e : j = k
    · subst e; simp [nk, Loans.set_self, h1]
    · simp only [List.mem_cons, e, false_or, Loans.set_other _ _ e]

/-- The buffers of every request in a list come back. -/
theorem says_back {c : d.Config} {t : Trace} {time n : Nat} (f : Nat → Nat) : ∀ (ks : List Nat) (loans : Loans d.Request), ks.Nodup →
    (∀ k ∈ ks, ∃ y, loans k = some y ∧ y.over = true ∧ f k = y.ticket ∧ y.Free d c t) →
    Says d c t time n loans (ks.map fun k => .returned (f k)) n (loans.cleared ks)
  | [], loans, _, _ => by unfold Loans.cleared; simp only [List.not_mem_nil, ite_false, List.map_nil]; exact .nil
  | k :: ks, loans, nd, h => by
    obtain ⟨y, h1, h2, h3, h4⟩ := h k (.head _)
    obtain ⟨nk, nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, h3]
    refine .returns k y h1 h2 h4 ?_
    have r := says_back (c := c) (t := t) (time := time) (n := n) f ks (loans.set k none) nd fun j hj => by
      obtain ⟨x, hx⟩ := h j (.tail _ hj)
      exact ⟨x, by rw [Loans.set_other _ _ (show j ≠ k from fun e => nk (e ▸ hj))]; exact hx⟩
    refine Eq.mp ?_ r
    congr 1
    funext j
    unfold Loans.cleared
    by_cases e : j = k
    · subst e; simp [Loans.set_self]
    · simp only [List.mem_cons, e, false_or, Loans.set_other _ _ e]

/-- The controller has shown right now that it is done with these buffers. -/
theorem free_now {c : d.Config} {x : Loan d.Request} {e : Event} {t : Trace} (h : x.trace <:+ t)
    (done : ∀ s ∈ d.buffers x.request, (d.hardware c).Done e t s) : x.Free d c (e :: t) :=
  fun s hs => ⟨[], e, t, rfl, h, done s hs, nofun⟩

end OdoDrive
