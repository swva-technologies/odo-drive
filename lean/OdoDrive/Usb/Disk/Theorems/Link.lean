-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Disk.Theorems.Command

/-!
# What the words have to do with what came to pass
-/

namespace OdoDrive.Usb.Disk

open Storage

variable {limit : UInt64} {s t : Words} {p q : Past} {what : Told}

/-- The open transfer goes to the disk. -/
abbrev Outward (s : Words) : Prop := s 5 = 1 ∨ s 5 = 2 ∧ s 4 = 6 ∧ s 15 = 2

/-- What the caller wants, by the words. -/
def errandAt (s : Words) : Option Errand :=
  if s 15 = 0 then none else if s 15 = 1 then some (.read (s 16) (s 17)) else if s 15 = 2 then some (.write (s 16) (s 17)) else some .flush

/-- A command is at work. -/
structure Working (limit : UInt64) (s : Words) (p : Past) : Prop where
  /-- It is this one. -/
  command : p.command = some (atWork s)
  /-- Its limit. -/
  due : (s 7).toNat = min (p.since + limit.toNat) 18446744073709551615
  /-- It is not from the future. -/
  since : p.since ≤ p.now
  /-- How much data it has. -/
  want : s 10 = wanted s (s 4)
  /-- How much was moved. -/
  moved : p.moved = (s 11).toNat
  /-- How far it is. -/
  part : s 5 = 1 ∧ p.over = 0 ∨ s 5 = 2 ∧ s 10 ≠ 0 ∧ p.over = 1 ∨
    s 5 = 3 ∧ (s 10 = 0 ∧ p.over = 1 ∨ s 10 ≠ 0 ∧ p.over = 2 ∧ s 18 = packed p.bytes 0 ∧ s 19 = packed p.bytes 1)
  /-- What is still to be handed over. -/
  held : s 20 ≠ 0 → s 5 ≠ 1 ∧ s 65 = s 2 ∧ s 66 = (if Outward s then 1 else 2) ∧ s 69 = if s 5 = 2 then s 10 else 13

/-- The words and what came to pass say the same. Only the words before 24 and those from 64 on matter. -/
structure Link (limit : UInt64) (s : Words) (p : Past) : Prop where
  /-- The limit. -/
  bound : s 22 = limit
  /-- The time. -/
  now : p.now = (s 0).toNat
  /-- The stages. -/
  stage : s 3 = 0 ∨ s 3 = 1 ∨ s 3 = 2 ∨ s 3 = 3 ∨ s 3 = 4
  /-- When a disk keeps the rules. -/
  good : p.good = true ↔ s 3 = 1 ∨ s 3 = 4
  /-- The disk. -/
  disk : p.disk = if s 3 = 0 ∨ s 3 = 3 then none else some (s 1)
  /-- Its slot. -/
  slot : s 3 = 1 → p.slot % 64 = (s 2).toNat
  /-- The open transfer. -/
  opened : p.opened = if s 5 = 0 ∨ s 20 ≠ 0 then none else some (decide (Outward s))
  /-- What the caller wants. -/
  errand : p.errand = errandAt s
  /-- It moves few bytes. -/
  few : s 15 = 1 ∨ s 15 = 2 → 1 ≤ (s 17).toNat ∧ (s 17).toNat * (s 12).toNat ≤ 65536
  /-- The size that the caller knows. -/
  size : p.size = if s 14 = 0 then none else some ((s 12).toNat, (s 13).toNat)
  /-- It is one of these. -/
  sizes : s 14 ≠ 0 → s 12 = 512 ∨ s 12 = 1024 ∨ s 12 = 2048 ∨ s 12 = 4096
  /-- When the caller can wait for something. -/
  job : s 15 ≠ 0 → s 14 ≠ 0 ∧ s 3 ≠ 0 ∧ s 3 ≠ 4 ∧ (s 3 = 1 → s 4 = 6 ∨ s 4 = 3 ∧ s 9 = 6) ∧ (s 15 = 1 ∨ s 15 = 2 ∨ s 15 = 3)
  /-- The commands. -/
  command : s 3 = 1 → (s 4 = 0 ∨ s 4 = 1 ∨ s 4 = 2 ∨ s 4 = 3 ∨ s 4 = 4 ∨ s 4 = 5 ∨ s 4 = 6) ∧ (s 4 = 6 → s 15 ≠ 0) ∧ (s 4 = 0 → s 5 = 0) ∧ (s 4 = 3 → s 9 = 6 → s 15 ≠ 0)
  /-- Nothing is left of the last disk before there is a new one. -/
  empty : s 3 = 0 → s 5 = 0 ∧ s 15 = 0 ∧ s 14 = 0
  /-- With a disk that is left alone nothing happens. -/
  left : s 3 = 4 → s 5 = 0 ∧ p.command = none
  /-- No command is at work. -/
  idle : s 3 = 1 → s 5 = 0 → p.command = none
  /-- One is. -/
  work : s 3 = 1 → s 5 ≠ 0 → Working limit s p

/-- The words that matter. -/
def kept (s : Words) : Words := fun j => if j < 24 ∨ 64 ≤ j then s j else 0

theorem Working.keeps (h : Working limit s p) : Working limit (kept s) p := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
theorem Working.kept (h : Working limit (kept s) p) : Working limit s p := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩

theorem Link.same (h : Link limit s p) (e : ∀ j, j < 24 ∨ 64 ≤ j → t j = s j) : Link limit t p := by
  have c : Link limit (kept s) p :=
    ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16, fun a b => (h.17 a b).keeps⟩
  have e : kept s = kept t := by
    funext j; unfold kept; split
    · next h => exact (e j h).symm
    · rfl
  rw [e] at c
  exact ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8, c.9, c.10, c.11, c.12, c.13, c.14, c.15, c.16, fun a b => (c.17 a b).kept⟩

theorem Link.answered (h : Link limit s p) (a : Option Answered) : Link limit s { p with answered := a } :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16, fun a b =>
    ⟨(h.17 a b).1, (h.17 a b).2, (h.17 a b).3, (h.17 a b).4, (h.17 a b).5, (h.17 a b).6, (h.17 a b).7⟩⟩

/-! ## What is said in one call -/

/-- What has to hold for a transfer. -/
structure Sound (q : Past) (t : Transfer) : Prop where
  /-- One at a time, and to whom. -/
  one : q.opened = none ∧ q.good = true ∧ q.disk ≠ none ∧ t.slot = q.slot % 64
  /-- If it is a command. -/
  command : ∀ bytes, t.bytes = some bytes →
    q.command = none ∧ t.out = true ∧ t.length = bytes.length ∧ ∃ c, commandOf bytes = some c ∧ q.Allows c
  /-- If it is not. -/
  data : t.bytes = none → ∃ c, q.command = some c ∧ (q.over = 1 ∧ c.length ≠ 0 ∧ t.length = c.length ∧ t.out = !c.sends ∨
    q.over = (if c.length = 0 then 1 else 2) ∧ t.length = 13 ∧ t.out = false)

/-- What has to hold for what the caller hears. -/
def Right (q : Past) (what : Told) : Tiding → Prop
  | .taken => q.errand = none ∧ q.opened = none ∧ ∃ e, what = .wants e ∧ ∃ size blocks, q.size = some (size, blocks) ∧
      match e with
      | .read first count | .write first count => 1 ≤ count.toNat ∧ first.toNat + count.toNat ≤ blocks ∧ count.toNat * size ≤ 65536
      | .flush => True
  | .done => (∃ e a, q.errand = some e ∧ q.answered = some a ∧ a.command.task = e.task ∧ a.well = true ∧ a.whole = true) ∧ q.opened = none
  | .failed => q.errand ≠ none ∧ q.opened = none
  | .ready size blocks => size ∈ [512, 1024, 2048, 4096] ∧ ∃ a, q.answered = some a ∧ a.well = true ∧
      (a.command.task = .size ∧ 8 ≤ a.moved ∧ blocks = big ((List.range' 0 4).map a.bytes) + 1 ∧ size = big ((List.range' 4 4).map a.bytes) ∨
        (∃ n, a.command.task = .wideSize n) ∧ 12 ≤ a.moved ∧ blocks = big ((List.range' 0 8).map a.bytes) + 1 ∧ size = big ((List.range' 8 4).map a.bytes))
  | .unready => q.size ≠ none ∧ q.errand = none ∧ q.opened = none
  | .refused => True

/-- After a call the words and what came to pass agree again, and what was said was right. -/
structure Goes (limit : UInt64) (q : Past) (what : Told) (t : Words) : Prop where
  /-- They agree. -/
  link : Link limit t (q.say what (says t))
  /-- The transfer. -/
  transfer : ∀ x, (says t).transfer = some x → Sound q x
  /-- What the caller hears. -/
  tiding : ∀ x, (says t).tiding = some x → Right q what x
  /-- A disk is taken only by `plug`. -/
  took : (says t).took = true → (∃ id slot, what = .plug id slot) ∧ q.disk = none ∧ q.opened = none ∧ q.errand = none ∧ q.size = none

/-- Nothing was said yet. -/
def Clear (s : Words) : Prop := s 24 = 0 ∧ s 27 = 0 ∧ s 28 = 0 ∧ s 30 = 0

theorem says_eq (s : Words) : says s = ⟨if s 30 = 0 then none else some ⟨(s 65).toNat, s 66 = 1, (s 69).toNat, if s 31 = 0 then none else some (bytesOf s)⟩,
    tidingOf s, s 28 = 1, s 27 = 2⟩ := rfl

/-- Words of which only what matters is known, and that say nothing. -/
theorem Goes.silent (h : Link limit t q) (c : Clear t) : Goes limit q what t := by
  have e : says t = ⟨none, none, false, false⟩ := by
    rw [says_eq]; unfold tidingOf; simp only [gets, c.1, c.2.1, c.2.2.1, c.2.2.2, ↓reduceIte]; simp
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun hx => ?_⟩
  · rw [e]; exact h
  all_goals rw [e] at hx; cases hx

/-- They say one thing to the caller. -/
theorem Goes.tells {x : Tiding} (e : tidingOf t = some x) (c : t 27 ≠ 2 ∧ t 28 = 0 ∧ t 30 = 0) (h : Link limit t (q.say what ⟨none, some x, false, false⟩))
    (r : Right q what x) : Goes limit q what t := by
  have e : says t = ⟨none, some x, false, false⟩ := by
    rw [says_eq, e]; simp [c.1, c.2.1, c.2.2]
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun hx => ?_⟩
  · rw [e]; exact h
  · rw [e] at hx; cases hx
  · rw [e] at hx; cases hx; exact r
  · rw [e] at hx; cases hx

end OdoDrive.Usb.Disk
