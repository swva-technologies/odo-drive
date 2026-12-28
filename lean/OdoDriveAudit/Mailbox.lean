-- SPDX-License-Identifier: MIT
import OdoDrive

/-!
# The general theorem used

The smallest device that shows what is dangerous: it has one register, which holds the address of a
descriptor, and the descriptor names a buffer. It exists only here. A driver for it is proved with
`Driver.confined_of_rules`, against every input, and a driver without the check is shown to break the
theorem. So the rules can be met, and they are not met by everything.
-/

namespace OdoDriveAudit.Mailbox

open OdoDrive

/-- What its one register may hold. It is 0 at the start, which means nothing. -/
abbrev Register (t : Trace) := t.Register (fun _ => false) (· == 0)

/-- It takes the descriptor whose address the register holds. -/
def hardware : Hardware where
  Place := Nat
  Begins t p := Register t 0 p ∧ p ≠ 0
  Moves _ _ _ := False
  Touches t p s := s = ⟨p, 8⟩ ∨ ∃ a n, t.Word p a ∧ t.Word (p + 4) n ∧ s = ⟨a, n⟩
  Writes _ := False
  Owner _ _ _ _ := False
  Done _ _ _ := False
  Leaves _ _ _ := False
  Uses _ p s := s = ⟨p, 8⟩
  Known r := r = 0

/-- The configurations with room for a descriptor. -/
def Valid (m : Memory) : Prop := m.Valid ∧ 8 ≤ m.grant.rings.length ∧ 0 < m.grant.rings.start

/-- A driver that hands over every buffer that `checks` lets through. -/
def driver (checks : Memory → Span → Bool) : Driver where
  hardware _ := hardware
  Config := Memory
  Valid := Valid
  capabilities := [4]
  Agrees _ _ := True
  memory := id
  Request := Span
  buffers s := [s]
  limit _ _ := none
  State := Nat
  start _ := 0
  step m n i := match i with
    | .submit s =>
      if checks m s then
        (n + 1, [.store m.grant.rings.start [s.start, s.length] 1, .write 0 m.grant.rings.start],
          [.accepted n s])
      else (n, [], [.refused s])
    | _ => (n, [], [])

/-- The check against the grant. -/
def inGrant (m : Memory) (s : Span) : Bool := decide (∃ b ∈ m.grant.buffers, s.Within b)

/-- The descriptor names a buffer of the grant. -/
def Written (m : Memory) (t : Trace) : Prop :=
  ∃ s, m.grant.Covers s ∧ (∀ v, t.Word m.grant.rings.start v → v = s.start) ∧
    ∀ v, t.Word (m.grant.rings.start + 4) v → v = s.length

/-- The rules of the driver. -/
def allows (m : Memory) : Event → Trace → Prop
  | .store a words _, _ => a = m.grant.rings.start ∧ ∃ s, m.grant.Covers s ∧ words = [s.start, s.length]
  | .write r v, t => r = 0 → v = m.grant.rings.start ∧ Written m t
  | _, _ => True

/-- What is written stays so, or is written anew. -/
theorem written_stays {m : Memory} {e : Event} {t : Trace} (h : allows m e t) (w : Written m t) :
    Written m (e :: t) := by
  cases e with
  | store a words last =>
    obtain ⟨rfl, s, hs, rfl⟩ := h
    refine ⟨s, hs, fun v hv => ?_, fun v hv => ?_⟩
    · have := (Trace.word_stored (k := 0) (by simp)).mp hv
      simpa using this.symm
    · have := (Trace.word_stored (k := 1) (by simp)).mp hv
      simpa using this.symm
  | _ => exact w

/-- The driver keeps the rules of the device. -/
def rules (m : Memory) (v : Valid m) : hardware.Rules m.grant where
  Allows := allows m
  Prepared t p := p = m.grant.rings.start ∧ Written m t
  begins := by
    rintro t p k ⟨hr, h0⟩
    induction t with
    | nil => exact absurd (hr rfl) h0
    | cons e t ih =>
      cases e with
      | write r x =>
        simp only [Register, Trace.Register, Bool.false_eq_true, ite_false] at hr
        by_cases h : r = 0
        · rw [ite_eq_left h] at hr
          subst hr
          exact k.1 h
        · rw [ite_eq_right h] at hr
          exact ih k.2 hr
      | _ => exact ⟨(ih k.2 hr).1, written_stays k.1 (ih k.2 hr).2⟩
  moves := fun _ _ h => h.elim
  stays := fun h _ ⟨hp, w⟩ => ⟨hp, written_stays h w⟩
  touches := by
    rintro t _ s - ⟨rfl, x, hx, h1, h2⟩ (rfl | ⟨a, n, ha, hn, rfl⟩)
    · exact .inl (.inr ⟨Nat.le_refl _, Nat.add_le_add_left v.2.1 _⟩)
    · rw [h1 a ha, h2 n hn]; exact hx
  stores := by
    rintro a words last t ⟨rfl, s, -, rfl⟩
    exact .inr ⟨Nat.le_refl _, Nat.add_le_add_left v.2.1 _⟩

/-- **The driver keeps the main theorem,** whatever it is told. -/
theorem confined (m : Memory) (h : History (driver inGrant)) (v : Valid m)
    (happens : (driver inGrant).Happens m h) :
    ∀ t, t <:+ h.trace → hardware.Confined m.grant t := by
  refine ((driver inGrant).confined_of_rules rules (fun _ _ _ => True) ?_ ?_ m h v happens).1
  · intro c v registers _; exact ⟨⟨trivial, trivial⟩, trivial⟩
  · intro c v h i _ k _
    refine ⟨?_, trivial⟩
    cases i with
    | submit s =>
      simp only [History.next, driver, Input.events, List.nil_append]
      split
      next hs =>
        obtain ⟨b, hb, hw⟩ : ∃ b ∈ c.grant.buffers, s.Within b := by simpa [inGrant] using hs
        have hs : allows c (.store c.grant.rings.start [s.start, s.length] 1) h.trace :=
          ⟨rfl, s, .inr ⟨b, hb, hw⟩, rfl⟩
        refine ⟨fun _ => ⟨rfl, s, .inr ⟨b, hb, hw⟩, fun v hv => ?_, fun v hv => ?_⟩, hs, k⟩
        · have := (Trace.word_stored (k := 0) (by simp)).mp hv
          simpa using this.symm
        · have := (Trace.word_stored (k := 1) (by simp)).mp hv
          simpa using this.symm
      next => exact k
    | time => exact k
    | register => exact ⟨trivial, k⟩
    | words => exact ⟨trivial, k⟩

/-- Without the check, one request is enough to break it. -/
example : ∃ m h, Valid m ∧ (driver fun _ _ => true).Happens m h ∧
    ¬ hardware.Confined m.grant h.trace := by
  let m : Memory := ⟨⟨⟨4096, 4096⟩, [⟨8192, 4096⟩]⟩, 32, .same, .same⟩
  have v : Valid m :=
    ⟨⟨by decide, by decide, by decide, by simp [m, Sharing.Whole]⟩, by decide, by decide⟩
  refine ⟨m, _, v, .next (.submit (Span.mk 0 8)) (.start (fun _ => 0) trivial), fun h => ?_⟩
  let t : Trace := [.write 0 4096, .store 4096 [0, 8] 1, .read 4 0]
  have begins : hardware.Begins t (4096 : Nat) := ⟨rfl, by decide⟩
  have touches : hardware.Touches t (4096 : Nat) ⟨0, 8⟩ := .inr ⟨0, 8, rfl, rfl, rfl⟩
  exact absurd (h ⟨0, 8⟩ ⟨_, .begins begins, touches⟩) (by decide)

end OdoDriveAudit.Mailbox
