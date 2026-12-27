-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Good

/-!
# The xHCI driver's steps keep its facts: giving up, starting and stopping
-/

namespace OdoDrive.Xhci

variable {c : Config} {s : State} {t t' : Trace} {time n : Nat} {loans : Loans Work}

theorem set_lane (s : State) (key k : Nat) (l : Lane) : (s.set key l).lanes k = if k = key then l else s.lanes k := rfl

/-- Work without buffers is a loan at place 0. -/
theorem Good.has_small (g : Good c s t time loans) (h : s.work = 1 ∨ s.work = 2 ∨ s.work = 4) :
    ∃ x, loans 0 = some x ∧ Small c s.ticket s.due x := by have := g.small; rwa [ite_eq_left h] at this

theorem Good.no_small (g : Good c s t time loans) (h : ¬ (s.work = 1 ∨ s.work = 2 ∨ s.work = 4)) :
    loans 0 = none := by have := g.small; rwa [ite_eq_right h] at this

/-- No control transfer is open while other work is. -/
theorem Good.no_control (g : Good c s t time loans) (h : s.work ≠ 5) (slot : Nat) : (s.lanes (4 * slot)).mode ≠ 2 :=
  fun e => h (g.control.2 slot e).1

theorem Good.no_settling (g : Good c s t time loans) (h : s.work ≠ 6) (k : Nat) : (s.lanes k).mode ≠ 3 :=
  fun e => h (g.settling.2 k e).1

/-- The work that is open is over, without success. -/
theorem Good.closes (g : Good c s t time loans) (h : s.work = 1 ∨ s.work = 2 ∨ s.work = 4) (moved : Option Nat)
    (hm : ∀ m, moved = some m → m = 0) (n : Nat) :
    Says c t time n loans (closed s.ticket moved) n (loans.set 0 none) ∧
      Good c { s with work := 0 } t time (loans.set 0 none) := by
  obtain ⟨x, h1, h2⟩ := g.has_small h
  refine ⟨?_, ?_⟩
  · rw [← h2.same]
    exact says_closed h1 h2.over (free_none h2.buffers t) fun m e => by rw [hm m e]; exact Nat.zero_le _
  · exact { now := g.now, kept := g.kept, told := g.told, ports := g.ports, cycles := g.cycles
            idle := fun _ => rfl, still := g.still, zero := g.zero, shut := g.shut, partly := g.partly, filled := g.filled
            small := Loans.set_self ..
            nowhere := g.nowhere
            lanes := fun k hk => by rw [Loans.set_other _ _ (by omega)]; exact g.lanes k hk
            control := ⟨nofun, fun slot e => absurd e (g.no_control (by omega) slot)⟩
            settling := ⟨nofun, fun k e => absurd e (g.no_settling (by omega) k)⟩
            command := ⟨(by rintro (h | h) <;> cases h), nofun, nofun⟩ }

/-- Whatever work is open is given up. -/
theorem Good.gives_up (g : Good c s t time loans) (n : Nat) : ∃ loans', Says c t time n loans (giveUp s).2 n loans' ∧
    Good c (giveUp s).1 t time loans' ∧ (giveUp s).1.work = 0 ∧ (giveUp s).1.phase = s.phase ∧
      (giveUp s).1.serial = s.serial ∧ (giveUp s).1.turn = s.turn ∧ (giveUp s).1.lap = s.lap ∧ (giveUp s).1.now = s.now := by
  unfold giveUp
  simp only []
  by_cases h : s.work = 1 ∨ s.work = 2 ∨ s.work = 4
  · rw [ite_eq_left h]
    obtain ⟨h1, h2⟩ := g.closes h none nofun n
    exact ⟨_, h1, h2, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right h]
  have h0 := g.no_small h
  by_cases h5 : s.work = 5
  · rw [ite_eq_left h5]
    obtain ⟨hs, hm, hd⟩ := g.control.1 h5
    have hr : s.phase = running := Decidable.byContradiction fun e => by have := g.idle e; omega
    obtain ⟨x, h1, h2, h3⟩ := (has_busy hm).mp (g.lanes _ (by omega))
    refine ⟨loans.set (4 * s.slot) (some { x with over := true }), ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [h3.ticket]; exact .ends (d := driver) _ x none h1 h2 nofun .nil
    · exact { now := g.now, kept := g.kept, told := g.told, ports := g.ports
              cycles := ⟨g.cycles.1, fun k => by rw [set_lane]; split; exact g.cycles.2 _; exact g.cycles.2 _⟩
              idle := fun _ => rfl, still := g.still, zero := g.zero
              shut := ⟨fun e => (by rw [show s.phase = halting from e] at hr; cases hr), fun _ e => absurd hr e⟩
              partly := g.partly, filled := g.filled
              small := (Loans.set_other _ _ (by omega)).trans h0
              nowhere := by rw [set_lane, ite_eq_right (by omega)]; exact g.nowhere
              lanes := fun k hk => by
                rw [set_lane]
                split
                · next e =>
                  rw [e, Loans.set_self, has_dead rfl]
                  exact ⟨_, rfl, rfl, h3.place, h3.ticket, h3.before, h3.request⟩
                · next e => rw [Loans.set_other _ _ e]; exact g.lanes k hk
              control := ⟨nofun, fun slot e => by
                rw [set_lane] at e
                split at e
                · cases e
                · next ne => exact absurd (g.control.2 slot e).2 (by omega)⟩
              settling := ⟨nofun, fun k e => by
                rw [set_lane] at e
                split at e
                · cases e
                · exact absurd e (g.no_settling (by omega) k)⟩
              command := ⟨(by rintro (h | h) <;> cases h), nofun, nofun⟩ }
  rw [ite_eq_right h5]
  by_cases h6 : s.work = 6
  · rw [ite_eq_left h6]
    obtain ⟨hs, hm⟩ := g.settling.1 h6
    have hr : s.phase = running := Decidable.byContradiction fun e => by have := g.idle e; omega
    have h1 := (has_none (by omega) (by omega)).mp (g.lanes (4 * s.slot) (by omega))
    refine ⟨loans, .nil, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact { now := g.now, kept := g.kept, told := g.told, ports := g.ports
            cycles := ⟨g.cycles.1, fun k => by rw [set_lane]; split; exact g.cycles.2 _; exact g.cycles.2 _⟩
            idle := fun _ => rfl, still := g.still, zero := g.zero
            shut := ⟨fun e => (by rw [show s.phase = halting from e] at hr; cases hr), fun _ e => absurd hr e⟩
            partly := g.partly, filled := g.filled
            small := h0
            nowhere := by rw [set_lane, ite_eq_right (by omega)]; exact g.nowhere
            lanes := fun k hk => by
              rw [set_lane]
              split
              · next e => rw [e, has_none (by simp) (by simp)]; exact h1
              · next e => exact g.lanes k hk
            control := ⟨nofun, fun slot e => by
              rw [set_lane] at e
              split at e
              · cases e
              · exact absurd e (g.no_control (by omega) slot)⟩
            settling := ⟨nofun, fun k e => by
              rw [set_lane] at e
              split at e
              · cases e
              · next ne => exact absurd (g.settling.2 k e).2 ne⟩
            command := ⟨(by rintro (h | h) <;> cases h), nofun, nofun⟩ }
  rw [ite_eq_right h6]
  exact ⟨loans, .nil,
    { now := g.now, kept := g.kept, told := g.told, ports := g.ports, cycles := g.cycles
      idle := fun _ => rfl, still := g.still, zero := g.zero, shut := g.shut, partly := g.partly, filled := g.filled
      small := h0, nowhere := g.nowhere, lanes := g.lanes
      control := ⟨nofun, fun slot e => absurd e (g.no_control h5 slot)⟩
      settling := ⟨nofun, fun k e => absurd e (g.no_settling h6 k)⟩
      command := ⟨(by rintro (h | h) <;> cases h), nofun, nofun⟩ }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem allows_command {v : Nat} (h : bit v 0 = false) : Allows c (.write usbCommand v) t :=
  ⟨.inr rfl, fun _ e => (by rw [h] at e; cases e), fun e => absurd e (by decide)⟩

/-- Lanes do not notice what does not touch their rings. -/
theorem Lane.Has.moves {k : Nat} {l : Lane} {x : Option (Loan Work)} (h : l.Has c t k x) (more : t <:+ t')
    (holds : ∀ i ws, Holds c t i ws → Holds c t' i ws) : l.Has c t' k x := by
  have go : ∀ y, Lent c t (k / 4) (k % 4) l y → Lent c t' (k / 4) (k % 4) l y := by
    intro y h
    obtain ⟨setup, data, h1, h2, h3⟩ := h.request
    refine ⟨h.place, h.ticket, h.before.trans more, setup, data, h1, h2, ?_⟩
    cases data with
    | none => exact h3
    | some b => exact ⟨h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, holds _ _ h3.2.2.2.2⟩
  by_cases h2 : l.mode = 2
  · rw [has_busy h2] at h ⊢; obtain ⟨y, h1, h2', h3⟩ := h; exact ⟨y, h1, h2', go y h3⟩
  · by_cases h5 : l.mode = 5
    · rw [has_dead h5] at h ⊢; obtain ⟨y, h1, h2', h3⟩ := h; exact ⟨y, h1, h2', go y h3⟩
    · rw [has_none h2 h5] at h ⊢; exact h

/-- The controller is told to stand still. -/
theorem Good.stops (g : Good c s t time loans) (hw : s.work = 0) (rest look : Nat) :
    Good c { s with phase := halting, step := 0, rest, look } (.write usbCommand 0 :: t) time loans where
  now := g.now
  kept := ⟨allows_command rfl, g.kept⟩
  told := g.told.more
  ports := g.ports
  cycles := g.cycles
  idle _ := hw
  still _ v h := by rwa [register_write (.inr rfl), ite_eq_left rfl] at h
  zero h := by cases h
  shut := ⟨fun _ k hk => (by cases hk), fun h => absurd rfl h⟩
  partly h := by cases h
  filled h := by rcases h with h | h <;> cases h
  small := g.small
  nowhere := g.nowhere
  lanes k hk := (g.lanes k hk).moves (List.suffix_cons _ _) fun _ _ => id
  control := g.control
  settling := g.settling
  command := ⟨fun h => (by have h : s.work = 1 ∨ s.work = 2 := h; omega), fun h => (by have h : s.work = 1 := h; omega), fun h => (by have h : s.work = 3 := h; omega)⟩

/-- **The controller has failed.** -/
theorem Good.fails (g : Good c s t time loans) (n : Nat) : Goes c t time n loans (fail s) := by
  obtain ⟨loans', h1, h2, h3, h4, h5, -⟩ := g.gives_up n
  exact ⟨n, loans', h1, id, h2.stops h3 _ _⟩

/-- Nothing changes but what no fact is about. -/
theorem Good.waits (g : Good c s t time loans) (rest look batch turn lap given port status cleared serial : Nat) :
    Good c { s with rest, look, batch, turn, lap, given, port, status, cleared, serial } t time loans :=
  { now := g.now, kept := g.kept, told := g.told, ports := g.ports, cycles := g.cycles, idle := g.idle, still := g.still
    zero := g.zero, shut := g.shut, partly := g.partly, filled := g.filled, small := g.small, nowhere := g.nowhere, lanes := g.lanes
    control := g.control, settling := g.settling, command := g.command }

/-- A question changes nothing. -/
theorem Good.reads (g : Good c s t time loans) (r v : Nat) : Good c s (.read r v :: t) time loans :=
  { now := g.now, kept := ⟨trivial, g.kept⟩, told := g.told.more, ports := g.ports, cycles := g.cycles, idle := g.idle
    still := fun h v e => g.still h v (register_read.mp e)
    zero := fun h h' r v hr e => g.zero h h' r v hr (register_read.mp e)
    shut := g.shut
    partly := fun h => ⟨(g.partly h).1, (g.partly h).2.1, fun j h1 h2 => ((g.partly h).2.2 j h1 h2).more (by simp)⟩
    filled := g.filled, small := g.small, nowhere := g.nowhere
    lanes := fun k hk => (g.lanes k hk).moves (List.suffix_cons _ _) fun _ _ => id
    control := g.control, settling := g.settling
    command := ⟨g.command.1, g.command.2⟩ }

theorem goes_same {s' : State} (l : List Action) (h : added l = [])
    (g' : Good c s' t time loans) : Goes c t time n loans (s', l, []) :=
  ⟨n, loans, .nil, id, by simp only [h]; exact g'⟩

/-! ## The controller stands still -/

/-- **A controller that stands still is done with every buffer.** -/
theorem done_still {v : Nat} {b : Span} (h : ∀ v, Register t usbCommand v → v = 0) (hv : bit v 0 = true) :
    (hardware c.chip).Done (.read usbStatus v) t b :=
  .inr ⟨v, rfl, hv, fun ⟨w, h1, h2⟩ => by rw [h w h1] at h2; cases h2⟩

/-- A lane is closed, and its buffer comes back. -/
theorem says_freed {k : Nat} {e : Event} (hl : (s.lanes k).Has c t k (loans k))
    (d : ∀ x, loans k = some x → Lent c t (k / 4) (k % 4) (s.lanes k) x → x.Free driver c (e :: t)) :
    Says c (e :: t) time n loans (freed (s.lanes k)) n (loans.set k none) := by
  unfold freed
  by_cases h2 : (s.lanes k).mode = 2
  · rw [ite_eq_left h2]
    obtain ⟨x, h1, h3, h4⟩ := (has_busy h2).mp hl
    rw [h4.ticket]
    exact says_closed h1 h3 (d x h1 h4) nofun
  · rw [ite_eq_right h2]
    by_cases h5 : (s.lanes k).mode = 5
    · rw [ite_eq_left h5]
      obtain ⟨x, h1, h3, h4⟩ := (has_dead h5).mp hl
      rw [h4.ticket]
      exact .returns (d := driver) k x h1 h3 (d x h1 h4) .nil
    · rw [ite_eq_right h5, Loans.set_same ((has_none h2 h5).mp hl)]; exact .nil

/-- One more lane is closed after the controller stood still. -/
theorem Good.releases (g : Good c s t time loans) (hp : s.phase = halting) {v : Nat} (hv : bit v 0 = true) :
    Says c (.read usbStatus v :: t) time n loans (freed (s.lanes s.step)) n (loans.set s.step none) ∧
      Good c ({ s with step := s.step + 1 }.set s.step .fresh) (.read usbStatus v :: t) time (loans.set s.step none) := by
  have hw : s.work = 0 := g.idle (by rw [hp]; decide)
  have h0 : loans 0 = none := g.no_small (by omega)
  have g' := g.reads usbStatus v
  have hr : s.phase ≠ running := by rw [hp]; decide
  have m0 : ∀ k, ({ s with step := s.step + 1 }.set s.step .fresh).lanes k = if k = s.step then .fresh else s.lanes k :=
    fun k => rfl
  constructor
  · by_cases h : s.step = 0
    · have hm := g.nowhere
      rw [h, Loans.set_same h0]
      unfold freed; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact .nil
    · exact says_freed (g.lanes _ (by omega)) fun x _ h4 => free_now h4.before fun b _ => done_still (g.still (.inl hp)) hv
  · exact { now := g'.now, kept := g'.kept, told := g'.told, ports := g'.ports
            cycles := ⟨g.cycles.1, fun k => by rw [m0]; split; exact Nat.le_refl _; exact g.cycles.2 k⟩
            idle := g'.idle, still := g'.still, zero := g'.zero
            shut := ⟨fun _ k (hk : k < s.step + 1) => by
              rw [m0]; split
              · rfl
              · exact g.shut.1 hp k (by omega), fun h => absurd hp h⟩
            partly := fun h => (by rw [show s.phase = filling from h] at hp; cases hp)
            filled := g'.filled
            small := by
              have : (loans.set s.step none) 0 = none := by unfold Loans.set; split <;> trivial
              have w : ¬ (s.work = 1 ∨ s.work = 2 ∨ s.work = 4) := by omega
              exact (ite_eq_right (c := s.work = 1 ∨ s.work = 2 ∨ s.work = 4) w).mpr this
            nowhere := by rw [m0]; split; rfl; exact g.nowhere
            lanes := fun k hk => by
              rw [m0]; split
              · next e => rw [e, Loans.set_self, has_none (by decide) (by decide)]
              · next e => rw [Loans.set_other _ _ e]; exact g'.lanes k hk
            control := ⟨fun e => (by rw [show s.work = 5 from e] at hw; cases hw), fun slot e => by
              rw [m0] at e; split at e
              · cases e
              · exact absurd e (g.no_control (by omega) slot)⟩
            settling := ⟨fun e => (by rw [show s.work = 6 from e] at hw; cases hw), fun k e => by
              rw [m0] at e; split at e
              · cases e
              · exact absurd e (g.no_settling (by omega) k)⟩
            command := ⟨fun e => (by have e : s.work = 1 ∨ s.work = 2 := e; omega), fun e => (by have e : s.work = 1 := e; omega), fun e => (by have e : s.work = 3 := e; omega)⟩ }

end OdoDrive.Xhci
