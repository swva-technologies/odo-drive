-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Asks

/-!
# The xHCI driver's facts hold after an event

The event ring is the one place where the controller says that it is done with a buffer. `free_transfer` and
`free_disabled` are those two moments.
-/

namespace OdoDrive.Xhci

variable {c : Config} {s s' : State} {t t' : Trace} {time n n' : Nat} {loans loans' : Loans Work}

/-- An event was loaded that the driver may not have asked for. -/
theorem Good.loads (g : Good c s t time loans) (hp : s.phase ≠ filling) (a first : Nat) (ws : List Nat) :
    Good c s (.load a ws first :: t) time loans :=
  { now := g.now, kept := ⟨trivial, g.kept⟩, told := g.told.more, ports := g.ports, cycles := g.cycles, idle := g.idle
    still := fun h v e => g.still h v (register_load.mp e)
    zero := fun h h' r v hr e => g.zero h h' r v hr (register_load.mp e)
    shut := g.shut
    partly := fun h => absurd h hp
    filled := g.filled, small := g.small, nowhere := g.nowhere
    lanes := fun k hk => (g.lanes k hk).moves (List.suffix_cons _ _) fun _ _ => id
    control := g.control, settling := g.settling
    command := ⟨g.command.1, g.command.2⟩ }

/-- The step keeps every fact while the event ring is left as it is. -/
def Acts (c : Config) (t : Trace) (time n : Nat) (loans : Loans Work) (s : State) (a : Answer) : Prop :=
  Goes c t time n loans a ∧ (a.1.phase = halting ∨
    a.1.phase = running ∧ a.1.turn = s.turn ∧ a.1.lap = s.lap ∧
      ∀ turn lap, Turned c t turn lap → Turned c (added a.2.1 ++ t) turn lap)

theorem acts_fails (g : Good c s t time loans) (s0 : State) : Acts c t time n loans s0 (fail s) := ⟨g.fails n, .inl rfl⟩

theorem acts_fine {P : Nat → Prop} {l : List Action} {news : List (News Work)} (h : Says c t time n loans news n' loans')
    (hn : n ≤ 256 * s'.serial → n' ≤ 256 * s'.serial) (g : Good c s' t time loans') (hr : s'.phase = running)
    (e : s'.turn = s.turn ∧ s'.lap = s.lap) (f : ∀ a ∈ l, Fine c P a) (hp : Spare c s' P) :
    Acts c t time n loans s (s', l, news) :=
  ⟨⟨n', loans', h, hn, g.keeps (keeps_actions f) hp hr⟩, .inr ⟨hr, e.1, e.2, fun _ _ tu => tu.keeps (keeps_actions f)⟩⟩

theorem acts_quiet (g : Good c s t time loans) (hr : s.phase = running) : Acts c t time n loans s (quiet s) :=
  acts_fine (P := fun _ => False) .nil id g hr ⟨rfl, rfl⟩ nofun spare_none

/-! ## Two ways to know that a buffer is free -/

/-- **A transfer is over.** Its entry named the whole buffer. -/
theorem free_transfer {y : Loan Work} {slot lane : Nat} {l : Lane} {at_ a b d e : Nat} (h : Lent c t slot lane l y)
    (new : New t at_ [a, b, d, e]) (he : wide a b = c.base + 16 * (cellOf slot lane + if lane = 0 then 1 else 0))
    (h1 : kind e = 32) (h2 : bit e 2 = false) (h3 : bits d 24 8 ∉ [14, 15, 26, 27, 28]) :
    y.Free driver c (.load at_ [a, b, d, e] 3 :: t) := by
  refine free_now h.before fun s hs => .inl ⟨at_, _, _, rfl, new, rfl, .inl ⟨h1, by simp [h2], h3, ?_⟩⟩
  obtain ⟨setup, data, h4, -, h5⟩ := h.request
  rw [h4] at hs
  cases data with
  | none => cases hs
  | some x =>
    cases hs with
    | tail _ hs => cases hs
    | head =>
      obtain ⟨-, hl1, hl2, -, hh⟩ := h5
      refine ⟨low s.start, high s.start, s.length, ?_, ?_, ?_, .inr ⟨Nat.le_of_eq (wide_low_high s.start), ?_⟩⟩
      · show t.Wrote (wide a b) _
        rw [he]; exact hh 0 _ rfl
      · show t.Wrote (wide a b + 4) _
        rw [he]; exact hh 1 _ rfl
      · show t.Wrote (wide a b + 8) _
        rw [he]; exact hh 2 _ rfl
      · rw [wide_low_high]
        have : s.length ≤ 512 := by unfold shareLength at hl2; split at hl2 <;> omega
        simp only [bits]; omega

/-- The rules hold for what the controller follows, too. -/
theorem follows_prepared (z : c.Sizes) (k : t.Kept (Allows c)) {p : Place} (h : (walk c.chip).Follows t p) : Prepared c t p := by
  let r : (walk c.chip).Rules c.memory.grant :=
    { Allows := Allows c, Prepared := Prepared c, begins := fun k h => begins z k h, moves := fun k h m => moves z k h m
      stays := fun ha _ => stays ha, touches := fun _ h m => touches_walk z h m, stores := stores_rings z }
  exact r.follows h k

/-- **A device is disabled.** Then nothing leads to its buffers any more. -/
theorem free_disabled (z : c.Sizes) (k : t.Kept (Allows c)) {y : Loan Work} {slot lane cycle target : Nat} {l : Lane}
    {at_ a b d e x1 x2 x3 : Nat} (h : Lent c t slot lane l y) (new : New t at_ [a, b, d, e]) (he : wide a b = c.base + 2048)
    (h1 : kind e = 33) (h2 : bits d 24 8 = 1) (hc : cycle ≤ 1 ∧ target < 32)
    (hh : Holds c t 128 [x1, x2, x3, last 10 0 cycle + 2 ^ 16 * target + 2 ^ 24 * slot]) : y.Free driver c (.load at_ [a, b, d, e] 3 :: t) := by
  have hz := z.slots
  have hs := h.place
  have kl := kind_last (type := 10) (flags := 0) (cycle := cycle) (slot := slot) (by decide) (by omega) (by omega) hc.2
  refine free_now h.before fun s hs' => .inl ⟨at_, _, _, rfl, new, rfl, .inr ⟨h1, h2, _, ?_, kl.1, ?_⟩⟩
  · show t.Wrote (wide a b + 12) _
    rw [he, show c.base + 2048 + 12 = c.base + 16 * 128 + 4 * 3 by omega]; exact hh 3 _ rfl
  · intro slot' p cy last' q size hf hr hk hq hd hn
    rw [kl.2]
    refine Decidable.byContradiction fun ne => hn ?_
    obtain ⟨setup, data, h4, -, h5⟩ := h.request
    rw [h4] at hs'
    cases data with
    | none => cases hs'
    | some x =>
      cases hs' with
      | tail _ hs' => cases hs'
      | head =>
        obtain ⟨⟨p1, lane', i, p2, p3, rfl⟩, -, f, -⟩ := follows_prepared z k hf
        obtain ⟨w0, w1, hw0, hw1, rfl⟩ := hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        have within : (⟨wide (w0 / 2 ^ 0 * 2 ^ 0) w1, bits size 0 17⟩ : Span).Within (c.share slot' lane') := by
          rcases lane_okay f p1 p2 p3 hw0 hw1 hd hr.1 with h | h | ⟨-, h | h | h⟩
          · omega
          · omega
          · simpa using h.2
          · omega
          · omega
        refine shares_apart hs.2.2 p2 (.inl (fun e => ne e.symm)) (.inr ⟨by rw [h5.1]; exact Nat.le_refl _, ?_⟩) within
        rw [h5.1]; exact Nat.add_le_add_left h5.2.2.1 _

/-! ## An endpoint has news -/

/-- A lane without a request may change its mode. -/
theorem Good.turns_idle (g : Good c s t time loans) (hr : s.phase = running) {key : Nat} (hk : 1 ≤ key) {l : Lane}
    (h0 : loans key = none) (hc : l.cycle ≤ 1) (hm : l.mode ≠ 2 ∧ l.mode ≠ 5)
    (e : s'.phase = s.phase ∧ s'.now = s.now ∧ s'.cycle = s.cycle ∧ s'.kind = s.kind ∧ s'.ticket = s.ticket ∧ s'.shape = s.shape)
    (m : ∀ j, s'.lanes j = if j = key then l else s.lanes j) (w : Turns c s s' key (s.lanes key) l none) :
    Good c s' t time loans := by
  have := g.sets (P := fun _ => False) hr .rfl hk hc ((has_none hm.1 hm.2).mpr rfl) (fun h => h.elim) (fun _ _ _ _ _ h => h) e m w
  rwa [Loans.set_same h0] at this

theorem Good.transfers (g : Good c s t time loans) (hr : s.phase = running) {slot lane entry at_ a b d e : Nat}
    (hs : 1 ≤ slot ∧ slot ≤ c.slots ∧ lane < 3) (new : New t at_ [a, b, d, e])
    (he : wide a b = c.base + 16 * (cellOf slot lane + entry)) (h1 : kind e = 32) (h2 : bit e 2 = false)
    (h3 : bits d 24 8 ∉ [14, 15, 26, 27, 28]) (left : Nat) :
    Acts c (.load at_ [a, b, d, e] 3 :: t) time n loans s (transferred c s slot lane entry (bits d 24 8) left) := by
  have g' := g.loads (by rw [hr]; decide) at_ 3 [a, b, d, e]
  have key : 1 ≤ 4 * slot + lane := by omega
  have cy := g.cycles.2 (4 * slot + lane)
  have q : (4 * slot + lane) / 4 = slot ∧ (4 * slot + lane) % 4 = lane := by omega
  unfold transferred
  simp only
  by_cases m2 : (s.lanes (4 * slot + lane)).mode = 2
  · rw [ite_eq_left m2]
    obtain ⟨y, l1, l2, l3⟩ := (has_busy m2).mp (g.lanes _ key)
    obtain ⟨y', l1', -, l4⟩ := (has_busy m2).mp (g'.lanes _ key)
    rw [l1] at l1'; cases l1'
    rw [q.1, q.2] at l3 l4
    have says : ∀ moved, y.Free driver c (.load at_ [a, b, d, e] 3 :: t) → (∀ m, moved = some m → m ≤ (y.request.buffers.map (·.length)).sum) →
        Says c (.load at_ [a, b, d, e] 3 :: t) time n loans (closed (s.lanes (4 * slot + lane)).ticket moved) n
          (loans.set (4 * slot + lane) none) := by
      intro moved free hm; rw [l3.ticket]; exact says_closed l1 l2 free hm
    -- What becomes of the work if the lane is not left waiting.
    have turns : ∀ (l : Lane) (x : Option (Loan Work)), l.mode ≠ 2 → l.mode ≠ 3 →
        Turns c s ({ s with work := if lane = 0 then 0 else s.work }.set (4 * slot + lane) l) (4 * slot + lane)
          (s.lanes (4 * slot + lane)) l x := by
      intro l x a1 a2
      by_cases h0 : lane = 0
      · subst h0
        have := g.control.2 slot m2
        exact .inr ⟨.inr ⟨.inl this.1, by omega⟩, .inl ⟨rfl, a1, a2⟩⟩
      · refine .inl ⟨?_, rfl, rfl, by omega, a2, by omega⟩
        show (if lane = 0 then 0 else s.work) = s.work
        rw [ite_eq_right h0]
    -- The buffer is free, and the lane goes to a mode without a request.
    have over : ∀ (moved : Option Nat) (mode : Nat) (l : List Action), mode ≠ 2 → mode ≠ 3 → mode ≠ 5 → (∀ a ∈ l, Fine c (fun _ => False) a) →
        y.Free driver c (.load at_ [a, b, d, e] 3 :: t) → (∀ m, moved = some m → m ≤ (y.request.buffers.map (·.length)).sum) →
        Acts c (.load at_ [a, b, d, e] 3 :: t) time n loans s
          ({ s with work := if lane = 0 then 0 else s.work }.set (4 * slot + lane) { s.lanes (4 * slot + lane) with mode }, l,
            closed (s.lanes (4 * slot + lane)).ticket moved) := by
      intro moved mode l a1 a2 a3 fine free hm
      refine acts_fine (P := fun _ => False) (says _ free hm) id ?_ hr ⟨rfl, rfl⟩ fine spare_none
      exact g'.sets (P := fun _ => False) hr .rfl key (l := { s.lanes (4 * slot + lane) with mode }) cy ((has_none a1 a3).mpr rfl)
        (fun h => h.elim) (fun _ _ _ _ _ h => h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (turns _ _ a1 a2)
    have share : ∀ a ∈ ([.refresh (c.share slot lane)] : List Action), Fine c (fun _ => False) a := by
      simp only [List.forall_mem_cons]; exact ⟨trivial, nofun⟩
    obtain ⟨setup, data, r1, r2, r3⟩ := l3.request
    by_cases h0 : (s.lanes (4 * slot + lane)).length ≠ 0 ∧ entry = if lane = 0 then 1 else 0
    · rw [ite_eq_left h0]
      have free : y.Free driver c (.load at_ [a, b, d, e] 3 :: t) :=
        free_transfer l3 new (by rw [he, h0.2]) h1 h2 h3
      obtain ⟨x, rfl⟩ : ∃ x, data = some x := by
        cases data with
        | none => exact absurd r3 h0.1
        | some x => exact ⟨x, rfl⟩
      obtain ⟨-, -, -, r4, -⟩ := r3
      have small : ∀ m, (if (bits d 24 8 = 1 ∨ bits d 24 8 = 13) ∧ left ≤ (s.lanes (4 * slot + lane)).length then
          some ((s.lanes (4 * slot + lane)).length - left) else none) = some m → m ≤ (y.request.buffers.map (·.length)).sum := by
        intro m hm
        split at hm
        · cases hm; rw [r1, r4]; simp [Work.buffers]
        · cases hm
      by_cases h4 : (bits d 24 8 = 1 ∨ bits d 24 8 = 13) ∧ lane = 0
      · -- The data are here, and the device has yet to confirm the transfer.
        rw [ite_eq_left h4]
        obtain ⟨h4, rfl⟩ := h4
        have w := g.control.2 slot m2
        refine acts_fine (P := fun _ => False) (says _ free small) id ?_ hr ⟨rfl, rfl⟩ share spare_none
        exact g'.sets (P := fun _ => False) hr .rfl key (l := { s.lanes (4 * slot + 0) with mode := 3 }) cy
          ((has_none (by simp) (by simp)).mpr rfl) (fun h => h.elim) (fun _ _ _ _ _ h => h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          (fun _ => rfl) (.inr ⟨.inr ⟨.inl w.1, by omega⟩, .inr (.inr ⟨rfl, (show 4 * slot + 0 = 4 * s.slot by omega), rfl⟩)⟩)
      · rw [ite_eq_right h4]
        exact over _ _ _ (by split <;> decide) (by split <;> decide) (by split <;> decide) share free small
    rw [ite_eq_right h0]
    by_cases h4 : (s.lanes (4 * slot + lane)).length = 0 ∧ entry = 2
    · rw [ite_eq_left h4]
      have hb : y.request.buffers = [] := by
        cases data with
        | none => rw [r1]; rfl
        | some x => exact absurd h4.1 (by have := r3.2.1; have := r3.2.2.2.1; omega)
      exact over _ _ _ (by split <;> decide) (by split <;> decide) (by split <;> decide) nofun (free_none hb _)
        (fun m hm => by split at hm <;> cases hm; exact Nat.zero_le _)
    · rw [ite_eq_right h4]
      refine acts_fine (P := fun _ => False) (by rw [l3.ticket]; exact .ends (d := driver) _ y none l1 l2 nofun .nil) id ?_ hr ⟨rfl, rfl⟩ nofun spare_none
      refine g'.sets (P := fun _ => False) hr .rfl key (l := { s.lanes (4 * slot + lane) with mode := 5 }) cy ?_
        (fun h => h.elim) (fun _ _ _ _ _ h => h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (turns _ _ (by simp) (by simp))
      rw [has_dead rfl, q.1, q.2]
      exact ⟨_, rfl, rfl, l4.place, l4.ticket, l4.before, l4.request⟩
  · rw [ite_eq_right m2]
    split
    · next h0 =>
      have w := g.settling.2 _ h0.1
      obtain rfl : lane = 0 := by omega
      have none_ := (has_none (by omega) (by omega)).mp (g.lanes _ key)
      unfold quiet
      refine acts_fine (P := fun _ => False) .nil id ?_ hr ⟨rfl, rfl⟩ nofun spare_none
      refine g'.turns_idle hr key (l := { s.lanes (4 * slot + 0) with mode := if bits d 24 8 = 1 then 1 else 4 }) none_ cy
        (by simp only; split <;> decide) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) ?_
      exact .inr ⟨.inr ⟨.inr w.1, w.2⟩, .inl ⟨rfl, by simp only; split <;> decide, by simp only; split <;> decide⟩⟩
    · exact acts_quiet g' hr

/-! ## A command is over -/

/-- A lane opens, if the device has its endpoint. -/
theorem Good.opens_lane (g : Good c s t time loans) (hr : s.phase = running) (hw : s.work = 0) {key : Nat} (hk : 1 ≤ key)
    (h0 : (s.lanes key).mode = 0) (door : Nat) : Good c (s.opens key door) t time loans ∧ (s.opens key door).phase = running ∧
      (s.opens key door).work = 0 ∧ (∀ j, j ≠ key → (s.opens key door).lanes j = s.lanes j) ∧
      (s.opens key door).turn = s.turn ∧ (s.opens key door).lap = s.lap ∧ (s.opens key door).ticket = s.ticket ∧
      (s.opens key door).serial = s.serial := by
  unfold State.opens
  split
  · exact ⟨g, hr, hw, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨?_, hr, hw, fun j hj => ite_eq_right hj, rfl, rfl, rfl, rfl⟩
    exact g.turns_idle hr hk (l := { s.lanes key with mode := 1, door }) ((has_none (by omega) (by omega)).mp (g.lanes key hk))
      (g.cycles.2 key) (by simp) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (.inr ⟨.inl hw, .inl ⟨hw, by simp, by simp⟩⟩)

/-- A lane is closed, and its loan is gone. -/
theorem Good.shuts (g : Good c s t time loans) (hr : s.phase = running) (hw : s.work = 0) {key : Nat} (hk : 1 ≤ key) :
    Good c (s.set key { s.lanes key with mode := 0 }) t time (loans.set key none) :=
  g.sets (P := fun _ => False) hr .rfl hk (l := { s.lanes key with mode := 0 }) (g.cycles.2 key)
    ((has_none (by simp) (by simp)).mpr rfl) (fun h => h.elim) (fun _ _ _ _ _ h => h) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    (fun _ => rfl) (.inr ⟨.inl hw, .inl ⟨hw, by simp, by simp⟩⟩)

/-- **The command that was open is over.** -/
theorem Good.completes (z : c.Sizes) (g : Good c s t time loans) (hr : s.phase = running) (hw : s.work = 1) {at_ a b d e : Nat}
    (new : New t at_ [a, b, d, e]) (he : wide a b = c.base + 2048) (h1 : kind e = 33) (slot : Nat) :
    Acts c (.load at_ [a, b, d, e] 3 :: t) time n loans s (completed c s (bits d 24 8) slot) := by
  have g' := g.loads (by rw [hr]; decide) at_ 3 [a, b, d, e]
  have cl := fun moved hm => g'.closes (.inl hw) moved hm n
  have simple : ∀ moved, (∀ m, moved = some m → m = 0) →
      Acts c (.load at_ [a, b, d, e] 3 :: t) time n loans s ({ s with work := 0 }, [], closed s.ticket moved) := fun moved hm =>
    acts_fine (P := fun _ => False) (cl moved hm).1 id (cl moved hm).2 hr ⟨rfl, rfl⟩ nofun spare_none
  have zero : ∀ m, some 0 = some m → m = 0 := fun m h => by cases h; rfl
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := g.command.1 (.inl hw)
  unfold completed
  simp only
  by_cases h9 : s.kind = 9
  · rw [ite_eq_left h9]
    split
    · exact simple none nofun
    split
    · next h =>
      obtain ⟨h2, h3⟩ := cl (some 0) zero
      refine acts_fine (P := fun _ => False) h2 id ?_ hr ⟨rfl, rfl⟩ nofun spare_none
      have h4 := h3.waits s.rest s.look s.batch s.turn s.lap slot s.port s.status s.cleared s.serial
      exact h4.turns_idle (l := { s.lanes (4 * slot + 3) with mode := 1 }) hr (show 1 ≤ 4 * slot + 3 by omega)
        ((has_none (l := s.lanes (4 * slot + 3)) (by omega) (by omega)).mp (h3.lanes _ (by omega))) (g.cycles.2 _) (by simp)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (.inr ⟨.inl rfl, .inl ⟨rfl, by simp, by simp⟩⟩)
    · exact acts_fails g' s
  rw [ite_eq_right h9]
  by_cases h10 : s.kind = 10
  · rw [ite_eq_left h10]
    split
    · exact acts_fails g' s
    next hc =>
    have hc : bits d 24 8 = 1 := Decidable.not_not.mp hc
    obtain ⟨cy, x1, x2, x3, x4, hcy, hh⟩ := g.command.2.1 hw
    rw [h10] at hh
    have hs := k4 h9
    have free : ∀ e' y, e' < 3 → loans (4 * s.slot + e') = some y → Lent c t s.slot e' (s.lanes (4 * s.slot + e')) y →
        y.Free driver c (.load at_ [a, b, d, e] 3 :: t) := fun e' y _ _ h => free_disabled z g.kept h new he h1 hc hcy hh
    have one : ∀ e', e' < 3 → ∀ l' : Loans Work, l' (4 * s.slot + e') = loans (4 * s.slot + e') →
        Says c (.load at_ [a, b, d, e] 3 :: t) time n l' (freed (s.lanes (4 * s.slot + e'))) n (l'.set (4 * s.slot + e') none) := by
      intro e' he' l' hl'
      have q : (4 * s.slot + e') / 4 = s.slot ∧ (4 * s.slot + e') % 4 = e' := by omega
      refine says_freed (by rw [hl']; exact g.lanes _ (by omega)) fun y hy h => ?_
      rw [q.1, q.2] at h
      exact free e' y he' (hl' ▸ hy) h
    obtain ⟨x, l1, l2⟩ := g.has_small (.inl hw)
    have r3 : loans (4 * s.slot + 3) = none := by
      have q : (4 * s.slot + 3) / 4 = s.slot ∧ (4 * s.slot + 3) % 4 = 3 := by omega
      have hl := g.lanes (4 * s.slot + 3) (by omega)
      by_cases m2 : (s.lanes (4 * s.slot + 3)).mode = 2
      · obtain ⟨_, _, _, h⟩ := (has_busy m2).mp hl; rw [q.1, q.2] at h; exact absurd h.place.2.2 (by decide)
      · by_cases m5 : (s.lanes (4 * s.slot + 3)).mode = 5
        · obtain ⟨_, _, _, h⟩ := (has_dead m5).mp hl; rw [q.1, q.2] at h; exact absurd h.place.2.2 (by decide)
        · exact (has_none m2 m5).mp hl
    have s0 := one 0 (by decide) loans rfl
    have s1 := one 1 (by decide) _ (Loans.set_other loans (key := 4 * s.slot + 0) none (by omega))
    have s2 := one 2 (by decide) ((loans.set (4 * s.slot + 0) none).set (4 * s.slot + 1) none)
      (by rw [Loans.set_other _ _ (by omega), Loans.set_other _ _ (by omega)])
    have s3 := says_closed (d := driver) (c := c) (t := .load at_ [a, b, d, e] 3 :: t) (time := time) (n := n) (key := 0) (x := x)
      (moved := some 0) (l := ((loans.set (4 * s.slot + 0) none).set (4 * s.slot + 1) none).set (4 * s.slot + 2) none)
      (by rw [Loans.set_other _ _ (by omega), Loans.set_other _ _ (by omega), Loans.set_other _ _ (by omega)]; exact l1)
      l2.over (free_none l2.buffers _) (fun m h => by cases h; exact Nat.zero_le _)
    rw [l2.same] at s3
    have h3 := (((((cl none nofun).2.shuts hr rfl (key := 4 * s.slot + 0) (by omega)).shuts hr rfl (key := 4 * s.slot + 1)
      (by omega)).shuts hr rfl (key := 4 * s.slot + 2) (by omega)).shuts hr rfl (key := 4 * s.slot + 3) (by omega))
    refine acts_fine (P := fun _ => False) (((s0.append s1).append s2).append s3) id ?_ hr ⟨rfl, rfl⟩ nofun spare_none
    refine cast (congrArg _ ?_) h3
    funext k
    unfold Loans.set
    by_cases e3 : k = 4 * s.slot + 3
    · rw [ite_eq_left e3, e3, r3]; simp
    · rw [ite_eq_right e3]
      repeat' split
      all_goals rfl
  rw [ite_eq_right h10]
  by_cases h15 : s.kind = 15
  · rw [ite_eq_left h15]
    split
    · -- One endpoint was stopped. The next command says what is left.
      have g1 := g'.waits s.rest s.look s.batch s.turn s.lap s.given s.port s.status (s.cleared + 1) s.serial
      obtain ⟨h3, h4⟩ := g1.closes_slot z hr (.inl hw) (k4 h9)
      exact ⟨⟨n, loans, .nil, id, h3⟩, .inr ⟨hr, rfl, rfl, h4⟩⟩
    · exact acts_fails g' s
  rw [ite_eq_right h15]
  split
  · split
    · next h11 =>
      obtain ⟨h2, h3⟩ := cl none nofun
      refine acts_fine (P := fun _ => False) h2 id ?_ hr ⟨rfl, rfl⟩ nofun spare_none
      have m0 := k6 h11
      exact h3.turns_idle (l := { s.lanes (4 * s.slot) with mode := 4 }) hr (by have := k4 h9; omega)
        ((has_none (l := s.lanes (4 * s.slot)) (by omega) (by omega)).mp (h3.lanes _ (by have := k4 h9; omega))) (g.cycles.2 _) (by simp)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (.inr ⟨.inl rfl, .inl ⟨rfl, by simp, by simp⟩⟩)
    · exact simple none nofun
  obtain ⟨h2, h3⟩ := cl (some 0) zero
  split
  · next h11 =>
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := h3.opens_lane hr rfl (key := 4 * s.slot) (by have := k4 h9; omega) (k6 h11) 1
    exact acts_fine (P := fun _ => False) (by rw [o7]; exact h2) id o1 o2 ⟨o5, o6⟩ nofun spare_none
  split
  · next h12 =>
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := h3.opens_lane hr rfl (key := 4 * s.slot + 1) (by omega) (k7 h12).1 s.shape.first.number
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := o1.opens_lane o2 o3 (key := 4 * s.slot + 2) (by omega)
      (by rw [o4 _ (by omega)]; exact (k7 h12).2) s.shape.second.number
    exact acts_fine (P := fun _ => False) (by rw [p7, o7]; exact h2) id p1 p2 ⟨p5.trans o5, p6.trans o6⟩ nofun spare_none
  · exact simple (some 0) zero

/-! ## Any event -/

theorem Good.stopped (g : Good c s t time loans) (hr : s.phase = running) (hw : s.work = 3) :
    Good c ({ s with work := 0, cycle := 1 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := 4 }) t time loans := by
  obtain ⟨-, k1, -, m0⟩ := g.command.2.2 hw
  have g' : Good c { s with work := 0, cycle := 1 } t time loans :=
  { now := g.now, kept := g.kept, told := g.told, ports := g.ports, cycles := ⟨Nat.le_refl _, g.cycles.2⟩
    idle := fun _ => rfl, still := g.still, zero := g.zero, shut := g.shut, partly := g.partly, filled := g.filled
    small := g.no_small (by omega), nowhere := g.nowhere, lanes := g.lanes
    control := ⟨nofun, fun slot e => absurd e (g.no_control (by omega) slot)⟩
    settling := ⟨nofun, fun k e => absurd e (g.no_settling (by omega) k)⟩
    command := ⟨(by rintro (h | h) <;> cases h), nofun, nofun⟩ }
  exact g'.turns_idle (l := { s.lanes (4 * s.slot) with mode := 4 }) hr (by omega)
    ((has_none (l := s.lanes (4 * s.slot)) (by omega) (by omega)).mp (g.lanes _ (by omega))) (g.cycles.2 _) (by simp)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ => rfl) (.inr ⟨.inl rfl, .inl ⟨rfl, by simp, by simp⟩⟩)

/-- **Whatever event comes.** -/
theorem Good.handles (z : c.Sizes) (g : Good c s t time loans) (hr : s.phase = running) {at_ a b d e : Nat}
    (new : New t at_ [a, b, d, e]) : Acts c (.load at_ [a, b, d, e] 3 :: t) time n loans s (event c s a b d e) := by
  have g' := g.loads (by rw [hr]; decide) at_ 3 [a, b, d, e]
  have still : Acts c (.load at_ [a, b, d, e] 3 :: t) time n loans s (quiet s) := acts_quiet g' hr
  unfold event
  simp only
  split
  · next h1 =>
    split
    · next h =>
      obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := h
      refine g.transfers hr ⟨by omega, h5, by omega⟩ new ?_ h1 (by simpa using h2) h3 _
      unfold cellOf; omega
    · exact still
  split
  · next h1 =>
    split
    · next hw =>
      split
      · next he =>
        split
        · exact acts_fails g' s
        · exact g.completes z hr hw new he h1 _
      · exact still
    split
    · next hw =>
      -- The command ring stands still.
      have ha := z.aligned.2.2
      refine acts_fine (P := fun i => i = 128) .nil id (g'.stopped hr hw.1) hr ⟨rfl, rfl⟩ ?_
        (fun i hi => ⟨fun _ => nofun, fun h => by omega⟩)
      simp only [List.forall_mem_cons]
      refine ⟨⟨rfl, 128, 0, 0, 0, 0, by unfold Config.cells; omega, by omega, rfl, ?_, rfl, by unfold Ring; omega⟩,
        ⟨by decide, ?_⟩, ⟨by decide, by aims⟩, nofun⟩
      · unfold Okay
        simp only [show 128 / 256 = 0 from rfl, show 128 % 256 = 128 from rfl, ite_eq_left]
        exact ⟨fun h => by omega, fun _ => .inl kind_zero, fun h => by omega, fun h => by omega⟩
      · refine ⟨?_, ?_, ?_, fun _ => ⟨1, by decide, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> intro h
        all_goals try exact absurd h (by decide)
        intro hi e; simp only [commandLow, segments, interrupters] at e hi; omega
    · exact still
  split
  · unfold quiet
    exact acts_fine (P := fun _ => False) .nil id (g'.waits _ _ _ _ _ _ _ _ _ _) hr ⟨rfl, rfl⟩ nofun spare_none
  split
  · exact acts_fails g' s
  · exact still

/-- The controller has failed while it was being started. -/
theorem fully_fails_early (g : Good c s t time loans) (hr : s.phase ≠ running) (a first : Nat) (ws : List Nat) :
    Fully c (.load a ws first :: t) time n loans (fail s) := by
  by_cases h : s.phase = filling
  · have hw := g.idle hr
    have : Good c { s with phase := waking } t time loans :=
      g.begins_phase hw (g.shut.2 (by rw [h]; decide) hr) rfl hw rfl g.cycles.1 (by simp only; decide) g.kept g.told
        (fun _ => g.zero (by rw [h]; decide) (by rw [h]; decide)) nofun nofun
    have f := fully_fails (n := n) (this.loads (by simp only; decide) a first ws)
    have e : ∀ p, fail { s with phase := p } = fail s := by
      intro p; unfold fail giveUp; simp only [hw]; rfl
    rwa [e] at f
  · exact fully_fails (g.loads h a first ws)

/-- The next event of the ring. -/
theorem Turned.next {turn lap at_ e first : Nat} {a b d : Nat} (h : Turned c t turn lap) (ha : at_ = c.event turn)
    (hb : e % 2 = lap) : Turned c (.load at_ [a, b, d, e] first :: t) ((turn + 1) % 32) (if (turn + 1) % 32 = 0 then 1 - lap else lap) := by
  have h1 := h.small
  have h2 := h.cycle
  refine ⟨Nat.mod_lt _ (by decide), by split <;> omega, fun j hj => ?_⟩
  by_cases e' : j = turn
  · subst e'; subst ha
    have := seen_load (t := t) (at_ := c.event j) (n := first) (w := [a, b, d, e])
    refine cast (congrArg _ ?_) this
    show bit e 0 = _
    unfold bit; rw [Nat.testBit_zero, hb]
    clear this h
    rcases (by omega : lap = 0 ∨ lap = 1) with rfl | rfl <;> (repeat' split) <;> first | rfl | omega
  · have := (h.seen j hj).more (e := .load at_ [a, b, d, e] first) fun w n => ⟨by
      rw [ha]; intro x; injection x with x; unfold Config.event at x; omega, by simp⟩
    refine cast (congrArg _ ?_) this
    clear this h
    rcases (by omega : lap = 0 ∨ lap = 1) with rfl | rfl <;> (repeat' split) <;> first | rfl | omega

/-- **An event was read,** or something that was not asked for. -/
theorem Good.loadeds (z : c.Sizes) (g : Good c s t time loans)
    (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap) (at_ first : Nat) (words : List Nat) :
    Fully c (.load at_ words first :: t) time n loans (loaded c s at_ words first) := by
  unfold loaded
  split
  · next h => exact fully_quiet (g.loads (by omega) _ _ _) (fun h' => by rcases h' with h' | h' <;> (rw [h'] at h; exact absurd h (by decide))) rfl
  split
  · next h => exact fully_fails_early g h _ _ _
  next h h0 =>
  have hr : s.phase = running := Decidable.not_not.mp h0
  have tr := tu (.inr hr)
  have g' := g.loads (by rw [hr]; decide) at_ first words
  split
  rotate_left
  · exact fully_fails g'
  next a b d e =>
  split
  · exact fully_fails g'
  next h3 =>
  obtain ⟨h1, rfl⟩ : at_ = c.event s.turn ∧ first = 3 := by
    constructor <;> (refine Decidable.byContradiction fun x => h3 ?_)
    · exact .inl x
    · exact .inr (.inl x)
  clear h3
  split
  · next h2 =>
    -- Nothing new.
    obtain ⟨l, hl, hl'⟩ := onward_is (c := c) s []
    rw [hl]
    have tl : Turned c (.load at_ [a, b, d, e] 3 :: t) s.turn s.lap := by
      refine ⟨tr.small, tr.cycle, fun j hj => ?_⟩
      by_cases e' : j = s.turn
      · subst e'; subst h1
        have := seen_load (t := t) (at_ := c.event s.turn) (n := 3) (w := [a, b, d, e])
        refine cast (congrArg _ ?_) this
        show bit e 0 = _
        unfold bit; rw [Nat.testBit_zero, ite_eq_right (Nat.lt_irrefl _)]
        have := tr.cycle
        congr 1; apply propext; omega
      · exact (tr.seen j hj).more fun w n => ⟨by
          rw [h1]; intro x; injection x with x; unfold Config.event at x; omega, by simp⟩
    exact fully_fine (P := fun _ => False) .nil id g' hr tl (by simpa using hl' _) spare_none
  next h4 =>
  have h2 : e % 2 = s.lap := Decidable.not_not.mp h4
  have new : New t at_ [a, b, d, e] := by
    subst h1
    refine (tr.seen s.turn tr.small).new ?_
    show bit e 0 ≠ _
    unfold bit; rw [Nat.testBit_zero, h2, ite_eq_right (Nat.lt_irrefl _)]
    have := tr.cycle
    rcases (by omega : s.lap = 0 ∨ s.lap = 1) with h | h <;> rw [h] <;> decide
  have acts := g.handles (n := n) z hr new
  have tn := tr.next (a := a) (b := b) (d := d) (first := 3) h1 h2
  generalize hx : event c s a b d e = x at acts
  obtain ⟨s1, actions, news⟩ := x
  simp only
  obtain ⟨⟨n', loans', a1, a2, a3⟩, a4⟩ := acts
  simp only at a1 a2 a3 a4
  split
  · next h3 =>
    exact ⟨⟨n', loans', a1, a2, a3⟩, fun h => by
      rcases a4 with a4 | a4
      · simp only [a4] at h; rcases h with h | h <;> cases h
      · exact absurd a4.1 h3⟩
  next h3 =>
  obtain ⟨hr1, e1, e2, a5⟩ := a4.resolve_left (fun h => h3 (by rw [h]; decide))
  have dq : ∀ v w, ∀ a ∈ ([.write dequeueLow v, .write dequeueHigh w] : List Action), Fine c (fun _ => False) a := by
    intro v w; simp only [List.forall_mem_cons]; exact ⟨(fine_dequeue (w := 0)).1, (fine_dequeue (v := 0)).2, nofun⟩
  -- Whatever fine actions follow, and whatever becomes of the counters.
  have after : ∀ (more : List Action) (s2 : State), (∀ a ∈ more, Fine c (fun _ => False) a) → Good c s2 (added actions ++ .load at_ [a, b, d, e] 3 :: t) time loans' →
      s2.phase = running → s2.serial = s1.serial → s2.turn = (s1.turn + 1) % 32 → s2.lap = (if (s1.turn + 1) % 32 = 0 then 1 - s1.lap else s1.lap) →
      Fully c (.load at_ [a, b, d, e] 3 :: t) time n loans (s2, actions ++ more, news) := by
    intro more s2 fine g2 r2 e3 e4 e5
    have k := keeps_actions (t := added actions ++ .load at_ [a, b, d, e] 3 :: t) fine
    refine ⟨⟨n', loans', a1, by simp only [e3]; exact a2, ?_⟩, fun _ => ?_⟩
    · simp only; rw [added_append, List.append_assoc]; exact g2.keeps k spare_none r2
    · simp only; rw [added_append, List.append_assoc, e4, e5, e1, e2]
      exact (a5 _ _ tn).keeps k
  split
  · obtain ⟨l, hl, hl'⟩ := onward_is (c := c)
      ({ s1 with turn := (s1.turn + 1) % events, lap := if (s1.turn + 1) % events = 0 then 1 - s1.lap else s1.lap, batch := s1.batch - 1, rest := s1.now })
      (actions ++ [.write dequeueLow (low (c.event ((s1.turn + 1) % events)) + 8), .write dequeueHigh (high (c.event ((s1.turn + 1) % events)))])
    simp only [hl]
    rw [List.append_assoc]
    exact after _ _ (List.forall_mem_append.mpr ⟨dq _ _, hl' _⟩) (a3.waits _ _ _ _ _ _ _ _ _ _) hr1 rfl rfl rfl
  · rw [List.append_assoc]
    refine after _ _ (List.forall_mem_append.mpr ⟨dq _ _, ?_⟩) (a3.waits _ _ _ _ _ _ _ _ _ _) hr1 rfl rfl rfl
    simp only [List.forall_mem_cons]; exact ⟨trivial, nofun⟩

end OdoDrive.Xhci
