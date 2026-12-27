-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Steps

/-!
# The xHCI driver's start keeps its facts

From a controller that stands still to one that runs: the reset, the filling of the memory and the registers.
-/

namespace OdoDrive.Xhci

variable {c : Config} {s : State} {t t' : Trace} {time n : Nat} {loans : Loans Work}

/-- No lane has a request, if none that is not closed is there. -/
theorem Good.no_loans (g : Good c s t time loans) (hw : s.work = 0)
    (h : ∀ k, (s.lanes k).mode ≠ 2 ∧ (s.lanes k).mode ≠ 3 ∧ (s.lanes k).mode ≠ 5) : loans = fun _ => none := by
  funext k
  by_cases hk : k = 0
  · subst hk; exact g.no_small (by omega)
  · exact (has_none (h k).1 (h k).2.2).mp (g.lanes k (by omega))

/-- A new phase of the start, in which nothing is open and no lane has a request. -/
theorem Good.begins_phase (g : Good c s t time loans) (hw : s.work = 0)
    (h : ∀ k, (s.lanes k).mode ≠ 2 ∧ (s.lanes k).mode ≠ 3 ∧ (s.lanes k).mode ≠ 5) {s' : State} (hs : s'.lanes = s.lanes)
    (hw' : s'.work = 0) (hn : s'.now = s.now) (hc : s'.cycle ≤ 1) (hp : resetting ≤ s'.phase ∧ s'.phase ≤ starting)
    (kept : t'.Kept (Allows c)) (told : Told c t')
    (zero : s'.phase ≤ filling → ∀ r v, r ≠ usbCommand → Register t' r v → v = 0)
    (fill : s'.phase = filling → s'.step ≤ c.fills ∧ FilledTo c t' (4 * s'.step) ∧
      ∀ j, j < 32 → 160 + j < 4 * s'.step → Seen t' (c.event j) false)
    (filled : s'.phase = starting → Filled c t') : Good c s' t' time loans where
  now := hn.trans g.now
  kept := kept
  told := told
  ports := g.ports
  cycles := ⟨hc, by rw [hs]; exact g.cycles.2⟩
  idle _ := hw'
  still h := by rcases h with h | h <;> rw [h] at hp <;> exact absurd hp (by decide)
  zero _ := zero
  shut := ⟨fun h => (by rw [h] at hp; exact absurd hp (by decide)), fun _ _ => by rw [hs]; exact h⟩
  partly := fill
  filled h := by
    rcases h with h | h
    · exact filled h
    · rw [h] at hp; exact absurd hp (by decide)
  small := by
    have := g.no_small (by omega)
    rwa [ite_eq_right (by omega)]
  nowhere := by rw [hs]; exact g.nowhere
  lanes k hk := by
    rw [hs, has_none (h k).1 (h k).2.2]
    exact (has_none (h k).1 (h k).2.2).mp (g.lanes k hk)
  control := ⟨fun e => by omega, fun slot e => by rw [hs] at e; exact absurd e (h _).1⟩
  settling := ⟨fun e => by omega, fun k e => by rw [hs] at e; exact absurd e (h _).2.1⟩
  command := ⟨fun e => by omega, fun e => by omega, fun e => by omega⟩

/-- The controller is told to reset itself. -/
theorem Good.resets (g : Good c s t time loans) (hp : s.phase = halting) (hk : 4 * c.slots + 4 ≤ s.step) (step : Nat) :
    Good c { s with phase := resetting, step } (.write usbCommand 2 :: t) time loans := by
  have hw : s.work = 0 := g.idle (by rw [hp]; decide)
  refine g.begins_phase hw (fun k => ?_) rfl hw rfl g.cycles.1 (by simp only; decide) ⟨allows_command rfl, g.kept⟩ g.told.more
    (fun _ r v _ h => (register_reset rfl).mp h) nofun nofun
  by_cases h : k < s.step
  · have := g.shut.1 hp k h; omega
  · have hl := g.lanes k (by omega)
    refine ⟨fun e => ?_, g.no_settling (by omega) k, fun e => ?_⟩
    · obtain ⟨_, _, _, h⟩ := (has_busy e).mp hl; have := h.place; omega
    · obtain ⟨_, _, _, h⟩ := (has_dead e).mp hl; have := h.place; omega

/-! ## The memory is filled -/

theorem kind_zero : kind 0 = 0 := by decide

/-- What a cell gets at the start is what it may hold. -/
theorem initial_okay (z : c.Sizes) (i : Nat) : ∃ a b d e, initial c i = [a, b, d, e] ∧ Okay c i a b d e ∧
    (160 ≤ i → i < 192 → e = 0) := by
  have hc : c.base % 64 = 0 := by have := z.aligned.2.2; omega
  have hz := z.slots
  have hp := z.pads.1
  have dev : ∀ k, c.device k % 64 = 0 := fun k => by unfold Config.device; omega
  have pad : ∀ k, (c.memory.grant.rings.start + c.page * k) % 4096 = 0 := fun k => by
    have h1 := z.aligned.1
    have : c.page * k % 4096 = 0 := by rw [Nat.mul_mod, z.aligned.2.1]; simp
    omega
  unfold initial Okay
  simp only
  by_cases h0 : i / 256 = 0
  · simp only [ite_eq_left h0]
    by_cases h1 : i % 256 < 128
    · rw [ite_eq_left h1]
      refine ⟨_, _, _, _, rfl, ⟨fun _ => ⟨fun h hs => ?_, fun h hs => ?_, fun hs => ?_⟩, fun h => by omega,
        fun h => by omega, fun h => by omega⟩, fun _ _ => by omega⟩
      · rw [ite_eq_left h, ite_eq_right hs]; exact wide_aligned 6 rfl (by decide) (by omega)
      · rw [ite_eq_right h, ite_eq_left hs]; exact wide_aligned 6 rfl (by decide) (dev _)
      · rw [ite_eq_left hs]; exact wide_aligned 6 rfl (by decide) (dev _)
    rw [ite_eq_right h1]
    by_cases h2 : i % 256 = 132
    · rw [ite_eq_left h2]
      exact ⟨_, _, _, _, rfl, ⟨fun h => by omega, fun h => by omega,
        fun _ => ⟨wide_aligned 6 rfl (by decide) (by omega), by decide⟩, fun h => by omega⟩, fun _ _ => rfl⟩
    rw [ite_eq_right h2]
    by_cases h3 : 192 ≤ i % 256
    · rw [ite_eq_left h3]
      refine ⟨_, _, _, _, rfl, ⟨fun h => by omega, fun h => by omega, fun h => by omega,
        fun _ => ⟨fun h => ?_, fun h => ?_⟩⟩, fun _ _ => by omega⟩
      · rw [ite_eq_left h]; exact wide_aligned 12 rfl (by decide) (pad _)
      · rw [ite_eq_left h]; exact wide_aligned 12 rfl (by decide) (pad _)
    · rw [ite_eq_right h3]
      exact ⟨_, _, _, _, rfl, ⟨fun h => by omega, fun _ => .inl kind_zero, fun h => by omega, fun h => by omega⟩,
        fun _ _ => rfl⟩
  · simp only [ite_eq_right h0]
    by_cases h1 : i / 256 ≤ c.slots ∧ i % 256 < 132 ∧ i % 256 % (c.context / 16) = 0
    · rw [ite_eq_left h1]
      simp only [ite_eq_left h1.1]
      refine ⟨_, _, _, _, rfl, ⟨fun _ _ _ => ⟨0, by decide, ?_⟩, fun h => by omega⟩, fun _ _ => by omega⟩
      have : c.ring (i / 256) 0 % 64 = 0 := by unfold Config.ring; omega
      unfold wide low high; omega
    · rw [ite_eq_right h1]
      refine ⟨_, _, _, _, rfl, ?_, fun _ _ => rfl⟩
      split
      · exact ⟨fun h h' => absurd ⟨by assumption, h, h'⟩ h1, fun _ _ => .inl kind_zero⟩
      · trivial

/-- Four cells more are filled. -/
theorem Good.fills (z : c.Sizes) (g : Good c s t time loans) (hp : s.phase = filling) (hk : s.step < c.fills) :
    Good c { s with step := s.step + 1 }
      (added (store4 (c.base + 64 * s.step) (fun i => initial c (4 * s.step + i)) ++ [.read usbStatus]) ++ t) time loans := by
  have hw : s.work = 0 := g.idle (by rw [hp]; decide)
  obtain ⟨h1, h2, h3⟩ := g.partly hp
  -- One cell more.
  have one : ∀ (i : Nat) (t : Trace), i < c.cells → t.Kept (Allows c) → FilledTo c t i →
      (∀ j, j < 32 → 160 + j < i → Seen t (c.event j) false) →
      let t' : Trace := Event.store (c.base + 16 * i) (initial c i) 3 :: t
      t'.Kept (Allows c) ∧ FilledTo c t' (i + 1) ∧ ∀ j, j < 32 → 160 + j < i + 1 → Seen t' (c.event j) false := by
    intro i t hi hk hf hs
    obtain ⟨a, b, d, e, hw, ok, he⟩ := initial_okay z i
    rw [hw]
    refine ⟨⟨⟨rfl, i, a, b, d, e, hi, rfl, rfl, ok⟩, hk⟩, fun j hj => ?_, fun j hj hj' => ?_⟩
    · by_cases e' : j = i
      · subst e'; exact cell_same ok
      · exact cell_other (by omega) (hf j (by omega))
    · by_cases e' : 160 + j = i
      · have : c.event j = c.base + 16 * i := by unfold Config.event; omega
        rw [this]
        have := seen_store (t := t) (at_ := c.base + 16 * i) (n := 3) (w := [a, b, d, e])
        rwa [show [a, b, d, e].getD 3 0 = 0 from he (by omega) (by omega)] at this
      · refine (hs j hj (by omega)).more fun w n => ⟨by simp, fun x => ?_⟩
        injection x with x; unfold Config.event at x; omega
  have cells : 4 * s.step + 3 < c.cells := by unfold Config.fills at hk; unfold Config.cells; omega
  obtain ⟨a1, a2, a3⟩ := one (4 * s.step) t (by omega) g.kept h2 h3
  obtain ⟨b1, b2, b3⟩ := one (4 * s.step + 1) _ (by omega) a1 a2 a3
  obtain ⟨d1, d2, d3⟩ := one (4 * s.step + 2) _ (by omega) b1 b2 b3
  obtain ⟨e1, e2, e3⟩ := one (4 * s.step + 3) _ (by omega) d1 d2 d3
  have shape : added (store4 (c.base + 64 * s.step) (fun i => initial c (4 * s.step + i)) ++ [.read usbStatus]) ++ t =
      .store (c.base + 16 * (4 * s.step + 3)) (initial c (4 * s.step + 3)) 3 ::
        .store (c.base + 16 * (4 * s.step + 2)) (initial c (4 * s.step + 2)) 3 ::
        .store (c.base + 16 * (4 * s.step + 1)) (initial c (4 * s.step + 1)) 3 ::
        .store (c.base + 16 * (4 * s.step)) (initial c (4 * s.step)) 3 :: t := by
    rw [show c.base + 16 * (4 * s.step + 3) = c.base + 64 * s.step + 48 by omega,
      show c.base + 16 * (4 * s.step + 2) = c.base + 64 * s.step + 32 by omega,
      show c.base + 16 * (4 * s.step + 1) = c.base + 64 * s.step + 16 by omega,
      show c.base + 16 * (4 * s.step) = c.base + 64 * s.step by omega]
    rfl
  rw [shape]
  refine g.begins_phase hw (g.shut.2 (by rw [hp]; decide) (by rw [hp]; decide)) rfl hw rfl g.cycles.1
    (by simp only [hp]; decide) e1 g.told.more.more.more.more (fun _ r v hr h => ?_) (fun _ => ⟨hk, e2, e3⟩)
    (fun h => by rw [show s.phase = starting from h] at hp; cases hp)
  exact g.zero (by rw [hp]; decide) (by rw [hp]; decide) r v hr
    (register_store.mp (register_store.mp (register_store.mp (register_store.mp h))))

/-! ## Registers -/

/-- Shows that a register may hold a value, where both are given. -/
macro "aims" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro h
  all_goals try exact absurd h (by decide)
  all_goals try exact rfl
  all_goals (
    intro hi e
    try simp only [configure, arrayLow, arrayHigh, commandLow, commandHigh, tableLow, tableHigh, management, segments,
      interrupters, Nat.mul_zero, Nat.add_zero] at e hi
    first
      | (exfalso; omega)
      | (have h0 : h = 0 := by omega
         rw [h0]; rfl))))

/-- A register that leads to no address may hold anything. -/
theorem aim_other {r v : Nat} (h : (0x1_0400 ≤ r ∧ r < 0x2_0028 ∨ 0x3_0000 ≤ r) ∨ r = usbStatus ∨ r = dequeueLow ∨ r = dequeueHigh) :
    Aim c r v := by
  simp only [usbStatus, dequeueLow, dequeueHigh] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro x
  all_goals try simp only [configure, arrayLow, arrayHigh, commandLow, commandHigh, tableLow, tableHigh] at x
  all_goals try (exfalso; omega)
  intro hi e
  simp only [segments, interrupters] at e hi
  exfalso; omega

/-- A register holds what was last written there, or what it held before. -/
theorem register_added {l : List Action} (h : ∀ a ∈ l, ∃ r v, a = .write r v ∧ r ≠ usbCommand) {r v : Nat}
    (hr : Register (added l ++ t) r v) : .write r v ∈ l ∨ Register t r v ∧ ∀ v', .write r v' ∉ l := by
  induction l generalizing t with
  | nil => exact .inr ⟨hr, by simp⟩
  | cons a l ih =>
    obtain ⟨r', v', rfl, ha⟩ := h a (.head _)
    rw [added_cons, List.append_assoc] at hr
    rcases ih (fun b hb => h b (.tail _ hb)) hr with h1 | ⟨h1, h2⟩
    · exact .inl (.tail _ h1)
    · replace h1 : if r' = r then v = v' else Register t r v := (register_write (.inl ha)).mp h1
      split at h1
      · next e => rw [← e, h1]; exact .inl (.head _)
      · next e =>
        refine .inr ⟨h1, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with hw | hw
        · injection hw with e'; exact e (by first | exact e' | exact e'.symm)
        · exact h2 w hw

/-- The registers that say where the table of segments is are written in an order that is right for a controller that reads
the table with the low half of its address, for one that reads it with the high half, and for one that waits. -/
theorem keeps_table {P : Nat → Prop} (told : Told c t) (filled : Filled c t) (held : Held c t)
    (none : ∀ i, i < interrupters → ∀ v, Register t (segments i) v → v = 0) :
    Keeps c P t (added [.write (tableHigh 0) (high (c.base + 2112)),
      .write (tableLow 0) (low (c.base + 2112)), .write (segments 0) 1,
      .write (tableLow 0) (low (c.base + 2112)), .write (tableHigh 0) (high (c.base + 2112))] ++ t) := by
  have a1 : Aim c (tableHigh 0) (high (c.base + 2112)) := by aims
  have a2 : Aim c (tableLow 0) (low (c.base + 2112)) := by aims
  have a3 : Aim c (segments 0) 1 := by aims
  have goes : ∀ {t : Trace} {r v : Nat}, r ≠ usbCommand → Aim c r v → Held c t → Held c (.write r v :: t) := by
    intro t r v hr ha h r' v' hr' h'
    rw [register_write (.inl hr)] at h'
    split at h'
    · next e => subst e h'; exact .inl ha
    · exact h r' v' hr' h'
  -- As long as nobody has a segment, nothing is read.
  have nothing : ∀ {t : Trace}, (∀ i, i < interrupters → ∀ v, Register t (segments i) v → v = 0) → Early c t :=
    fun h i hi n hn h0 => by rw [h i hi n hn] at h0; exact absurd rfl h0
  have other : ∀ {t : Trace} {r v : Nat}, r ≠ usbCommand → (∀ i, r ≠ segments i) →
      (∀ i, i < interrupters → ∀ v, Register t (segments i) v → v = 0) →
      ∀ i, i < interrupters → ∀ v', Register (.write r v :: t) (segments i) v' → v' = 0 := by
    intro t r v hr hs h i hi v' h'
    rw [register_write (.inl hr), ite_eq_right (hs i)] at h'
    exact h i hi v' h'
  have ne1 : ∀ i, tableHigh 0 ≠ segments i := fun i => by unfold tableHigh segments; omega
  have ne2 : ∀ i, tableLow 0 ≠ segments i := fun i => by unfold tableLow segments; omega
  have n1 := other (v := high (c.base + 2112)) (by decide) ne1 none
  have n2 := other (v := low (c.base + 2112)) (by decide) ne2 n1
  have h2 := goes (by decide) a2 (goes (by decide) a1 held)
  have h3 := goes (by decide) a3 h2
  have h4 := goes (by decide) a2 h3
  have h5 := goes (by decide) a1 h4
  -- Then the first has one, and both halves of its address are there.
  have first : ∀ i, i < interrupters → ∀ v, Register (.write (segments 0) 1 :: .write (tableLow 0) (low (c.base + 2112)) ::
      .write (tableHigh 0) (high (c.base + 2112)) :: t) (segments i) v → bits v 0 16 ≠ 0 → i = 0 := by
    intro i hi v hv h0
    rw [register_write (.inl (by decide))] at hv
    split at hv
    · next e => unfold segments at e; omega
    · rw [n2 i hi v hv] at h0; exact absurd rfl h0
  have w1 : Keeps c P t _ := keeps_write (by decide) a1 fun _ => nothing n1
  have w2 := w1.trans (keeps_write (by decide) a2 fun _ => nothing n2)
  have w3 := w2.trans (keeps_write (by decide) a3 fun _ i hi v hv h0 =>
    ⟨first i hi v hv h0, told.more.more.more, filled, h3,
      fun v hv => by simpa [register_write, tableLow, tableHigh, segments, usbCommand] using hv,
      fun v hv => by simpa [register_write, tableLow, tableHigh, segments, usbCommand] using hv⟩)
  have w4 := w3.trans (keeps_write (by decide) a2 fun _ i hi v hv h0 =>
    ⟨first i hi v (by rwa [register_write (.inl (by decide)), ite_eq_right (ne2 i)] at hv) h0, told.more.more.more.more, filled, h4,
      fun v hv => by simpa [register_write, tableLow, tableHigh, segments, usbCommand] using hv,
      fun v hv => by simpa [register_write, tableLow, tableHigh, segments, usbCommand] using hv⟩)
  exact w4.trans (keeps_write (by decide) a1 fun _ i hi v hv h0 =>
    ⟨first i hi v (by
        rw [register_write (.inl (by decide)), ite_eq_right (ne1 i)] at hv
        rwa [register_write (.inl (by decide)), ite_eq_right (ne2 i)] at hv) h0,
      told.more.more.more.more.more, filled, h5,
      fun v hv => by simpa [register_write, tableLow, tableHigh, segments, usbCommand] using hv,
      fun v hv => by simpa [register_write, tableLow, tableHigh, segments, usbCommand] using hv⟩)

/-- **The controller is let go,** after all of its memory was filled and all of its registers were set. -/
theorem Good.lets_go (g : Good c s t time loans) (hp : s.phase = filling) (hk : ¬ s.step < c.fills) :
    Good c (begin c s).1 (added (begin c s).2.1 ++ t) time loans ∧
      Turned c (added (begin c s).2.1 ++ t) 0 1 := by
  have hw : s.work = 0 := g.idle (by rw [hp]; decide)
  obtain ⟨h1, h2, h3⟩ := g.partly hp
  have hs : s.step = c.fills := by omega
  have full : Filled c t := by
    have : c.cells = 4 * s.step := by rw [hs]; unfold Config.cells Config.fills; omega
    unfold Filled; rw [this]; exact h2
  have room : 192 ≤ 4 * s.step := by rw [hs]; unfold Config.fills; omega
  -- All writes but the last. Those about the table of segments come between the others.
  obtain ⟨l1, hl1⟩ : ∃ l : List Action, l = [.write configure c.slots,
      .write arrayLow (low c.base), .write arrayHigh (high c.base),
      .write commandLow (low (c.base + 2048) + 1), .write commandHigh (high (c.base + 2048)),
      .write dequeueLow (low (c.event 0)), .write dequeueHigh (high (c.event 0))] := ⟨_, rfl⟩
  obtain ⟨l2, hl2⟩ : ∃ l : List Action, l = [.write (tableHigh 0) (high (c.base + 2112)),
      .write (tableLow 0) (low (c.base + 2112)), .write (segments 0) 1,
      .write (tableLow 0) (low (c.base + 2112)), .write (tableHigh 0) (high (c.base + 2112))] := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : List Action, l = l1 ++ (l2 ++ [.write management 3]) := ⟨_, rfl⟩
  have fine1 : ∀ a ∈ l1, Fine c (fun _ => False) a := by
    rw [hl1]
    simp only [List.forall_mem_cons, Fine]
    refine ⟨⟨by decide, by aims⟩, ⟨by decide, by aims⟩, ⟨by decide, by aims⟩, ⟨by decide, ?_⟩, ⟨by decide, by aims⟩,
      ⟨by decide, aim_other (by simp)⟩, ⟨by decide, aim_other (by simp)⟩, nofun⟩
    refine ⟨?_, ?_, ?_, fun _ => ⟨1, by decide, rfl⟩, ?_, ?_, ?_, ?_⟩ <;> intro h
    all_goals try exact absurd h (by decide)
    intro hi e; simp only [commandLow, segments, interrupters] at e hi; omega
  have fine3 : Fine c (fun _ => False) (.write management 3) := ⟨by decide, by aims⟩
  have writes1 : ∀ a ∈ l1, ∃ r v, a = .write r v ∧ r ≠ usbCommand := by
    rw [hl1]; simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> exact ⟨_, _, rfl, by decide⟩
  have zero := g.zero (by rw [hp]; decide) (by rw [hp]; decide)
  have k1 := keeps_actions (t := t) fine1
  have k2 : Keeps c (fun _ => False) (added l1 ++ t) (added l2 ++ (added l1 ++ t)) := by
    rw [hl2]
    refine keeps_table (k1.told g.told) (k1.filled _ full) (fun r v hr h => ?_) fun i hi v h => ?_
    · rcases register_added writes1 h with h | h
      · exact .inl (fine1 _ h).2
      · exact .inr (zero r v hr h.1)
    · rcases register_added writes1 h with h | h
      · refine absurd ?_ (fine1 _ h).1.2
        unfold segments; unfold interrupters at hi; unfold OfTable; omega
      · exact zero _ v (by unfold segments usbCommand; omega) h.1
  have k : Keeps c (fun _ => False) t (added l ++ t) := by
    have k3 := (k1.trans k2).trans (keeps_actions (l := [.write management 3]) (by simpa using fine3))
    rw [hl, added_append, added_append]
    simpa only [List.append_assoc] using k3
  have aims : ∀ a ∈ l, ∃ r v, a = .write r v ∧ r ≠ usbCommand ∧ Aim c r v := by
    intro a ha
    rw [hl] at ha
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨r, v, rfl, hr⟩ := writes1 a h
      exact ⟨r, v, rfl, hr, (fine1 _ h).2⟩
    · rw [hl2] at h
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl, by decide, by aims⟩
  have aimed : ∀ r v, r ≠ usbCommand → Register (added l ++ t) r v → Aim c r v := by
    intro r v hr h
    rcases register_added (fun a ha => have ⟨r, v, e, hr, _⟩ := aims a ha; ⟨r, v, e, hr⟩) h with h | ⟨h, hn⟩
    · obtain ⟨_, _, e, -, ha⟩ := aims _ h
      injection e with e1 e2; subst e1 e2; exact ha
    · -- It was not written, so it is still zero, and none of those that lead to an address.
      have h0 := g.zero (by rw [hp]; decide) (by rw [hp]; decide) r v hr h
      subst h0
      rw [hl, hl1, hl2] at hn
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro rfl; exact absurd (by simp) (hn c.slots)
      · rintro rfl; exact absurd (by simp) (hn (low c.base))
      · rintro rfl; exact absurd (by simp) (hn (high c.base))
      · rintro rfl; exact absurd (by simp) (hn (low (c.base + 2048) + 1))
      · rintro rfl; exact absurd (by simp) (hn (high (c.base + 2048)))
      · rintro rfl; exact absurd (by simp) (hn (low (c.base + 2112)))
      · rintro rfl; exact absurd (by simp) (hn (high (c.base + 2112)))
      · rintro i hi rfl
        by_cases h0 : i = 0
        · subst h0; exact absurd (by simp) (hn 1)
        · rw [ite_eq_right h0]
  have shape : added (begin c s).2.1 ++ t = .write usbCommand 5 :: (added l ++ t) := by rw [hl, hl1, hl2]; rfl
  rw [shape]
  constructor
  · refine g.begins_phase hw (g.shut.2 (by rw [hp]; decide) (by rw [hp]; decide)) rfl hw rfl (Nat.le_refl 1)
      (by simp only [begin]; decide)
      ⟨⟨.inr rfl, fun _ _ => ⟨by decide, k.told g.told, k.filled _ full, aimed⟩, fun e => absurd e (by decide)⟩, k.kept g.kept⟩ (k.told g.told).more
      (fun h => absurd h (by simp only [begin]; decide)) (fun h => by cases h) (fun _ => k.filled _ full)
  · refine ⟨by decide, by decide, fun j hj => ?_⟩
    rw [ite_eq_right (by omega)]
    exact (k.seen j _ hj (h3 j hj (by omega))).more (by simp)

end OdoDrive.Xhci
