-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Start

/-!
# The xHCI driver's facts hold after a register or the time

And after the commands that such an answer lets out.
-/

namespace OdoDrive.Xhci

variable {c : Config} {s s' : State} {t t' : Trace} {time n n' : Nat} {loans loans' : Loans Work}

/-- The step keeps every fact, that of the event ring included. -/
def Fully (c : Config) (t : Trace) (time n : Nat) (loans : Loans Work) (a : Answer) : Prop :=
  Goes c t time n loans a ∧
    (a.1.phase = starting ∨ a.1.phase = running → Turned c (added a.2.1 ++ t) a.1.turn a.1.lap)

theorem Turned.keeps {P : Nat → Prop} {turn lap : Nat} (h : Turned c t turn lap) (k : Keeps c P t t') :
    Turned c t' turn lap :=
  ⟨h.small, h.cycle, fun j hj => k.seen j _ hj (h.seen j hj)⟩

/-- Two lists of news, and what the first left in order. -/
theorem fully_fine {P : Nat → Prop} {l : List Action} {news : List (News Work)} (h : Says c t time n loans news n' loans')
    (hn : n ≤ 256 * s'.serial → n' ≤ 256 * s'.serial) (g : Good c s' t time loans') (hr : s'.phase = running)
    (tu : Turned c t s'.turn s'.lap) (f : ∀ a ∈ l, Fine c P a) (hp : Spare c s' P) :
    Fully c t time n loans (s', l, news) :=
  ⟨⟨n', loans', h, hn, g.keeps (keeps_actions f) hp hr⟩, fun _ => tu.keeps (keeps_actions f)⟩

/-- Nothing in the memory changes. -/
theorem spare_none : Spare c s (fun _ => False) := fun _ h => h.elim

theorem fully_fails (g : Good c s t time loans) : Fully c t time n loans (fail s) :=
  ⟨g.fails n, fun h => by rcases h with h | h <;> cases h⟩

/-- Nothing happens but a question, or nothing at all. -/
theorem fully_quiet (g : Good c s' t time loans) (tu : s'.phase = starting ∨ s'.phase = running → Turned c t s'.turn s'.lap)
    {l : List Action} (h : added l = []) : Fully c t time n loans (s', l, []) :=
  ⟨goes_same l h g, fun hp => by simp only [h]; exact tu hp⟩

/-- It is too early, and the driver looks again later. -/
theorem fully_again (g : Good c s t time loans) (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap) :
    Fully c t time n loans (again s) := by
  unfold again quiet
  generalize later s.now 1000 = rest
  exact fully_quiet (g.waits rest _ _ _ _ _ _ _ _ _) tu rfl

/-- The controller answers that it runs. -/
theorem Good.enters (g : Good c s t time loans) (hp : s.phase = starting ∨ s.phase = running) :
    Good c { s with phase := running } t time loans where
  now := g.now
  kept := g.kept
  told := g.told
  ports := g.ports
  cycles := g.cycles
  idle h := absurd rfl h
  still h := by rcases h with h | h <;> cases h
  zero _ h := absurd h (by simp only; decide)
  shut := ⟨nofun, fun _ h => absurd rfl h⟩
  partly h := by cases h
  filled _ := g.filled hp
  small := g.small
  nowhere := g.nowhere
  lanes := g.lanes
  control := g.control
  settling := g.settling
  command := g.command

theorem fine_other {P : Nat → Prop} {r v : Nat} (h0 : r ≠ usbCommand)
    (h : (0x1_0400 ≤ r ∧ r < 0x2_0028 ∨ 0x3_0000 ≤ r) ∨ r = usbStatus ∨ r = dequeueLow ∨ r = dequeueHigh) :
    Fine c P (.write r v) :=
  ⟨⟨h0, by simp only [usbStatus, dequeueLow, dequeueHigh] at h; unfold OfTable; omega⟩, aim_other h⟩

theorem fine_status {P : Nat → Prop} {v : Nat} : Fine c P (.write usbStatus v) :=
  fine_other (by decide) (.inr (.inl rfl))

theorem fine_management {P : Nat → Prop} {v : Nat} : Fine c P (.write management v) :=
  fine_other (by decide) (.inl (.inl (by decide)))

theorem fine_dequeue {P : Nat → Prop} {v w : Nat} : Fine c P (.write dequeueLow v) ∧ Fine c P (.write dequeueHigh w) :=
  ⟨fine_other (by decide) (.inr (.inr (.inl rfl))), fine_other (by decide) (.inr (.inr (.inr rfl)))⟩

theorem fine_bell {P : Nat → Prop} {slot v : Nat} : Fine c P (.write (doorbell slot) v) :=
  fine_other (by unfold doorbell usbCommand; omega) (.inl (.inr (by unfold doorbell; omega)))

theorem fine_port {P : Nat → Prop} (g : Good c s t time loans) (place v : Nat) :
    Fine c P (.write (portStatus (c.ports.getD place 1)) v) := by
  have : c.ports.getD place 1 ≤ 255 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : c.ports[place]? with
    | none => decide
    | some p => exact g.ports p (List.mem_of_getElem? h)
  exact fine_other (by unfold portStatus usbCommand; omega) (.inl (.inl (by unfold portStatus; omega)))

/-- **What the status says is heard.** -/
theorem Good.hears_status (z : c.Sizes) (g : Good c s t time loans)
    (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap) (v : Nat) :
    Fully c (.read usbStatus v :: t) time n loans (status c s v) := by
  have g' := g.reads usbStatus v
  have tu' : s.phase = starting ∨ s.phase = running → Turned c (.read usbStatus v :: t) s.turn s.lap :=
    fun h => (tu h).keeps (P := fun _ => False) keeps_read
  have wait : Fully c (.read usbStatus v :: t) time n loans (again s) := fully_again g' tu'
  unfold status
  by_cases h0 : s.phase = halting
  · rw [ite_eq_left h0]
    by_cases hv : bit v 0
    · rw [ite_eq_left hv]
      obtain ⟨h1, h2⟩ := g.releases (n := n) h0 hv
      by_cases h3 : s.step < 4 * c.slots + 3
      · simp only [ite_eq_left h3]
        exact ⟨⟨_, _, h1, id, h2⟩, fun h => by
          rcases h with h | h <;> (rw [show s.phase = _ from h] at h0; cases h0)⟩
      · simp only [ite_eq_right h3]
        exact ⟨⟨_, _, h1, id, h2.resets h0 (show 4 * c.slots + 4 ≤ s.step + 1 by omega) s.step⟩,
          fun h => by rcases h with h | h <;> cases h⟩
    · rw [ite_eq_right hv]; exact wait
  rw [ite_eq_right h0]
  by_cases h1 : s.phase = waking
  · rw [ite_eq_left h1]
    split
    · exact wait
    · have hw := g.idle (by rw [h1]; decide)
      refine fully_quiet ?_ (fun h => by rcases h with h | h <;> cases h) rfl
      exact g'.begins_phase hw (g.shut.2 h0 (by rw [h1]; decide)) rfl hw rfl g.cycles.1 (by simp only; decide) g'.kept g'.told
        (fun _ => g'.zero (by rw [h1]; decide) (by rw [h1]; decide))
        (fun _ => ⟨Nat.zero_le _, fun i hi => (by simp only at hi; omega), fun j _ hj => (by simp only at hj; omega)⟩) nofun
  rw [ite_eq_right h1]
  by_cases h2 : s.phase = filling
  · rw [ite_eq_left h2]
    by_cases h3 : s.step < c.fills
    · rw [ite_eq_left h3]
      exact ⟨⟨n, loans, .nil, id, g'.fills z h2 h3⟩, fun h => by
        rcases h with h | h <;> (rw [show s.phase = _ from h] at h2; cases h2)⟩
    · rw [ite_eq_right h3]
      obtain ⟨h4, h5⟩ := g'.lets_go h2 h3
      exact ⟨⟨n, loans, .nil, id, h4⟩, fun _ => h5⟩
  rw [ite_eq_right h2]
  split
  · exact wait
  split
  · next hp =>
    split
    · exact fully_fails g'
    · refine fully_fine (P := fun _ => False) .nil id ((g'.enters hp).waits _ _ _ _ _ _ _ _ _ _) rfl (tu' hp) ?_ spare_none
      simp only [List.forall_mem_cons]
      exact ⟨fine_status, fine_management, trivial, nofun⟩
  · exact fully_quiet g' tu' rfl

/-! ## A command -/

/-- The cells that a command for this device needs. -/
def ForCommand (slot : Nat) (i : Nat) : Prop := i = 128 ∨ i = 129 ∨ 1 ≤ slot ∧ i / 256 = slot ∧ i % 256 < 132

theorem kind_last {type flags cycle target slot : Nat} (h1 : type < 64) (h2 : flags + cycle < 1024) (h3 : slot < 256) (h4 : target < 32) :
    kind (last type flags cycle + 2 ^ 16 * target + 2 ^ 24 * slot) = type ∧
      bits (last type flags cycle + 2 ^ 16 * target + 2 ^ 24 * slot) 24 8 = slot := by
  unfold kind bits last; constructor <;> omega

theorem target_small (s : State) : s.target < 32 := by unfold State.target; split <;> omega

/-- A cell of an input context, of which only the third pair of words matters. -/
theorem input_cell (z : c.Sizes) {slot i a b d e lane : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots) (hi : i / 256 = slot)
    (h : i % 256 < 132)
    (hd : i % 256 % (c.context / 16) = 0 → c.context / 16 < i % 256 → lane < 3 ∧ wide (d / 16 * 16) e = c.ring slot lane) :
    Fine c (ForCommand slot) (.store (c.base + 16 * i) [a, b, d, e] 3) := by
  refine ⟨rfl, i, a, b, d, e, ?_, rfl, rfl, ?_, .inr (.inr ⟨hs.1, hi, h⟩), fun hr => ?_⟩
  · have := z.slots; unfold Config.cells; omega
  · unfold Okay
    simp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ⟨fun _ h1 h2 => ⟨lane, by rw [hi]; exact hd h1 h2⟩, fun h' => by omega⟩
  · unfold Ring at hr; omega

/-- The context of an endpoint in the input context, which leads to the ring of its lane. -/
theorem endpoint_fine (z : c.Sizes) {slot e lane interval type packet cycle : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots)
    (he : 1 ≤ e ∧ e < 32) (hl : lane < 3) (hc : cycle ≤ 1) :
    ∀ a ∈ c.endpoint (c.input slot + (e + 1) * c.context) slot lane interval type packet cycle, Fine c (ForCommand slot) a := by
  have ha := z.aligned.2.2
  have hr : c.ring slot lane % 64 = 0 := by unfold Config.ring; omega
  have hw : wide ((low (c.ring slot lane) + cycle) / 16 * 16) (high (c.ring slot lane)) = c.ring slot lane := by
    unfold wide low high; omega
  unfold Config.endpoint
  simp only [List.forall_mem_cons]
  rcases z.context with h | h
  · have p1 : c.input slot + (e + 1) * c.context = c.base + 16 * (256 * slot + 2 * (e + 1)) := by
      rw [h]; unfold Config.input; omega
    rw [p1, show c.base + 16 * (256 * slot + 2 * (e + 1)) + 16 = c.base + 16 * (256 * slot + 2 * (e + 1) + 1) by omega]
    exact ⟨input_cell z hs (by omega) (by omega) fun _ _ => ⟨hl, hw⟩,
      input_cell (lane := lane) z hs (by omega) (by omega) fun h' _ => by rw [h] at h'; omega, nofun⟩
  · have p1 : c.input slot + (e + 1) * c.context = c.base + 16 * (256 * slot + 4 * (e + 1)) := by
      rw [h]; unfold Config.input; omega
    rw [p1, show c.base + 16 * (256 * slot + 4 * (e + 1)) + 16 = c.base + 16 * (256 * slot + 4 * (e + 1) + 1) by omega]
    exact ⟨input_cell z hs (by omega) (by omega) fun _ _ => ⟨hl, hw⟩,
      input_cell (lane := lane) z hs (by omega) (by omega) fun h' _ => by rw [h] at h'; omega, nofun⟩

/-- **What a command needs in the input context may be there.** -/
theorem contexts_fine (z : c.Sizes) (g : Good c s t time loans)
    (hk : 9 ≤ s.kind ∧ (s.kind ≤ 13 ∨ s.kind = 15) ∧ s.slot ≤ c.slots ∧ (s.kind ≠ 9 → 1 ≤ s.slot) ∧
      (s.kind = 12 → s.shape.first.good ∧ (s.shape.second.number = 0 ∨ s.shape.second.good))) :
    ∀ a ∈ contexts c s, Fine c (ForCommand s.slot) a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hk
  by_cases h9 : s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15
  · unfold contexts
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; exact nofun
  have hs : 1 ≤ s.slot ∧ s.slot ≤ c.slots := ⟨h4 (by omega), h3⟩
  have flags : ∀ n, ∀ a ∈ ([.store (c.input s.slot) [0, n, 0, 0] 3] : List Action), Fine c (ForCommand s.slot) a := by
    intro n
    rw [show c.input s.slot = c.base + 16 * (256 * s.slot) by unfold Config.input; omega]
    simp only [List.forall_mem_cons]
    exact ⟨input_cell (lane := 0) z hs (by omega) (by omega) fun _ h => by omega, nofun⟩
  have slot : ∀ a ∈ ([.store (c.input s.slot + c.context) [s.shape.slot.1 % 2 ^ 32, s.shape.slot.2.1 % 2 ^ 32,
      s.shape.slot.2.2 % 2 ^ 32, 0] 3] : List Action), Fine c (ForCommand s.slot) a := by
    have : c.input s.slot + c.context = c.base + 16 * (256 * s.slot + c.context / 16) := by
      unfold Config.input; rcases z.context with h | h <;> rw [h]
      all_goals omega
    rw [this]
    simp only [List.forall_mem_cons]
    have hc := z.context
    exact ⟨input_cell (lane := 0) z hs (by omega) (by omega) fun _ h => by omega, nofun⟩
  have cyc := fun k => g.cycles.2 k
  have one : ∀ a ∈ c.endpoint (c.input s.slot + 2 * c.context) s.slot 0 0 4 s.shape.packet (s.lanes (4 * s.slot + 0)).cycle,
      Fine c (ForCommand s.slot) a := endpoint_fine z hs (e := 1) (by decide) (by decide) (cyc _)
  unfold contexts
  simp only
  split
  · intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact slot a ha
    · exact one a ha
    · exact flags _ a ha
  split
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact one a ha
    · exact flags _ a ha
  split
  · next h12 =>
    obtain ⟨f1, f2⟩ := h5 h12
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with ((ha | ha) | ha) | ha
    · exact slot a ha
    · exact endpoint_fine z hs ⟨by have := f1.1; omega, f1.2⟩ (by decide) (cyc _) a ha
    · split at ha
      · cases ha
      · next hn =>
        have f2 := f2.resolve_left hn
        exact endpoint_fine z hs ⟨by have := f2.1; omega, f2.2⟩ (by decide) (cyc _) a ha
    · exact flags _ a ha
  · exact nofun

/-- **A command is given.** The state says already which one, and that it is waiting for its answer. -/
theorem Good.sends (z : c.Sizes) (g : Good c s t time loans) (hr : s.phase = running) (hw : s.work = 2) :
    Good c (send c s).1 (added (send c s).2 ++ t) time loans ∧
      ∀ turn lap, Turned c t turn lap → Turned c (added (send c s).2 ++ t) turn lap := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := g.command.1 (.inr hw)
  have hz := z.slots
  have fine := contexts_fine z g ⟨h1, h2, h3, h4, h5⟩
  have kl := kind_last (flags := 0) (cycle := s.cycle) (show s.kind < 64 by omega) (by have := g.cycles.1; omega)
    (show s.slot < 256 by omega) (target_small s)
  have ha := z.aligned.2.2
  -- The command itself.
  have cmd : ∀ p, (s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15 ∨ p = c.input s.slot) →
      Okay c 128 (low p) (high p) 0 (last s.kind 0 s.cycle + 2 ^ 16 * s.target + 2 ^ 24 * s.slot) := by
    intro p hp
    unfold Okay
    simp only [show 128 / 256 = 0 from rfl, show 128 % 256 = 128 from rfl, ite_eq_left]
    refine ⟨fun h => by omega, fun _ => .inr (.inr ⟨rfl, ?_⟩), fun h => by omega, fun h => by omega⟩
    rw [kl.1, kl.2]
    rcases hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · by_cases h9 : s.kind = 9
      · exact .inl h9
      by_cases h10 : s.kind = 10
      · exact .inr (.inl h10)
      by_cases h15 : s.kind = 15
      · exact .inr (.inr (.inl h15))
      refine .inr (.inr (.inr ⟨by omega, h4 h9, h3, ?_⟩))
      rw [h]
      exact wide_aligned 4 rfl (by decide) (by unfold Config.input; omega)
  have lnk : Okay c 129 (low (c.base + 2048)) (high (c.base + 2048)) 0 (last 6 2 (1 - s.cycle)) := by
    unfold Okay
    simp only [show 129 / 256 = 0 from rfl, show 129 % 256 = 129 from rfl, ite_eq_left]
    refine ⟨fun h => by omega, fun _ => .inr (.inl ⟨?_, wide_aligned 4 rfl (by decide) (by omega)⟩), fun h => by omega,
      fun h => by omega⟩
    have := g.cycles.1
    unfold kind bits last; omega
  have cells : 129 < c.cells := by unfold Config.cells; omega
  obtain ⟨p, hp, hsend⟩ : ∃ p, (s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15 ∨ p = c.input s.slot) ∧ (send c s).2 =
      contexts c s ++ [.store (c.base + 16 * 129) (link (c.base + 2048) s.cycle) 3,
        .store (c.base + 16 * 128) [low p, high p, 0, last s.kind 0 s.cycle + 2 ^ 16 * s.target + 2 ^ 24 * s.slot] 3, .write (doorbell 0) 0] := by
    refine ⟨if s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15 then 0 else c.input s.slot, ?_, rfl⟩
    by_cases h : s.kind = 9 ∨ s.kind = 10 ∨ s.kind = 15
    · rcases h with h | h | h; exact .inl h; exact .inr (.inl h); exact .inr (.inr (.inl h))
    · rw [ite_eq_right h]; exact .inr (.inr (.inr rfl))
  have all : ∀ a ∈ (send c s).2, Fine c (ForCommand s.slot) a := by
    rw [hsend, List.forall_mem_append]
    simp only [List.forall_mem_cons]
    exact ⟨fine, ⟨rfl, 129, _, _, _, _, cells, rfl, rfl, lnk, .inr (.inl rfl), by unfold Ring; omega⟩,
      ⟨rfl, 128, _, _, _, _, by omega, rfl, rfl, cmd p hp, .inl rfl, by unfold Ring; omega⟩, fine_bell, nofun⟩
  have k := keeps_actions (t := t) all
  have spare : Spare c s (ForCommand s.slot) := by
    rintro i (h | h | h)
    · exact ⟨fun _ => by omega, fun h' => by omega⟩
    · exact ⟨fun _ => by omega, fun h' => by omega⟩
    · exact ⟨fun _ => by omega, fun _ _ => by omega⟩
  have g' := g.keeps k spare hr
  refine ⟨?_, fun turn lap tu => tu.keeps k⟩
  exact { now := g'.now, kept := g'.kept, told := g'.told, ports := g'.ports
          cycles := ⟨by show 1 - s.cycle ≤ 1; omega, g'.cycles.2⟩
          idle := fun h => absurd hr h, still := g'.still, zero := g'.zero, shut := g'.shut, partly := g'.partly
          filled := g'.filled
          small := by
            have := g.has_small (.inr (.inl hw))
            exact (ite_eq_left (c := 1 = 1 ∨ 1 = 2 ∨ 1 = 4) (.inl rfl)).mpr this
          nowhere := g'.nowhere, lanes := g'.lanes
          control := ⟨nofun, fun slot e => absurd e (g.no_control (by omega) slot)⟩
          settling := ⟨nofun, fun k e => absurd e (g.no_settling (by omega) k)⟩
          command := ⟨fun _ => ⟨h1, h2, h3, h4, h5, h6, h7⟩, fun _ => by
            refine ⟨s.cycle, low p, high p, 0, s.target, ⟨g.cycles.1, target_small s⟩, ?_⟩
            rw [hsend, added_append, List.append_assoc, added_cons, List.append_assoc]
            refine holds_store (P := fun _ => False) ?_ id (by simp)
            simp only [List.forall_mem_cons]
            exact ⟨fine_bell, nofun⟩, nofun⟩ }

/-- On the way to give a slot back, the next command may be another one. -/
theorem Good.turns_kind (g : Good c s t time loans) (hr : s.phase = running) (hw : s.work = 1 ∨ s.work = 2) (hs : 1 ≤ s.slot) {kind : Nat}
    (hk : kind = 10 ∨ kind = 15) (cleared : Nat) : Good c { s with work := 2, kind, cleared } t time loans where
  now := g.now
  kept := g.kept
  told := g.told
  ports := g.ports
  cycles := g.cycles
  idle h := absurd hr h
  still := g.still
  zero := g.zero
  shut := g.shut
  partly := g.partly
  filled := g.filled
  small := (ite_eq_left (c := 2 = 1 ∨ 2 = 2 ∨ 2 = 4) (.inr (.inl rfl))).mpr (g.has_small (by omega))
  nowhere := g.nowhere
  lanes := g.lanes
  control := ⟨nofun, fun slot e => absurd e (g.no_control (by omega) slot)⟩
  settling := ⟨nofun, fun k e => absurd e (g.no_settling (by omega) k)⟩
  command := ⟨fun _ => ⟨by simp only; omega, by simp only; omega, (g.command.1 hw).2.2.1, fun _ => hs, fun h => by simp only at h; omega,
    fun h => by simp only at h; omega, fun h => by simp only at h; omega⟩, nofun, nofun⟩

/-- **The next step on the way to give a slot back.** -/
theorem Good.closes_slot (z : c.Sizes) (g : Good c s t time loans) (hr : s.phase = running) (hw : s.work = 1 ∨ s.work = 2) (hs : 1 ≤ s.slot) :
    Good c (closing c s).1 (added (closing c s).2 ++ t) time loans ∧
      ∀ turn lap, Turned c t turn lap → Turned c (added (closing c s).2 ++ t) turn lap := by
  have e : closing c s = send c { s with work := 2, kind := if s.unstopped = 3 then 10 else 15, cleared := s.unstopped } := rfl
  rw [e]
  exact (g.turns_kind hr hw hs (kind := if s.unstopped = 3 then 10 else 15) (by split <;> simp) s.unstopped).sends z hr rfl

/-- Going on with the ports adds at most a question. -/
theorem onward_is (s : State) (before : List Action) : ∃ l, onward c s before = (s, before ++ l, []) ∧
    ∀ P, ∀ a ∈ l, Fine c P a := by
  unfold onward
  split
  · exact ⟨[], by simp, nofun⟩
  · exact ⟨_, rfl, fun P => by simp only [List.forall_mem_cons]; exact ⟨trivial, nofun⟩⟩

/-- A register was read. -/
theorem Good.hears (z : c.Sizes) (g : Good c s t time loans)
    (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap) (r v : Nat) :
    Fully c (.read r v :: t) time n loans (heard c s r v) := by
  have g' := g.reads r v
  have tu' : s.phase = starting ∨ s.phase = running → Turned c (.read r v :: t) s.turn s.lap :=
    fun h => (tu h).keeps (P := fun _ => False) keeps_read
  have still : Fully c (.read r v :: t) time n loans (quiet s) := fully_quiet g' tu' rfl
  unfold heard
  by_cases h0 : r = usbStatus
  · rw [ite_eq_left h0]
    by_cases h1 : s.phase = running ∧ s.work = 2
    · rw [ite_eq_left h1]
      split
      · exact fully_fails g'
      split
      · next h2 =>
        -- More of the device's context is cleared.
        have hz := z.slots
        have hs := (g.command.1 (.inr h1.2)).2.2.1
        have cell : ∀ j, j < 4 → Fine c (fun i => c.slots < i / 256)
            (.store (c.device s.slot + 64 * s.cleared + 16 * j) [0, 0, 0, 0] 3) := by
          intro j hj
          refine ⟨rfl, (c.slots + 1) * 256 + 128 * s.slot + 4 * s.cleared + j, 0, 0, 0, 0, ?_, ?_, rfl, ?_, ?_, ?_⟩
          · unfold Config.cells; omega
          · unfold Config.device; omega
          · unfold Okay; simp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; trivial
          · omega
          · unfold Ring; omega
        refine fully_fine (P := fun i => c.slots < i / 256) .nil id (g'.waits _ _ _ _ _ _ _ _ _ _) h1.1 (tu' (.inr h1.1)) ?_
          (fun i hi => ⟨fun h => by omega, fun _ h => by omega⟩)
        unfold store4
        simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
        exact ⟨cell 0 (by decide), cell 1 (by decide), cell 2 (by decide), cell 3 (by decide), trivial, nofun⟩
      · obtain ⟨h3, h4⟩ := g'.sends z h1.1 h1.2
        exact ⟨⟨n, loans, .nil, id, h3⟩, fun _ => h4 _ _ (tu' (.inr h1.1))⟩
    · rw [ite_eq_right h1, h0]; exact g.hears_status z tu v
  rw [ite_eq_right h0]
  split
  · split
    · next h1 =>
      split
      · exact fully_again g' tu'
      · have hw := g.idle (by rw [h1]; decide)
        refine fully_quiet ?_ (fun h => by rcases h with h | h <;> cases h) rfl
        exact g'.begins_phase hw (g.shut.2 (by rw [h1]; decide) (by rw [h1]; decide)) rfl hw rfl g.cycles.1
          (by simp only; decide) g'.kept g'.told (fun _ => g'.zero (by rw [h1]; decide) (by rw [h1]; decide)) nofun nofun
    · exact still
  split
  · next h1 =>
    -- A port.
    have tr := tu' (.inr h1.1)
    unfold looked
    simp only
    by_cases h2 : s.work = 4 ∧ s.slot = s.look - 1 ∧ bit v 21 = true
    · rw [ite_eq_left h2]
      obtain ⟨h3, h4⟩ := g'.closes (.inr (.inr h2.1)) (if bit v 1 then some 0 else none)
        (fun m => by split <;> simp; exact Eq.symm) n
      obtain ⟨l, hl, hl'⟩ := onward_is (c := c) ({ s with work := 0, look := s.look - 1, port := s.look - 1 + 1, status := v % 2 ^ 32 })
        [.write (portStatus (c.ports.getD (s.look - 1) 1)) (512 + 131072 * bits v 17 7)]
      simp only [hl]
      exact fully_fine (P := fun _ => False) h3 id (h4.waits _ _ _ _ _ _ _ _ _ _) h1.1 tr
        (List.forall_mem_append.mpr ⟨by simpa using fine_port g _ _, hl' _⟩) spare_none
    · rw [ite_eq_right h2]
      obtain ⟨l, hl, hl'⟩ := onward_is (c := c) ({ s with look := s.look - 1, port := s.look - 1 + 1, status := v % 2 ^ 32 })
        [.write (portStatus (c.ports.getD (s.look - 1) 1)) (512 + 131072 * bits v 17 7)]
      simp only [hl]
      exact fully_fine (P := fun _ => False) .nil id (g'.waits _ _ _ _ _ _ _ _ _ _) h1.1 tr
        (List.forall_mem_append.mpr ⟨by simpa using fine_port g _ _, hl' _⟩) spare_none
  · exact still

end OdoDrive.Xhci
