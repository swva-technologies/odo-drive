-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Fits

/-!
# The xHCI driver never writes under the controller's eyes

`Kempt` is what this rests on. While the controller stands still it is nowhere, and all memory may be written. While it runs,
a plan says where it is.
-/

namespace OdoDrive.Xhci

variable {c : Config} {s s' : State} {t : Trace} {time : Nat} {loans : Loans Work}

/-! ## A controller that stands still -/

/-- It is nowhere, and does not run. -/
def Asleep (c : Config) (t : Trace) : Prop := (hardware c.chip).Away t ∧ ¬ Runs t

/-- It stays so after an event that does not wake it. -/
theorem Asleep.next {e : Event} (h : Asleep c t) (r : ¬ Runs (e :: t)) (n : ∀ r v, e = .write r v → r = usbCommand) : Asleep c (e :: t) := by
  refine ⟨Hardware.away_next (fun p b => ?_) fun p f => absurd f (h.1 p), r⟩
  cases p with
  | array | command => exact r b.1
  | table i a =>
    rcases b.1 with b | ⟨r', v, before, e', hr⟩
    · exact r b
    · cases e'
      have := n r' v rfl
      subst this
      unfold usbCommand segments tableLow tableHigh at hr; omega
  | _ => exact b.elim

theorem Asleep.reads (h : Asleep c t) (r v : Nat) : Asleep c (.read r v :: t) :=
  h.next (fun ⟨w, h1, h2⟩ => h.2 ⟨w, register_read.mp h1, h2⟩) nofun

theorem Asleep.loads (h : Asleep c t) (a f : Nat) (ws : List Nat) : Asleep c (.load a ws f :: t) :=
  h.next (fun ⟨w, h1, h2⟩ => h.2 ⟨w, register_load.mp h1, h2⟩) nofun

theorem Asleep.stores (h : Asleep c t) (a l : Nat) (ws : List Nat) : Asleep c (.store a ws l :: t) :=
  h.next (fun ⟨w, h1, h2⟩ => h.2 ⟨w, register_store.mp h1, h2⟩) nofun

/-- **It says that it stands still,** and was told to. -/
theorem asleep_still {v : Nat} (r : ¬ Runs t) (h : bit v 0 = true) : Asleep c (.read usbStatus v :: t) := by
  refine ⟨Hardware.away_next (fun p b => ?_) fun p _ => .inl ⟨v, rfl, h, r⟩, fun ⟨w, h1, h2⟩ => r ⟨w, register_read.mp h1, h2⟩⟩
  have r' : ¬ Runs (.read usbStatus v :: t) := fun ⟨w, h1, h2⟩ => r ⟨w, register_read.mp h1, h2⟩
  cases p with
  | array | command => exact r' b.1
  | table i a =>
    rcases b.1 with b | ⟨_, _, _, e', _⟩
    · exact r' b
    · cases e'
  | _ => exact b.elim

/-! ## Between two calls -/

/-- The first cells hold what they get at the start. -/
def Blank (c : Config) (t : Trace) (n : Nat) : Prop := ∀ i, i < n → Cell t (c.base + 16 * i) fun a b d e => [a, b, d, e] = initial c i

/-- What holds between two calls. -/
structure Kempt (c : Config) (s : State) (t : Trace) : Prop where
  /-- Nothing was written under the controller's eyes. -/
  careful : t.Kept (hardware c.chip).Careful
  /-- It stands still from when it said so to when it is told to run. -/
  asleep : s.phase = halting ∧ 1 ≤ s.step ∨ resetting ≤ s.phase ∧ s.phase ≤ filling → Asleep c t
  /-- Then all lanes are closed. -/
  fresh : (s.phase = halting → ∀ k, k < s.step → s.lanes k = .fresh) ∧
    (resetting ≤ s.phase → s.phase ≤ filling → ∀ k, k ≤ 4 * c.slots + 3 → s.lanes k = .fresh)
  /-- And the memory is filled. -/
  blank : s.phase = filling → Blank c t (4 * s.step)
  /-- When it runs, a plan says where it is. -/
  live : s.phase = starting ∨ s.phase = running → ∃ J, Live c J t ∧ Fits c J s

/-- Nothing changed that matters here. -/
theorem Kempt.same (k : Kempt c s t) (e : s'.phase = s.phase ∧ s'.step = s.step ∧ s'.cycle = s.cycle ∧ s'.work = s.work ∧ s'.kind = s.kind ∧
    s'.slot = s.slot ∧ s'.lanes = s.lanes) : Kempt c s' t := by
  obtain ⟨e1, e2, e3⟩ := e
  have e7 := e3.2.2.2.2
  obtain ⟨k1, k2, k3, k4, k5⟩ := k
  constructor
  · exact k1
  · rw [e1, e2]; exact k2
  · rw [e1, e2, e7]; exact k3
  · rw [e1, e2]; exact k4
  · rw [e1]; exact fun h => have ⟨J, h1, h2⟩ := k5 h; ⟨J, h1, h2.same e3⟩

theorem Kempt.quiets (k : Kempt c s t) (e : s'.phase = s.phase ∧ s'.step = s.step ∧ s'.cycle = s.cycle ∧ s'.work = s.work ∧ s'.kind = s.kind ∧
    s'.slot = s.slot ∧ s'.lanes = s.lanes) (l : List Action) (h : added l = []) : Kempt c s' (added l ++ t) := by rw [h]; exact k.same e

theorem Kempt.waits (k : Kempt c s t) : Kempt c (again s).1 (added (again s).2.1 ++ t) := by
  unfold again quiet
  generalize later s.now 1000 = r
  show Kempt c { s with rest := r } t
  exact k.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The driver is told something. -/
theorem Kempt.told (z : c.Sizes) (k : Kempt c s t) {e : Event} (kn : Trace.Kept (Allows c) (e :: t))
    (h : (∃ r v, e = .read r v) ∨ ∃ a ws f, e = .load a ws f) : Kempt c s (e :: t) := by
  rcases h with ⟨r, v, rfl⟩ | ⟨a, ws, f, rfl⟩
  · exact ⟨⟨trivial, k.careful⟩, fun h => (k.asleep h).reads _ _, k.fresh, k.blank, fun h => have ⟨J, h1, h2⟩ := k.live h
      ⟨J, (h1.light z (e := .read r v) trivial kn).2, h2⟩⟩
  · exact ⟨⟨trivial, k.careful⟩, fun h => (k.asleep h).loads _ _ _, k.fresh, k.blank, fun h => have ⟨J, h1, h2⟩ := k.live h
      ⟨J, (h1.light z (e := .load a ws f) trivial kn).2, h2⟩⟩

/-- The controller is told to stand still. -/
theorem kempt_halts (k : t.Kept (hardware c.chip).Careful) (h : s'.phase = halting ∧ s'.step = 0) : Kempt c s' (.write usbCommand 0 :: t) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨.inl (by decide), k⟩, fun h => ?_, ⟨fun _ k hk => by omega, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [h1, h2] at h; exact absurd h (by decide)
  · rw [h1] at h; exact absurd h (by decide)
  · rw [h1] at h; exact absurd h (by decide)
  · rw [h1] at h; exact absurd h (by decide)

/-- **The controller has failed.** -/
theorem kempt_fails (k : t.Kept (hardware c.chip).Careful) (s : State) : Kempt c (fail s).1 (added (fail s).2.1 ++ t) :=
  kempt_halts k ⟨rfl, rfl⟩

/-- What a step leaves that works or fails. -/
def Settled (p : Nat) (a : Answer) : Prop := a.1.phase = p ∨ a.1.phase = halting ∧ a.1.step = 0

theorem settled_ite {P : Prop} [Decidable P] {p : Nat} {a b : Answer} (h : Settled p a) (h' : Settled p b) : Settled p (if P then a else b) := by
  split
  · exact h
  · exact h'

theorem settled_fails {p : Nat} : Settled p (fail s) := .inr ⟨rfl, rfl⟩

/-- After a step of a controller that runs. -/
theorem Works.kempt {a : Answer} (w : Works c t a) (k : t.Kept (hardware c.chip).Careful) (kn : (added a.2.1 ++ t).Kept (Allows c)) (r : Settled running a) :
    Kempt c a.1 (added a.2.1 ++ t) := by
  obtain ⟨w1, w2⟩ := w kn
  rcases r with r | ⟨r, r'⟩
  · refine ⟨w1 k, fun h => ?_, ⟨fun h => ?_, fun _ h => ?_⟩, fun h => ?_, w2⟩
    · rw [r] at h; exact h.elim (fun h => absurd h.1 (by decide)) fun h => absurd h.2 (by decide)
    all_goals rw [r] at h; exact absurd h (by decide)
  · refine ⟨w1 k, fun h => ?_, ⟨fun _ k hk => by omega, fun h => ?_⟩, fun h => ?_, w2⟩
    · rw [r, r'] at h; exact absurd h (by decide)
    all_goals rw [r] at h; exact absurd h (by decide)

/-! ## The start -/

/-- One more cell is filled. -/
theorem blank_store (z : c.Sizes) {n : Nat} (h : t.Kept (hardware c.chip).Careful ∧ Asleep c t ∧ Blank c t n) :
    Trace.Kept (hardware c.chip).Careful (.store (c.base + 16 * n) (initial c n) 3 :: t) ∧ Asleep c (.store (c.base + 16 * n) (initial c n) 3 :: t) ∧
      Blank c (.store (c.base + 16 * n) (initial c n) 3 :: t) (n + 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨h2.1.careful, h1⟩, h2.stores _ _ _, fun i hi => ?_⟩
  obtain ⟨a, b, d, e, he, -⟩ := initial_okay z n
  rw [he]
  by_cases e' : i = n
  · subst e'; exact cell_same he.symm
  · exact cell_other (by omega) (h3 i (by omega))

/-- What the rings hold at the start is no request. -/
theorem initial_dark {i : Nat} (h : i = 128 ∨ 1 ≤ i / 256 ∧ 132 ≤ i % 256) : ∃ a b d, initial c i = [a, b, d, 0] := by
  unfold initial
  simp only
  rcases h with rfl | ⟨h1, h2⟩
  · exact ⟨0, 0, 0, rfl⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact ⟨0, 0, 0, rfl⟩

theorem Blank.dark {n i : Nat} (h : Blank c t n) (hi : i < n) (r : i = 128 ∨ 1 ≤ i / 256 ∧ 132 ≤ i % 256) : Cell t (c.base + 16 * i) (Dark true) := by
  intro a b d e h0 h1 h2 h3
  have := h i hi _ _ _ _ h0 h1 h2 h3
  obtain ⟨a', b', d', e'⟩ := initial_dark (c := c) r
  rw [e'] at this
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨-, -, -, rfl⟩ := this
  exact (by decide : bit 0 0 ≠ true)

/-- Nothing is asked for yet. -/
def Plan.first : Plan := ⟨true, .idle, 0, 0, fun _ _ => true, fun _ _ => .idle, fun _ => False⟩

theorem live_first (z : c.Sizes) (a : (hardware c.chip).Away t) (b : Blank c t c.cells) : Live c .first t := by
  have hz := z.slots
  refine ⟨fun p f => absurd f (a p), ?_, nofun, fun n l h1 h2 h3 => ?_, fun g => (by cases g.1), fun g => (by cases g.1)⟩
  · have := b.dark (i := 128) (by unfold Config.cells; omega) (.inl rfl)
    exact this
  · have := b.dark (i := 256 * n + 192 + 4 * l) (by unfold Config.cells; omega) (.inr ⟨by omega, by omega⟩)
    rw [show c.base + 16 * (256 * n + 192 + 4 * l) = c.ring n l by unfold Config.ring; omega] at this
    exact this

/-- Registers are written before the controller runs. -/
theorem Live.presets (z : c.Sizes) {J : Plan} {l : List Action} (h : ∀ a ∈ l, ∃ r v, a = .write r v ∧ r ≠ usbCommand ∧ Known r) (hr : ¬ Runs t)
    (live : Live c J t) (careful : t.Kept (hardware c.chip).Careful) (k : (added l ++ t).Kept (Allows c)) :
    (added l ++ t).Kept (hardware c.chip).Careful ∧ Live c J (added l ++ t) ∧ ¬ Runs (added l ++ t) := by
  induction l generalizing t with
  | nil => exact ⟨careful, live, hr⟩
  | cons a l ih =>
    obtain ⟨r, v, rfl, h1, h2⟩ := h _ (.head _)
    rw [added_cons, List.append_assoc] at k ⊢
    have k' : Trace.Kept (Allows c) (.write r v :: t) := k.suffix (List.suffix_append _ _)
    have hr' : ¬ Runs (.write r v :: t) := fun ⟨w, h3, h4⟩ => hr ⟨w, by rwa [register_write (.inl h1), ite_eq_right h1] at h3, h4⟩
    obtain ⟨c1, c2⟩ := live.writes z h2 k' fun x => absurd x hr'
    exact ih (fun b hb => h b (.tail _ hb)) hr' c2 ⟨c1, careful⟩ k

/-- **The controller is let go,** with all rings empty. -/
theorem Kempt.begins (z : c.Sizes) (k : Kempt c s t) (hw : s.work = 0) (hp : s.phase = filling) (hk : ¬ s.step < c.fills)
    (kn : (added (begin c s).2.1 ++ t).Kept (Allows c)) : Kempt c (begin c s).1 (added (begin c s).2.1 ++ t) := by
  have ha := z.aligned.2.2
  have hz := z.slots
  have full : Blank c t c.cells := fun i hi => k.blank hp i (by unfold Config.cells at hi; unfold Config.fills at hk; omega)
  have sleep := k.asleep (.inr (by rw [hp]; decide))
  have fresh := k.fresh.2 (by rw [hp]; decide) (by rw [hp]; decide)
  obtain ⟨l, hl⟩ : ∃ l : List Action, l = [.write configure c.slots,
      .write arrayLow (low c.base), .write arrayHigh (high c.base),
      .write commandLow (low (c.base + 2048) + 1), .write commandHigh (high (c.base + 2048)),
      .write dequeueLow (low (c.event 0)), .write dequeueHigh (high (c.event 0)),
      .write (tableHigh 0) (high (c.base + 2112)), .write (tableLow 0) (low (c.base + 2112)),
      .write (segments 0) 1,
      .write (tableLow 0) (low (c.base + 2112)), .write (tableHigh 0) (high (c.base + 2112)),
      .write management 3] := ⟨_, rfl⟩
  have shape : added (begin c s).2.1 ++ t = .write usbCommand 5 :: (added l ++ t) := by rw [hl]; rfl
  rw [shape] at kn ⊢
  have table : ∀ r, (r = segments 0 ∨ r = tableLow 0 ∨ r = tableHigh 0) → Known r := fun r h => .inr (.inl ⟨0, by decide, h⟩)
  have writes : ∀ a ∈ l, ∃ r v, a = .write r v ∧ r ≠ usbCommand ∧ Known r := by
    rw [hl]; simp only [List.forall_mem_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, nofun⟩ <;> refine ⟨_, _, rfl, by decide, ?_⟩ <;>
      first | exact table _ (.inl rfl) | exact table _ (.inr (.inl rfl)) | exact table _ (.inr (.inr rfl)) | exact .inl (by decide)
  obtain ⟨h1, h2, h3⟩ := (live_first z sleep.1 full).presets z writes sleep.2 k.careful kn.2
  obtain ⟨h4, h5⟩ := h2.writes z (r' := usbCommand) (v := 5) (.inl (by decide)) kn fun _ w hw' => by
    rw [register_write (.inr (by decide)), ite_eq_right (by decide)] at hw'
    show bit w 0 = true
    rcases register_added (fun a ha => have ⟨r, v, e, hr, _⟩ := writes a ha; ⟨r, v, e, hr⟩) hw' with h | ⟨-, h⟩
    · rw [hl] at h
      have : w = low (c.base + 2048) + 1 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, Action.write.injEq] at h
        rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> first | exact absurd h.1 (by decide) | exact h.2
      rw [this]; unfold bit low; rw [Nat.testBit_zero]; exact decide_eq_true (by omega)
    · exact absurd (by rw [hl]; simp) (h (low (c.base + 2048) + 1))
  refine ⟨⟨h4, h1⟩, fun h => ?_, ⟨fun h => ?_, fun _ h => ?_⟩, fun h => ?_, fun _ => ⟨_, h5, ?_⟩⟩
  · exact h.elim (fun h => absurd h.1 (by simp only [begin]; decide)) fun h => absurd h.2 (by simp only [begin]; decide)
  · exact absurd h (by simp only [begin]; decide)
  · exact absurd h (by simp only [begin]; decide)
  · exact absurd h (by simp only [begin]; decide)
  · have lane : ∀ n l, n ≤ c.slots → l < 3 → (begin c s).1.lanes (4 * n + l) = .fresh := fun n l h1 h2 => fresh _ (by omega)
    have hw : (begin c s).1.work = 0 := hw
    exact { cycle := (by decide : true = bit 1 0), stage := (ite_eq_right (by omega)).symm, order := fun h => by omega
            turn := fun n l h1 h2 => by rw [lane n l h1 h2]; exact (by decide : true = bit 1 0)
            ring := fun n l h1 h2 => by rw [lane n l h1 h2]; exact ⟨by simp [Plan.first], fun _ => rfl, fun h => by simp [Lane.fresh] at h⟩
            held := fun _ _ h => h.elim, given := fun h => by omega, clears := fun h => by omega
            data := fun n l h1 h2 _ h => by rw [lane n l h1 h2] at h; cases h }

/-! ## What the controller says -/

theorem Kempt.status (z : c.Sizes) (g : Good c s t time loans) (k : Kempt c s t) (v : Nat) (kr : Trace.Kept (Allows c) (.read usbStatus v :: t))
    (kn : (added (status c s v).2.1 ++ .read usbStatus v :: t).Kept (Allows c)) :
    Kempt c (status c s v).1 (added (status c s v).2.1 ++ .read usbStatus v :: t) := by
  have k' := k.told z kr (.inl ⟨_, _, rfl⟩)
  have wait : Kempt c (again s).1 (added (again s).2.1 ++ .read usbStatus v :: t) := k'.waits
  revert kn
  unfold Xhci.status
  split
  · next hp =>
    split
    · next hv =>
      have sleep : Asleep c (.read usbStatus v :: t) := asleep_still (fun ⟨w, h1, h2⟩ => by rw [g.still (.inl hp) w h1] at h2; cases h2) hv
      have fresh : ∀ k, k < s.step + 1 → (s.set s.step .fresh).lanes k = .fresh := fun k' h => by
        rw [set_lane]; split
        · rfl
        · exact k.fresh.1 hp k' (by omega)
      simp only
      split
      · intro _
        refine ⟨k'.careful, fun _ => sleep, ⟨fun _ => fresh, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
        all_goals simp only [State.set, hp] at h; exact absurd h (by decide)
      · intro _
        have reset : Asleep c (.write usbCommand 2 :: .read usbStatus v :: t) :=
          sleep.next (fun ⟨w, h1, h2⟩ => by rw [register_reset (by decide)] at h1; subst h1; cases h2) fun _ _ h => by cases h; rfl
        refine ⟨⟨.inl (by decide), k'.careful⟩, fun _ => reset, ⟨nofun, fun _ _ j hj => fresh j (by omega)⟩, nofun, fun h => ?_⟩
        exact absurd h (by simp only; decide)
    · exact fun _ => wait
  split
  · next hp =>
    split
    · exact fun _ => wait
    · intro _
      refine ⟨k'.careful, fun _ => k'.asleep (.inr (by rw [hp]; decide)), ⟨nofun, fun _ _ => k.fresh.2 (by rw [hp]; decide) (by rw [hp]; decide)⟩,
        fun _ i hi => absurd hi (Nat.not_lt_zero _), fun h => ?_⟩
      exact absurd h (by simp only [ask]; decide)
  split
  · next hp =>
    split
    · intro _
      have b1 := blank_store z ⟨k'.careful, k'.asleep (.inr (by rw [hp]; decide)), k'.blank hp⟩
      have b4 := blank_store z (blank_store z (blank_store z b1))
      have places : c.base + 64 * s.step = c.base + 16 * (4 * s.step) ∧ c.base + 64 * s.step + 16 = c.base + 16 * (4 * s.step + 1) ∧
        c.base + 64 * s.step + 32 = c.base + 16 * (4 * s.step + 2) ∧ c.base + 64 * s.step + 48 = c.base + 16 * (4 * s.step + 3) := by omega
      have shape : added (store4 (c.base + 64 * s.step) (fun i => initial c (4 * s.step + i)) ++ [.read usbStatus]) ++ .read usbStatus v :: t =
          .store (c.base + 16 * (4 * s.step + 3)) (initial c (4 * s.step + 3)) 3 :: .store (c.base + 16 * (4 * s.step + 2)) (initial c (4 * s.step + 2)) 3 ::
          .store (c.base + 16 * (4 * s.step + 1)) (initial c (4 * s.step + 1)) 3 :: .store (c.base + 16 * (4 * s.step)) (initial c (4 * s.step)) 3 ::
          .read usbStatus v :: t := by
        unfold store4; rw [places.2.1, places.2.2.1, places.2.2.2, places.1]; rfl
      rw [shape]
      refine ⟨b4.1, fun _ => b4.2.1, ⟨fun h => ?_, k.fresh.2⟩, fun _ => ?_, fun h => ?_⟩
      · simp only [hp] at h; exact absurd h (by decide)
      · show Blank c _ (4 * (s.step + 1))
        exact b4.2.2
      · simp only [hp] at h; exact absurd h (by decide)
    · next hk => exact k'.begins z (g.idle (by rw [hp]; decide)) hp hk
  split
  · exact fun _ => wait
  split
  · next hp =>
    split
    · exact fun _ => kempt_fails k'.careful _
    · intro kn
      obtain ⟨J, h1, h2⟩ := k'.live hp
      refine Works.kempt (a := (_, _, [])) (Does.works h1 (.slight z ?_) (h2.same ⟨rfl, rfl, rfl, rfl, rfl⟩)) k'.careful kn (.inl rfl)
      simp only [List.forall_mem_cons]
      exact ⟨slight_write (by decide) (.inl (by decide)), slight_write (by decide) (.inl (by decide)), slight_load _ _ _, nofun⟩
  · exact fun _ => k'.quiets ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ [] rfl

/-- **A register was read.** -/
theorem Kempt.hears (z : c.Sizes) (g : Good c s t time loans) (ports : ∀ p ∈ c.ports, 1 ≤ p ∧ p ≤ 255) (k : Kempt c s t) (r v : Nat)
    (kr : Trace.Kept (Allows c) (.read r v :: t)) (kn : (added (heard c s r v).2.1 ++ .read r v :: t).Kept (Allows c)) :
    Kempt c (heard c s r v).1 (added (heard c s r v).2.1 ++ .read r v :: t) := by
  have k' := k.told z kr (.inl ⟨_, _, rfl⟩)
  have hz := z.slots
  have still : Kempt c (quiet s).1 (added (quiet s).2.1 ++ .read r v :: t) := k'.quiets ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ [] rfl
  revert kn
  unfold heard
  split
  · next h0 =>
    subst h0
    split
    · next h1 =>
      obtain ⟨J, live, f⟩ := k'.live (.inr h1.1)
      obtain ⟨-, -, c3, c4, -, c6, -⟩ := g.command.1 (.inr h1.2)
      have h11 := f.clears h1.2
      have s1 := c4 (by omega)
      have idle : J.stage = .idle := by rw [f.stage, ite_eq_right (by omega)]
      split
      · exact fun _ => kempt_fails k'.careful _
      split
      · next h2 =>
        intro kn
        have cell : ∀ {x t} (j : Nat), x = c.device s.slot + 64 * s.cleared + 16 * j → j < 4 → Does c J J t [.store x [0, 0, 0, 0] 3] := by
          rintro x t j rfl hj
          rw [show c.device s.slot + 64 * s.cleared + 16 * j = c.base + 16 * ((c.slots + 1) * 256 + 128 * s.slot + 4 * s.cleared + j) by
            unfold Config.device; omega]
          refine .context z ⟨s1, c3⟩ (.inr ⟨fun h => f.held _ c3 h (c6 h11), fun h => ?_, by omega, by omega⟩) fun h => ?_
          · have := h.1.1; rw [idle] at this; cases this
          · have := h.1; rw [idle] at this; cases this
        refine Works.kempt (a := (_, _, [])) (Does.works live ?_ (f.same ⟨rfl, rfl, rfl, rfl, rfl⟩)) k'.careful kn (.inl h1.1)
        exact (((cell 0 rfl (by decide)).cons ((cell 1 rfl (by decide)).cons ((cell 2 rfl (by decide)).cons (cell 3 rfl (by decide)))))).append
          (.slight z (by simp only [List.forall_mem_cons]; exact ⟨slight_read _, nofun⟩))
      · intro kn
        have d := does_send (s := s) (J := J) (t := .read usbStatus v :: t) z ⟨by omega, by omega⟩ g.cycles.1 c3 (fun _ => s1) (fun h => by omega) g.cycles.2 idle f.cycle
          (fun l hl => f.turn _ l c3 hl) fun h l hl hl' => by
            obtain rfl : l = 0 := hl'.mpr (by omega)
            exact (f.ring s.slot 0 c3 hl).2.1 (.inl (c6 h11))
        refine Works.kempt (a := (_, _, [])) (d.works live ?_) k'.careful kn (.inl h1.1)
        exact { cycle := by
                  show (!J.cycle) = bit (1 - s.cycle) 0
                  rw [f.cycle, bit_turned g.cycles.1]
                stage := rfl, order := fun _ => ⟨rfl, rfl⟩, turn := f.turn, ring := f.ring, held := f.held
                given := fun _ h => (by have h : s.kind = 12 ∨ s.kind = 13 := h; omega), clears := nofun, data := f.data }
    · exact k.status z g v kr
  split
  · split
    · next h1 =>
      split
      · exact fun _ => k'.waits
      · intro _
        refine ⟨k'.careful, fun _ => k'.asleep (.inr (by rw [h1]; decide)), ⟨nofun, fun _ _ => k.fresh.2 (by rw [h1]; decide) (by rw [h1]; decide)⟩, nofun, fun h => ?_⟩
        exact absurd h (by simp only [ask]; decide)
    · exact fun _ => still
  split
  · next h1 =>
    obtain ⟨J, live, f⟩ := k'.live (.inr h1.1)
    intro kn
    have port : 1 ≤ c.ports.getD (s.look - 1) 1 ∧ c.ports.getD (s.look - 1) 1 ≤ 255 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : c.ports[s.look - 1]? with
      | none => exact ⟨Nat.le_refl _, by decide⟩
      | some p => exact ports p (List.mem_of_getElem? h)
    have seen : ∀ w, ∀ a ∈ ([.write (portStatus (c.ports.getD (s.look - 1) 1)) w] : List Action), Slight a := fun w => by
      simp only [List.forall_mem_cons]
      exact ⟨slight_write (by unfold portStatus; simp only [usbCommand, commandLow, commandHigh]; omega) (.inr (.inr (.inl ⟨_, port.1, port.2, rfl⟩))), nofun⟩
    revert kn
    unfold looked
    simp only
    split
    · next h2 =>
      obtain ⟨l, hl, hl'⟩ := onward_slight (c := c) ({ s with work := 0, look := s.look - 1, port := s.look - 1 + 1, status := v % 2 ^ 32 })
        [.write (portStatus (c.ports.getD (s.look - 1) 1)) (512 + 131072 * bits v 17 7)]
      simp only [hl]
      intro kn
      exact Works.kempt (a := (_, _, [])) (Does.works live (.slight z (List.forall_mem_append.mpr ⟨seen _, hl'⟩))
        (f.takes (by omega) (by simp only; decide) nofun ⟨rfl, rfl⟩)) k'.careful kn (.inl h1.1)
    · obtain ⟨l, hl, hl'⟩ := onward_slight (c := c) ({ s with look := s.look - 1, port := s.look - 1 + 1, status := v % 2 ^ 32 })
        [.write (portStatus (c.ports.getD (s.look - 1) 1)) (512 + 131072 * bits v 17 7)]
      simp only [hl]
      intro kn
      exact Works.kempt (a := (_, _, [])) (Does.works live (.slight z (List.forall_mem_append.mpr ⟨seen _, hl'⟩))
        (f.same ⟨rfl, rfl, rfl, rfl, rfl⟩)) k'.careful kn (.inl h1.1)
  · exact fun _ => still

/-! ## What is not a register -/

theorem settled_opens {key door : Nat} : (s.opens key door).phase = s.phase := by unfold State.opens; split <;> rfl

theorem settled_transferred (slot lane entry code left : Nat) : Settled s.phase (transferred c s slot lane entry code left) := by
  unfold transferred
  simp only
  exact settled_ite (settled_ite (settled_ite (.inl rfl) (.inl rfl)) (settled_ite (.inl rfl) (.inl rfl))) (settled_ite (.inl rfl) (.inl rfl))

theorem settled_completed (code slot : Nat) : Settled s.phase (completed c s code slot) := by
  unfold completed
  simp only
  exact settled_ite (settled_ite (.inl rfl) (settled_ite (.inl rfl) settled_fails)) (settled_ite (settled_ite settled_fails (.inl rfl))
    <| settled_ite (settled_ite (.inl rfl) settled_fails) (settled_ite (.inl (by split <;> rfl)) (settled_ite (.inl settled_opens) (settled_ite (.inl (settled_opens.trans settled_opens)) (.inl rfl)))))

theorem settled_event (a b d e : Nat) : Settled s.phase (event c s a b d e) := by
  unfold event
  simp only
  split
  · split
    · exact settled_transferred ..
    · exact .inl rfl
  split
  · split
    · split
      · split
        · exact settled_fails
        · exact settled_completed ..
      · exact .inl rfl
    split <;> exact .inl rfl
  split
  · exact .inl rfl
  split
  · exact settled_fails
  · exact .inl rfl

/-- An event with the cycle bit that the driver waits for is new. -/
theorem Turned.new {turn lap a b d e : Nat} (tr : Turned c t turn lap) (h : e % 2 = lap) : New t (c.event turn) [a, b, d, e] := by
  refine (tr.seen turn tr.small).new ?_
  show bit e 0 ≠ _
  unfold bit; rw [Nat.testBit_zero, h, ite_eq_right (Nat.lt_irrefl _)]
  have := tr.cycle
  rcases (by omega : lap = 0 ∨ lap = 1) with h | h <;> rw [h] <;> decide

/-- **An event was read,** or something that was not asked for. -/
theorem Kempt.loadeds (z : c.Sizes) (g : Good c s t time loans) (tu : s.phase = starting ∨ s.phase = running → Turned c t s.turn s.lap)
    (k : Kempt c s t) (at_ first : Nat) (words : List Nat) (kr : Trace.Kept (Allows c) (.load at_ words first :: t))
    (kn : (added (loaded c s at_ words first).2.1 ++ .load at_ words first :: t).Kept (Allows c)) :
    Kempt c (loaded c s at_ words first).1 (added (loaded c s at_ words first).2.1 ++ .load at_ words first :: t) := by
  have k' := k.told z kr (.inr ⟨_, _, _, rfl⟩)
  have fails : Kempt c (fail s).1 (added (fail s).2.1 ++ .load at_ words first :: t) := kempt_fails k'.careful s
  revert kn
  unfold loaded
  split
  · exact fun _ => k'.quiets ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ [] rfl
  split
  · exact fun _ => fails
  next h h0 =>
  have hr : s.phase = running := Decidable.not_not.mp h0
  have tr := tu (.inr hr)
  split
  rotate_left
  · exact fun _ => fails
  next a b d e =>
  split
  · exact fun _ => fails
  next h3 =>
  obtain ⟨h1, rfl⟩ : at_ = c.event s.turn ∧ first = 3 := by
    constructor <;> (refine Decidable.byContradiction fun x => h3 ?_)
    · exact .inl x
    · exact .inr (.inl x)
  clear h3
  split
  · obtain ⟨l, hl, hl'⟩ := onward_slight (c := c) s []
    rw [hl]
    intro kn
    obtain ⟨J, live, f⟩ := k'.live (.inr hr)
    exact Works.kempt (a := (_, _, [])) (Does.works live (.slight z (by simpa using hl')) f) k'.careful kn (.inl hr)
  next h4 =>
  have new : New t at_ [a, b, d, e] := h1 ▸ tr.new (Decidable.not_not.mp h4)
  obtain ⟨J, live, f⟩ := k.live (.inr hr)
  have w := works_event z g live f new kr
  have st := settled_event (c := c) (s := s) a b d e
  rw [hr] at st
  generalize event c s a b d e = x at w st
  obtain ⟨s1, actions, news⟩ := x
  simp only
  split
  · exact fun kn => w.kempt k'.careful kn st
  next h5 =>
  have h5 : s1.phase = running := Decidable.not_not.mp h5
  split
  · obtain ⟨l, hl, hl'⟩ := onward_slight (c := c) ({ s1 with turn := (s1.turn + 1) % events, lap := if (s1.turn + 1) % events = 0 then 1 - s1.lap else s1.lap, batch := s1.batch - 1, rest := s1.now })
      (actions ++ [.write dequeueLow (low (c.event ((s1.turn + 1) % events)) + 8), .write dequeueHigh (high (c.event ((s1.turn + 1) % events)))])
    rw [hl]
    simp only [List.append_assoc]
    intro kn
    exact Works.kempt (a := (_, _, [])) (w.more z h5 (List.forall_mem_append.mpr ⟨slight_dequeue _ _, hl'⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩) k'.careful kn (.inl h5)
  · simp only [List.append_assoc]
    intro kn
    exact Works.kempt (a := (_, _, [])) (w.more z h5 (List.forall_mem_append.mpr ⟨slight_dequeue _ _, by
      simp only [List.forall_mem_cons]; exact ⟨slight_load _ _ _, nofun⟩⟩) ⟨rfl, rfl, rfl, rfl, rfl⟩) k'.careful kn (.inl h5)

/-- The driver looks at what it waits for. -/
theorem Kempt.polls (k : Kempt c s t) : Kempt c (poll s).1 (added (poll s).2.1 ++ t) := by
  unfold poll ask
  generalize later s.now 1000 = r
  split
  · exact kempt_halts k.careful ⟨rfl, rfl⟩
  split
  · exact k.quiets (s' := { s with rest := r }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ [.read usbCommand] rfl
  · exact k.quiets (s' := { s with rest := if s.phase = running then never else r }) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ [.read usbStatus] rfl

/-- **It is later now.** -/
theorem Kempt.ticks (z : c.Sizes) (g : Good c s t time loans) (k : Kempt c s t) (now : Nat) (kn : (added (tick c s now).2.1 ++ t).Kept (Allows c)) :
    Kempt c (tick c s now).1 (added (tick c s now).2.1 ++ t) := by
  have ha := z.aligned.2.2
  have k' : Kempt c { s with now := max now s.now } t := k.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have runs : s.work ≠ 0 → s.phase = running := fun h => Decidable.byContradiction fun e => h (g.idle e)
  revert kn
  unfold tick
  simp only
  split
  · exact fun _ => k'.polls
  next h0 =>
  have hr := runs fun h => h0 (.inl h)
  split
  · next h1 =>
    intro kn
    obtain ⟨J, live, f⟩ := k.live (.inr hr)
    have full : J.stage = .full := by rw [f.stage, ite_eq_left (.inl h1.1)]
    have cy := g.cycles.1
    have bit0 : bit (low (c.base + 2048) + 4 + (1 - s.cycle)) 0 = if J.stage = .full then !J.cycle else J.cycle := by
      rw [ite_eq_left full, f.cycle, ← bit_turned cy]
      unfold bit low; rw [Nat.testBit_zero, Nat.testBit_zero]; congr 1; apply propext; omega
    have k1 : Trace.Kept (Allows c) (.write commandLow (low (c.base + 2048) + 4 + (1 - s.cycle)) :: t) := kn.2
    obtain ⟨c1, l1⟩ := live.writes z (.inl (by decide)) k1 fun _ w hw => by
      rw [register_write (.inl (by decide)), ite_eq_left rfl] at hw
      rw [hw]; exact bit0
    obtain ⟨c2, l2⟩ := l1.writes z (r' := commandHigh) (v := high (c.base + 2048)) (.inl (by decide)) kn fun _ w hw => by
      rw [register_write (.inl (by decide)), ite_eq_right (by decide), register_write (.inl (by decide)), ite_eq_left rfl] at hw
      rw [hw]; exact bit0
    refine ⟨⟨c2, c1, k.careful⟩, fun h => ?_, ⟨fun h => ?_, fun _ h => ?_⟩, fun h => ?_, fun _ => ⟨J, l2, ?_⟩⟩
    · simp only [hr] at h; exact h.elim (fun h => absurd h.1 (by decide)) fun h => absurd h.2 (by decide)
    · simp only [hr] at h; exact absurd h (by decide)
    · simp only [hr] at h; exact absurd h (by decide)
    · simp only [hr] at h; exact absurd h (by decide)
    · exact { cycle := f.cycle, stage := full, order := fun _ => f.order (.inl h1.1), turn := f.turn, ring := f.ring, held := f.held
              given := nofun, clears := nofun, data := f.data }
  split
  · exact fun _ => kempt_fails k.careful _
  · next h1 h2 =>
    intro _
    refine Kempt.polls ?_
    obtain ⟨J, live, f⟩ := k.live (.inr hr)
    have none_ : s.work ≠ 1 ∧ s.work ≠ 3 := by omega
    have phase : (giveUp { s with now := max now s.now }).1.phase = running := by
      unfold giveUp; simp only []; repeat' split
      all_goals exact hr
    have fits : ∃ J', Live c J' t ∧ Fits c J' (giveUp { s with now := max now s.now }).1 := by
      have lane : ∀ m, m = 4 ∨ m = 5 → s.slot ≤ c.slots → (s.lanes (4 * s.slot)).mode = 2 ∨ (s.lanes (4 * s.slot)).mode = 3 →
          Fits c J ({ s with now := max now s.now, work := 0 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := m }) := fun m hm hs h => by
        have full := (f.ring s.slot 0 hs (by decide)).2.2 h
        have := f.sets (s' := { s with now := max now s.now, work := 0 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := m }) (n := s.slot) (l := 0) (by decide)
          (L := { s.lanes (4 * s.slot) with mode := m }) (g := J.ring s.slot 0) (y := J.turn s.slot 0) (f.turn s.slot 0 hs (by decide))
          ⟨by rw [full]; decide, fun h => by simp only at h; omega, fun _ => full⟩ (fun _ => by simp only; omega) (fun h => absurd rfl h) rfl
          (.inr ⟨none_, by simp only [State.set]; decide⟩) fun _ => rfl
        rwa [Plan.put_self] at this
      refine ⟨J, live, ?_⟩
      unfold giveUp
      simp only []
      split
      · exact f.takes none_ (by simp only; decide) nofun ⟨rfl, rfl⟩
      split
      · next h5 =>
        obtain ⟨s1, m, -⟩ := g.control.1 h5
        have hs : s.slot ≤ c.slots := by
          obtain ⟨_, _, _, h⟩ := (has_busy m).mp (g.lanes _ (by omega)); have := h.place.2.1; omega
        exact lane 5 (.inr rfl) hs (.inl m)
      split
      · next h6 =>
        obtain ⟨s1, m⟩ := g.settling.1 h6
        by_cases hs : s.slot ≤ c.slots
        · exact lane 4 (.inl rfl) hs (.inr m)
        · exact f.far (s' := { s with now := max now s.now, work := 0 }.set (4 * s.slot) { s.lanes (4 * s.slot) with mode := 4 }) none_
            (by simp only [State.set]; decide) rfl fun n l h1 h2 => ite_eq_right (by omega)
      · exact f.takes none_ (by simp only; decide) nofun ⟨rfl, rfl⟩
    refine ⟨k.careful, fun h => ?_, ⟨fun h => ?_, fun _ h => ?_⟩, fun h => ?_, fun _ => fits⟩
    · rw [phase] at h; exact h.elim (fun h => absurd h.1 (by decide)) fun h => absurd h.2 (by decide)
    all_goals rw [phase] at h; exact absurd h (by decide)

/-- **The caller wants something.** -/
theorem Kempt.submits (z : c.Sizes) (g : Good c s t time loans) (ports : ∀ p ∈ c.ports, 1 ≤ p ∧ p ≤ 255) (k : Kempt c s t) (q : Work)
    (kn : (added (submit c s q).2.1 ++ t).Kept (Allows c)) : Kempt c (submit c s q).1 (added (submit c s q).2.1 ++ t) := by
  by_cases hr : s.phase = running
  · obtain ⟨J, live, f⟩ := k.live (.inr hr)
    refine (works_submit z g ports live f q).kempt k.careful kn (.inl ?_)
    unfold submit
    simp only
    repeat' split
    all_goals exact hr
  · have : submit c s q = (s, [], [.refused q]) := by
      unfold submit; exact ite_eq_left (.inl hr)
    rw [this]; exact k

/-- The driver begins in order. -/
theorem begins_kempt (c : Config) (registers : Nat → Nat) : Kempt c (start c) (capabilities.map fun r => .read r (registers r)) := by
  have k : Kempt c (start c) [] := ⟨trivial, fun h => h.elim (fun h => absurd h.1 (by simp only [start]; decide)) fun h => absurd h.2 (by simp only [start]; decide),
    ⟨nofun, fun _ h => absurd h (by simp only [start]; decide)⟩, nofun, fun h => absurd h (by simp only [start]; decide)⟩
  have all : ∀ l : List Nat, Kempt c (start c) (l.map fun r => .read r (registers r)) := fun l => by
    induction l with
    | nil => exact k
    | cons r l ih => exact ⟨⟨trivial, ih.careful⟩, fun h => (ih.asleep h).reads _ _, ih.fresh, nofun, fun h => absurd h (by simp only [start]; decide)⟩
  exact all _

end OdoDrive.Xhci
