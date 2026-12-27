-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Stores

/-!
# What the controller leaves

Four things tell the driver that the controller has left a ring or a context: a request that ended well, the end of a command,
the word that the command ring stands still, and a controller that stands still altogether.
-/

namespace OdoDrive.Xhci

variable {c : Config} {t : Trace} {J : Plan} {r n : Nat} {z : Bool}

/-! ## The way through a full ring -/

/-- **From its first entry to its last, a full ring leads through all of them,** and there the controller waits at the link. `P`
makes a place of an address and a cycle bit. -/
theorem ring_done {P : Nat → Bool → Place} (step : ∀ a y b y', Next t a y b y' → Step t (P a y) (P b y'))
    (back : ∀ a y q, Step t (P a y) q → ∃ b y', q = P b y' ∧ Next t a y b y') (one : ∀ a y b y', P a y = P b y' → a = b ∧ y = y')
    (hn : 1 ≤ n) (h : Rung t r n .full z) {a : Nat} {y : Bool} (s : Spot t r n .full z a y) :
    (a = r + 16 * n ∧ y = !z) ∨
      Reaches t (P a y) (P (r + 16 * (n - 1)) (!z)) ∧ ¬ Beyond t (P (r + 16 * (n - 1)) (!z)) (P a y) := by
  -- Along the entries.
  have along : ∀ k i, i + k = n - 1 → Reaches t (P (r + 16 * i) (!z)) (P (r + 16 * (n - 1)) (!z)) := by
    intro k
    induction k with
    | zero => intro i hi; rw [show i = n - 1 by omega]; exact .same _
    | succ k ih =>
      intro i hi
      refine .step (step _ _ _ _ (leads_step (h.1 i (by omega))).2) ?_
      rw [show r + 16 * i + 16 = r + 16 * (i + 1) by omega]; exact ih (i + 1) (by omega)
  have only : ∀ {b y'}, Beyond t (P (r + 16 * (n - 1)) (!z)) (P b y') → b = r + 16 * n ∧ y' = !z := by
    rintro b y' ⟨q, s1, s2⟩
    obtain ⟨b1, y1, rfl, m⟩ := back _ _ _ s1
    obtain ⟨rfl, rfl⟩ := leads_next (h.1 (n - 1) (by omega)) m
    generalize hq : P (r + 16 * (n - 1) + 16) (!z) = q at s2
    generalize hq' : P b y' = q' at s2
    cases s2 with
    | same => have := one _ _ _ _ (hq'.trans hq.symm); exact ⟨by omega, this.2⟩
    | step s3 _ =>
      rw [← hq] at s3
      obtain ⟨_, _, -, m⟩ := back _ _ _ s3
      obtain ⟨_, hr⟩ := next_ready m
      rw [show r + 16 * (n - 1) + 16 = r + 16 * n by omega] at hr
      exact absurd hr (dark (leads_dark h.2))
  rcases s with ⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases e : i = n
    · subst e; exact .inl ⟨rfl, rfl⟩
    · refine .inr ⟨along (n - 1 - i) i (by omega), fun b => ?_⟩
      have := (only b).1; omega
  · refine .inr ⟨.step (step _ _ _ _ (leads_step h.2).2) (along (n - 1) 0 (by omega)), fun b => ?_⟩
    have := (only b).2; revert this; cases y <;> decide

theorem command_back (a : Nat) (y : Bool) (q : Place) (s : Step t (.command a y) q) : ∃ b y', q = .command b y' ∧ Next t a y b y' := by
  cases q <;> first | exact ⟨_, _, rfl, s⟩ | exact s.elim

theorem transfer_back (slot a : Nat) (y : Bool) (q : Place) (s : Step t (.transfer slot a y) q) :
    ∃ b y', q = .transfer slot b y' ∧ Next t a y b y' := by
  cases q <;> first | (obtain ⟨rfl, s⟩ := s; exact ⟨_, _, rfl, s⟩) | exact s.elim

/-- A ring whose request is over waits for the next one. -/
theorem rung_over (hn : 1 ≤ n) (h : Rung t r n .full z) : Rung t r n .idle z ∧ Spot t r n .idle z (r + 16 * n) (!z) := by
  refine ⟨?_, .inr ⟨⟨rfl, rfl⟩, leads_dark h.2⟩⟩
  have := leads_dark (h.1 0 (by omega))
  rwa [Bool.not_not] at this

/-! ## Answers -/

/-- The same plan, with other stages. Loads change no memory. -/
theorem Live.hears (zs : c.Sizes) (h : Live c J t) {at_ first : Nat} {words : List Nat} (k : Trace.Kept (Allows c) (.load at_ words first :: t))
    {J' : Plan} (now : J'.Shows c t) (in_ : ∀ p, (hardware c.chip).At t p → ¬ (hardware c.chip).Leaves (.load at_ words first) t p → J.In c t p → J'.In c t p) :
    (hardware c.chip).Careful (.load at_ words first) t ∧ Live c J' (.load at_ words first :: t) :=
  ⟨trivial, live_next zs k (now.same (t := t) (t' := _ :: t) fun _ _ => .rfl) (fun a y => by rintro ⟨-, -, -, _, _, _, e, _⟩; cases e) fun p f l =>
    (in_ p f l (h.at_ p f)).same (t := t) (t' := _ :: t) fun _ _ => .rfl⟩

/-- **A request of a lane ended well.** Its ring waits again. -/
theorem Live.transfer_over (zs : c.Sizes) (h : Live c J t) {at_ : Nat} {words : List Nat} (k : Trace.Kept (Allows c) (.load at_ words 3 :: t))
    (new : New t at_ words) (h1 : kind (words.getD 3 0) = 32) (h2 : bit (words.getD 3 0) 2 = false) (h3 : code words ∈ [1, 13])
    {n l : Nat} (hn : 1 ≤ n ∧ n ≤ c.slots) (hl : l < 3) (he : about words = c.ring n l + 16 * (links l - 1)) (full : J.ring n l = .full) :
    (hardware c.chip).Careful (.load at_ words 3) t ∧ Live c (J.put n l .idle (J.turn n l)) (.load at_ words 3 :: t) := by
  have ls := links_pos l
  have rung := h.shows.lanes n l hn.1 hn.2 hl
  rw [full] at rung
  have over := rung_over ls.1 rung
  refine h.hears zs k ⟨h.shows.command, h.shows.order, fun m l' h1 h2 h3 => ?_, fun g l' names => ?_, fun g f e hf h1 h2 h3 => ?_⟩ fun p f lv i => ?_
  · unfold Plan.put; simp only
    split
    · next e => obtain ⟨rfl, rfl⟩ := e; exact over.1
    · exact h.shows.lanes _ _ h1 h2 h3
  · unfold Plan.put; simp only
    split
    · rfl
    · exact h.shows.free g l' names
  · obtain ⟨l', h4, h5⟩ := h.shows.input g f e hf h1 h2 h3
    refine ⟨l', h4, ?_⟩
    unfold Plan.put; simp only
    split
    · next e => rw [← e.1, ← e.2]; exact h5
    · exact h5
  · cases p with
    | transfer m a y =>
      obtain ⟨l', h4, s⟩ := i
      refine ⟨l', h4, ?_⟩
      unfold Plan.put; simp only
      split
      · next e =>
        obtain ⟨rfl, rfl⟩ := e
        rw [full] at s
        rcases ring_done (P := .transfer m) (fun _ _ _ _ m => ⟨rfl, m⟩) (transfer_back m) (fun _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) ls.1 rung s
          with ⟨rfl, rfl⟩ | ⟨s1, s2⟩
        · exact over.2
        · refine absurd (.inr (.inl ⟨words, ⟨at_, rfl, new⟩, .inl ⟨h1, by rw [h2]; nofun, h3, m, !J.turn m l', ?_⟩⟩)) lv
          rw [he]
          obtain ⟨last, hr⟩ := (leads_step (rung.1 (links l' - 1) (by omega))).1
          exact ⟨last, hr, s1, s2⟩
      · exact s
    | _ => exact i

/-- The plan after the command is over: its slot's context is the controller's now, if it was given, or `gone` says that the
controller has nothing of the slot any more. -/
def Plan.done (J : Plan) (gone : Prop) [Decidable gone] : Plan :=
  { J with stage := .idle
           ring := fun n l => if gone ∧ n = J.slot then .idle else J.ring n l
           held := fun n => (J.held n ∨ J.Gives ∧ n = J.slot) ∧ ¬ (gone ∧ n = J.slot) }

/-- **A command is over.** -/
theorem Live.command_over (zs : c.Sizes) (h : Live c J t) {at_ : Nat} {words : List Nat} (k : Trace.Kept (Allows c) (.load at_ words 3 :: t))
    (new : New t at_ words) (h1 : kind (words.getD 3 0) = 33) (h2 : code words ≠ 24) (he : about words = c.base + 2048) (full : J.stage = .full)
    (gone : Prop) [Decidable gone] (hg : gone → code words = 1 ∧ J.kind = 10) (some_ : ∀ n l, n ≤ c.slots → l < 3 → J.ring n l ≠ .linked) :
    (hardware c.chip).Careful (.load at_ words 3) t ∧ Live c (J.done gone) (.load at_ words 3 :: t) := by
  have rung := h.shows.command
  rw [full] at rung
  have over := rung_over (Nat.le_refl _) rung
  obtain ⟨last, hr⟩ := (leads_step (rung.1 0 (by decide))).1
  rw [Nat.mul_zero, Nat.add_zero] at hr
  -- No other command comes after it.
  have noMore : ∀ q r, Beyond t (.command (about words) (!J.cycle)) q → ¬ (walk c.chip).Moves t q r := by
    rintro q r ⟨q1, s1, s2⟩ m
    obtain ⟨b, y, rfl, m1⟩ := command_back _ _ _ s1
    rw [he] at m1
    obtain ⟨rfl, rfl⟩ := leads_next (rung.1 0 (by decide)) m1
    have stop : ∀ last, ¬ Ready t (c.base + 2048 + 16 * 0 + 16) (!J.cycle) last := fun last hr => dark (leads_dark rung.2) hr
    cases s2 with
    | same =>
      cases r <;> simp only [walk] at m
      · exact stop _ m.choose_spec.choose_spec.choose_spec.1
      · exact stop _ m.choose_spec.1
      · exact stop _ m.choose_spec.1
      · exact stop _ m.choose_spec.choose_spec.1
    | step s3 _ =>
      obtain ⟨_, _, -, m2⟩ := command_back _ _ _ s3
      obtain ⟨_, hr⟩ := next_ready m2
      exact stop _ hr
  have leaves : ∀ p, (match p with
      | .command _ _ => ¬ Beyond t (.command (about words) (!J.cycle)) p
      | .input _ _ => ∀ q r, Beyond t (.command (about words) (!J.cycle)) q → ¬ (walk c.chip).Moves t q r
      | .transfer slot _ _ | .context slot _ => code words = 1 ∧ kind last = 10 ∧ slot = bits last 24 8 ∧
          ∀ q r, Beyond t (.command (about words) (!J.cycle)) q → ¬ (walk c.chip).Moves t q r
      | _ => False) → (hardware c.chip).Leaves (.load at_ words 3) t p := fun p hp =>
    .inr (.inl ⟨words, ⟨at_, rfl, new⟩, .inr ⟨h1, h2, !J.cycle, last, by rw [he]; exact hr, by cases p <;> exact hp⟩⟩)
  obtain ⟨_, _, _, o1, o2⟩ := (h.shows.order full).last hr.1
  refine h.hears zs k ⟨over.1, nofun, fun m l h1 h2 h3 => ?_, fun g => (by cases g.1), fun g => (by cases g.1)⟩ fun p f lv i => ?_
  · have hm := h.shows.lanes m l h1 h2 h3
    unfold Plan.done; simp only
    split
    · cases hs : J.ring m l with
      | idle => rwa [hs] at hm
      | linked => exact absurd hs (some_ m l h2 h3)
      | full => rw [hs] at hm; exact (rung_over (links_pos l).1 hm).1
    · exact hm
  · cases p with
    | command a y =>
      have s : Spot t _ _ _ _ a y := i
      rw [full] at s
      rcases ring_done (P := .command) (fun _ _ _ _ m => m) command_back (fun _ _ _ _ e => by cases e; exact ⟨rfl, rfl⟩) (Nat.le_refl _) rung s
        with ⟨rfl, rfl⟩ | ⟨-, s2⟩
      · exact over.2
      · exact absurd (leaves _ (by rw [he]; exact s2)) lv
    | input slot a => exact absurd (leaves _ noMore) lv
    | context slot a =>
      exact .inl ⟨i, fun g => lv (leaves _ ⟨(hg g.1).1, o1.trans (hg g.1).2, g.2.trans o2.symm, noMore⟩)⟩
    | transfer slot a y =>
      obtain ⟨l, h3, s⟩ := i
      refine ⟨l, h3, ?_⟩
      show Spot t _ _ (if gone ∧ slot = J.slot then .idle else J.ring slot l) _ a y
      rw [ite_eq_right fun g => lv (leaves _ ⟨(hg g.1).1, o1.trans (hg g.1).2, g.2.trans o2.symm, noMore⟩)]
      exact s
    | _ => trivial

/-! ## Registers that the controller notices -/

/-- The address of the command ring and its cycle bit, from the registers. -/
theorem begins_command (zs : c.Sizes) (k : t.Kept (Allows c)) {a : Nat} {y : Bool} (b : (walk c.chip).Begins t (.command a y)) :
    a = c.base + 2048 ∧ ∃ v, Register t commandLow v ∧ bit v 0 = y := by
  obtain ⟨r, ⟨x, w, hx, hw, rfl⟩, hy, -⟩ := b
  obtain ⟨-, -, aim⟩ := runs_ready k r
  obtain ⟨m, hm, e⟩ := (aim _ _ (by decide) hx).2.2.2.1 rfl
  refine ⟨?_, hy⟩
  have := zs.aligned.2.2
  rw [e, upper_same zs k hw (by decide) (Nat.add_le_add_left (by decide) _) (fun _ h => h.2.2.2.2.1 rfl)
    (fun _ h => (aim _ _ (by decide) h).2.2.2.2.1 rfl)]
  unfold wide low high; omega

/-- A register is written that the controller may notice. If it takes the address of the command ring then, it is where the plan has it. -/
theorem Live.writes (zs : c.Sizes) (h : Live c J t) {r' v : Nat} (known : Known r') (k : Trace.Kept (Allows c) (.write r' v :: t))
    (reg : Runs (.write r' v :: t) → ∀ w, Register (.write r' v :: t) commandLow w → bit w 0 = if J.stage = .full then !J.cycle else J.cycle) :
    (hardware c.chip).Careful (.write r' v) t ∧ Live c J (.write r' v :: t) := by
  refine ⟨known, live_next zs k (h.shows.same (t := t) (t' := _ :: t) fun _ _ => .rfl) (fun a y b => ?_) fun p f _ =>
    (h.at_ p f).same (t := t) (t' := _ :: t) fun _ _ => .rfl⟩
  have run := b.1
  obtain ⟨rfl, w, hw, rfl⟩ := begins_command zs k b
  rw [reg run w hw]
  show Spot _ _ _ _ _ _ _
  cases hs : J.stage with
  | idle => exact .inl ⟨rfl, rfl⟩
  | linked => exact .inl ⟨rfl, rfl⟩
  | full => exact .inl ⟨0, by decide, rfl, rfl⟩

/-- The plan after the command ring stood still: it is empty, and the controller may have the context of the slot. -/
def Plan.stopped (J : Plan) : Plan := { J.done False with cycle := true }

theorem zero_last {a last : Nat} {y : Bool} (h : Cell t a fun _ _ _ e => e = 0) (hr : Ready t a y last) : last = 0 :=
  have ⟨_, _, _, e⟩ := h.last hr.1; e

/-- **The driver takes the command out of a ring that stands still,** and names the ring once more. -/
theorem Live.clears (zs : c.Sizes) (l1 : Live c J t) (hs : 1 ≤ J.slot) (stopped : Stopped t) {v w : Nat} (hv : bit v 0 = true)
    (k : Trace.Kept (Allows c) (.write commandHigh w :: .write commandLow v :: .store (c.base + 2048) [0, 0, 0, 0] 3 :: t)) :
    (t.Kept (hardware c.chip).Careful → Trace.Kept (hardware c.chip).Careful
      (.write commandHigh w :: .write commandLow v :: .store (c.base + 2048) [0, 0, 0, 0] 3 :: t)) ∧
      Live c J.stopped (.write commandHigh w :: .write commandLow v :: .store (c.base + 2048) [0, 0, 0, 0] 3 :: t) := by
  obtain ⟨k4, k3, k2, k1⟩ := k
  have stopped' : Stopped (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) := by
    obtain ⟨l, e, t0, words, rfl, ho, h1, h2, h3⟩ := stopped
    exact ⟨_ :: l, e, t0, words, rfl, ho, h1, h2, fun x hx v => by
      cases hx with
      | head => exact ⟨nofun, nofun⟩
      | tail _ hx => exact h3 x hx v⟩
  -- The command is taken out.
  have c2 : (hardware c.chip).Careful (.store (c.base + 2048) [0, 0, 0, 0] 3) t := by
    rw [show c.base + 2048 = c.base + 16 * 128 by omega]
    refine careful_cell zs k1 (.inl rfl) (fun _ _ _ _ => stopped) (fun m y last f => ?_) (fun m h1 h2 _ => by omega) (fun m h1 h2 _ => by omega)
    obtain ⟨⟨m1, m2⟩, lane, j, h3, h4, e⟩ := (at_prepared zs k1 f).1
    unfold Config.ring at e; omega
  have zero : Cell (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) (c.base + 2048) fun _ _ _ e => e = 0 := cell_same rfl
  have lanes : ∀ slot lane, 1 ≤ slot → slot ≤ c.slots → lane < 3 → Rung (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t)
      (c.ring slot lane) (links lane) (J.ring slot lane) (J.turn slot lane) := fun m l h1 h2 h3 =>
    (l1.shows.lanes m l h1 h2 h3).other (by unfold Config.ring; omega)
  have in1 : ∀ p, (hardware c.chip).At t p → (∀ a y, p ≠ .command a y) → J.In c (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) p := fun p f hp => by
    have i := l1.at_ p f
    cases p with
    | command a y => exact absurd rfl (hp a y)
    | transfer m a y =>
      obtain ⟨l, h3, s⟩ := i
      obtain ⟨⟨m1, m2⟩, -⟩ := (at_prepared zs k1 f).1
      exact ⟨l, h3, s.other (by unfold Config.ring; omega)⟩
    | _ => exact i
  have input : J.Gives → ∀ flags e, Trace.Word (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) (c.input J.slot + 4) flags → 1 ≤ e → e < 32 →
      bit flags e → ∃ lane, J.Names lane ∧ Cell (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) (c.input J.slot + (e + 1) * c.context)
        fun _ _ d e' => wide (d / 16 * 16) e' = c.ring J.slot lane ∧ bit d 0 = J.turn J.slot lane := fun g flags e hf h1 h2 h3 => by
    rw [Trace.word_apart (by unfold Config.input; simp only [List.length_cons, List.length_nil]; omega)] at hf
    obtain ⟨l, h4, h5⟩ := l1.shows.input g flags e hf h1 h2 h3
    exact ⟨l, h4, cell_other (by unfold Config.input; omega) h5⟩
  have free := l1.shows.free
  have k2' : Trace.Kept (Allows c) (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) := ⟨k2, k1⟩
  have k3' : Trace.Kept (Allows c) (.write commandLow v :: .store (c.base + 2048) [0, 0, 0, 0] 3 :: t) := ⟨k3, k2'⟩
  have k4' : Trace.Kept (Allows c) (.write commandHigh w :: .write commandLow v :: .store (c.base + 2048) [0, 0, 0, 0] 3 :: t) := ⟨k4, k3'⟩
  have in2 : ∀ p, (hardware c.chip).At (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) p → (∀ a y, p ≠ .command a y) →
      J.In c (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) p := by
    refine Hardware.at_next (fun p hb hp => ?_) (fun p f _ => in1 p f) fun p q f i m =>
      J.moves_from zs k2' lanes free input (command := fun _ _ => True) (fun _ _ _ _ _ _ => trivial) (fun y last _ hr hk => ?_)
        (I := fun p => (∀ a y, p ≠ .command a y) → J.In c (.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) p)
        (fun a y => iff_true_intro fun h => absurd rfl (h a y)) (fun p hp => ⟨fun h => h hp, fun h _ => h⟩) f i m
    · cases p with
      | command a y => exact absurd rfl (hp a y)
      | array | table => trivial
      | _ => exact hb.elim
    · have e := zero_last zero hr
      rw [e, kind_zero] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  suffices h : Live c J.stopped (.write commandLow v :: .store (c.base + 2048) [0, 0, 0, 0] 3 :: t) by
    obtain ⟨c4, l4⟩ := h.writes zs (r' := commandHigh) (v := w) (.inl (by decide)) k4' fun _ x hx => by
      rw [register_write (.inl (by decide)), ite_eq_right (by decide), register_write (.inl (by decide)), ite_eq_left rfl] at hx
      subst hx
      exact hv
    exact ⟨fun kc => ⟨c4, .inl (by decide), c2, kc⟩, l4⟩
  clear k4 k4'
  clear in1 input
  revert k2' k3' stopped' zero lanes in2
  generalize hu : (Event.store (c.base + 2048) [0, 0, 0, 0] 3 :: t) = u
  intro stopped' zero lanes k2' k3' in2
  have shows : J.stopped.Shows c u := by
    refine ⟨fun a b d e h0 h1 h2 h3 => ?_, nofun, fun m l h1 h2 h3 => ?_, fun g => (by cases g.1), fun g => (by cases g.1)⟩
    · have := zero _ _ _ _ h0 h1 h2 h3
      subst this; exact (by decide : bit 0 0 ≠ true)
    · have := lanes m l h1 h2 h3
      show Rung u (c.ring m l) (links l) (if False ∧ m = J.slot then .idle else J.ring m l) (J.turn m l)
      rwa [ite_eq_right (·.1)]
  -- The new address takes the place of the old one.
  refine live_next zs k3' (shows.same (t := u) (t' := _ :: u) fun _ _ => .rfl) (fun a y b => ?_) fun p f lv => ?_
  · obtain ⟨rfl, w, hw, rfl⟩ := begins_command zs k3' b
    rw [register_write (.inl (by decide)), ite_eq_left rfl] at hw
    subst hw
    exact .inl ⟨rfl, hv⟩
  · have leaves : ((∃ a y, p = .command a y) ∨ ∃ slot a, p = .input slot a) → False := fun hp => lv (.inr (.inr ⟨v, rfl, stopped', hp⟩))
    have i := in2 p f fun a y e => leaves (.inl ⟨a, y, e⟩)
    refine Plan.In.same (t := u) (t' := _ :: u) (fun _ _ => .rfl) ?_
    cases p with
    | command a y => exact (leaves (.inl ⟨a, y, rfl⟩)).elim
    | input slot a => exact (leaves (.inr ⟨slot, a, rfl⟩)).elim
    | context slot a => exact .inl ⟨i, fun g => g.1⟩
    | transfer slot a y =>
      obtain ⟨l, h3, s⟩ := i
      refine ⟨l, h3, ?_⟩
      show Spot u (c.ring slot l) (links l) (if False ∧ slot = J.slot then .idle else J.ring slot l) (J.turn slot l) a y
      rwa [ite_eq_right (·.1)]
    | _ => trivial

end OdoDrive.Xhci
