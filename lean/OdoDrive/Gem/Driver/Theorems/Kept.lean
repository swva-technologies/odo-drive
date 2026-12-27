-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Theorems
import OdoDrive.Gem.Driver.Theorems.Asks
import OdoDrive.Gem.Driver.Theorems.Careful
import OdoDrive.Gem.Driver.Theorems.Lists

/-!
# The GEM driver keeps its promises

`always` says that the invariant holds after everything that can happen. The promises follow from it.
`transferAddresses_in_driverRegion` is the main theorem.
-/

namespace OdoDrive.Gem

variable {c : Config} {s : State} {t : Trace} {time n : Nat} {loans : Loans Job}

/-! ## The invariant holds always -/

/-- The driver begins in order. -/
theorem begins_good (z : c.Sizes) {registers : Nat → Nat} (h : c.Agrees registers) :
    Inv c (start c) (capabilities.map fun r => .read r (registers r)) 0 [] fun _ => none := by
  obtain ⟨h1, -, h2, -⟩ := h
  have hc := z.counts
  have none : ∀ key, ¬ Open c (start c) key := open_empty ⟨rfl, rfl⟩ (show 0 < _ by omega) (show 0 < _ by omega)
  refine ⟨?_, 0, Nat.zero_le _, .empty⟩
  exact { now := rfl, kept := ⟨trivial, trivial, trivial, trivial⟩
          told := ⟨⟨_, .head _, h1⟩, _, .tail _ (.tail _ (.head _)), h2⟩
          small := ⟨⟨show 0 < _ by omega, Nat.zero_le _⟩, show 0 < _ by omega, Nat.zero_le _⟩
          young := Nat.le_refl _, idle := fun _ _ => ⟨rfl, rfl⟩
          stops := nofun, partly := nofun, pointed := nofun, runs := nofun
          open_ := fun key h => absurd h (none key), shut := fun _ _ => rfl
          differ := fun k _ h => absurd h (none k)
          dues := fun _ j _ h => absurd h (Nat.not_lt_zero j) }

/-- One more call. -/
theorem Inv.next (z : c.Sizes) {h : History driver} {loans : Loans Job} (inv : Inv c h.state h.trace h.time h.said loans)
    (i : Input Job) : ∃ loans', Inv c (h.next c i).state (h.next c i).trace (h.next c i).time (h.next c i).said loans' := by
  obtain ⟨g, n, hn, book⟩ := inv
  obtain ⟨s, t, time, said⟩ := h
  simp only at g hn book
  have go : ∀ (a : Answer) (t' : Trace) (time' : Nat), Goes c t' time' n loans a → s.serial ≤ a.1.serial →
      ∃ loans', Inv c a.1 (added a.2.1 ++ t') time' ((a.2.2.map fun x => ⟨t', time', x⟩).reverse ++ said) loans' := by
    rintro a t' time' ⟨n', loans', h1, h2, h3⟩ h5
    exact ⟨loans', h3, n', h2 (by omega), h1.book book⟩
  cases i with
  | submit q => exact go (submit c s q) t time (g.submits z hn q) (serial_submit q)
  | register r v => exact go (heard c s r v) _ time (g.hears z r v) (Nat.le_of_eq (serial_heard r v).symm)
  | words a ws f => exact go (loaded c s a ws f) _ time (g.loadeds z a ws f) (Nat.le_of_eq (serial_loaded a f ws).symm)
  | time now => exact go (tick c s now) t (max now time) (g.ticks z now) (Nat.le_of_eq (serial_tick now).symm)

/-- **The invariant holds, whatever happens.** -/
theorem always {h : History driver} (v : c.Valid) (happens : driver.Happens c h) :
    ∃ loans, Inv c h.state h.trace h.time h.said loans := by
  induction happens with
  | start registers agrees => exact ⟨_, begins_good v.sizes agrees⟩
  | next i _ ih => obtain ⟨_, inv⟩ := ih; exact inv.next v.sizes i

/-- **Nothing is written under the controller's eyes,** at any time. -/
theorem always_kempt {h : History driver} (v : c.Valid) (happens : driver.Happens c h) : Kempt c h.state h.trace := by
  induction happens with
  | start registers _ => exact begins_kempt c registers
  | @next h i before ih =>
    obtain ⟨_, inv⟩ := always v before
    cases i with
    | submit q => exact ih.submits v.sizes inv.good q
    | register r x => exact ih.hears v.sizes inv.good r x
    | words a ws f => exact ih.loadeds inv.good a ws f
    | time now => exact ih.ticks now

/-- **The main theorem for the GEM driver.** At every moment, whatever the controller, the link and the network say, all
memory that the controller may touch is memory that the driver was given for it. -/
theorem transferAddresses_in_driverRegion {h : History driver} (v : c.Valid) (happens : driver.Happens c h) :
    ∀ t, t <:+ h.trace → hardware.Confined c.memory.grant t := by
  obtain ⟨_, inv⟩ := always v happens
  exact (rules v.sizes).confined inv.good.kept

/-! ## What is stored -/

/-- Where a store was allowed. -/
theorem stored {a last : Nat} {words : List Nat} {t : Trace} (k : t.Kept (Allows c)) (h : .store a words last ∈ t) :
    4 * words.length = c.entry ∧ ∃ i, i < c.entries ∧ a = c.place i ∧ last = c.last i := by
  obtain ⟨later, before, rfl⟩ := List.append_of_mem h
  obtain ⟨i, x, y, w, h2, h3, rfl, h4, -⟩ := (k.suffix (List.suffix_append later _)).1
  exact ⟨words_length .., i, h2, h3, h4⟩

theorem prepared (v : c.Valid) {t : Trace} (k : t.Kept (Allows c)) {p : Place} (f : hardware.Follows t p) : Prepared c t p :=
  (rules v.sizes).follows f k

theorem stores_whole (v : c.Valid) {t : Trace} (k : t.Kept (Allows c)) {a last word : Nat} {words : List Nat} {p : Place} {s : Span}
    (h : .store a words last ∈ t) (f : hardware.Follows t p) (o : hardware.Owner t p s word)
    (ap : ¬ Span.Apart ⟨a, 4 * words.length⟩ s) : a = s.start ∧ last = word ∧ last < words.length := by
  obtain ⟨h2, i, -, rfl, rfl⟩ := stored k h
  obtain ⟨⟨-, -, j, own, he⟩, -, -, aim⟩ := prepared v k f
  obtain ⟨⟨size, hs, rfl⟩, rfl⟩ := o
  obtain rfl := aim.size v.sizes hs
  have ij : i = j := Decidable.byContradiction fun ne => ap (by
    have := place_apart (c := c) ne
    unfold Span.Apart; simp only [h2, he]; omega)
  subst ij
  have en : 8 ≤ c.entry := by rcases v.sizes.entry.1 with h | h <;> omega
  refine ⟨he.symm, ?_, ?_⟩
  · unfold Config.Own at own
    unfold Config.last
    cases hp : p.receives <;> simp only [hp, ite_true, ite_false, Bool.false_eq_true] at own ⊢ <;> split at own
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (.inl own)]
    · rw [ite_eq_left (.inr (by omega))]
  · unfold Config.last; split <;> omega

theorem lines_apart (v : c.Valid) {t : Trace} (k : t.Kept (Allows c)) {n : Nat} (hl : c.memory.rings = .lines n)
    {a last : Nat} {words : List Nat} {p : Place} {s : Span} (h : .store a words last ∈ t) (f : hardware.Follows t p)
    (ht : hardware.Touches t p s) :
    let lines : Span := ⟨a / n * n, (a + 4 * words.length + n - 1) / n * n - a / n * n⟩
    lines.Apart s ∨ lines.Within s := by
  have z := v.sizes
  obtain ⟨h2, i, hi, rfl, -⟩ := stored k h
  obtain ⟨-, h1⟩ := v.marks n hl
  have h4 : 4 ≤ n := by have := v.memory.whole.1; rw [hl] at this; exact this.1
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h1
  -- A descriptor is whole lines.
  have line : ∃ x, c.place i = x * n := by
    obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero z.entry.2
    refine ⟨m * (y + i), ?_⟩
    unfold Config.place; rw [hy, ← Nat.mul_add, hm, Nat.mul_assoc, Nat.mul_comm]
  obtain ⟨x, hx⟩ := line
  have e1 : c.place i / n * n = c.place i := by rw [hx, Nat.mul_div_cancel _ (by omega)]
  have e2 : (c.place i + 4 * words.length + n - 1) / n * n = c.place i + c.entry := by
    have : c.place i + 4 * words.length + n - 1 = n - 1 + (x + m) * n := by rw [h2, hx, hm, Nat.add_mul, Nat.mul_comm n m]; omega
    rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.add_mul, ← hx, hm, Nat.mul_comm n m]
  simp only [e1, e2, Nat.add_sub_cancel_left]
  rcases touches_parts z (prepared v k f) ht with h | ⟨j, r, rfl, -⟩ | ⟨b, hb, w⟩
  · exact .inl (.inr (.inl h))
  · rcases Nat.lt_or_ge i j with l | l
    · have := place_apart (c := c) (Nat.ne_of_lt l)
      have : c.place i ≤ c.place j := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      left; unfold Span.Apart; simp only; omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
      have e : c.place (j + d) = c.place j + c.entry * d := by unfold Config.place; rw [Nat.mul_add]; omega
      rw [e]
      rcases Nat.lt_or_ge d (1 + r) with l | l
      · have := Nat.mul_le_mul_left c.entry (Nat.succ_le_of_lt l)
        rw [Nat.mul_succ] at this
        right; unfold Span.Within; simp only; omega
      · have := Nat.mul_le_mul_left c.entry l
        left; unfold Span.Apart; simp only; omega
  · have ap := (List.pairwise_cons.mp v.memory.apart).1 b hb
    obtain ⟨p1, p2⟩ := z.place 1 (i := i) (by omega)
    have : c.memory.grant.rings.start ≤ c.place i := by rw [p1]; exact Nat.le_add_right _ _
    left; unfold Span.Apart Span.Within at *; simp only; omega

/-! ## Frames that are being sent -/

/-- **A frame that is not over is in the ring,** and the driver waits for the oldest at least. -/
theorem Inv.waits {said : List (Said Job)} (inv : Inv c s t time said loans) {t0 : Trace} {t1 k most : Nat} {q : Job}
    (ha : ⟨t0, t1, .accepted k q⟩ ∈ said) (ho : k ∉ Tickets.all Tickets.ended said) (hl : driver.limit c q = some most) :
    s.phase = running ∧ s.sending ≠ 0 ∧ (s.slots (256 + s.send)).due ≤ t1 + most := by
  obtain ⟨g, n, -, book⟩ := inv
  obtain ⟨key, l, h1, rfl⟩ := (Book.facts book).is_open ha ho
  have hk : Open c s key := Classical.byContradiction fun x => by rw [g.shut key x] at h1; cases h1
  obtain ⟨y, e, over, lent⟩ := g.open_ key hk
  rw [h1] at e; cases e
  have nh : s.phase ≠ halting := by simpa using over.symm
  have h := lent.asked
  unfold Asked at h
  split at h
  · simp only at h; rw [h.1] at hl; cases hl
  · next big =>
    obtain ⟨b, w, e, -, -, -, due, -⟩ := h
    simp only at e due
    subst e; cases hl
    have hw : Waits s.send s.sending c.sends (key - 256) := (hk.resolve_left fun x => big x.1).2
    have hr : s.phase = running := Decidable.byContradiction fun nr => by
      have := (g.idle nh nr).2; have := g.small; unfold Waits at hw; omega
    obtain ⟨j, hj, ej⟩ := (waits_iff g.small.2.1 g.small.2.2).mp hw
    have d := (g.dues 0 j (Nat.zero_le _) hj).1
    rw [← ej, Nat.add_zero, show round s.send c.sends = s.send from ite_eq_left g.small.2.1,
      show 256 + (key - 256) = key by omega] at d
    exact ⟨hr, by omega, Nat.le_trans d due⟩

/-! ## Every promise -/

theorem finished_all (h : History driver) : h.finished = Tickets.all Tickets.ended h.said := by
  unfold History.finished Tickets.all Tickets.ended; congr; funext x; cases x with | mk _ _ n => cases n <;> rfl

/-- **Every promise of `Driver.Promise` is kept.** -/
theorem driver_keeps : driver.Promise := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := Book.promises driver fun c h v p => by
    obtain ⟨loans, inv⟩ := always (c := c) v p
    obtain ⟨n, -, b⟩ := inv.book
    exact ⟨n, loans, b⟩
  have kept : ∀ {c h}, driver.Valid c → driver.Happens c h → h.trace.Kept (Allows c) := fun {c h} v p => by
    obtain ⟨_, inv⟩ := always (c := c) v p; exact inv.good.kept
  exact {
    confined := fun _ _ v p => transferAddresses_in_driverRegion v p
    stores_inside := fun c h v p _ _ _ hs => (rules (Config.Valid.sizes v)).stores_inside (kept v p) hs
    handed_last := fun c h v p a words last hs q s word f o ap => stores_whole v (kept v p) hs f o ap
    stores_free := fun c h v p a words last q hs => Hardware.stores_free (always_kempt v p).careful hs
    writes_known := fun c h v p r x hs => Hardware.writes_known (always_kempt v p).careful hs
    lines_apart := fun c h n v p hl a words last hs q s f _ ht => lines_apart v (kept v p) hl hs f ht
    asks_last := fun c h i v p => by
      cases i with
      | submit q => exact (tidy_submit q).1
      | register r x => exact (tidy_heard r x).1
      | words a ws f => exact (tidy_loaded a f ws).1
      | time now => exact (tidy_tick now).1
    answers := fun c h i v p => by
      cases i with
      | submit q => exact (tidy_submit q).2
      | register r x => exact (tidy_heard r x).2
      | words a ws f => exact (tidy_loaded a f ws).2
      | time now => exact (tidy_tick now).2
    accepts_inside := b1, tickets_differ := b2, finishes_once := b3, returns_once := b4, returned_when_done := b5
    success_is_real := b6
    ends := fun c h k q t n most now v p ha hl hn => by
      rw [finished_all]
      refine Decidable.byContradiction fun ho => ?_
      obtain ⟨_, inv⟩ := always (c := c) v (p.next (.time now))
      obtain ⟨w1, w2, w3⟩ := inv.waits (q := q) (List.mem_append_right _ ha) ho hl
      have e := tick_ends (c := c) (s := h.state) now
      have e1 : (h.next c (.time now)).state.now = max now h.state.now := e.1
      have e2 : (h.next c (.time now)).state.now <
        ((h.next c (.time now)).state.slots (256 + (h.next c (.time now)).state.send)).due := e.2 w1 w2
      omega }

/-- A part of a list of news is news, if the whole is. -/
theorem no_length {l : List Nat} {k m : Nat} : .finished k (some m) ∉ l.map fun k => (News.finished k none : News Job) := by
  simp

/-- What gives no lengths. -/
theorem quiet_heard (r v k m : Nat) : .finished k (some m) ∉ (heard c s r v).2.2 := by
  have h0 : ∀ {a : Answer}, a.2.2 = [] → .finished k (some m) ∉ a.2.2 := fun h => by rw [h]; exact nofun
  have ite : ∀ {p : Prop} [Decidable p] {a b : Answer}, .finished k (some m) ∉ a.2.2 → .finished k (some m) ∉ b.2.2 →
      .finished k (some m) ∉ (if p then a else b).2.2 := by intro p _ a b h h'; split <;> assumption
  have f : ∀ s, .finished k (some m) ∉ (fail c s).2.2 := fun s => no_length
  have i0 : ∀ {p : Prop} [Decidable p] {a b : Answer}, a.2.2 = [] → b.2.2 = [] → (if p then a else b).2.2 = [] := by
    intro p _ a b h h'; split <;> assumption
  have dc : ∀ s, (decided c s).2.2 = [] := fun s => by unfold decided; exact i0 rfl rfl
  unfold heard
  refine ite (h0 ?_) (ite ?_ (ite ?_ (ite (h0 (i0 (i0 rfl rfl) rfl)) (ite ?_ (h0 rfl)))))
  · unfold ready
    exact i0 (i0 rfl (i0 rfl rfl)) (i0 (i0 rfl rfl) (i0 (i0 rfl rfl) (i0 (i0 rfl (i0 rfl rfl)) rfl)))
  · unfold interrupted
    exact ite (h0 rfl) (ite (ite (f _) (h0 rfl)) (h0 rfl))
  · unfold told
    exact ite (h0 rfl) (ite (ite (f _) (h0 rfl)) (h0 (i0 (i0 rfl (i0 rfl (i0 (i0 rfl rfl) (i0 rfl
      (i0 (i0 rfl (dc _)) (i0 rfl (dc _))))))) rfl)))
  · unfold halted
    refine ite (ite (h0 rfl) ?_) (h0 rfl)
    simp

/-- **What is cleaned before a frame is sent** is made of whole lines of the cache, holds the frame, and stays in the
share of its buffer. -/
theorem units_whole (v : c.Valid) (lined : ∀ n, c.memory.buffers = .lines n → 256 % n = 0) {k : Nat} {b : Span}
    (h1 : (c.share k).start ≤ b.start) (h2 : b.start + b.length ≤ (c.share k).start + (c.share k).length) :
    let u := units (unitOf c.memory.buffers) b
    c.memory.buffers.Whole u ∧ (u.start ≤ b.start ∧ b.start + b.length ≤ u.start + u.length) ∧
      (c.share k).start ≤ u.start ∧ u.start + u.length ≤ (c.share k).start + (c.share k).length := by
  have sm := Config.Valid.sizes v
  obtain ⟨data, hd, -, -, -, -, lb⟩ := v.shares
  have hc : c.data = data.start := by unfold Config.data; rw [hd]
  -- Units go into the start of a share and into its size, and lines go into units.
  have into : ∀ n U : Nat, 0 < U → U % n = 0 → ∀ a, a / U * U % n = 0 := fun n U _ h a => by rw [Nat.mul_mod, h]; simp
  have key : ∃ U, unitOf c.memory.buffers = U ∧ (U = 64 ∨ U = 128 ∨ U = 256) ∧ c.data % U = 0 ∧ c.buffer % U = 0 ∧
      ∀ n, c.memory.buffers = .lines n → 4 ≤ n ∧ U % n = 0 := by
    have hw := v.memory.whole.2 data (by rw [hd]; simp)
    have d64 := sm.data.1
    have b64 := sm.buffer.1
    cases hs : c.memory.buffers with
    | same => exact ⟨64, rfl, by simp, d64, b64, by simp⟩
    | lines n =>
      rw [hs] at hw
      obtain ⟨n4, ds, -⟩ := hw
      have bn := lb n hs
      have ln := lined n hs
      rw [← hc] at ds
      by_cases e : n = 128
      · subst e; exact ⟨128, rfl, by simp, ds, bn, by simp⟩
      by_cases e' : n = 256
      · subst e'; exact ⟨256, rfl, by simp, ds, bn, by simp⟩
      refine ⟨64, by unfold unitOf; simp [e, e'], by simp, d64, b64, ?_⟩
      intro n' hn'
      cases hn'
      refine ⟨n4, ?_⟩
      have le : n ≤ 256 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero ln)
      have : ∀ i : Fin 257, 256 % i.val = 0 → i.val ≠ 128 → i.val ≠ 256 → 64 % i.val = 0 := by
        set_option maxRecDepth 4000 in decide
      exact this ⟨n, by omega⟩ ln e e'
  obtain ⟨U, hU, some, dU, bU, whole⟩ := key
  have sU : (c.data + c.buffer * k) % U = 0 := by rw [Nat.add_mod, Nat.mul_mod, dU, bU]; simp
  rw [hU]
  simp only [Config.share] at h1 h2 ⊢
  refine ⟨?_, ?_⟩
  · cases hs : c.memory.buffers with
    | same => trivial
    | lines n =>
      obtain ⟨n4, un⟩ := whole n hs
      exact ⟨n4, into n U (by omega) un _, into n U (by omega) un _⟩
  · unfold units
    dsimp only
    generalize c.data + c.buffer * k = a at *
    generalize c.buffer = z at *
    rcases some with e | e | e <;> subst e <;> omega

/-- **And those of `Port.Promise`.** -/
theorem port_keeps : port.Promise where
  sizes c h job k v p := by
    intro ha
    simp only [port, step, submit] at ha
    split at ha
    · simp at ha
    split at ha
    · split at ha
      · next h => exact h.2.2.2.1
      · simp at ha
    · split at ha
      · next h => exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩
      · simp at ha
  lengths c h i k job t0 t1 moved v p ha hf := by
    obtain ⟨loans, inv⟩ := always (c := c) v p
    obtain ⟨g, n, -, book⟩ := inv
    have sm := g.small
    have hc := (Config.Valid.sizes v).counts
    -- The loan of an open request is what was accepted with its ticket.
    have job_is : ∀ key y, loans key = some y → y.ticket = k → y.request = job := by
      intro key y hy e
      have fs := Book.facts book
      have := (fs.loan _ _ hy).1
      rw [e] at this
      exact (Book.same fs.once this ha).2.2
    cases i with
    | submit q =>
      have := (tidy_submit (c := c) (s := h.state) q).2
      simp only [port, step, submit] at hf
      split at hf
      · simp at hf
      split at hf <;> split at hf <;> simp at hf
    | register r x => exact absurd hf (quiet_heard r x k moved)
    | time now =>
      exfalso
      simp only [port, step, tick] at hf
      split at hf
      · exact no_length hf
      split at hf
      · split at hf
        · exact no_length hf
        · cases hf
      · cases hf
    | words a ws first =>
      have nr : ∀ s, (nextReceive c s).2.2 = [] := fun s => by unfold nextReceive; split <;> rfl
      simp only [port, step, loaded] at hf
      split at hf
      · next x y =>
        split at hf
        · cases hf
        split at hf
        · next hs =>
          split at hf
          · rw [nr] at hf; cases hf
          split at hf
          · exact absurd hf no_length
          · simp only [Answer.after, closed, List.mem_cons, News.finished.injEq, reduceCtorEq, List.not_mem_nil, or_false,
              Option.some.injEq] at hf
            obtain ⟨y, hy, -, l⟩ := g.open_ (256 + h.state.send) (.inr ⟨by omega, by unfold Waits; omega⟩)
            have j := job_is _ y hy (l.ticket.symm.trans hf.1.symm)
            have as := l.asked
            unfold Asked at as
            rw [ite_eq_right (by omega)] at as
            obtain ⟨b, w, e, -, -, len, -⟩ := as
            rw [e] at j; subst j
            exact hf.2.trans len
        split at hf
        · next hs =>
          split at hf
          · cases hf
          · simp only [Answer.after, closed, List.mem_cons, News.finished.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hf
            obtain ⟨y', hy, -, l⟩ := g.open_ h.state.receive (.inl ⟨by omega, by unfold Waits; omega⟩)
            have j := job_is _ y' hy (l.ticket.symm.trans hf.1.symm)
            have as := l.asked
            unfold Asked at as
            rw [ite_eq_left (by omega)] at as
            rw [as.1] at j; subst j
            exact ⟨a, [x, y], by rw [hs.1], hf.2.symm⟩
        · cases hf
      · cases hf
  accepts := Ethernet.accept_keeps
  wakes_in_time c h k q t n most v p ha hl ho := by
    obtain ⟨_, inv⟩ := always (c := c) v p
    have ho : k ∉ Tickets.all Tickets.ended h.said := finished_all h ▸ ho
    obtain ⟨w1, w2, w3⟩ := inv.waits (q := q) ha ho hl
    show wake h.state ≤ _
    unfold wake
    rw [ite_eq_left ⟨w1, w2⟩]
    exact Nat.le_trans (Nat.min_le_right _ _) w3

end OdoDrive.Gem
