-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Theorems
import OdoDrive.Xhci.Driver.Theorems.Idle
import OdoDrive.Xhci.Driver.Theorems.Lists

/-!
# The xHCI driver keeps its promises

`always` says that the invariant holds after everything that can happen. The promises follow from it.
`transferAddresses_in_driverRegion` is the main theorem.
-/

namespace OdoDrive.Xhci

variable {c : Config} {s : State} {t : Trace} {time n : Nat} {loans : Loans Work}

/-! ## The invariant holds always -/

/-- The driver begins in order. -/
theorem begins_good {registers : Nat → Nat} (h : c.Agrees registers) :
    Inv c (start c) (capabilities.map fun r => .read r (registers r)) 0 [] fun _ => none := by
  obtain ⟨-, hp, h2, h3, -, k, h4, h5, h6⟩ := h
  refine ⟨?_, (fun h => by rcases h with h | h <;> cases h), 0, Nat.zero_le _, .empty⟩
  exact { now := rfl, kept := ⟨trivial, trivial, trivial, trivial, trivial⟩
          told := ⟨⟨_, .tail _ (.head _), h2⟩, ⟨_, .tail _ (.tail _ (.head _)), h3⟩, k, h4,
            by rw [← h5]; exact .tail _ (.tail _ (.tail _ (.head _))), h6⟩
          ports := fun p h => by have := (hp p h).2; unfold bits at this; omega
          cycles := ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩, idle := fun _ => rfl
          still := fun _ v h => h rfl
          zero := fun _ h => absurd h (by simp only [start]; decide)
          shut := ⟨nofun, fun _ _ _ => ⟨nofun, nofun, nofun⟩⟩, partly := nofun
          filled := fun h => by rcases h with h | h <;> cases h
          small := rfl, nowhere := rfl, lanes := fun k _ => (has_none (l := .fresh) (by decide) (by decide)).mpr rfl
          control := ⟨nofun, fun _ h => by cases h⟩, settling := ⟨nofun, fun _ h => by cases h⟩
          command := ⟨(by rintro (h | h) <;> cases h), nofun, nofun⟩ }

/-- One more call. -/
theorem Inv.next (z : c.Sizes) {h : History driver} {loans : Loans Work} (inv : Inv c h.state h.trace h.time h.said loans)
    (i : Input Work) : ∃ loans', Inv c (h.next c i).state (h.next c i).trace (h.next c i).time (h.next c i).said loans' := by
  obtain ⟨g, tu, n, hn, book⟩ := inv
  obtain ⟨s, t, time, said⟩ := h
  simp only at g tu hn book
  -- What is left to show about each kind of input.
  have go : ∀ (a : Answer) (t' : Trace) (time' : Nat), Fully c t' time' n loans a → s.serial ≤ a.1.serial →
      ∃ loans', Inv c a.1 (added a.2.1 ++ t') time' ((a.2.2.map fun x => ⟨t', time', x⟩).reverse ++ said) loans' := by
    rintro a t' time' ⟨⟨n', loans', h1, h2, h3⟩, h4⟩ h5
    exact ⟨loans', h3, h4, n', h2 (by omega), h1.book book⟩
  have g0 : Good c { s with port := 0 } t time loans := g.waits _ _ _ _ _ _ _ _ _ _
  cases i with
  | submit q => exact go (submit c { s with port := 0 } q) t time (g0.submits z tu hn q) (serial_submit (s := { s with port := 0 }) q)
  | register r v => exact go (heard c { s with port := 0 } r v) _ time (g0.hears z tu r v) (Nat.le_of_eq (serial_heard (s := { s with port := 0 }) r v).symm)
  | words a ws f => exact go (loaded c { s with port := 0 } a ws f) _ time (g0.loadeds z tu a f ws) (Nat.le_of_eq (serial_loaded (s := { s with port := 0 }) a f ws).symm)
  | time now => exact go (tick c { s with port := 0 } now) t (max now time) (g0.ticks tu now) (Nat.le_of_eq (serial_tick (s := { s with port := 0 }) now).symm)

/-- **The invariant holds, whatever happens.** -/
theorem always {h : History driver} (v : c.Valid) (happens : driver.Happens c h) :
    ∃ loans, Inv c h.state h.trace h.time h.said loans := by
  induction happens with
  | start registers agrees => exact ⟨_, begins_good agrees⟩
  | next i _ ih => obtain ⟨_, inv⟩ := ih; exact inv.next v.sizes i

/-- The ports have numbers of one byte, and there is no port 0. -/
theorem ports_numbered {h : History driver} (happens : driver.Happens c h) : ∀ p ∈ c.ports, 1 ≤ p ∧ p ≤ 255 := by
  induction happens with
  | start registers agrees =>
    obtain ⟨-, hp, -⟩ := agrees
    exact fun p h => ⟨(hp p h).1, by have := (hp p h).2; unfold bits at this; omega⟩
  | next i _ ih => exact ih

/-- **Nothing is written under the controller's eyes,** at any time. -/
theorem always_kempt {h : History driver} (v : c.Valid) (happens : driver.Happens c h) : Kempt c h.state h.trace := by
  induction happens with
  | start registers _ => exact begins_kempt c registers
  | @next h i before ih =>
    obtain ⟨_, inv⟩ := always v before
    obtain ⟨_, after⟩ := always v (before.next i)
    have ports := ports_numbered before
    have k : Kempt c { h.state with port := 0 } h.trace := ih.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have g : Good c { h.state with port := 0 } h.trace h.time _ := inv.good.waits _ _ _ _ _ _ _ _ _ _
    have kn := after.good.kept
    cases i with
    | submit q => exact k.submits v.sizes g ports q kn
    | register r x => exact k.hears v.sizes g ports r x ⟨trivial, inv.good.kept⟩ kn
    | words a ws f => exact k.loadeds v.sizes g inv.turned a f ws ⟨trivial, inv.good.kept⟩ kn
    | time now => exact k.ticks v.sizes g now kn

/-- **No endpoint works whose slot is given back,** at any time. -/
theorem always_rested {h : History driver} (v : c.Valid) (happens : driver.Happens c h) : Rested c h.state h.trace := by
  induction happens with
  | start registers _ => exact begins_rested c registers
  | @next h i before ih =>
    obtain ⟨_, inv⟩ := always v before
    have k := always_kempt v before
    refine ih.next v.sizes inv (fun e he => ?_) (ports_numbered before) i
    have k0 : Kempt c { h.state with port := 0 } h.trace := k.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine k0.told v.sizes ?_ he
    rcases he with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact ⟨trivial, inv.good.kept⟩

/-- **The main theorem for the xHCI driver.** At every moment, whatever the controller, its ports and its devices say, all
memory that the controller may touch is memory that the driver was given for it. -/
theorem transferAddresses_in_driverRegion {h : History driver} (v : c.Valid) (happens : driver.Happens c h) :
    ∀ t, t <:+ h.trace → (hardware c.chip).Confined c.memory.grant t := by
  obtain ⟨_, inv⟩ := always v happens
  exact (rules v).confined inv.good.kept

/-! ## What is stored -/

/-- Where a store was allowed. -/
theorem stored {a last : Nat} {words : List Nat} {t : Trace} (k : t.Kept (Allows c)) (h : .store a words last ∈ t) :
    last = 3 ∧ words.length = 4 ∧ ∃ i, i < c.cells ∧ a = c.base + 16 * i := by
  obtain ⟨later, before, rfl⟩ := List.append_of_mem h
  obtain ⟨h1, i, _, _, _, _, h2, h3, rfl, -⟩ := (k.suffix (List.suffix_append later _)).1
  exact ⟨h1, rfl, i, h2, h3⟩

theorem prepared (v : c.Valid) {t : Trace} (k : t.Kept (Allows c)) {p : Place} (f : (hardware c.chip).Follows t p) : Prepared c t p :=
  (rules v).follows f k

theorem stores_whole (v : c.Valid) {t : Trace} (k : t.Kept (Allows c)) {a last word : Nat} {words : List Nat} {p : Place} {s : Span}
    (h : .store a words last ∈ t) (f : (hardware c.chip).Follows t p) (o : (hardware c.chip).Owner t p s word)
    (ap : ¬ Span.Apart ⟨a, 4 * words.length⟩ s) : a = s.start ∧ last = word ∧ last < words.length := by
  obtain ⟨rfl, h2, i, -, rfl⟩ := stored k h
  have at_ := (prepared v k f).1
  rw [h2] at ap ⊢
  unfold Span.Apart at ap
  cases p <;> simp only [hardware, walk] at o
  case command b _ =>
    obtain ⟨rfl, rfl⟩ := o
    obtain ⟨j, _, rfl⟩ := at_
    refine ⟨?_, rfl, by decide⟩
    simp only at ap ⊢
    omega
  case transfer slot b _ =>
    obtain ⟨rfl, rfl⟩ := o
    obtain ⟨_, lane, j, _, _, rfl⟩ := at_
    refine ⟨?_, rfl, by decide⟩
    unfold Config.ring at ap ⊢
    simp only at ap ⊢
    omega
  all_goals exact o.elim

/-- Lines that divide 256 bytes never lie across the edge of a range of such steps. -/
theorem lines_clean {n a : Nat} {s : Span} (h0 : 256 % n = 0) (h1 : 1 ≤ n) (ha : a % 16 = 0) (hs : s.start % 256 = 0 ∧ s.length % 256 = 0) :
    let lines : Span := ⟨a / n * n, (a + 4 * 4 + n - 1) / n * n - a / n * n⟩
    lines.Apart s ∨ lines.Within s := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
  -- The block of 256 bytes around the descriptor.
  have lo : a / 256 * 256 ≤ a / n * n := by
    have : a / 256 * 256 = a / 256 * k * n := by rw [hk, Nat.mul_comm n k, Nat.mul_assoc]
    rw [this]
    refine Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by omega)).mpr ?_)
    rw [← this]; omega
  have hi : (a + 4 * 4 + n - 1) / n * n ≤ a / 256 * 256 + 256 := by
    have e : a / 256 * 256 + 256 = (a / 256 * k + k) * n := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm k n, ← hk]
    rw [e]
    refine Nat.mul_le_mul_right _ (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_))
    rw [Nat.add_mul (_ + _) 1 n, ← e]; omega
  simp only
  unfold Span.Apart Span.Within
  simp only
  generalize a / n * n = x at *
  generalize (a + 4 * 4 + n - 1) / n * n = y at *
  omega

theorem lines_apart (v : c.Valid) {t : Trace} (k : t.Kept (Allows c)) {n : Nat} (hl : c.memory.rings = .lines n)
    {a last : Nat} {words : List Nat} {p : Place} {s : Span} (h : .store a words last ∈ t) (f : (hardware c.chip).Follows t p)
    (hw : (hardware c.chip).Writes p) (ht : (hardware c.chip).Touches t p s) :
    let lines : Span := ⟨a / n * n, (a + 4 * words.length + n - 1) / n * n - a / n * n⟩
    lines.Apart s ∨ lines.Within s := by
  obtain ⟨rfl, h2, i, -, rfl⟩ := stored k h
  obtain ⟨at_, told, -, -⟩ := prepared v k f
  have z := v.sizes
  have ha := z.aligned.2.2
  have h4 : 4 ≤ n := by have := v.memory.whole.1; rw [hl] at this; exact this.1
  rw [h2]
  refine lines_clean (v.lines.1 n hl) (by omega) (by omega) ?_
  replace ht : (walk c.chip).Touches t p s := ht.elim id fun ⟨_, m, far⟩ => absurd far (never_past v (prepared v k f) m)
  cases p <;> simp only [hardware, walk] at hw ht at_
  case page b =>
    obtain ⟨size, h1, rfl⟩ := ht
    obtain ⟨m, _, rfl⟩ := at_
    rw [told.paged h1]
    have h1 := z.aligned.1
    have h2 := z.aligned.2.1
    have : c.page * m % 4096 = 0 := by rw [Nat.mul_mod, h2]; simp
    simp only; omega
  case device b =>
    obtain ⟨size, h1, rfl⟩ := ht
    obtain ⟨m, _, _, rfl⟩ := at_
    rw [told.size h1]
    simp only [Config.device]
    rcases z.context with h | h <;> rw [h] <;> omega
  case context slot b =>
    obtain ⟨size, h1, rfl⟩ := ht
    obtain ⟨_, _, rfl⟩ := at_
    rw [told.size h1]
    simp only [Config.device]
    rcases z.context with h | h <;> rw [h] <;> omega
  case events b m =>
    obtain ⟨rfl, rfl⟩ := at_
    subst ht
    exact ⟨by simp only; omega, (show 16 * 32 % 256 = 0 by decide)⟩
  all_goals exact hw.elim

/-! ## Work with a limit -/

/-- **Open work that has a limit is the work that the driver waits for.** -/
theorem Inv.waits {said : List (Said Work)} (inv : Inv c s t time said loans) {t0 : Trace} {t1 k most : Nat} {q : Work}
    (ha : ⟨t0, t1, .accepted k q⟩ ∈ said) (ho : k ∉ Tickets.all Tickets.ended said) (hl : driver.limit c q = some most) :
    s.work ≠ 0 ∧ s.work ≠ 3 ∧ s.due ≤ t1 + most := by
  obtain ⟨g, -, n, -, book⟩ := inv
  obtain ⟨key, l, h1, rfl⟩ := (Book.facts book).is_open ha ho
  by_cases h0 : key = 0
  · subst h0
    have := g.small
    split at this
    · next hw =>
      obtain ⟨x, h2, h3⟩ := this
      rw [h1] at h2; cases h2
      have e : most = c.limit := by
        have hb := h3.buffers
        cases q with
        | transfer a b d e => cases d <;> cases hl; rfl
        | _ => cases hl; rfl
      rw [e]; exact ⟨by omega, by omega, h3.ends⟩
    · rw [h1] at this; cases this
  · have hl' := g.lanes key (by omega)
    have lent : (s.lanes key).mode = 2 ∧ Lent c t (key / 4) (key % 4) (s.lanes key) ⟨k, q, t0, t1, false⟩ := by
      by_cases m2 : (s.lanes key).mode = 2
      · obtain ⟨y, e, _, h⟩ := (has_busy m2).mp hl'; rw [h1] at e; cases e; exact ⟨m2, h⟩
      · by_cases m5 : (s.lanes key).mode = 5
        · obtain ⟨y, e, ov, h⟩ := (has_dead m5).mp hl'; rw [h1] at e; cases e; cases ov
        · rw [(has_none m2 m5).mp hl'] at h1; cases h1
    obtain ⟨setup, data, e, r2, -⟩ := lent.2.request
    simp only at e
    subst e
    have lane : key % 4 = 0 := Decidable.byContradiction fun ne => by rw [r2.mpr ne] at hl; cases hl
    have e : most = c.limit := by
      cases setup with
      | none => cases hl
      | some => cases hl; rfl
    have key4 : key = 4 * (key / 4) := by omega
    have w := g.control.2 (key / 4) (by rw [← key4]; exact lent.1)
    have := (g.control.1 w.1).2.2 _ (by rw [w.2, ← key4]; exact h1)
    rw [e]; exact ⟨by omega, by omega, this⟩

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
    stores_inside := fun c h v p _ _ _ hs => (rules v).stores_inside (kept v p) hs
    handed_last := fun c h v p a words last hs q s word f o ap => stores_whole v (kept v p) hs f o ap
    stores_free := fun c h v p a words last q hs => Hardware.stores_free (always_kempt v p).careful hs
    writes_known := fun c h v p r x hs => Hardware.writes_known (always_kempt v p).careful hs
    lines_apart := fun c h n v p hl a words last hs q s f hw ht => lines_apart v (kept v p) hl hs f hw ht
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
      have w := inv.waits (q := q) (List.mem_append_right _ ha) ho hl
      have e := tick_ends (c := c) (s := { h.state with port := 0 }) now
      have e1 : (h.next c (.time now)).state.now = max now h.state.now := e.1
      have e2 : (h.next c (.time now)).state.work = 0 ∨ (h.next c (.time now)).state.work = 3 ∨
        (h.next c (.time now)).state.now < (h.next c (.time now)).state.due := e.2
      omega }

/-- **And that of `Host.Promise`.** -/
theorem host_keeps : host.Promise where
  wakes_in_time c h k q t n most v p ha hl ho := by
    obtain ⟨_, inv⟩ := always (c := c) v p
    have ho : k ∉ Tickets.all Tickets.ended h.said := finished_all h ▸ ho
    obtain ⟨w1, -, w3⟩ := inv.waits (q := q) ha ho hl
    show wake h.state ≤ _
    unfold wake
    rw [ite_eq_right w1]
    exact Nat.le_trans (Nat.min_le_right _ _) w3
  disables_idle c h v p t ht slot endpoint hs d := by
    obtain ⟨_, inv⟩ := always (c := c) v p
    exact Sounds.now (Trace.Kept.suffix (always_rested v p).sounds ht) slot endpoint hs (disables_closes v (inv.good.kept.suffix ht) d)

end OdoDrive.Xhci
