-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Theorems.Lists
import OdoDrive.Smmu.Driver.Theorems.Requests

/-!
# The driver of an SMMU keeps its promises

`always` says that the invariant holds after everything that can happen. The promises follow from it. `transferAddresses_in_driverRegion` is the main
theorem, and `own` in `guard_keeps` is what the driver is for: each device reaches its own memory and nothing else.
-/

namespace OdoDrive.Smmu

variable {c : Config} {s : State} {t : Trace} {time : Nat} {loans : Loans Job}

/-! ## The invariant holds always -/

/-- The driver begins in order. -/
theorem begins_good (z : c.Sizes) (registers : Nat → Nat) :
    Inv c (start c) (capabilities.map fun r => .read r (registers r)) 0 [] fun _ => none := by
  have none : ∀ key, ¬ (start c).Taken key := fun key h => absurd h (Nat.lt_irrefl 0)
  have b0 : Base c (start c) [] := {
    kept := trivial, careful := trivial
    where_ := fun p f => by
      generalize ht : ([] : Trace) = t at f
      induction f with
      | begins w => subst ht; exact (walks_off id fixed_first quiet_first w).elim
      | moves _ m => exact m.elim
      | stays => cases ht
    stage := {
      phases := Nat.zero_le _, patient := id, settled := fun _ => trivial, off := fun _ => fixed_first
      away := fun _ p f => by
        generalize ht : ([] : Trace) = t at f
        induction f with
        | begins w => subst ht; exact (walks_off id fixed_first quiet_first w).elim
        | moves _ m => exact m.elim
        | stays => cases ht
      fill := fun _ => ⟨Nat.zero_le _, fun i h => absurd h (Nat.not_lt_zero _), fun h => absurd h.symm (Nat.succ_ne_zero _)⟩
      aimed := fun h => absurd rfl h, sure := quiet_first.sure, quiet := fun _ => quiet_first
      again := by rintro (h | h) <;> cases h
      ending := fun h => absurd h.1 (show ¬ 9 ≤ 0 by decide), left := nofun
      queue := by rintro (h | h) <;> cases h
      none := fun _ key h => none key h.2
      idle := by rintro (h | h | h | h | h) <;> cases h
      ordered := by rintro (h | h | h | h | h) <;> cases h
      live := fun h => absurd h.1 (show ¬ 3 ≤ 0 by decide)
      draw := nofun, settle := nofun, open_ := nofun, cut := nofun }
    slots := ⟨fun key o => absurd o.2 (none key), fun i _ o => absurd o.2 (none i)⟩ }
  have reads : ∀ l : List Nat, Base c (start c) (l.map fun r => .read r (registers r)) := fun l => by
    induction l with
    | nil => exact b0
    | cons r l ih => exact ih.told z trivial
  exact ⟨⟨rfl, reads _, .inl rfl, ⟨Nat.le_refl _, Nat.zero_le _⟩, fun _ => Nat.le_refl _, fun h => absurd h (none _), nofun, fun key h => absurd h.2 (none key),
    fun _ _ => rfl⟩, 0, Nat.zero_le _, .empty⟩

/-- One more call. -/
theorem Inv.next (z : c.Sizes) {h : History driver} {loans : Loans Job} (inv : Inv c h.state h.trace h.time h.said loans)
    (i : Input Job) : ∃ loans', Inv c (h.next c i).state (h.next c i).trace (h.next c i).time (h.next c i).said loans' := by
  obtain ⟨g, n, hn, book⟩ := inv
  obtain ⟨s, t, time, said⟩ := h
  simp only at g hn book
  have go : ∀ (a : Answer) (t' : Trace) (time' : Nat), Goes c s t' time' loans a →
      ∃ loans', Inv c a.1 (added a.2.1 ++ t') time' ((a.2.2.map fun x => ⟨t', time', x⟩).reverse ++ said) loans' := by
    intro a t' time' go
    obtain ⟨n', loans', h1, h2, h3⟩ := go n hn
    exact ⟨loans', h3, n', h2, h1.book book⟩
  cases i with
  | submit q => exact go (submit c s q) t time (g.submits z q)
  | register r v => exact go (heard c s r v) _ time (g.hears z r v)
  | words a ws f => exact go (quiet s) _ time (g.told z (e := .load a ws f) trivial).quiets
  | time now => exact go (tick c s now) t (max now time) (g.ticks z now)

/-- **The invariant holds, whatever happens.** -/
theorem always {h : History driver} (v : c.Valid) (happens : driver.Happens c h) :
    ∃ loans, Inv c h.state h.trace h.time h.said loans := by
  induction happens with
  | start registers _ => exact ⟨_, begins_good v.sizes registers⟩
  | next i _ ih => obtain ⟨_, inv⟩ := ih; exact inv.next v.sizes i

/-- **The main theorem for the driver of an SMMU.** At every moment, all memory that the SMMU may touch, or a device behind it, is memory that the
driver was given for that. -/
theorem transferAddresses_in_driverRegion {h : History driver} (v : c.Valid) (happens : driver.Happens c h) :
    ∀ t, t <:+ h.trace → (hardware c.chip).Confined c.memory.grant t := by
  obtain ⟨_, inv⟩ := always v happens
  exact (rules v.sizes).confined inv.good.base.kept

/-! ## What is stored -/

/-- The lines of the cache for some whole units that lie in a range of whole lines lie in it too. -/
theorem lines_within {n a b lo len : Nat} (hn : 0 < n) (h1 : lo ≤ a) (h2 : b ≤ lo + len) (h3 : lo % n = 0) (h4 : len % n = 0) :
    lo ≤ a / n * n ∧ (b + n - 1) / n * n ≤ lo + len := by
  obtain ⟨x, rfl⟩ := Nat.dvd_of_mod_eq_zero h3
  obtain ⟨y, rfl⟩ := Nat.dvd_of_mod_eq_zero h4
  constructor
  · rw [Nat.mul_comm (a / n)]
    exact Nat.mul_le_mul_left n ((Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.mul_comm]; exact h1))
  · rw [← Nat.mul_add, Nat.mul_comm n]
    refine Nat.mul_le_mul_right n (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn).mpr ?_))
    rw [Nat.succ_mul, Nat.mul_comm, Nat.mul_add]
    omega

theorem stored {a last : Nat} {words : List Nat} (k : t.Kept (Allows c)) (h : .store a words last ∈ t) : Stores c a words last := by
  obtain ⟨later, before, rfl⟩ := List.append_of_mem h
  exact (k.suffix (List.suffix_append later _)).1.2 _ _ _ rfl

theorem lines_apart (v : c.Valid) (k : t.Kept (Allows c)) {n : Nat} (hl : c.memory.rings = .lines n) {a last : Nat} {words : List Nat} {p : Place} {s : Span}
    (h : .store a words last ∈ t) (f : (hardware c.chip).Follows t p) (w : (hardware c.chip).Writes p) (ht : (hardware c.chip).Touches t p s) :
    let lines : Span := ⟨a / n * n, (a + 4 * words.length + n - 1) / n * n - a / n * n⟩
    lines.Apart s ∨ lines.Within s := by
  have z := v.sizes
  have wh := v.memory.whole.1
  rw [hl] at wh
  obtain ⟨w4, w1, w2⟩ := wh
  have r := z.room
  have d := z.data.2.2
  obtain ⟨-, -, s3, s4, s5⟩ := stored k h
  have pr : Fine c p := (rules z).follows f k
  obtain ⟨rfl, -⟩ := pr.touches z ht
  have le := lines_within (n := n) (a := a) (b := a + 4 * words.length) (by omega) s4 (show _ ≤ c.table + c.memory.grant.rings.length by omega) w1 w2
  cases p with
  | page stream first base size =>
    have pr : c.data.start ≤ base ∧ base + size ≤ c.data.start + c.data.length := pr
    refine .inl ?_
    have e : c.memory.grant.rings.start = c.table := rfl
    unfold Span.Apart at *
    simp only [Named]
    generalize a / n * n = x at *
    generalize (a + 4 * words.length + n - 1) / n * n = y at *
    omega
  | _ => exact w.elim

/-! ## What is open -/

/-- A device that has a place has a loan. -/
theorem Inv.lent {said : List (Said Job)} (inv : Inv c s t time said loans) {key : Nat} (o : Owned c s key) :
    ∃ k t0 n, ⟨t0, n, .accepted k (.lend (s.slots key).stream ⟨(s.slots key).start, (s.slots key).length⟩ ⟨(s.slots key).data, (s.slots key).size⟩)⟩ ∈ said ∧
      k ∉ Tickets.all Tickets.gave said := by
  obtain ⟨g, n, -, book⟩ := inv
  obtain ⟨y, y1, y2, y3, y4, y5⟩ := g.open_ key o.opens_
  have l := (Book.facts book).loan key y y1
  rw [ite_eq_left o.1] at y5
  rw [y5] at l
  exact ⟨y.ticket, y.trace, y.time, l.1, l.2.2⟩

/-- **While a device is to be cut off, that is what the driver does,** and it looks in time. -/
theorem Inv.waits {said : List (Said Job)} (inv : Inv c s t time said loans) {t0 : Trace} {t1 k stream : Nat}
    (ha : ⟨t0, t1, .accepted k (.cut stream)⟩ ∈ said) (ho : k ∉ Tickets.all Tickets.ended said) :
    (s.phase = cutting ∧ s.due ≤ t1 + c.limit) ∧ k + 1 = (s.slots c.devices).mark ∧ stream = (s.slots s.key).stream := by
  obtain ⟨g, n, -, book⟩ := inv
  obtain ⟨key, l, h1, rfl⟩ := (Book.facts book).is_open ha ho
  have hk : Open c s key := Classical.byContradiction fun x => by rw [g.shut key x] at h1; cases h1
  obtain ⟨y, e, over, y3, y4, y5⟩ := g.open_ key hk
  rw [h1] at e; cases e
  have nh : ¬ halting ≤ s.phase := by simpa using over.symm
  split at y5
  · cases y5
  · next hn =>
    have := hk.1
    obtain rfl : key = c.devices := by omega
    rcases g.last hk.2 with l | l
    · refine ⟨⟨l.1, y5.2 l.1⟩, y3.symm, ?_⟩
      have := y5.1
      cases this
      exact l.2
    · exact absurd l.1 nh

theorem Inv.at_page {said : List (Said Job)} (inv : Inv c s t time said loans) {stream from_ to : Nat} (r : Reaches c.chip t stream from_ to) :
    to = from_ ∧ ∃ key, Linked c s key ∧ (s.slots key).stream = stream ∧
      ((s.slots key).start ≤ to ∧ to < (s.slots key).start + (s.slots key).length ∨ (s.slots key).data ≤ to ∧ to < (s.slots key).data + (s.slots key).size) := by
  obtain ⟨first, base, size, i, f, hi, rfl, rfl⟩ := r
  obtain ⟨key, l, e, rfl, cv⟩ := inv.good.base.where_ _ f
  unfold Slot.Covers at cv
  exact ⟨rfl, key, l, e, by omega⟩

/-! ## Every promise -/

theorem finished_all (h : History driver) : h.finished = Tickets.all Tickets.ended h.said := by
  unfold History.finished Tickets.all Tickets.ended; congr; funext x; cases x with | mk _ _ n => cases n <;> rfl

theorem returned_all (h : History driver) : h.returned = Tickets.all Tickets.gave h.said := by
  unfold History.returned Tickets.all Tickets.gave; congr; funext x; cases x with | mk _ _ n => cases n <;> rfl

/-- **Every promise of `Driver.Promise` is kept.** -/
theorem driver_keeps : driver.Promise := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := Book.promises driver fun c h v p => by
    obtain ⟨loans, inv⟩ := always (c := c) v p
    obtain ⟨n, -, b⟩ := inv.book
    exact ⟨n, loans, b⟩
  have kept : ∀ {c h}, driver.Valid c → driver.Happens c h → h.trace.Kept (Allows c) := fun {c h} v p => by
    obtain ⟨_, inv⟩ := always (c := c) v p; exact inv.good.base.kept
  have careful : ∀ {c h}, driver.Valid c → driver.Happens c h → h.trace.Kept (hardware c.chip).Careful := fun {c h} v p => by
    obtain ⟨_, inv⟩ := always (c := c) v p; exact inv.good.base.careful
  exact {
    confined := fun _ _ v p => transferAddresses_in_driverRegion v p
    stores_inside := fun c h v p _ _ _ hs => (rules (Config.Valid.sizes v)).stores_inside (kept v p) hs
    handed_last := fun c h v p a words last hs q u word f o ap => by
      have z := Config.Valid.sizes v
      have pr : Fine c q := (rules z).follows f (kept v p)
      obtain ⟨s1, rfl, s3, -⟩ := stored (kept v p) hs
      cases q with
      | streams base count =>
        obtain ⟨rfl, i, hi, rfl⟩ := o
        obtain ⟨rfl, rfl⟩ := pr
        have b := z.base
        refine ⟨?_, rfl, by omega⟩
        unfold Span.Apart at ap
        simp only at ap ⊢
        omega
      | _ => exact o.elim
    stores_free := fun c h v p a words last q hs => Hardware.stores_free (careful v p) hs
    writes_known := fun c h v p r x hs => Hardware.writes_known (careful v p) hs
    lines_apart := fun c h n v p hl a words last hs q s f w ht => lines_apart v (kept v p) hl hs f w ht
    asks_last := fun c h i v p => by
      cases i with
      | submit q => exact (tidy_submit q).1
      | register r x => exact (tidy_heard r x).1
      | words a ws f => exact nofun
      | time now => exact (tidy_tick now).1
    answers := fun c h i v p => by
      cases i with
      | submit q => exact (tidy_submit q).2
      | register r x => exact (tidy_heard r x).2
      | words a ws f => rfl
      | time now => exact (tidy_tick now).2
    accepts_inside := b1, tickets_differ := b2, finishes_once := b3, returns_once := b4, returned_when_done := b5
    success_is_real := b6
    ends := fun c h k q t n most now v p ha hl hn => by
      cases q with
      | lend => cases hl
      | cut stream =>
        cases hl
        rw [finished_all]
        refine Decidable.byContradiction fun ho => ?_
        obtain ⟨_, inv⟩ := always (c := c) v (p.next (.time now))
        obtain ⟨⟨w1, w2⟩, -⟩ := inv.waits (stream := stream) (List.mem_append_right _ ha) ho
        have e2 : (h.next c (.time now)).state.now < (h.next c (.time now)).state.due := early_tick (c := c) (s := h.state) now w1
        have e1 : (h.next c (.time now)).state.now = max now h.time := inv.good.now
        omega }

/-- **And those of `Guard.Promise`:** each device reaches all of its own memory, and nothing else. -/
theorem guard_keeps : guard.Promise where
  own c h stream from_ to v p r := by
    obtain ⟨_, inv⟩ := always (c := c) v p
    obtain ⟨e, key, l, rfl, hx⟩ := inv.at_page r
    obtain ⟨k, t0, n, h1, h2⟩ := inv.lent l.1
    exact ⟨e, k, _, _, t0, n, h1, by rw [returned_all]; exact h2, hx⟩
  whole c h stream v p ho := by
    obtain ⟨_, inv⟩ := always (c := c) v p
    have ho : decide (_ ∧ _ ∧ _) = true := ho
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true ho
    have fi : h.state.Taken (h.state.find stream c.devices c.devices) ∧ (h.state.slots (h.state.find stream c.devices c.devices)).stream = stream := by
      rcases find_is h.state stream c.devices c.devices with e | e
      · omega
      · exact e.2
    generalize h.state.find stream c.devices c.devices = key at *
    obtain ⟨tk, rfl⟩ := fi
    have l : Linked c h.state key := ⟨⟨h2, tk⟩, by rw [h3]; decide⟩
    obtain ⟨k, t0, n, g1, g2⟩ := inv.lent l.1
    refine ⟨k, _, _, t0, n, g1, by rw [returned_all]; exact g2, fun a ha => ?_⟩
    have st := inv.good.base.stage
    have nn : ¬ (h.state.phase = filling ∨ h.state.phase = starting ∨ h.state.phase = clearing ∨ h.state.phase = enabling ∨ h.state.phase = resting) := fun x => st.none x key l.1
    have ph := st.phases
    have live : Live h.state := by unfold Live; simp only [filling, starting, clearing, enabling, halting] at *; omega
    obtain ⟨l1, l2, l3⟩ := st.live live
    have ai := st.aimed fun e => nn (.inl e)
    have px := inv.good.base.slots.placed key l.1
    exact reaches_all v.sizes ai.1 l1 l2 l px.toFits px.stream (word_held (l3 key l h3).word) ha
  cut_off c h i stream k moved t n v p ha hf from_ to r := by
    obtain ⟨_, inv⟩ := always (c := c) v p
    obtain ⟨_, inv'⟩ := always (c := c) v (p.next i)
    obtain ⟨-, key, l, e, -⟩ := inv'.at_page r
    -- Before, the request was open, and it was this one.
    have ho : k ∉ Tickets.all Tickets.ended h.said := fun x => by
      obtain ⟨_, -, b⟩ := inv'.book
      have nd := (Book.facts b).ended.1
      have s1 : (h.next c i).said = (((guard.step c h.state i).2.2.map fun x => (⟨i.events ++ h.trace, _, x⟩ : Said Job))).reverse ++ h.said := rfl
      rw [s1] at nd
      unfold Tickets.all at nd x
      rw [List.filterMap_append, List.nodup_append] at nd
      refine nd.2.2 k ?_ k x rfl
      rw [List.mem_filterMap]
      exact ⟨_, List.mem_reverse.mpr (List.mem_map.mpr ⟨_, hf, rfl⟩), rfl⟩
    obtain ⟨⟨hp, -⟩, -, e'⟩ := inv.waits ha ho
    obtain ⟨rfl, -⟩ := succeeds hf
    -- So its device has no place any more.
    have st := inv.good.base.stage
    have d1 := (st.cut hp).1
    have kD : h.state.key ≠ c.devices := Nat.ne_of_lt d1.1
    have hs : (h.next c (.register ordersDone h.state.bell)).state = (heard c h.state ordersDone h.state.bell).1 := rfl
    have hs' : (h.next c (.register ordersDone h.state.bell)).state = { (h.state.put h.state.key { h.state.slots h.state.key with mark := 0 }).put c.devices
        { h.state.slots c.devices with mark := 0 } with phase := running, rest := never, due := never } := by
      rw [hs]
      unfold heard forgot
      simp [hp, show ¬ cutting = clearing by decide, show ¬ cutting = settling by decide, show ¬ cutting = opening by decide]
    rw [hs'] at l e
    have nD := Nat.ne_of_lt l.1.1
    by_cases x : key = h.state.key
    · subst x
      have := l.1.2
      unfold State.Taken State.put at this
      simp [kD] at this
    · have ow : Owned c h.state key := ⟨l.1.1, by
        have := l.1.2; unfold State.Taken State.put at this; unfold State.Taken; simpa [nD, x] using this⟩
      have cl := (inv.good.base.slots.clear key h.state.key ow d1 x).1
      simp only [State.put, nD, x, ite_false] at e
      exact cl (e.trans e')
  wakes_in_time c h k stream t n v p ha ho := by
    obtain ⟨_, inv⟩ := always (c := c) v p
    obtain ⟨⟨w1, w2⟩, -⟩ := inv.waits ha (finished_all h ▸ ho)
    show wake h.state ≤ _
    unfold wake
    rw [ite_eq_right (by rw [w1]; decide)]
    exact Nat.le_trans (Nat.min_le_right _ _) w2

end OdoDrive.Smmu
