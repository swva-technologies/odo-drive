-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Theorems
import OdoDrive.Nvme.Driver.Theorems.Asks
import OdoDrive.Nvme.Driver.Theorems.Ends

/-!
# The NVMe driver keeps its promises

`always` says that the invariant holds after everything that can happen. The promises follow from it.
`transferAddresses_in_driverRegion` is the main theorem.
-/

namespace OdoDrive.Nvme

variable {c : Config} {s : State} {t : Trace} {time : Nat} {loans : Loans Job}

/-! ## The invariant holds always -/

/-- At first the controller is nowhere. -/
theorem away_first {t : Trace} (h : ∀ t', t' <:+ t → Halted t') : (hardware c.chip).Away t := by
  induction t with
  | nil =>
    intro p f
    generalize ht : ([] : Trace) = t at f
    induction f with
    | begins b => subst ht; exact (h [] (List.suffix_refl _)).begins _ b
    | moves _ _ ih => exact ih ht
    | stays => cases ht
  | cons e t ih => exact away_more (ih fun t' ht => h t' (ht.trans (List.suffix_cons _ _))) (h _ (List.suffix_refl _))

/-- The driver begins in order. -/
theorem begins_good (z : c.Sizes) (registers : Nat → Nat) :
    Inv c (start c) (capabilities.map fun r => .read r (registers r)) 0 [] fun _ => none := by
  have d := z.depth
  have none : ∀ key, ¬ Open c (start c) key := fun key h => absurd h.2 (Nat.lt_irrefl 0)
  have hh : ∀ t' : Trace, t' <:+ (capabilities.map fun r => .read r (registers r)) → Halted t' := by
    have h0 : Halted [] := ⟨0, fun _ => rfl, by decide⟩
    intro t' h
    simp only [capabilities, List.map_cons, List.map_nil, List.suffix_cons_iff, List.suffix_nil] at h
    rcases h with rfl | rfl | rfl
    · exact (h0.more (e := .read _ _) nofun).more (e := .read _ _) nofun
    · exact h0.more (e := .read _ _) nofun
    · exact h0
  have aw : (hardware c.chip).Away _ := away_first hh
  have b0 : ∀ r v, Bell (capabilities.map fun r => .read r (registers r)) r v → v = 0 := fun r v h => by
    simp only [capabilities, List.map_cons, List.map_nil, bell_read] at h; exact h rfl
  refine ⟨⟨?_, seens_none (show filling ≠ _ by decide) (show filling ≠ _ by decide) (show filling ≠ _ by decide) (show filling ≠ _ by decide)⟩,
    ⟨0, Nat.zero_le _, .empty⟩, nofun⟩
  exact {
    now := rfl, kept := ⟨trivial, trivial, trivial⟩
    small := ⟨show 0 < _ by omega, Nat.zero_le _, show 0 < _ by omega, ⟨Nat.le_refl _, Nat.zero_le _⟩, fun _ => Nat.le_refl _, Nat.zero_le _,
      fun _ _ => none, nofun⟩
    regs := ⟨fun _ _ _ => hh _ (List.suffix_refl _), fun _ v h => b0 _ v h, fun v h => b0 _ v h⟩
    places := ⟨⟨trivial, trivial, trivial⟩, fun a h => absurd h (aw _), fun a h => absurd h (aw _), fun _ => aw⟩
    talk := ⟨⟨Nat.zero_le _, fun i h => absurd h (Nat.not_lt_zero i)⟩, nofun, by
      intro h; rcases h with h | h <;> exact absurd (show filling = _ from h) (by decide), nofun, by
      intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show filling = _ from h) (by decide), nofun, nofun, by
      intro h; rcases h with ⟨h, -⟩ | h <;> exact absurd (show filling = _ from h) (by decide)⟩
    open_ := fun key h => absurd h (none key)
    shut := fun _ _ => rfl }

/-- One more call. -/
theorem Inv.next (z : c.Sizes) {h : History driver} {loans : Loans Job} (inv : Inv c h.state h.trace h.time h.said loans)
    (i : Input Job) : ∃ loans', Inv c (h.next c i).state (h.next c i).trace (h.next c i).time (h.next c i).said loans' := by
  obtain ⟨g, ⟨n, hn, book⟩, fm⟩ := inv
  obtain ⟨s, t, time, said⟩ := h
  simp only at g hn book fm
  have go : ∀ (a : Answer) (t' : Trace) (time' : Nat), Goes c s t' time' loans a →
      ∃ loans', Inv c a.1 (added a.2.1 ++ t') time' ((a.2.2.map fun x => ⟨t', time', x⟩).reverse ++ said) loans' := by
    intro a t' time' go
    obtain ⟨n', loans', h1, h2, h3, h4⟩ := go n hn
    refine ⟨loans', h3, ⟨n', h2, h1.book book⟩, fun t0 n0 k q hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · simp only [List.mem_reverse, List.mem_map] at hm
      obtain ⟨x, hx, e⟩ := hm
      cases e; exact h4 k q hx
    · exact fm _ _ _ _ hm
  cases i with
  | submit q => exact go (submit c s q) t time (g.submits z q)
  | register r v => exact go (heard c s r v) _ time (g.hears z r v)
  | words a ws f => exact go (loaded c s a ws f) _ time (g.loadeds z a ws f)
  | time now => exact go (tick c s now) t (max now time) (g.ticks z now)

/-- **The invariant holds, whatever happens.** -/
theorem always {h : History driver} (v : c.Valid) (happens : driver.Happens c h) :
    ∃ loans, Inv c h.state h.trace h.time h.said loans := by
  induction happens with
  | start registers _ => exact ⟨_, begins_good v.sizes registers⟩
  | next i _ ih => obtain ⟨_, inv⟩ := ih; exact inv.next v.sizes i

/-- **The main theorem for the NVMe driver.** At every moment, whatever the controller says, all memory that it may touch is
memory that the driver was given for it. -/
theorem transferAddresses_in_driverRegion {h : History driver} (v : c.Valid) (happens : driver.Happens c h) :
    ∀ t, t <:+ h.trace → (hardware c.chip).Confined c.memory.grant t := by
  obtain ⟨_, inv⟩ := always v happens
  exact (rules v.sizes).confined inv.good.most.kept

/-! ## What is stored -/

/-- The sizes that a line of the cache can have. -/
theorem line_sizes {n : Nat} (h : 256 % n = 0) (h4 : 4 ≤ n) : n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128 ∨ n = 256 := by
  have le : n ≤ 256 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero h)
  have all : ∀ i : Fin 257, 256 % i.val = 0 → 4 ≤ i.val → i.val = 4 ∨ i.val = 8 ∨ i.val = 16 ∨ i.val = 32 ∨ i.val = 64 ∨ i.val = 128 ∨ i.val = 256 := by
    set_option maxRecDepth 4000 in decide
  exact all ⟨n, by omega⟩ h h4

/-- The lines of a range of 64 bytes that lies in a larger one, both made of whole lines, lie in it too. -/
theorem lines_within {n a lo hi : Nat} (h : n = 4 ∨ n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64 ∨ n = 128 ∨ n = 256) (h1 : lo ≤ a) (h2 : a + 64 ≤ hi)
    (h3 : lo % 256 = 0) (h4 : hi % 256 = 0) :
    lo ≤ a / n * n ∧ a / n * n + ((a + 64 + n - 1) / n * n - a / n * n) ≤ hi := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem lines_apart (v : c.Valid) {t : Trace} (k : t.Kept (Allows c)) {n : Nat} (hl : c.memory.rings = .lines n)
    {a last : Nat} {words : List Nat} {p : Place} {s : Span} (h : .store a words last ∈ t) (f : (hardware c.chip).Follows t p)
    (w : (hardware c.chip).Writes p) (ht : (hardware c.chip).Touches t p s) :
    let lines : Span := ⟨a / n * n, (a + 4 * words.length + n - 1) / n * n - a / n * n⟩
    lines.Apart s ∨ lines.Within s := by
  have z := v.sizes
  have pl := places c
  have b := z.base
  have d := z.depth
  have sizes := line_sizes (v.lines.1 n hl) (by have := v.memory.whole.1; rw [hl] at this; exact this.1)
  obtain ⟨later, before, rfl⟩ := List.append_of_mem h
  have st : Stores c a words := (k.suffix (List.suffix_append later _)).1
  have len := st.length
  have pr := (rules z).follows f k
  -- What it touches is the place itself.
  have nm : Named c.chip (later ++ .store a words last :: before) p s := by
    rcases ht with ht | ⟨s', ht, past⟩
    · exact ht
    · exact absurd past ((named_parts z pr ht).covers z).2
  rw [len]
  intro lines
  show _ ∨ Span.Within ⟨a / n * n, (a + 64 + n - 1) / n * n - a / n * n⟩ s
  have pick : ∃ lo hi, (lo ≤ a ∧ a + 64 ≤ hi ∧ lo % 256 = 0 ∧ hi % 256 = 0) ∧ ((hi ≤ c.adminDone ∨ c.done + 4096 ≤ lo) ∨
      (lo = c.adminDone ∧ hi = c.adminDone + 256) ∨ (lo = c.done ∧ hi = c.done + 16 * c.depth) ∨ lo = c.queue ∧ hi ≤ c.done) ∧
      (hi ≤ c.about ∨ c.space + 4096 ≤ lo) := by
    obtain ⟨-, h | h | h | h | h⟩ := st.place z
    · exact ⟨c.adminQueue, c.adminQueue + 512, by omega, by omega, by omega⟩
    · exact ⟨c.table, c.table + 4096 * c.tables, by omega, by omega, by omega⟩
    · exact ⟨c.adminDone, c.adminDone + 256, by omega, by omega, by omega⟩
    · exact ⟨c.done, c.done + 16 * c.depth, by omega, by omega, by omega⟩
    · exact ⟨c.queue, c.queue + 4096, by omega, by omega, by omega⟩
  obtain ⟨lo, hi, ⟨h1, h2, h3, h4⟩, h5, h6⟩ := pick
  have lw := lines_within sizes h1 h2 h3 h4
  have e : lines = ⟨a / n * n, (a + 64 + n - 1) / n * n - a / n * n⟩ := rfl
  rw [e]
  generalize a / n * n = l0 at lw ⊢
  generalize (a + 64 + n - 1) / n * n - l0 = l1 at lw ⊢
  unfold Span.Apart Span.Within
  cases p with
  | queue => exact w.elim
  | command => exact w.elim
  | answers base size =>
    cases nm
    rcases pr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only <;> omega
  | page x =>
    cases nm
    rcases pr with rfl | rfl <;> simp only <;> omega

/-! ## Requests that are open -/

/-- **While a request is not over the disk is ready,** and the driver looks in time. -/
theorem Inv.waits {said : List (Said Job)} (inv : Inv c s t time said loans) {t0 : Trace} {t1 k : Nat} {q : Job}
    (ha : ⟨t0, t1, .accepted k q⟩ ∈ said) (ho : k ∉ Tickets.all Tickets.ended said) : s.phase = running ∧ s.due ≤ t1 + c.limit := by
  obtain ⟨g, ⟨n, -, book⟩, -⟩ := inv
  obtain ⟨key, l, h1, rfl⟩ := (Book.facts book).is_open ha ho
  have hk : Open c s key := Classical.byContradiction fun x => by rw [g.most.shut key x] at h1; cases h1
  obtain ⟨y, e, over, lent⟩ := g.most.open_ key hk
  rw [h1] at e; cases e
  have nh : s.phase ≠ halting := by simpa using over.symm
  have hr : s.phase = running := Decidable.byContradiction fun nr => g.most.small.idle nh nr key hk
  exact ⟨hr, Nat.le_trans (g.most.small.dues hr key hk) lent.due⟩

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
    obtain ⟨_, inv⟩ := always (c := c) v p; exact inv.good.most.kept
  have careful : ∀ {c h}, driver.Valid c → driver.Happens c h → h.trace.Kept (hardware c.chip).Careful := fun {c h} v p => by
    obtain ⟨_, inv⟩ := always (c := c) v p; exact inv.good.most.places.careful
  exact {
    confined := fun _ _ v p => transferAddresses_in_driverRegion v p
    stores_inside := fun c h v p _ _ _ hs => (rules (Config.Valid.sizes v)).stores_inside (kept v p) hs
    handed_last := fun c h v p a words last hs q s word f o ap => o.elim
    stores_free := fun c h v p a words last q hs => Hardware.stores_free (careful v p) hs
    writes_known := fun c h v p r x hs => Hardware.writes_known (careful v p) hs
    lines_apart := fun c h n v p hl a words last hs q s f w ht => lines_apart v (kept v p) hl hs f w ht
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
      cases hl
      rw [finished_all]
      refine Decidable.byContradiction fun ho => ?_
      obtain ⟨_, inv⟩ := always (c := c) v (p.next (.time now))
      obtain ⟨w1, w2⟩ := inv.waits (q := q) (List.mem_append_right _ ha) ho
      obtain ⟨e, e1⟩ := early_tick (c := c) (s := h.state) now
      have e2 : (h.next c (.time now)).state.now < (h.next c (.time now)).state.due := e w1
      have e1 : (h.next c (.time now)).state.now = max now h.state.now := e1
      omega }

/-- **And those of `Disk.Promise`.** -/
theorem disk_keeps : disk.Promise where
  outside_refused c h job k v p := by
    intro ha
    have r : ∀ {q : Job}, News.accepted k job ∉ (h.state, ([] : List Action), [News.refused q]).2.2 := by simp
    simp only [disk, step, submit] at ha
    split at ha
    · exact absurd ha r
    · next hs =>
      have hp : h.state.phase = running := Decidable.byContradiction fun x => hs (.inl x)
      have ok : ∀ {first count b}, c.Takes h.state first count b →
          ∃ n, disk.ready h.state = some n ∧ 1 ≤ count ∧ first + count ≤ n ∧ b.length = count * 2 ^ c.chip.shift := by
        rintro first count b ⟨⟨h1, -, h2, -⟩, ⟨h3, h4⟩, -⟩
        exact ⟨h.state.blocks, by show ready h.state = _; unfold ready; rw [ite_eq_left hp], h1, by omega, h2⟩
      cases job with
      | read first count b =>
        simp only at ha
        split at ha
        · next ht => exact ok ht
        · exact absurd ha r
      | write first count b =>
        simp only at ha
        split at ha
        · next ht => exact ok ht
        · exact absurd ha r
      | flush => trivial
  format_checked c h job k t n v p ha := by
    obtain ⟨_, inv⟩ := always (c := c) v p
    exact inv.formatted _ _ _ _ ha
  commands_inside c h v p queue a hq f := by
    obtain ⟨loans, inv⟩ := always (c := c) v p
    have g := inv.good.most
    have q1 : queue = 1 := by
      rcases (rules v.sizes).follows f.follows g.kept with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hq
      · exact h
    subst q1
    obtain ⟨key, ho, rfl⟩ := g.places.one a f
    obtain ⟨y, h1, -, lent⟩ := g.open_ key ho
    obtain ⟨n, -, book⟩ := inv.book
    have l := (Book.facts book).loan key y h1
    refine ⟨_, y.ticket, y.request, y.trace, y.time, lent.sent, l.1, ?_, (words_say lent.fit fun _ _ => rfl).2.1⟩
    rw [returned_all]; exact l.2.2
  wakes_in_time c h k q t n v p ha ho := by
    obtain ⟨_, inv⟩ := always (c := c) v p
    have ho : k ∉ Tickets.all Tickets.ended h.said := finished_all h ▸ ho
    obtain ⟨w1, w2⟩ := inv.waits (q := q) ha ho
    show wake h.state ≤ _
    unfold wake
    rw [ite_eq_left w1]
    exact Nat.le_trans (Nat.min_le_right _ _) w2

end OdoDrive.Nvme
