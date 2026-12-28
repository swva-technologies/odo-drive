-- SPDX-License-Identifier: MIT
import OdoDrive.Tickets.Theorems
import OdoDrive.Smmu.Driver.Theorems.Walks

/-!
# What the driver of an SMMU knows between two events

`Stage` says for each phase what registers and tables are. `Base` adds where the SMMU can be, and that all rules were kept. `Base.step` is how one event
leads from one state to the next, also in the middle of a list of actions. `Good` ties it all to the loans that are open.
-/

namespace OdoDrive.Smmu

/-- The driver of the promises. -/
abbrev driver : Driver := guard.driver

/-- This news follows, and changes the loans in this way. -/
abbrev Says (c : Config) := OdoDrive.Says driver c

variable {c : Config} {s s' : State} {t t' : Trace} {e : Event} {time : Nat} {loans : Loans Job}

instance (r : Nat) : Decidable (Known r) := inferInstanceAs (Decidable (_ ∈ _))

/-! ## The parts -/

/-- A device has this place. -/
def Owned (c : Config) (s : State) (key : Nat) : Prop := key < c.devices ∧ s.Taken key

/-- The slots that differ only in what the driver does with them. -/
def Like (x y : Slot) : Prop := ∃ mark link, y = { x with mark, link }

/-- What two devices have shares nothing. -/
def Clear (x y : Slot) : Prop := x.stream ≠ y.stream ∧ Span.Apart ⟨x.start, x.length⟩ ⟨y.start, y.length⟩ ∧ Span.Apart ⟨x.start, x.length⟩ ⟨y.data, y.size⟩ ∧
  Span.Apart ⟨x.data, x.size⟩ ⟨y.start, y.length⟩ ∧ Span.Apart ⟨x.data, x.size⟩ ⟨y.data, y.size⟩

/-- The places of the devices are in order. -/
structure Slots (c : Config) (s : State) : Prop where
  /-- Each has what it may have. -/
  placed : ∀ key, Owned c s key → (s.slots key).Placed c
  /-- And no two share anything. -/
  clear : ∀ i j, Owned c s i → Owned c s j → i ≠ j → Clear (s.slots i) (s.slots j)

/-- The first so many entries are filled with nothing. -/
def Zeroed (c : Config) (t : Trace) (n : Nat) : Prop := ∀ i, i < n → i < 2 ^ c.depth → ∀ k, k < 16 → t.Wrote (c.entry i + 4 * k) 0

/-- The SMMU translates, from here on until it has to stop. -/
def Live (s : State) : Prop := 3 ≤ s.phase ∧ s.phase ≤ 8

/-- What registers and tables are in each phase. -/
structure Stage (c : Config) (s : State) (t : Trace) : Prop where
  /-- There are no other phases. -/
  phases : s.phase ≤ 12
  /-- What runs was never changed too early. -/
  patient : ¬ Hasty t
  /-- And in most phases the last change has taken effect. -/
  settled : ¬ Changing s.phase → Settled t
  /-- The SMMU is off, or was told to be. -/
  off : s.phase = filling ∨ s.phase = halting ∨ s.phase = resting → Fixed t control 0
  /-- And it is nowhere. -/
  away : s.phase = filling → (hardware c.chip).Away t
  /-- The table of streams is filled first, and then the queue. -/
  fill : s.phase = filling → s.step ≤ 2 ^ c.depth + 1 ∧ Zeroed c t s.step ∧ (s.step = 2 ^ c.depth + 1 → Orders c t)
  /-- From then on the SMMU knows where everything is. -/
  aimed : s.phase ≠ filling → Aimed c t ∧ Orders c t
  /-- A walk that is still on its way began where the driver wanted. -/
  sure : Sure c t
  /-- None is, before the SMMU translates, and after it forgot everything again. -/
  quiet : s.phase = filling ∨ s.phase = starting ∨ s.phase = clearing ∨ s.phase = resting → Quiet t
  /-- At first it takes only orders. -/
  queue : s.phase = starting ∨ s.phase = clearing → Fixed t control c.queue ∧ Zeroed c t (2 ^ c.depth)
  /-- After it stopped it takes only orders, too. -/
  again : s.phase = resuming ∨ s.phase = emptying → Fixed t control c.queue
  /-- **Until it has forgotten everything,** walks may still be on their way. They lead through the same tables as before. -/
  ending : halting ≤ s.phase ∧ s.phase ≤ emptying → Quiet t ∨ Mapped c s t
  /-- Then it has only the queue. -/
  left : s.phase = resting → ∀ p, (hardware c.chip).At t p → p = .orders c.orders
  /-- No device has anything then. -/
  none : s.phase = filling ∨ s.phase = starting ∨ s.phase = clearing ∨ s.phase = enabling ∨ s.phase = resting → ∀ key, ¬ Owned c s key
  /-- It has nothing to do. -/
  idle : s.phase = starting ∨ s.phase = enabling ∨ s.phase = running ∨ s.phase = drawing ∨ s.phase = resuming → Idle t s.bell
  /-- Or it has the orders of a flush. -/
  ordered : s.phase = clearing ∨ s.phase = settling ∨ s.phase = opening ∨ s.phase = cutting ∨ s.phase = emptying → Ordered t s.bell
  /-- Later it translates. -/
  live : Live s → Fixed t control (c.queue + 1) ∧ Mapped c s t ∧
    ∀ key, Linked c s key → (s.slots key).link = 2 → t.Wrote (c.entry (s.slots key).stream) valid
  /-- The tables of a device are written before the SMMU is told of it. -/
  draw : s.phase = drawing → Owned c s s.key ∧ (s.slots s.key).link = 0 ∧ s.step ≤ c.pieces ∧ Drawn c t s.key (s.slots s.key) s.step
  /-- And its entry. -/
  settle : s.phase = settling → Owned c s s.key ∧ (s.slots s.key).link = 0 ∧ Drawn c t s.key (s.slots s.key) c.pieces ∧
    ∀ k, k < 16 → t.Wrote (c.entry (s.slots s.key).stream + 4 * k) ((c.words s.key void).getD k 0)
  /-- Then the entry becomes valid. -/
  open_ : s.phase = opening → Owned c s s.key ∧ (s.slots s.key).link = 1 ∧ t.Wrote (c.entry (s.slots s.key).stream) valid
  /-- Or it is not valid any more. -/
  cut : s.phase = cutting → Owned c s s.key ∧ (s.slots s.key).link = 1 ∧ t.Wrote (c.entry (s.slots s.key).stream) void

/-- What holds after every event. -/
structure Base (c : Config) (s : State) (t : Trace) : Prop where
  /-- The rules of the main theorem were kept. -/
  kept : t.Kept (Allows c)
  /-- No store was where the SMMU is at work. -/
  careful : t.Kept (hardware c.chip).Careful
  /-- Where the SMMU can be. -/
  where_ : ∀ p, (hardware c.chip).At t p → Ours c s p
  /-- The registers and tables. -/
  stage : Stage c s t
  /-- The devices. -/
  slots : Slots c s

/-- A request that is open, and its loan. -/
structure Lent (c : Config) (s : State) (t : Trace) (key : Nat) (y : Loan Job) : Prop where
  /-- The mark is that of the ticket. -/
  ticket : (s.slots key).mark = y.ticket + 1
  /-- It was taken before now. -/
  before : y.trace <:+ t
  /-- What was asked. -/
  request : if key < c.devices then y.request = .lend (s.slots key).stream ⟨(s.slots key).start, (s.slots key).length⟩ ⟨(s.slots key).data, (s.slots key).size⟩
    else y.request = .cut (s.slots key).stream ∧ (s.phase = cutting → s.due ≤ y.time + c.limit)

/-- The request at this place is open. -/
def Open (c : Config) (s : State) (key : Nat) : Prop := key < c.devices + 1 ∧ s.Taken key

/-- What holds between two calls. -/
structure Good (c : Config) (s : State) (t : Trace) (time : Nat) (loans : Loans Job) : Prop where
  /-- The driver knows the time. -/
  now : s.now = time
  /-- What was done. -/
  base : Base c s t
  /-- How far orders were given. -/
  bell : s.bell = 0 ∨ s.bell = 4
  /-- All memory was free when a ticket was given out that is not in the future. -/
  young : s.since ≤ s.serial ∧ s.serial ≤ many
  /-- Marks are those of tickets that were given out. -/
  marks : ∀ key, (s.slots key).mark ≤ s.serial
  /-- A device is being cut off only in that phase, and until the SMMU has stopped and forgotten everything. -/
  last : s.Taken c.devices → (s.phase = cutting ∧ (s.slots c.devices).stream = (s.slots s.key).stream) ∨ halting ≤ s.phase ∧ s.phase ≤ emptying
  /-- And in that phase one is. -/
  part : s.phase = cutting → s.Taken c.devices
  /-- An open request is a loan. The caller was told that it is over if the SMMU is to stop. -/
  open_ : ∀ key, Open c s key → ∃ y, loans key = some y ∧ y.over = decide (halting ≤ s.phase) ∧ Lent c s t key y
  /-- There are no others. -/
  shut : ∀ key, ¬ Open c s key → loans key = none

/-- What the whole memory of the driver means. -/
structure Inv (c : Config) (s : State) (t : Trace) (time : Nat) (said : List (Said Job)) (loans : Loans Job) : Prop where
  /-- What it knows. -/
  good : Good c s t time loans
  /-- The news. -/
  book : ∃ n, n ≤ s.serial ∧ Book driver c said n loans

/-- The step says what follows, and leaves the driver in order. `t` is the trace with what it was told, and `s` the state
before. -/
def Goes (c : Config) (s : State) (t : Trace) (time : Nat) (loans : Loans Job) (a : Answer) : Prop :=
  ∀ n, n ≤ s.serial → ∃ n' loans', Says c t time n loans a.2.2 n' loans' ∧ n' ≤ a.1.serial ∧ Good c a.1 (added a.2.1 ++ t) time loans'

/-! ## Two states that say the same of the devices -/

theorem Linked.owned {key : Nat} (h : Linked c s key) : Owned c s key := h.1

theorem Slots.fits (h : Slots c s) {key : Nat} (l : Linked c s key) : (s.slots key).Fits c := (h.placed key l.owned).toFits

theorem Slots.sole (h : Slots c s) (i j : Nat) (hi : Linked c s i) (hj : Linked c s j) (e : (s.slots i).stream = (s.slots j).stream) : i = j :=
  Decidable.byContradiction fun n => (h.clear i j hi.owned hj.owned n).1 e

/-- The SMMU was told of the same devices. -/
def Same (c : Config) (s s' : State) : Prop := ∀ key, (Linked c s' key ↔ Linked c s key) ∧ (Linked c s key → Like (s.slots key) (s'.slots key))

theorem Like.rfl_ (x : Slot) : Like x x := ⟨x.mark, x.link, rfl⟩

theorem Same.of_eq (h : s'.slots = s.slots) (h' : s'.since = s.since) : Same c s s' := fun key => by
  unfold Linked State.Taken; rw [h, h']; exact ⟨.rfl, fun _ => Like.rfl_ _⟩

/-- What a place is stays so, if no device is left out. -/
theorem Ours.mono (h : ∀ key, Linked c s key → Linked c s' key ∧ Like (s.slots key) (s'.slots key)) {p : Place} (o : Ours c s p) : Ours c s' p := by
  cases p with
  | orders => exact o
  | streams => exact o
  | entry stream address name =>
    obtain ⟨key, l, h1, h2, h3⟩ := o
    obtain ⟨l', m, k, e⟩ := h key l
    exact ⟨key, l', by rw [e]; exact h1, h2, h3⟩
  | table stream level first base count =>
    obtain ⟨key, l, h1, h2⟩ := o
    obtain ⟨l', m, k, e⟩ := h key l
    exact ⟨key, l', by rw [e]; exact h1, by rw [e]; exact h2⟩
  | page stream first base size =>
    obtain ⟨key, l, h1, h2, h3⟩ := o
    obtain ⟨l', m, k, e⟩ := h key l
    exact ⟨key, l', by rw [e]; exact h1, h2, by rw [e]; exact h3⟩

theorem Same.ours (h : Same c s s') {p : Place} (o : Ours c s p) : Ours c s' p := o.mono fun key l => ⟨(h key).1.mpr l, (h key).2 l⟩

/-! ## Stores miss what they should -/

theorem EntrySure.stays {key stream : Nat} (h : EntrySure c t key stream) (he : ∀ k, 1 ≤ k → k < 16 → Misses e (c.entry stream + 4 * k)) :
    EntrySure c (e :: t) key stream := fun k h1 h2 => (h k h1 h2).stays (he k h1 h2)

theorem TablesSure.stays {key : Nat} {x : Slot} (h : TablesSure c t key x) (he : ∀ level first base count i, TableOf c key x level first base count → i < count →
    Misses e (base + 8 * i) ∧ Misses e (base + 8 * i + 4)) : TablesSure c (e :: t) key x := fun level first base count i tb hi =>
  ⟨(h level first base count i tb hi).1.stays (he level first base count i tb hi).1, (h level first base count i tb hi).2.stays (he level first base count i tb hi).2⟩

theorem Blank.stays {stream : Nat} (h : Blank c t stream) (he : Misses e (c.entry stream)) : Blank c (e :: t) stream := fun v hv => h v (held_before he hv)

theorem Drawn.sure (z : c.Sizes) {key : Nat} {x : Slot} (h : Drawn c t key x c.pieces) (f : Flushes e t) : TablesSure c (e :: t) key x := by
  intro level first base count i tb hi
  obtain ⟨n, j, hn, hj, e1, e2, e3⟩ := tb.piece z hi
  obtain ⟨h1, h2⟩ := h n hn j hj
  rw [e3, e1, e2]
  exact ⟨flushed_only f h1, flushed_only f h2⟩

/-- An event that stores nothing in a table that the SMMU knows. -/
theorem Mapped.stays (m : Mapped c s t) (h : Same c s s') (he : ∀ key, Linked c s key → ∀ level first base count i,
    TableOf c key (s.slots key) level first base count → i < count → Misses e (base + 8 * i) ∧ Misses e (base + 8 * i + 4))
    (hs : ∀ stream, stream < 2 ^ c.depth → ∀ k, k < 16 → Misses e (c.entry stream + 4 * k)) (sl : Slots c s) : Mapped c s' (e :: t) := by
  constructor
  · intro key l
    have l := (h key).1.mp l
    obtain ⟨m', k, q⟩ := (h key).2 l
    rw [q]
    exact (m.entry key l).stays fun k _ hk => hs _ (sl.placed key l.1).stream k hk
  · intro key l
    have l := (h key).1.mp l
    obtain ⟨m', k, q⟩ := (h key).2 l
    rw [q]
    exact fun v hv => m.first key l v (held_before (hs _ (sl.placed key l.1).stream 0 (by decide)) hv)
  · intro key l
    have l := (h key).1.mp l
    obtain ⟨m', k, q⟩ := (h key).2 l
    rw [q]
    exact (m.tables key l).stays (he key l)
  · intro stream hn hl
    refine (m.blank stream hn fun key l e' => ?_).stays (hs stream hn 0 (by decide))
    obtain ⟨m', k, q⟩ := (h key).2 l
    exact hl key ((h key).1.mpr l) (by rw [q]; exact e')

theorem Mapped.quiet (m : Mapped c s t) (h : Same c s s') (he : NoStore e) (sl : Slots c s) : Mapped c s' (e :: t) :=
  m.stays h (fun _ _ _ _ _ _ _ _ _ => ⟨he.misses _, he.misses _⟩) (fun _ _ _ _ => he.misses _) sl

theorem Aimed.stays (a : Aimed c t) (h : ∀ r v, e = .write r v → r = control ∨ r = ordersEnd ∨ r = ordersDone) : Aimed c (e :: t) := by
  have go : ∀ {r v}, r ≠ control → r ≠ ordersEnd → r ≠ ordersDone → Fixed t r v → Fixed (e :: t) r v := fun n1 n2 n3 f =>
    f.stays fun x he => (h _ x he).elim n1 (·.elim n2 n3)
  exact ⟨⟨go (by decide) (by decide) (by decide) a.streams.1, go (by decide) (by decide) (by decide) a.streams.2.1,
    go (by decide) (by decide) (by decide) a.streams.2.2⟩, go (by decide) (by decide) (by decide) a.orders.1, go (by decide) (by decide) (by decide) a.orders.2⟩

theorem Orders.stays (o : Orders c t) (h : ∀ k, k < 16 → Misses e (c.orders + 4 * k)) : Orders c (e :: t) := fun k hk => (misses_wrote (h k hk)).mpr (o k hk)

theorem Zeroed.stays {n : Nat} (o : Zeroed c t n) (h : NoStore e) : Zeroed c (e :: t) n := fun i h1 h2 k hk => (still_wrote h).mpr (o i h1 h2 k hk)

/-! ## One event -/

/-- Where a walk leads in each phase. -/
theorem Stage.walks (z : c.Sizes) (g : Stage c s t) (sl : Slots c s) {p : Place} (w : Walk c.chip t p) : Ours c s p := by
  have ph := g.phases
  by_cases h1 : s.phase = filling
  · exact (walks_off g.patient (g.off (.inl h1)) (g.quiet (.inl h1)) w).elim
  obtain ⟨a, o⟩ := g.aimed h1
  by_cases h3 : s.phase = starting ∨ s.phase = clearing
  · rw [walks_queue z g.patient a o (g.queue h3).1 (g.quiet (by omega)) w]; exact rfl
  by_cases h4 : s.phase = resting
  · exact (walks_off g.patient (g.off (by omega)) (g.quiet (by omega)) w).elim
  by_cases h5 : halting ≤ s.phase
  · have r : Fixed t control 0 ∨ Fixed t control c.queue := by
      by_cases h6 : s.phase = halting
      · exact .inl (g.off (by omega))
      · exact .inr (g.again (by simp only [halting, resuming, emptying, resting] at *; omega))
    rcases g.ending ⟨h5, by simp only [halting, emptying, resting] at *; omega⟩ with q | m
    · rcases r with r | r
      · exact (walks_off g.patient r q w).elim
      · rw [walks_queue z g.patient a o r q w]; exact rfl
    · rcases r with r | r
      · exact Smmu.walks z g.patient a o r (.inl rfl) g.sure m (fun _ l => sl.fits l) sl.sole w
      · exact Smmu.walks z g.patient a o r (.inr (.inl rfl)) g.sure m (fun _ l => sl.fits l) sl.sole w
  · obtain ⟨r, m, -⟩ := g.live (by unfold Live; simp only [filling, starting, clearing, halting] at *; omega)
    exact Smmu.walks z g.patient a o r (.inr (.inr rfl)) g.sure m (fun _ l => sl.fits l) sl.sole w

/-- The registers keep a walk where it was. -/
theorem sure_told (g : Sure c t) (h : Asked e) : Sure c (e :: t) := by
  rintro lo hi size (⟨v, h0, b, h1, h2, h3⟩ | ⟨-, x⟩)
  · have k : ∀ {r v}, Register (e :: t) r v → Register t r v := fun x => (register_other fun r v he => by rw [he] at h; exact h).mp x
    exact g _ _ _ (streams_now (k h0) b (k h1) (k h2) (k h3))
  · exact g _ _ _ x

/-- **How one event leads to the next state.** -/
theorem Base.step (z : c.Sizes) (b : Base c s t) (g : Stage c s' (e :: t)) (sl : Slots c s') (known : ∀ r v, e = .write r v → Known r)
    (stores : ∀ a ws l, e = .store a ws l → Stores c a ws l ∧ ∀ p, (hardware c.chip).At t p → ∀ u, (hardware c.chip).Uses t p u →
      Span.Apart ⟨a, 4 * ws.length⟩ u)
    (old : ∀ p, (hardware c.chip).At t p → Ours c s p → ¬ (hardware c.chip).Leaves e t p → Ours c s' p) : Base c s' (e :: t) := by
  refine ⟨⟨⟨fun p w => (g.walks z sl w).fine z fun key l => sl.placed key l.1, fun a ws l h => (stores a ws l h).1⟩, b.kept⟩, ⟨?_, b.careful⟩, ?_, g, sl⟩
  · cases e with
    | write r v => exact known r v rfl
    | store a ws l => exact fun p u f h => (stores a ws l rfl).2 p f u h
    | read | load | board => trivial
  · exact Hardware.at_next (h := hardware c.chip) (I := Ours c s') (fun p w => g.walks z sl w) (fun p f l => old p f (b.where_ p f) l)
      fun _ _ _ _ m => m.elim

theorem Asked.noStore (h : Asked e) : NoStore e := by rintro a ws l rfl; exact h
theorem Asked.noWrite (h : Asked e) (r v : Nat) : e ≠ .write r v := by rintro rfl; exact h
theorem Asked.silent (h : Asked e) : Silent e := fun r v he => absurd he (h.noWrite r v)

/-- **An answer to a question,** or a value that nobody asked for. It changes nothing that the driver knows. -/
theorem Stage.told (g : Stage c s t) (sl : Slots c s) (h : Asked e) : Stage c s (e :: t) := by
  have w := h.noStore
  have f : ∀ {r v}, Fixed t r v → Fixed (e :: t) r v := fun f => f.stays fun x => h.noWrite _ x
  have o := fun {a v : Nat} => (still_wrote (t := t) w (x := a) (v := v))
  have qu : s.phase = filling ∨ s.phase = starting ∨ s.phase = clearing ∨ s.phase = resting → Quiet (e :: t) := fun x => by
    rcases x with x | x | x | x
    · exact (g.quiet (.inl x)).stays (f (g.off (.inl x))) rfl
    · exact (g.quiet (.inr (.inl x))).stays (f (g.queue (.inl x)).1) (queue_off c)
    · exact (g.quiet (.inr (.inr (.inl x)))).stays (f (g.queue (.inr x)).1) (queue_off c)
    · exact (g.quiet (.inr (.inr (.inr x)))).stays (f (g.off (.inr (.inr x)))) rfl
  have pt := patient_stays g.patient (e := e) fun v => h.noWrite _ v
  have dr : ∀ {key x m}, Drawn c t key x m → Drawn c (e :: t) key x m := fun d => d.stays fun _ _ _ _ => w.misses _
  exact {
    phases := g.phases, patient := pt, settled := fun x => (g.settled x).stays fun v => h.noWrite _ v, off := fun x => f (g.off x)
    away := fun x => Hardware.away_next (h := hardware c.chip) (fun p b => walks_off pt (f (g.off (.inl x))) (qu (.inl x)) b) fun p a => absurd a (g.away x p)
    fill := fun x => ⟨(g.fill x).1, (g.fill x).2.1.stays w, fun y => ((g.fill x).2.2 y).stays fun _ _ => w.misses _⟩
    aimed := fun x => ⟨(g.aimed x).1.stays fun r v he => absurd he (h.noWrite r v), (g.aimed x).2.stays fun _ _ => w.misses _⟩
    sure := sure_told g.sure h
    quiet := qu
    again := fun x => f (g.again x)
    ending := fun x => (g.ending x).imp (fun q => by
      by_cases y : s.phase = halting
      · exact q.stays (f (g.off (.inr (.inl y)))) rfl
      · exact q.stays (f (g.again (by simp only [halting, resuming, emptying] at *; omega))) (queue_off c)) fun m => m.quiet (.of_eq rfl rfl) w sl
    left := fun x => Hardware.at_next (h := hardware c.chip) (I := fun p => p = .orders c.orders) (fun p b => (walks_off pt (f (g.off (.inr (.inr x))))
      (qu (.inr (.inr (.inr x)))) b).elim) (fun p a _ => g.left x p a) fun _ _ _ _ m => m.elim
    queue := fun x => ⟨f (g.queue x).1, (g.queue x).2.stays w⟩
    none := g.none, idle := fun x => (g.idle x).stays h.silent, ordered := fun x => (g.ordered x).stays h
    live := fun x => ⟨f (g.live x).1, (g.live x).2.1.quiet (.of_eq rfl rfl) w sl, fun key l y => o.mpr ((g.live x).2.2 key l y)⟩
    draw := fun x => ⟨(g.draw x).1, (g.draw x).2.1, (g.draw x).2.2.1, dr (g.draw x).2.2.2⟩
    settle := fun x => ⟨(g.settle x).1, (g.settle x).2.1, dr (g.settle x).2.2.1, fun k hk => o.mpr ((g.settle x).2.2.2 k hk)⟩
    open_ := fun x => ⟨(g.open_ x).1, (g.open_ x).2.1, o.mpr (g.open_ x).2.2⟩
    cut := fun x => ⟨(g.cut x).1, (g.cut x).2.1, o.mpr (g.cut x).2.2⟩ }

theorem Stage.steady (g : Stage c s t) (h : ¬ Changing s.phase) : Steady t := ⟨g.patient, g.settled h⟩

theorem Base.told (z : c.Sizes) (b : Base c s t) (h : Asked e) : Base c s (e :: t) :=
  b.step z (b.stage.told b.slots h) b.slots (fun r v he => absurd he (h.noWrite r v)) (fun a ws l he => absurd he (h.noStore a ws l)) fun _ _ o _ => o

theorem Lent.more {key : Nat} {y : Loan Job} (h : Lent c s t key y) (m : t <:+ t') : Lent c s t' key y := ⟨h.ticket, h.before.trans m, h.request⟩

theorem Good.told (z : c.Sizes) (g : Good c s t time loans) (h : Asked e) : Good c s (e :: t) time loans :=
  { g with
    base := g.base.told z h
    open_ := fun key o => by
      obtain ⟨y, h1, h2, h3⟩ := g.open_ key o
      exact ⟨y, h1, h2, h3.more (List.suffix_cons _ _)⟩ }

/-- The state says the same, but for the time and when to look again. -/
structure Still (s s' : State) : Prop where
  /-- The phase. -/
  phase : s'.phase = s.phase
  /-- Its step. -/
  step : s'.step = s.step
  /-- The orders. -/
  bell : s'.bell = s.bell
  /-- The place that the phase is about. -/
  key : s'.key = s.key
  /-- The places. -/
  slots : s'.slots = s.slots
  /-- Those that are old. -/
  since : s'.since = s.since
  /-- The tickets. -/
  serial : s'.serial = s.serial

theorem Still.eq (h : Still s s') : s' = { s with now := s'.now, rest := s'.rest, due := s'.due } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases s; cases s'; simp_all

theorem Stage.calm (g : Stage c s t) (now rest due : Nat) : Stage c { s with now, rest, due } t :=
  have m : Mapped c s t → Mapped c { s with now, rest, due } t := fun m => ⟨m.entry, m.first, m.tables, m.blank⟩
  ⟨g.phases, g.patient, g.settled, g.off, g.away, g.fill, g.aimed, g.sure, g.quiet, g.queue, g.again, fun x => (g.ending x).imp id m, g.left, g.none, g.idle, g.ordered,
    fun x => ⟨(g.live x).1, m (g.live x).2.1, (g.live x).2.2⟩,
    g.draw, g.settle, g.open_, g.cut⟩

theorem Slots.calm (g : Slots c s) (now rest due : Nat) : Slots c { s with now, rest, due } := ⟨g.placed, g.clear⟩

theorem Base.calm (b : Base c s t) (now rest due : Nat) : Base c { s with now, rest, due } t :=
  ⟨b.kept, b.careful, fun p f => (Same.of_eq rfl rfl).ours (b.where_ p f), b.stage.calm now rest due, b.slots.calm now rest due⟩

/-- **Only times have changed.** -/
theorem Good.calm (g : Good c s t time loans) (now rest due : Nat) (hd : s.phase = cutting → due ≤ s.due) : Good c { s with now, rest, due } t now loans :=
  ⟨rfl, g.base.calm now rest due, g.bell, g.young, g.marks, g.last, g.part, fun key o => by
    obtain ⟨y, h1, h2, h3, h4, h5⟩ := g.open_ key o
    refine ⟨y, h1, h2, h3, h4, ?_⟩
    split at h5
    · next h => rw [ite_eq_left h]; exact h5
    · next h => rw [ite_eq_right h]; exact ⟨h5.1, fun x => Nat.le_trans (hd x) (h5.2 x)⟩, g.shut⟩

/-- No news. -/
theorem goes_acts {l : List Action} (g : Good c s' (added l ++ t) time loans) (hs : s'.serial = s.serial) : Goes c s t time loans (s', l, []) :=
  fun n hn => ⟨n, loans, .nil, by simp only [hs]; exact hn, g⟩

theorem Good.quiets (g : Good c s t time loans) : Goes c s t time loans (Smmu.quiet s) := goes_acts g rfl

/-- The state before matters only by its tickets. -/
theorem Goes.from (hs : s'.serial = s.serial) {a : Answer} (h : Goes c s' t time loans a) : Goes c s t time loans a := by
  unfold Goes at *; rw [hs] at h; exact h

end OdoDrive.Smmu
