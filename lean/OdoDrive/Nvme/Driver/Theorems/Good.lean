-- SPDX-License-Identifier: MIT
import OdoDrive.Nvme.Driver.Theorems.Trace

/-!
# What the NVMe driver knows between two calls

`Good` ties the driver's memory to what happened and to the loans that are open. The loan of a request has the number of its
place in the queue.

`Most` is all of it but what the driver knows of the answers that it looked at last. An answer that nobody asked for spoils only that,
and then the driver stops the controller.
-/

namespace OdoDrive.Nvme

/-- The driver of the promises. -/
abbrev driver : Driver := disk.driver

/-- This news follows, and changes the loans in this way. -/
abbrev Says (c : Config) := OdoDrive.Says driver c

/-- The request at this place is open. -/
def Open (c : Config) (s : State) (key : Nat) : Prop := key < c.depth ∧ s.Taken key

theorem mem_keys (c : Config) (s : State) (key : Nat) : key ∈ c.keys s s.since ↔ Open c s key := by
  simp [Config.keys, Open, State.Taken]

theorem nodup_keys (c : Config) (s : State) (since : Nat) : (c.keys s since).Nodup := List.nodup_range.filter _

/-! ## The parts -/

/-- The driver's own numbers. -/
structure Small (c : Config) (s : State) : Prop where
  /-- The next answer is one of the queue. -/
  head : s.head < c.depth
  /-- And its sign is a bit. -/
  turn : s.turn ≤ 1
  /-- So is the next place. -/
  tail : s.tail < c.depth
  /-- The buffers were all free when a ticket was given out that is not in the future. -/
  young : s.since ≤ s.serial ∧ s.serial ≤ many
  /-- Marks are those of tickets that were given out. -/
  marks : ∀ key, (s.slots key).mark ≤ s.serial
  /-- A request never moves more than 1 MiB. -/
  most : s.most ≤ 2 ^ 20
  /-- Requests are open only while the controller runs, or until it has stopped. -/
  idle : s.phase ≠ halting → s.phase ≠ running → ∀ key, ¬ Open c s key
  /-- None has to be over before the driver looks. -/
  dues : s.phase = running → ∀ key, Open c s key → s.due ≤ (s.slots key).due

/-- What the registers hold. -/
structure Regs (c : Config) (s : State) (t : Trace) : Prop where
  /-- The controller stands still, or was told to. -/
  halted : s.phase ≠ enabling → s.phase ≠ asking → s.phase ≠ running → Halted t
  /-- It has the admin commands up to the one that the driver waits for. -/
  bell0 : s.phase ≠ running → ∀ v, Bell t (c.chip.tail 0) v → v = if s.phase = asking then number s.step + 1 else 0
  /-- And the requests up to the next place. -/
  bell1 : ∀ v, Bell t (c.chip.tail 1) v → v = if s.phase = running then s.tail else 0

/-- Where the controller can be, and that the driver wrote nothing under its eyes. -/
structure Where (c : Config) (s : State) (t : Trace) : Prop where
  /-- No store was where it is at work. -/
  careful : t.Kept (hardware c.chip).Careful
  /-- It has only the commands of open requests. -/
  one : ∀ a, (hardware c.chip).At t (.command 1 a) → ∃ key, Open c s key ∧ a = c.queue + 64 * key
  /-- And the admin commands that it was given. -/
  zero : ∀ a, (hardware c.chip).At t (.command 0 a) → ∃ i, i < 5 ∧ a = c.adminQueue + 64 * i ∧ s.phase ≠ enabling ∧
    (s.phase = asking → i ≤ number s.step)
  /-- While the driver writes what the controller reads at its start, it is nowhere. -/
  away : s.phase = filling ∨ s.phase = resting ∨ s.phase = clearing → (hardware c.chip).Away t

/-- What was done and said at the start. -/
structure Talk (c : Config) (s : State) (t : Trace) : Prop where
  /-- The lists are filled first of all. -/
  tables : if s.phase = filling then s.step ≤ 64 * c.tables ∧ TabledTo c t s.step else Tabled c t
  /-- So many answers are cleared. -/
  clears : s.phase = clearing → s.step ≤ 4 + c.depth / 4
  /-- The controller has the admin queue. -/
  admin : s.phase = enabling ∨ s.phase = asking → (hardware c.chip).Follows t (.queue 0 c.adminQueue 16)
  /-- It was asked what its disk is. -/
  page : s.phase = asking → 2 ≤ s.step → (hardware c.chip).Follows t (.page c.space)
  /-- It has the queue of answers. -/
  answers : s.phase = asking ∧ 6 ≤ s.step ∨ s.phase = running → (hardware c.chip).Follows t (.answers c.done c.depth)
  /-- The steps of the talk. -/
  steps : s.phase = asking → s.step < 8
  /-- The number of the format was read. -/
  reading : s.phase = asking → s.step = 4 → ∃ words, .load c.space words 0 ∈ t ∧ bits (words.getD 6 0) 16 4 = s.found
  /-- And the format is the caller's. -/
  formatted : s.phase = asking ∧ 5 ≤ s.step ∨ s.phase = running → Formatted c t

/-- The word of an answer that has its sign. -/
def Config.sign (c : Config) (i : Nat) : Nat := c.done + 16 * i + 12

/-- What the driver saw last where the answers are. The new ones have another sign than the old ones. -/
def Seens (c : Config) (s : State) (t : Trace) : Prop := ∀ i, i < c.depth →
  (s.phase = clearing → 16 * i + 256 < 64 * s.step → Seen t (c.sign i) 0) ∧
  (s.phase = enabling ∨ s.phase = asking → Seen t (c.sign i) 0) ∧
  (s.phase = running → ∃ v, Seen t (c.sign i) v ∧ (bit v 16 = true ↔ (i < s.head ↔ s.turn = 1)))

/-- An open request, and its loan. -/
structure Lent (c : Config) (t : Trace) (s : State) (key : Nat) (y : Loan Job) : Prop where
  /-- The mark is that of the ticket. -/
  ticket : (s.slots key).mark = y.ticket + 1
  /-- It was taken before now. -/
  before : y.trace <:+ t
  /-- It fits. -/
  fit : Fit c y.request
  /-- It has to be over in time. -/
  due : (s.slots key).due ≤ y.time + c.limit
  /-- Its buffer is known. -/
  buffer : y.request.buffers = [⟨(s.slots key).start, (s.slots key).length⟩] ∨ y.request.buffers = [] ∧ (s.slots key).length = 0
  /-- And its command is in the queue. -/
  sent : Sent t (c.queue + 64 * key) (at_ (c.words key y.request))

/-- What holds between two calls, whatever was read. -/
structure Most (c : Config) (s : State) (t : Trace) (time : Nat) (loans : Loans Job) : Prop where
  /-- The driver knows the time. -/
  now : s.now = time
  /-- The rules of the main theorem were kept. -/
  kept : t.Kept (Allows c)
  /-- Its numbers. -/
  small : Small c s
  /-- The registers. -/
  regs : Regs c s t
  /-- Where the controller is. -/
  places : Where c s t
  /-- What was said. -/
  talk : Talk c s t
  /-- An open request is a loan. The caller was told that it is over if the controller is to stop. -/
  open_ : ∀ key, Open c s key → ∃ y, loans key = some y ∧ y.over = decide (s.phase = halting) ∧ Lent c t s key y
  /-- There are no others. -/
  shut : ∀ key, ¬ Open c s key → loans key = none

/-- What holds between two calls. -/
structure Good (c : Config) (s : State) (t : Trace) (time : Nat) (loans : Loans Job) : Prop where
  /-- Nearly everything. -/
  most : Most c s t time loans
  /-- And what was seen of the answers. -/
  seens : Seens c s t

/-- What the whole memory of the driver means. -/
structure Inv (c : Config) (s : State) (t : Trace) (time : Nat) (said : List (Said Job)) (loans : Loans Job) : Prop where
  /-- Most of it. -/
  good : Good c s t time loans
  /-- The news. -/
  book : ∃ n, n ≤ s.serial ∧ Book driver c said n loans
  /-- No request was taken before the disk said what it is. -/
  formatted : ∀ t' n k q, ⟨t', n, .accepted k q⟩ ∈ said → Formatted c t'

/-- The step says what follows, and leaves the driver in order. `t` is the trace with what it was told, and `s` the state
before. -/
def Goes (c : Config) (s : State) (t : Trace) (time : Nat) (loans : Loans Job) (a : Answer) : Prop :=
  ∀ n, n ≤ s.serial → ∃ n' loans', Says c t time n loans a.2.2 n' loans' ∧ n' ≤ a.1.serial ∧ Good c a.1 (added a.2.1 ++ t) time loans' ∧
    ∀ k q, .accepted k q ∈ a.2.2 → Formatted c t

variable {c : Config} {s s' : State} {t t' : Trace} {time : Nat} {loans : Loans Job} {P : Nat → Prop}

/-! ## What does not disturb -/

theorem Lent.over {key : Nat} {y : Loan Job} (h : Lent c t s key y) (k : Over c P t t') (hk : key < c.depth) (hp : ¬ P key)
    (e : s'.slots key = s.slots key) : Lent c t' s' key y :=
  ⟨by rw [e]; exact h.ticket, h.before.trans k.more, h.fit, by rw [e]; exact h.due, by rw [e]; exact h.buffer, k.sents key hk hp _ h.sent⟩

/-- The same requests are open. -/
structure Same (s s' : State) : Prop where
  /-- Their places. -/
  slots : s'.slots = s.slots
  /-- Those that are old. -/
  since : s'.since = s.since
  /-- The tickets. -/
  serial : s'.serial = s.serial

theorem Same.open_ (e : Same s s') (key : Nat) : Open c s' key ↔ Open c s key := by
  unfold Open State.Taken; rw [e.slots, e.since]

/-- **The same requests are open, and none is at a place that was written.** -/
theorem Most.moves (g : Most c s t time loans) (k : Over c P t t') (hp : ∀ key, Open c s key → ¬ P key) (e : Same s s') {time' : Nat}
    (hn : s'.now = time') (over : s'.phase = halting ↔ s.phase = halting) (small : Small c s')
    (regs : Regs c s' t') (places : Where c s' t') (talk : Talk c s' t') : Most c s' t' time' loans where
  now := hn
  kept := k.kept g.kept
  small := small
  regs := regs
  places := places
  talk := talk
  open_ key h := by
    have h := (e.open_ key).mp h
    obtain ⟨y, h1, h2, h3⟩ := g.open_ key h
    exact ⟨y, h1, by rw [h2]; exact decide_eq_decide.mpr over.symm, h3.over k h.1 (hp key h) (by rw [e.slots])⟩
  shut key h := g.shut key fun x => h ((e.open_ key).mpr x)

/-- The state says the same of the controller. -/
structure Still (s s' : State) : Prop extends Same s s' where
  /-- The phase. -/
  phase : s'.phase = s.phase
  /-- Its step. -/
  step : s'.step = s.step
  /-- What was found. -/
  found : s'.found = s.found
  /-- The next answer. -/
  head : s'.head = s.head
  /-- Its sign. -/
  turn : s'.turn = s.turn
  /-- The next place. -/
  tail : s'.tail = s.tail

/-- **Only what no fact is about has changed.** -/
theorem Most.calm (g : Most c s t time loans) (e : Still s s') {time' : Nat} (hn : s'.now = time') (hm : s'.most ≤ 2 ^ 20)
    (hd : s'.phase = running → ∀ key, Open c s key → s'.due ≤ (s.slots key).due) : Most c s' t time' loans := by
  have o : ∀ key, Open c s' key ↔ Open c s key := e.open_
  refine g.moves (P := fun _ => False) .rfl (fun _ _ => id) e.toSame hn (by rw [e.phase]) ?_ ?_ ?_ ?_
  · exact { head := by rw [e.head]; exact g.small.head
            turn := by rw [e.turn]; exact g.small.turn
            tail := by rw [e.tail]; exact g.small.tail
            young := by rw [e.since, e.serial]; exact g.small.young
            marks := by rw [e.slots, e.serial]; exact g.small.marks
            most := hm
            idle := fun h h' key x => g.small.idle (e.phase ▸ h) (e.phase ▸ h') key ((o key).mp x)
            dues := fun h key x => by rw [e.slots]; exact hd h key ((o key).mp x) }
  · exact ⟨by rw [e.phase]; exact g.regs.halted, by rw [e.phase, e.step]; exact g.regs.bell0, by rw [e.phase, e.tail]; exact g.regs.bell1⟩
  · refine ⟨g.places.careful, fun a h => ?_, by rw [e.phase, e.step]; exact g.places.zero, by rw [e.phase]; exact g.places.away⟩
    obtain ⟨key, x, h⟩ := g.places.one a h
    exact ⟨key, (o key).mpr x, h⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := g.talk
    constructor <;> simp only [e.phase, e.step, e.found] <;> assumption

theorem Seens.calm (h : Seens c s t) (e : Still s s') : Seens c s' t := by
  unfold Seens at *; simp only [e.phase, e.step, e.head, e.turn]; exact h

theorem Good.calm (g : Good c s t time loans) (e : Still s s') (hn : s'.now = s.now) (hm : s'.most ≤ 2 ^ 20) (hd : s'.due = s.due) :
    Good c s' t time loans :=
  ⟨g.most.calm e (hn.trans g.most.now) hm fun h key x => by rw [hd]; exact g.most.small.dues (e.phase ▸ h) key x, g.seens.calm e⟩

/-! ## What was read -/

/-- **An answer to a question,** or a value that nobody asked for. -/
theorem Most.told (z : c.Sizes) (g : Most c s t time loans) {e : Event} (h : (∃ r v, e = .read r v) ∨ ∃ a ws f, e = .load a ws f) :
    Most c s (e :: t) time loans := by
  have ha : Allows c e t := by rcases h with ⟨r, v, rfl⟩ | ⟨a, ws, f, rfl⟩ <;> trivial
  have o : Over c (fun _ => False) t (e :: t) := by
    rcases h with ⟨r, v, rfl⟩ | ⟨a, ws, f, rfl⟩
    · exact over_read z
    · exact over_load z
  have k := o.kept g.kept
  have nw : ∀ r v, e ≠ .write r v := by rcases h with ⟨r, v, rfl⟩ | ⟨a, ws, f, rfl⟩ <;> exact nofun
  have hb : ∀ r v, Bell (e :: t) r v → Bell t r v := by
    rcases h with ⟨r, v, rfl⟩ | ⟨a, ws, f, rfl⟩
    · exact fun _ _ h => bell_read.mp h
    · exact fun _ _ h => bell_load.mp h
  have before : ∀ {n a}, (hardware c.chip).At (e :: t) (.command n a) → (hardware c.chip).At t (.command n a) := fun x =>
    (at_before z k (fun _ _ => nw _ _) x).1
  have more : ∀ {p : Place}, (hardware c.chip).Follows t p → (hardware c.chip).Follows (e :: t) p := fun f => .stays e f
  refine g.moves o (fun _ _ => id) ⟨rfl, rfl, rfl⟩ g.now .rfl g.small ?_ ?_ ?_
  · exact ⟨fun h1 h2 h3 => (g.regs.halted h1 h2 h3).more fun v => nw _ _, fun h v x => g.regs.bell0 h v (hb _ _ x),
      fun v x => g.regs.bell1 v (hb _ _ x)⟩
  · refine ⟨⟨?_, g.places.careful⟩, fun a x => g.places.one a (before x), fun a x => g.places.zero a (before x), fun h1 => ?_⟩
    · rcases h with ⟨r, v, rfl⟩ | ⟨a, ws, f, rfl⟩ <;> trivial
    · refine away_more (g.places.away h1) ((g.regs.halted ?_ ?_ ?_).more fun v => nw _ _) <;>
        rcases h1 with h1 | h1 | h1 <;> rw [h1] <;> decide
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := g.talk
    refine ⟨?_, t2, fun h => more (t3 h), fun h h' => more (t4 h h'), fun h => more (t5 h), t6, fun h h' => ?_, fun h => ?_⟩
    · split at t1
      · next h => rw [ite_eq_left h]; exact ⟨t1.1, o.tabled _ t1.2⟩
      · next h => rw [ite_eq_right h]; exact o.tabled _ t1
    · obtain ⟨words, h1, h2⟩ := t7 h h'
      exact ⟨words, .tail _ h1, h2⟩
    · obtain ⟨page, words, format, h1, h2, h3, h4⟩ := t8 h
      exact ⟨page, words, format, more h1, .tail _ h2, .tail _ h3, h4⟩

/-- Reading a register says nothing of the answers in memory. -/
theorem Good.reads (z : c.Sizes) (g : Good c s t time loans) (r v : Nat) : Good c s (.read r v :: t) time loans :=
  ⟨g.most.told z (.inl ⟨r, v, rfl⟩), g.seens⟩

/-- Where no fact is about the answers, anything may be read. -/
theorem seens_none (h : s.phase ≠ clearing) (h1 : s.phase ≠ enabling) (h2 : s.phase ≠ asking) (h3 : s.phase ≠ running) : Seens c s t :=
  fun _ _ => ⟨fun x => absurd x h, fun x => (x.elim h1 h2).elim, fun x => absurd x h3⟩

/-- Reading elsewhere does not touch them. -/
theorem Seens.loads (h : Seens c s t) {a f : Nat} {ws : List Nat} (ap : a + 4 * ws.length ≤ c.done ∨ c.done + 16 * c.depth ≤ a) :
    Seens c s (.load a ws f :: t) := by
  have go : ∀ {i v}, i < c.depth → Seen t (c.sign i) v → Seen (.load a ws f :: t) (c.sign i) v := fun hi x =>
    seen_more x fun a' ws' l' e => by
      rcases e with e | e <;> cases e
      unfold Config.sign; omega
  intro i hi
  obtain ⟨h1, h2, h3⟩ := h i hi
  exact ⟨fun x y => go hi (h1 x y), fun x => go hi (h2 x), fun x => (h3 x).imp fun v y => ⟨go hi y.1, y.2⟩⟩

/-! ## Answers without news -/

/-- No news. -/
theorem goes_acts {l : List Action} (g : Good c s' (added l ++ t) time loans) (hs : s'.serial = s.serial) : Goes c s t time loans (s', l, []) :=
  fun n hn => ⟨n, loans, .nil, by simp only [hs]; exact hn, g, nofun⟩

/-- And nothing told to the controller. -/
theorem goes_same {l : List Action} (g : Good c s' t time loans) (h : added l = []) (hs : s'.serial = s.serial) :
    Goes c s t time loans (s', l, []) := goes_acts (by rw [h]; exact g) hs

/-- The state before matters only by its tickets. -/
theorem Goes.from (hs : s'.serial = s.serial) {a : Answer} (h : Goes c s' t time loans a) : Goes c s t time loans a := by
  unfold Goes at *; rw [hs] at h; exact h

theorem Good.quiets (g : Good c s t time loans) : Goes c s t time loans (quiet s) := goes_same g rfl rfl

end OdoDrive.Nvme
