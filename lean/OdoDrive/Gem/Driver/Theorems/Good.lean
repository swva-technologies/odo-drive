-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Theorems.Trace

/-!
# What the GEM driver knows between two calls

`Good` ties the driver's memory to what happened and to the loans that are open. A request to receive is the loan with the
number of its descriptor, and a request to send that with 256 more.
-/

namespace OdoDrive.Gem

/-- The driver of the promises. -/
abbrev driver : Driver := port.driver

/-- This news follows, and changes the loans in this way. -/
abbrev Says (c : Config) := OdoDrive.Says driver c

/-! ## Rings -/

/-- Place `i` of a ring of this size is one of the `count` that begin at `first`. -/
def Waits (first count size i : Nat) : Prop :=
  i < size ∧ (first ≤ i ∧ i < first + count ∨ i < first ∧ i + size < first + count)

theorem waits_iff {first count size i : Nat} (hf : first < size) (hc : count ≤ size) :
    Waits first count size i ↔ ∃ j, j < count ∧ i = round (first + j) size := by
  unfold Waits round
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨i - first, by omega, by split <;> omega⟩
    · exact ⟨i + size - first, by omega, by split <;> omega⟩
  · rintro ⟨j, hj, rfl⟩
    split <;> omega

theorem round_lt {first j size : Nat} (hf : first < size) (hj : j ≤ size) : round (first + j) size < size := by
  unfold round; split <;> omega

/-- The request with this number is open. -/
def Open (c : Config) (s : State) (key : Nat) : Prop :=
  key < 256 ∧ Waits s.receive s.receiving c.receives key ∨ 256 ≤ key ∧ Waits s.send s.sending c.sends (key - 256)

/-- Its descriptor. -/
def Config.at_ (c : Config) (key : Nat) : Nat := if key < 256 then key else c.receives + (key - 256)

/-- The numbers of so many requests to receive and to send, the oldest first. -/
def keys (c : Config) (s : State) (receiving sending : Nat) : List Nat :=
  (List.range receiving).map (fun i => round (s.receive + i) c.receives) ++
    (List.range sending).map fun i => 256 + round (s.send + i) c.sends

theorem tickets_keys (c : Config) (s : State) (a b : Nat) : tickets c s a b = (keys c s a b).map fun k => (s.slots k).ticket := by
  unfold tickets keys; rw [List.map_append, List.map_map, List.map_map]; rfl

/-! ## The invariant -/

/-- What is asked for, and what is in the descriptor. -/
def Asked (c : Config) (t : Trace) (key : Nat) (x : Slot) (y : Loan Job) : Prop :=
  if key < 256 then
    y.request = .receive (c.share x.share) ∧
      ∃ w, (w = 0 ∨ w = 2) ∧ Holds c t (c.at_ key) (low (c.share x.share).start + w) 0 (high (c.share x.share).start)
  else ∃ b w, y.request = .send b ∧
    ((c.share x.share).start ≤ b.start ∧ b.start + b.length ≤ (c.share x.share).start + c.buffer) ∧
    (14 ≤ b.length ∧ b.length ≤ 1514) ∧ x.length = b.length ∧ x.due ≤ y.time + c.limit ∧
    (bit w 31 = false ∧ bits w 0 14 = b.length) ∧ Holds c t (c.at_ key) (low b.start) w (high b.start)

/-- An open request, and its loan. -/
structure Lent (c : Config) (t : Trace) (s : State) (key : Nat) (y : Loan Job) : Prop where
  /-- The ticket is the loan's. -/
  ticket : (s.slots key).ticket = y.ticket
  /-- It was taken before now. -/
  before : y.trace <:+ t
  /-- It has a share, which is marked. -/
  share : (s.slots key).share < c.shares ∧ s.marks (s.slots key).share = (s.slots key).ticket + 1
  /-- It was taken since the buffers were all free. -/
  young : s.since ≤ (s.slots key).ticket ∧ (s.slots key).ticket < s.serial
  /-- Its request. -/
  asked : Asked c t key (s.slots key) y

/-- The controller was told to stop. -/
structure Stops (s : State) (t : Trace) : Prop where
  /-- It was. -/
  told : ∀ v, Register t control v → v = talks
  /-- And it has shown that it knows. -/
  knows : s.step = 1 → .read control talks ∈ t.takeWhile fun e => e != .write control talks

/-- What holds between two calls. -/
structure Good (c : Config) (s : State) (t : Trace) (time : Nat) (loans : Loans Job) : Prop where
  /-- The driver knows the time. -/
  now : s.now = time
  /-- The rules of the main theorem were kept. -/
  kept : t.Kept (Allows c)
  /-- What the controller said of itself was read. -/
  told : Told c t
  /-- The places in the rings are places. -/
  small : (s.receive < c.receives ∧ s.receiving ≤ c.receives) ∧ s.send < c.sends ∧ s.sending ≤ c.sends
  /-- The buffers were all free when a ticket was given out that is not in the future. -/
  young : s.since ≤ s.serial
  /-- Requests are open only while the controller runs, or until it has stopped. -/
  idle : s.phase ≠ halting → s.phase ≠ running → s.receiving = 0 ∧ s.sending = 0
  /-- A controller that is to stop was told so. -/
  stops : s.phase = halting → Stops s t
  /-- The descriptors are filled from the first on. -/
  partly : s.phase = filling → s.step ≤ c.entries ∧ FilledTo c t s.step
  /-- And so are the registers. -/
  pointed : s.phase = pointing → (s.step ≤ c.queues + 1 ∧ Filled c t) ∧ (s.step ≤ c.queues → ∀ q, q < s.step → Aims c t (receiveRing q) ∧ Aims c t (transmitRing q)) ∧
    (s.step = c.queues + 1 → Aimed c t)
  /-- A controller that runs has all it needs. -/
  runs : s.phase = running → Set c t
  /-- An open request is a loan. The caller was told that it is over if the controller is to stop. -/
  open_ : ∀ key, Open c s key → ∃ y, loans key = some y ∧ y.over = decide (s.phase = halting) ∧ Lent c t s key y
  /-- There are no others. -/
  shut : ∀ key, ¬ Open c s key → loans key = none
  /-- Two requests have two tickets. -/
  differ : ∀ k k', Open c s k → Open c s k' → (s.slots k).ticket = (s.slots k').ticket → k = k'
  /-- The oldest frame has to be sent first. -/
  dues : ∀ i j, i ≤ j → j < s.sending → (s.slots (256 + round (s.send + i) c.sends)).due ≤ (s.slots (256 + round (s.send + j) c.sends)).due ∧
    (s.slots (256 + round (s.send + j) c.sends)).due ≤ later s.now c.limit

/-- What the whole memory of the driver means. -/
structure Inv (c : Config) (s : State) (t : Trace) (time : Nat) (said : List (Said Job)) (loans : Loans Job) : Prop where
  /-- Most of it. -/
  good : Good c s t time loans
  /-- The news. -/
  book : ∃ n, n ≤ s.serial ∧ Book driver c said n loans

/-- The step says what follows, and leaves the driver in order. `t` is the trace with what it was told. -/
def Goes (c : Config) (t : Trace) (time n : Nat) (loans : Loans Job) (a : Answer) : Prop :=
  ∃ n' loans', Says c t time n loans a.2.2 n' loans' ∧ (n ≤ a.1.serial → n' ≤ a.1.serial) ∧
    Good c a.1 (added a.2.1 ++ t) time loans'

variable {c : Config} {s : State} {t t' : Trace} {time n : Nat} {loans : Loans Job}

/-! ## Which requests are open -/

theorem Good.mem_keys (g : Good c s t time loans) (z : c.Sizes) (key : Nat) :
    key ∈ keys c s s.receiving s.sending ↔ Open c s key := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := g.small
  have hc := z.counts
  unfold keys Open
  rw [waits_iff h1 h2, waits_iff h3 h4]
  simp only [List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · have := round_lt h1 (j := j) (by omega); exact .inl ⟨by omega, j, hj, rfl⟩
    · exact .inr ⟨by omega, j, hj, by omega⟩
  · rintro (⟨_, j, hj, e⟩ | ⟨_, j, hj, e⟩)
    · exact .inl ⟨j, hj, e.symm⟩
    · exact .inr ⟨j, hj, by omega⟩

theorem nodup_map {f : Nat → Nat} {n : Nat} (h : ∀ i j, i < n → j < n → f i = f j → i = j) : ((List.range n).map f).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih fun i j hi hj => h i j (by omega) (by omega), by simp, ?_⟩
    intro a ha b hb e
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    simp at hb; subst hb
    have := h i n (by omega) (by omega) e; omega

theorem Good.nodup (g : Good c s t time loans) (z : c.Sizes) : (keys c s s.receiving s.sending).Nodup := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := g.small
  have hc := z.counts
  have inj : ∀ {f size i j : Nat}, f < size → i < size → j < size → round (f + i) size = round (f + j) size → i = j := by
    intro f size i j _ _ _; unfold round; split <;> split <;> omega
  unfold keys
  rw [List.nodup_append]
  refine ⟨nodup_map fun i j hi hj e => inj h1 (by omega) (by omega) e, nodup_map fun i j hi hj e => inj h3 (by omega) (by omega) (by omega), ?_⟩
  intro a ha b hb e
  simp only [List.mem_map, List.mem_range] at ha hb
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  have := round_lt h1 (j := i) (by omega); omega

theorem at_small (z : c.Sizes) {key : Nat} (h : Open c s key) : c.at_ key < c.receives + c.sends ∧ (key < 256 ↔ c.at_ key < c.receives) := by
  have := z.counts
  unfold Open Waits at h; unfold Config.at_
  split <;> omega

theorem at_inj (z : c.Sizes) {k k' : Nat} (h : Open c s k) {s' : State} (h' : Open c s' k') (e : c.at_ k = c.at_ k') : k = k' := by
  have a := (at_small z h).2
  rw [e] at a
  have b := a.trans (at_small z h').2.symm
  clear a
  unfold Config.at_ at e
  split at e <;> split at e <;> omega

/-- Without requests in the rings none is open. -/
theorem open_empty {s' : State} (h : s'.receiving = 0 ∧ s'.sending = 0)
    (hr : s'.receive < c.receives) (hs : s'.send < c.sends) (key : Nat) : ¬ Open c s' key := by
  unfold Open Waits; omega

/-! ## All requests at once -/

/-- The loans when these requests are over. -/
def ended (ks : List Nat) (loans : Loans Job) : Loans Job :=
  fun k => if k ∈ ks then (loans k).map (fun y => { y with over := true }) else loans k

/-- The loans when the buffers of these requests are back. -/
def cleared (ks : List Nat) (loans : Loans Job) : Loans Job := fun k => if k ∈ ks then none else loans k

/-- Every request in a list is over. -/
theorem says_over (f : Nat → Nat) : ∀ (ks : List Nat) (loans : Loans Job), ks.Nodup →
    (∀ k ∈ ks, ∃ y, loans k = some y ∧ y.over = false ∧ f k = y.ticket) →
    Says c t time n loans (ks.map fun k => .finished (f k) none) n (ended ks loans)
  | [], loans, _, _ => by unfold ended; simp only [List.not_mem_nil, ite_false, List.map_nil]; exact .nil
  | k :: ks, loans, nd, h => by
    obtain ⟨y, h1, h2, h3⟩ := h k (.head _)
    obtain ⟨nk, nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, h3]
    refine .ends (d := driver) k y none h1 h2 nofun ?_
    have r := says_over f ks (loans.set k (some { y with over := true })) nd fun j hj => by
      obtain ⟨x, hx⟩ := h j (.tail _ hj)
      exact ⟨x, by rw [Loans.set_other _ _ (show j ≠ k from fun e => nk (e ▸ hj))]; exact hx⟩
    refine Eq.mp ?_ r
    congr 1
    funext j
    unfold ended
    by_cases e : j = k
    · subst e; simp [nk, Loans.set_self, h1]
    · simp only [List.mem_cons, e, false_or, Loans.set_other _ _ e]

/-- The buffers of every request in a list come back. -/
theorem says_back (f : Nat → Nat) : ∀ (ks : List Nat) (loans : Loans Job), ks.Nodup →
    (∀ k ∈ ks, ∃ y, loans k = some y ∧ y.over = true ∧ f k = y.ticket ∧ y.Free driver c t) →
    Says c t time n loans (ks.map fun k => .returned (f k)) n (cleared ks loans)
  | [], loans, _, _ => by unfold cleared; simp only [List.not_mem_nil, ite_false, List.map_nil]; exact .nil
  | k :: ks, loans, nd, h => by
    obtain ⟨y, h1, h2, h3, h4⟩ := h k (.head _)
    obtain ⟨nk, nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, h3]
    refine .returns (d := driver) k y h1 h2 h4 ?_
    have r := says_back f ks (loans.set k none) nd fun j hj => by
      obtain ⟨x, hx⟩ := h j (.tail _ hj)
      exact ⟨x, by rw [Loans.set_other _ _ (show j ≠ k from fun e => nk (e ▸ hj))]; exact hx⟩
    refine Eq.mp ?_ r
    congr 1
    funext j
    unfold cleared
    by_cases e : j = k
    · subst e; simp [Loans.set_self]
    · simp only [List.mem_cons, e, false_or, Loans.set_other _ _ e]

/-- The controller has shown right now that it is done with these buffers. -/
theorem free_now {x : Loan Job} {e : Event} {t : Trace} (h : x.trace <:+ t)
    (d : ∀ s ∈ driver.buffers x.request, hardware.Done e t s) : x.Free driver c (e :: t) :=
  fun s hs => ⟨[], e, t, rfl, h, d s hs, nofun⟩

/-! ## What does not disturb -/

/-- The parts of the state that say which requests are open. -/
structure Same (s s' : State) : Prop where
  /-- The oldest to receive. -/
  receive : s'.receive = s.receive
  /-- How many. -/
  receiving : s'.receiving = s.receiving
  /-- The oldest to send. -/
  send : s'.send = s.send
  /-- How many. -/
  sending : s'.sending = s.sending
  /-- The requests. -/
  slots : s'.slots = s.slots
  /-- The marks. -/
  marks : s'.marks = s.marks
  /-- The tickets. -/
  serial : s'.serial = s.serial
  /-- Those that are old. -/
  since : s'.since = s.since

theorem Same.rfl : Same s s := ⟨_root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl⟩

theorem Same.open_ {s' : State} (h : Same s s') (key : Nat) : Open c s' key ↔ Open c s key := by
  unfold Open; rw [h.receive, h.receiving, h.send, h.sending]

variable {P : Nat → Prop}

theorem Asked.keeps {key : Nat} {x : Slot} {y : Loan Job} (h : Asked c t key x y) (k : Keeps c P t t') (hp : ¬ P (c.at_ key)) :
    Asked c t' key x y := by
  unfold Asked at *
  split at h
  · next e =>
    rw [ite_eq_left e]
    obtain ⟨h1, w, h2, h3⟩ := h
    exact ⟨h1, w, h2, k.holds _ _ _ _ hp h3⟩
  · next e =>
    rw [ite_eq_right e]
    obtain ⟨b, w, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨b, w, h1, h2, h3, h4, h5, h6, k.holds _ _ _ _ hp h7⟩

theorem Lent.keeps {s' : State} {key : Nat} {y : Loan Job} (h : Lent c t s key y) (e : Same s s') (k : Keeps c P t t')
    (hp : ¬ P (c.at_ key)) : Lent c t' s' key y := by
  refine ⟨?_, h.before.trans k.more, ?_, ?_, ?_⟩
  · rw [e.slots]; exact h.ticket
  · rw [e.slots, e.marks]; exact h.share
  · rw [e.slots, e.since, e.serial]; exact h.young
  · rw [e.slots]; exact h.asked.keeps k hp

theorem later_mono {a b w : Nat} (h : a ≤ b) : later a w ≤ later b w := by unfold later; omega
theorem later_le (a w : Nat) : later a w ≤ a + w := Nat.min_le_left _ _

/-- **Nothing but fine actions happened,** in descriptors that no request needs, and the driver is in this phase now. -/
theorem Good.moves (g : Good c s t time loans) (k : Keeps c P t t') (hp : ∀ key, Open c s key → ¬ P (c.at_ key)) {s' : State}
    (e : Same s s') {time' : Nat} (hn : s'.now = time') (ht : time ≤ time') (over : s'.phase = halting ↔ s.phase = halting)
    (idle : s'.phase ≠ halting → s'.phase ≠ running → s.receiving = 0 ∧ s.sending = 0) (stops : s'.phase = halting → Stops s' t')
    (partly : s'.phase = filling → s'.step ≤ c.entries ∧ FilledTo c t' s'.step)
    (pointed : s'.phase = pointing → (s'.step ≤ c.queues + 1 ∧ Filled c t') ∧
      (s'.step ≤ c.queues → ∀ q, q < s'.step → Aims c t' (receiveRing q) ∧ Aims c t' (transmitRing q)) ∧ (s'.step = c.queues + 1 → Aimed c t'))
    (runs : s'.phase = running → Set c t') : Good c s' t' time' loans where
  now := hn
  kept := k.kept g.kept
  told := k.told g.told
  small := by rw [e.receive, e.receiving, e.send, e.sending]; exact g.small
  young := by rw [e.since, e.serial]; exact g.young
  idle h h' := by rw [e.receiving, e.sending]; exact idle h h'
  stops := stops
  partly := partly
  pointed := pointed
  runs := runs
  open_ key h := by
    have h := (e.open_ key).mp h
    obtain ⟨y, h1, h2, h3⟩ := g.open_ key h
    exact ⟨y, h1, by rw [h2]; exact decide_eq_decide.mpr over.symm, h3.keeps e k (hp key h)⟩
  shut key h := g.shut key fun x => h ((e.open_ key).mpr x)
  differ k k' h h' := by rw [e.slots]; exact g.differ k k' ((e.open_ k).mp h) ((e.open_ k').mp h')
  dues i j hij hj := by
    rw [e.sending] at hj
    rw [e.slots, e.send, hn]
    have := g.dues i j hij hj
    refine ⟨this.1, Nat.le_trans this.2 (later_mono ?_)⟩
    rw [g.now]; exact ht

/-- The same in the same phase, if the controller was not told anything in a phase in which it is to stop. -/
theorem Good.stays (g : Good c s t time loans) (k : Keeps c P t t') (hp : ∀ key, Open c s key → ¬ P (c.at_ key)) {s' : State}
    (e : Same s s') {time' : Nat} (hn : s'.now = time') (ht : time ≤ time') (hs : s'.phase = s.phase ∧ s'.step = s.step)
    (quiet : s.phase = halting → Stops s t → Stops s t') : Good c s' t' time' loans := by
  refine g.moves k hp e hn ht (by rw [hs.1]) (by rw [hs.1]; exact g.idle) ?_ ?_ ?_ ?_ <;> rw [hs.1] <;> intro h
  · have := quiet h (g.stops h); exact ⟨this.told, by rw [hs.2]; exact this.knows⟩
  · rw [hs.2]; exact ⟨(g.partly h).1, k.filled _ (g.partly h).2⟩
  · rw [hs.2]
    obtain ⟨h1, h2, h3⟩ := g.pointed h
    exact ⟨⟨h1.1, k.filled _ h1.2⟩, fun hq q hs => ⟨k.aims _ (h2 hq q hs).1, k.aims _ (h2 hq q hs).2⟩, fun hq r => k.aims r (h3 hq r)⟩
  · exact k.set (g.runs h)

/-- What was read tells nothing to the controller. -/
theorem Stops.reads (h : Stops s t) (r v : Nat) : Stops s (.read r v :: t) := by
  refine ⟨fun w hw => h.told w (register_read.mp hw), fun hs => ?_⟩
  rw [List.takeWhile_cons]
  simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
  exact .tail _ (h.knows hs)

theorem Stops.loads (h : Stops s t) (a f : Nat) (ws : List Nat) : Stops s (.load a ws f :: t) := by
  refine ⟨fun w hw => h.told w (register_load.mp hw), fun hs => ?_⟩
  rw [List.takeWhile_cons]
  simp only [bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
  exact .tail _ (h.knows hs)

theorem Good.reads (g : Good c s t time loans) (r v : Nat) : Good c s (.read r v :: t) time loans :=
  g.stays (P := fun _ => False) keeps_read (fun _ _ => id) .rfl g.now (Nat.le_refl _) ⟨rfl, rfl⟩ fun _ h => h.reads r v

theorem Good.loads (g : Good c s t time loans) (a f : Nat) (ws : List Nat) : Good c s (.load a ws f :: t) time loans :=
  g.stays (P := fun _ => False) keeps_load (fun _ _ => id) .rfl g.now (Nat.le_refl _) ⟨rfl, rfl⟩ fun _ h => h.loads a f ws

end OdoDrive.Gem
