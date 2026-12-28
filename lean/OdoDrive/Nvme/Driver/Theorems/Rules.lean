-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Theorems
import OdoDrive.Nvme.Driver.Spec

/-!
# How the NVMe driver keeps its controller inside

The rules that the driver keeps (`rules`), for the general theorem in `OdoDrive.Confined.Theorems`.

The driver writes four things to memory, each always at the same places: the admin commands, the lists of pages, answers that are
cleared, and the commands of requests that fit (`Fit`). It rings a doorbell only for commands that are written, and the
first one for a request only after the lists were written.
-/

namespace OdoDrive.Nvme

/-! ## Registers -/

theorem register_write {t : Trace} {r' v' r v : Nat} :
    Register (.write r' v' :: t) r v ↔ if r' = r then v = v' else Register t r v := by simp [Register, Trace.Register]

@[simp] theorem register_read {t : Trace} {r' v' r v : Nat} :
    Register (.read r' v' :: t) r v ↔ Register t r v := by simp [Register, Trace.Register]

@[simp] theorem register_load {t : Trace} {a f r v : Nat} {ws : List Nat} :
    Register (.load a ws f :: t) r v ↔ Register t r v := by simp [Register, Trace.Register]

@[simp] theorem register_store {t : Trace} {a l r v : Nat} {ws : List Nat} :
    Register (.store a ws l :: t) r v ↔ Register t r v := by simp [Register, Trace.Register]

@[simp] theorem register_board {t : Trace} {r' v' r v : Nat} :
    Register (.board r' v' :: t) r v ↔ Register t r v := by simp [Register, Trace.Register]

theorem bell_write {t : Trace} {r' v' r v : Nat} :
    Bell (.write r' v' :: t) r v ↔ if stops (.write r' v') then v = 0 else if r' = r then v = v' else Bell t r v := by
  simp only [Bell, Trace.Register]

@[simp] theorem bell_read {t : Trace} {r' v' r v : Nat} : Bell (.read r' v' :: t) r v ↔ Bell t r v := by
  simp [Bell, Trace.Register, stops]

@[simp] theorem bell_load {t : Trace} {a f r v : Nat} {ws : List Nat} : Bell (.load a ws f :: t) r v ↔ Bell t r v := by
  simp [Bell, Trace.Register, stops]

@[simp] theorem bell_store {t : Trace} {a l r v : Nat} {ws : List Nat} : Bell (.store a ws l :: t) r v ↔ Bell t r v := by
  simp [Bell, Trace.Register, stops]

@[simp] theorem bell_board {t : Trace} {r' v' r v : Nat} : Bell (.board r' v' :: t) r v ↔ Bell t r v := by
  simp [Bell, Trace.Register, stops]

/-! ## Numbers -/

theorem bit_eq (v n : Nat) : bit v n = decide (v / 2 ^ n % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq

theorem wide_low_high (x : Nat) : wide (low x) (high x) = x := by unfold wide low high; omega

/-- What the configuration gives, in numbers. -/
structure Config.Sizes (c : Config) : Prop where
  /-- The memory for rings begins with a page. -/
  base : c.adminQueue % 4096 = 0
  /-- Six pages and the lists have room. -/
  room : 4096 * (6 + c.tables) ≤ c.memory.grant.rings.length
  /-- The entries of the queues. -/
  depth : c.depth % 16 = 0 ∧ 16 ≤ c.depth ∧ c.depth ≤ 64
  /-- The size of a block. -/
  shift : 9 ≤ c.chip.shift ∧ c.chip.shift ≤ 12
  /-- The distance of the doorbells. -/
  stride : c.chip.stride < 16
  /-- The buffers are one range. -/
  data : c.data % 4096 = 0 ∧ (1 ≤ c.pages ∧ c.pages ≤ 65536) ∧ c.data ≤ 2 ^ 64 - 2 ^ 29 ∧
    ∃ b ∈ c.memory.grant.buffers, b.start = c.data ∧ 4096 * c.pages ≤ b.length
  /-- The controller can use all addresses. -/
  reached : c.adminQueue + c.memory.grant.rings.length ≤ 2 ^ c.chip.reach ∧ c.data + 4096 * c.pages ≤ 2 ^ c.chip.reach
  /-- And they have 64 bits. -/
  top : c.adminQueue + c.memory.grant.rings.length ≤ 2 ^ 64

theorem Config.Valid.sizes {c : Config} (v : c.Valid) : c.Sizes := by
  obtain ⟨b, hb, h1, h2, h3, h4⟩ := v.buffers
  have hd : c.data = b.start := by simp [Config.data, hb]
  have r1 := v.memory.reached c.memory.grant.rings (.head _)
  have r2 := v.memory.reached b (by rw [hb]; exact .tail _ (.head _))
  have top : 2 ^ c.memory.addressBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) v.memory.bits.2
  have re : 2 ^ c.memory.addressBits ≤ 2 ^ c.chip.reach := Nat.pow_le_pow_right (by decide) v.reach
  exact ⟨v.room.2, v.room.1, v.depth, v.shift, v.stride, ⟨by omega, h2, by omega, b, by rw [hb]; exact .head _, hd.symm, h3⟩,
    ⟨by unfold Config.adminQueue; omega, by omega⟩, by unfold Config.adminQueue; omega⟩

/-- Where the parts of the memory for rings are. -/
theorem places (c : Config) : c.adminDone = c.adminQueue + 4096 ∧ c.queue = c.adminQueue + 8192 ∧ c.done = c.adminQueue + 12288 ∧
    c.about = c.adminQueue + 16384 ∧ c.space = c.adminQueue + 20480 ∧ c.table = c.adminQueue + 24576 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The two doorbells for commands. -/
theorem tails (c : Config) : ∃ d, 4 ≤ d ∧ c.chip.tail 0 = 0x1000 ∧ c.chip.tail 1 = 0x1000 + 2 * d ∧
    c.chip.head 0 = 0x1000 + d ∧ c.chip.head 1 = 0x1000 + 3 * d ∧ d = 4 * 2 ^ c.chip.stride := by
  have := Nat.one_le_two_pow (n := c.chip.stride)
  refine ⟨4 * 2 ^ c.chip.stride, by omega, ?_, ?_, ?_, ?_, rfl⟩ <;> simp [Chip.tail, Chip.head]

/-! ## What is written to memory -/

/-- A request that may be written to the queue. -/
def Fit (c : Config) : Job → Prop
  | .read first count b | .write first count b =>
    (1 ≤ count ∧ count ≤ 2048 ∧ b.length = count * 2 ^ c.chip.shift ∧ b.length ≤ 2 ^ 20) ∧
      (c.data ≤ b.start ∧ b.start % 512 = 0 ∧ b.start + b.length ≤ c.data + 4096 * c.pages) ∧ first < 2 ^ 64
  | .flush => True

/-- The words of a list, by their numbers. -/
def at_ (ws : List Nat) (k : Nat) : Nat := ws.getD k 0

theorem sent_same {t : Trace} {a last : Nat} {ws : List Nat} (h : ws.length = 16) : Sent (.store a ws last :: t) a (at_ ws) := by
  intro k hk
  refine wrote_same ?_
  unfold at_; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

theorem sent_other {t : Trace} {a b last : Nat} {ws : List Nat} {w : Nat → Nat} (h : ws.length = 16) (ap : a + 64 ≤ b ∨ b + 64 ≤ a)
    (s : Sent t a w) : Sent (.store b ws last :: t) a w := fun k hk => (wrote_other (by omega)).mpr (s k hk)

/-- What was sent is what is there. -/
theorem Sent.command {t : Trace} {a : Nat} {w w' : Nat → Nat} (h : Sent t a w) (h' : Command t a w') :
    ∀ k, k < 16 → w' k = w k := fun k hk => wrote_word (h k hk) (h' k hk)

/-- The lists of pages were written, up to this chunk. -/
def TabledTo (c : Config) (t : Trace) (n : Nat) : Prop := ∀ i, i < 8 * n →
  t.Wrote (c.table + 8 * i) (low (c.listed i)) ∧ t.Wrote (c.table + 8 * i + 4) (high (c.listed i))

/-- All of them were. -/
abbrev Tabled (c : Config) (t : Trace) : Prop := TabledTo c t (64 * c.tables)

/-- What a register may hold. -/
def Aim (c : Config) (r v : Nat) : Prop :=
  (r = adminSizes → v = 0xf_000f) ∧ (r = adminQueueLow → v = low c.adminQueue) ∧ (r = adminQueueHigh → v = high c.adminQueue) ∧
    (r = adminDoneLow → v = low c.adminDone) ∧ (r = adminDoneHigh → v = high c.adminDone)

/-- This register holds what it may. -/
def Aims (c : Config) (t : Trace) (r : Nat) : Prop := ∀ v, Register t r v → Aim c r v

/-- Every register does. -/
def Aimed (c : Config) (t : Trace) : Prop := ∀ r, Aims c t r

/-- An admin command is where it belongs. -/
def Ordered (c : Config) (t : Trace) (n : Nat) : Prop := n < 5 ∧ Sent t (c.adminQueue + 64 * n) (at_ (c.order n))

/-- A command of a request is where it belongs. -/
def Queued (c : Config) (t : Trace) (key : Nat) : Prop :=
  key < c.depth ∧ ∃ job, Fit c job ∧ Sent t (c.queue + 64 * key) (at_ (c.words key job))

/-- What the driver may store. -/
def Stores (c : Config) (a : Nat) (ws : List Nat) : Prop :=
  (∃ n, n < 5 ∧ a = c.adminQueue + 64 * n ∧ ws = c.order n) ∨
    (∃ n, n < 64 * c.tables ∧ a = c.table + 64 * n ∧ ws = c.chunk n) ∨
    (∃ n, n < 4 + c.depth / 4 ∧ a = c.cleared n ∧ ws = zeros) ∨
    ∃ key job, key < c.depth ∧ Fit c job ∧ a = c.queue + 64 * key ∧ ws = c.words key job

/-- What the driver may write to a register. -/
def Writes (c : Config) (r v : Nat) (t : Trace) : Prop :=
  Aim c r v ∧ (r = control → bit v 0 → v = goes ∧ Aimed c t) ∧
    (r = c.chip.tail 0 → ∀ old i, Bell t r old → Handed 16 old v i → Ordered c t i) ∧
    (r = c.chip.tail 1 → Tabled c t ∧ ∀ old i, Bell t r old → Handed c.depth old v i → Queued c t i)

/-- What the driver lets happen. -/
def Allows (c : Config) : Event → Trace → Prop
  | .store a ws _, _ => Stores c a ws
  | .write r v, t => Writes c r v t
  | _, _ => True

variable {c : Config}

theorem order_length (n : Nat) : (c.order n).length = 16 := by
  unfold Config.order; repeat' split
  all_goals rfl

theorem words_length (key : Nat) (job : Job) : (c.words key job).length = 16 := by cases job <;> rfl

theorem Stores.length {a : Nat} {ws : List Nat} (h : Stores c a ws) : ws.length = 16 := by
  rcases h with ⟨n, -, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨n, -, -, rfl⟩ | ⟨n, job, -, -, -, rfl⟩
  · exact order_length n
  · rfl
  · rfl
  · exact words_length n job

/-- Every store lies in the page of its kind. -/
theorem Stores.place (z : c.Sizes) {a : Nat} {ws : List Nat} (h : Stores c a ws) : a % 64 = 0 ∧
    ((c.adminQueue ≤ a ∧ a + 64 ≤ c.adminQueue + 320) ∨ (c.table ≤ a ∧ a + 64 ≤ c.table + 4096 * c.tables) ∨
      (c.adminDone ≤ a ∧ a + 64 ≤ c.adminDone + 256) ∨ (c.done ≤ a ∧ a + 64 ≤ c.done + 16 * c.depth) ∨
      (c.queue ≤ a ∧ a + 64 ≤ c.queue + 64 * c.depth)) := by
  have p := places c
  have b := z.base
  have d := z.depth
  rcases h with ⟨n, h, rfl, -⟩ | ⟨n, h, rfl, -⟩ | ⟨n, h, rfl, -⟩ | ⟨n, job, h, -, rfl, -⟩
  · omega
  · omega
  · unfold Config.cleared; split <;> omega
  · omega

theorem ordered_stays (z : c.Sizes) {t : Trace} {n : Nat} {e : Event} (ha : Allows c e t) (h : Ordered c t n) : Ordered c (e :: t) n := by
  cases e with
  | store a ws l =>
    have len := Stores.length ha
    have pl := (Stores.place z ha).2
    have p := places c
    refine ⟨h.1, ?_⟩
    rcases ha with ⟨m, hm, rfl, rfl⟩ | ha
    · by_cases e : n = m
      · subst e; exact sent_same len
      · exact sent_other len (by omega) h.2
    · refine sent_other len ?_ h.2
      have d := z.depth
      have b := h.1
      rcases ha with ⟨m, hm, rfl, -⟩ | ⟨m, hm, rfl, -⟩ | ⟨m, job, hm, -, rfl, -⟩
      · omega
      · unfold Config.cleared; split <;> omega
      · omega
  | write | read | load | board => exact h

theorem queued_stays (z : c.Sizes) {t : Trace} {key : Nat} {e : Event} (ha : Allows c e t) (h : Queued c t key) :
    Queued c (e :: t) key := by
  cases e with
  | store a ws l =>
    have len := Stores.length ha
    have p := places c
    have d := z.depth
    obtain ⟨b, job, f, s⟩ := h
    refine ⟨b, ?_⟩
    rcases ha with ⟨m, hm, rfl, rfl⟩ | ⟨m, hm, rfl, -⟩ | ⟨m, hm, rfl, -⟩ | ⟨m, job', hm, f', rfl, rfl⟩
    · exact ⟨job, f, sent_other len (by omega) s⟩
    · exact ⟨job, f, sent_other len (by omega) s⟩
    · exact ⟨job, f, sent_other len (by unfold Config.cleared; split <;> omega) s⟩
    · by_cases e : key = m
      · subst e; exact ⟨job', f', sent_same len⟩
      · exact ⟨job, f, sent_other len (by omega) s⟩
  | write | read | load | board => exact h

/-- Eight addresses that were just written. -/
theorem chunk_same {t : Trace} {n l i : Nat} (h : 8 * n ≤ i) (h' : i < 8 * n + 8) :
    Trace.Wrote (.store (c.table + 64 * n) (c.chunk n) l :: t) (c.table + 8 * i) (low (c.listed i)) ∧
      Trace.Wrote (.store (c.table + 64 * n) (c.chunk n) l :: t) (c.table + 8 * i + 4) (high (c.listed i)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have hj : j < 8 := by omega
  rw [show c.table + 8 * (8 * n + j) = c.table + 64 * n + 4 * (2 * j) by omega,
    show c.table + 64 * n + 4 * (2 * j) + 4 = c.table + 64 * n + 4 * (2 * j + 1) by omega]
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨wrote_same rfl, wrote_same rfl⟩

theorem tabled_stays (z : c.Sizes) {t : Trace} {n : Nat} {e : Event} (ha : Allows c e t) (h : TabledTo c t n) : TabledTo c (e :: t) n := by
  cases e with
  | store a ws l =>
    have len := Stores.length ha
    have p := places c
    have d := z.depth
    intro i hi
    have far : ∀ {a}, (a + 64 ≤ c.table + 8 * i ∨ c.table + 8 * i + 8 ≤ a) →
        Trace.Wrote (.store a ws l :: t) (c.table + 8 * i) (low (c.listed i)) ∧
          Trace.Wrote (.store a ws l :: t) (c.table + 8 * i + 4) (high (c.listed i)) := fun ap =>
      ⟨(wrote_other (by omega)).mpr (h i hi).1, (wrote_other (by omega)).mpr (h i hi).2⟩
    rcases ha with ⟨m, hm, rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩ | ⟨m, hm, rfl, -⟩ | ⟨m, job', hm, f', rfl, rfl⟩
    · exact far (by omega)
    · by_cases e : 8 * m ≤ i ∧ i < 8 * m + 8
      · exact chunk_same e.1 e.2
      · exact far (by omega)
    · exact far (by unfold Config.cleared; split <;> omega)
    · exact far (by omega)
  | write | read | load | board => exact h

/-- One chunk more. -/
theorem tabled_more (z : c.Sizes) {t : Trace} {n l : Nat} (hn : n < 64 * c.tables) (h : TabledTo c t n) :
    TabledTo c (.store (c.table + 64 * n) (c.chunk n) l :: t) (n + 1) := by
  intro i hi
  by_cases e : i < 8 * n
  · exact tabled_stays (e := .store _ _ l) z (.inr (.inl ⟨n, hn, rfl, rfl⟩)) h i e
  · exact chunk_same (by omega) (by omega)

/-- A register that was written with what it may hold holds it, and no other is spoiled. -/
theorem aims_write {t : Trace} {r v r' : Nat} (ha : Aim c r v) (h : r = r' ∨ Aims c t r') : Aims c (.write r v :: t) r' := by
  intro w hw
  rw [register_write] at hw
  split at hw
  · next e => subst e hw; exact ha
  · next e => exact (h.resolve_left e) w hw

theorem aims_stays {t : Trace} {r : Nat} {e : Event} (ha : Allows c e t) (h : Aims c t r) : Aims c (e :: t) r := by
  cases e with
  | write r' v' => exact aims_write ha.1 (.inr h)
  | store => exact fun v hv => h v (register_store.mp hv)
  | read => exact fun v hv => h v (register_read.mp hv)
  | load => exact fun v hv => h v (register_load.mp hv)
  | board => exact fun v hv => h v (register_board.mp hv)

/-- A controller that runs has everything it needs. -/
theorem runs_ready {t : Trace} (k : t.Kept (Allows c)) {v : Nat} (r : Register t control v) (b : bit v 0) : v = goes ∧ Aimed c t := by
  induction t with
  | nil => have := r rfl; subst this; simp at b
  | cons e t ih =>
    obtain ⟨ha, k⟩ := k
    have stay : v = goes ∧ Aimed c t → v = goes ∧ Aimed c (e :: t) := fun ⟨h1, h2⟩ => ⟨h1, fun r => aims_stays ha (h2 r)⟩
    cases e with
    | store => exact stay (ih k (register_store.mp r))
    | read => exact stay (ih k (register_read.mp r))
    | load => exact stay (ih k (register_load.mp r))
    | board => exact stay (ih k (register_board.mp r))
    | write r' v' =>
      rw [register_write] at r
      split at r
      · next e => subst r; exact stay (ha.2.1 e b)
      · exact stay (ih k r)

/-! ## Where the controller can be -/

/-- The driver has prepared this place. -/
def Prepared (c : Config) (t : Trace) : Place → Prop
  | .queue n base size => n = 0 ∧ base = c.adminQueue ∧ size = 16 ∨ n = 1 ∧ base = c.queue ∧ size = c.depth
  | .command n a => (n = 0 ∧ ∃ i, a = c.adminQueue + 64 * i ∧ Ordered c t i) ∨
    n = 1 ∧ Tabled c t ∧ ∃ i, a = c.queue + 64 * i ∧ Queued c t i
  | .answers base size => base = c.adminDone ∧ size = 16 ∨ base = c.done ∧ size = c.depth
  | .page a => a = c.about ∨ a = c.space

/-- It begins only at such places. -/
theorem begins {t : Trace} (z : c.Sizes) (k : t.Kept (Allows c)) {p : Place} (h : Begins t p) : Prepared c t p := by
  obtain ⟨v, sizes, a, a', b, b', h1, h2, h3, h4, h5, h6, h7, h⟩ := h
  obtain ⟨rfl, aim⟩ := runs_ready k h1 h2
  have e3 := (aim _ _ h3).1 rfl
  have e4 := (aim _ _ h4).2.1 rfl
  have e5 := (aim _ _ h5).2.2.1 rfl
  have e6 := (aim _ _ h6).2.2.2.1 rfl
  have e7 := (aim _ _ h7).2.2.2.2 rfl
  have pl := places c
  have base := z.base
  rcases h with h | rfl | rfl
  · exact absurd (by unfold Plain bits; decide) h
  · refine .inl ⟨rfl, ?_, by rw [e3]; decide⟩
    rw [e4, e5]; unfold wide low high; omega
  · refine .inl ⟨?_, by rw [e3]; decide⟩
    rw [e6, e7]; unfold wide low high; omega

/-- What the admin commands say. -/
theorem order_says {w : Nat → Nat} (z : c.Sizes) {n : Nat} (hn : n < 5) (h : ∀ k, k < 16 → w k = at_ (c.order n) k) :
    Harmless w ∧ (kind w = 1 → n = 4 ∧ bits (w 10) 0 16 = 1 ∧ one w = c.queue ∧ bits (w 10) 16 16 + 1 = c.depth) ∧
      (kind w = 5 → n = 3 ∧ one w = c.done ∧ bits (w 10) 16 16 + 1 = c.depth) ∧ (kind w = 6 → one w = c.about ∨ one w = c.space) := by
  have p := places c
  have b := z.base
  have d := z.depth
  have h0 := h 0 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    simp only [Config.order, order, at_, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, Nat.reduceEqDiff,
      Nat.succ_ne_self, show ¬ (1 = 0) by decide] at h0 h6 h7 h10 h11 <;>
    simp only [Harmless, kind, one, h0, h6, h7, h10, h11, wide_low_high, bits, bit_eq] <;> simp <;> omega

/-- The controller goes on only to places that are prepared. -/
theorem moves {t : Trace} (z : c.Sizes) (k : t.Kept (Allows c)) {p q : Place} (h : Prepared c t p) (m : Moves c.chip t p q) :
    Prepared c t q := by
  obtain ⟨d, d4, t0, t1, -⟩ := tails c
  have admin : ∀ {n a}, Prepared c t (.command n a) → n = 0 → ∃ i, i < 5 ∧ ∀ w, Command t a w → ∀ k, k < 16 → w k = at_ (c.order i) k := by
    rintro n a (⟨-, i, rfl, hi, s⟩ | ⟨rfl, -⟩) h0
    · exact ⟨i, hi, fun w hw => s.command hw⟩
    · cases h0
  cases p with
  | queue n base size =>
    cases q with
    | command n' a =>
      obtain ⟨rfl, new, rest, old, i, rfl, hb, hh, rfl⟩ := m
      obtain ⟨ha, k⟩ := k
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact .inl ⟨rfl, i, rfl, ha.2.2.1 rfl old i hb hh⟩
      · obtain ⟨tb, q⟩ := ha.2.2.2 rfl
        exact .inr ⟨rfl, tb, i, rfl, q old i hb hh⟩
    | _ => exact m.elim
  | command n a =>
    cases n with
    | succ n => cases q <;> exact m.elim
    | zero =>
      obtain ⟨i, hi, s⟩ := admin h rfl
      cases q with
      | command => exact m.elim
      | queue n base size =>
        obtain ⟨w, hw, h1, rfl, rfl, rfl⟩ := m
        obtain ⟨-, r, -, -⟩ := order_says z hi (s w hw)
        exact .inr (r h1).2
      | answers base size =>
        obtain ⟨w, hw, h1, rfl, rfl⟩ := m
        obtain ⟨-, -, r, -⟩ := order_says z hi (s w hw)
        exact .inr (r h1).2
      | page a =>
        obtain ⟨w, hw, h1, rfl⟩ := m
        exact (order_says z hi (s w hw)).2.2.2 h1
  | answers => cases q <;> exact m.elim
  | page => cases q <;> exact m.elim

/-! ## The data of a request -/

/-- What the words of a request's command say. -/
structure Tells (c : Config) (w : Nat → Nat) (b : Span) : Prop where
  /-- The first address. -/
  one : one w = b.start
  /-- The second. -/
  two : two w = c.second b
  /-- How much. -/
  size : c.chip.size w = b.length

theorem moves_tell {w : Nat → Nat} {op key first count : Nat} {b : Span} (hop : op = 1 ∨ op = 2) (hc : 1 ≤ count ∧ count ≤ 2048)
    (hl : b.length = count * 2 ^ c.chip.shift) (h : ∀ k, k < 16 → w k = at_ (c.move op key first count b) k) :
    Tells c w b ∧ bits (w 0) 8 8 = 0 ∧ kind w = op ∧ wide (w 10) (w 11) = first ∧ bits (w 12) 0 16 + 1 = count ∧ bits (w 0) 16 16 = key % 2 ^ 16 := by
  have h0 := h 0 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  simp only [Config.move, at_, List.getD_cons_zero, List.getD_cons_succ] at h0 h6 h7 h8 h9 h10 h11 h12
  have e : bits (w 12) 0 16 + 1 = count := by rw [h12]; unfold bits; omega
  refine ⟨⟨by unfold Nvme.one; rw [h6, h7, wide_low_high], by unfold Nvme.two; rw [h8, h9, wide_low_high], ?_⟩, ?_, ?_, ?_, e, ?_⟩
  · unfold Chip.size; rw [e, hl]
  · rw [h0]; unfold bits; omega
  · unfold kind; rw [h0]; unfold bits; omega
  · rw [h10, h11, wide_low_high]
  · rw [h0]; unfold bits; omega

/-- A buffer that a request may have. -/
def Lies (c : Config) (b : Span) : Prop :=
  0 < b.length ∧ b.length ≤ 2 ^ 20 ∧ c.data ≤ b.start ∧ b.start % 512 = 0 ∧ b.start + b.length ≤ c.data + 4096 * c.pages

/-- Where the addresses of the pages of a buffer are that has more than two. -/
theorem second_lists (z : c.Sizes) {b : Span} (l : Lies c b) (h : upTo b.start + 4096 < b.length) :
    ∃ p, c.second b = c.table + 4096 * (p / 256) + 8 * (p % 256) ∧ p / 256 < c.tables ∧ b.start + upTo b.start = c.data + 4096 * p ∧
      ∀ i, upTo b.start + 4096 * i < b.length → i < 256 ∧ ∃ j, j < 512 * c.tables ∧ c.second b + 8 * i = c.table + 8 * j ∧
        c.listed j = b.start + upTo b.start + 4096 * i := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := l
  have d := z.data
  refine ⟨(b.start - c.data) / 4096 + 1, ?_, ?_, ?_, ?_⟩
  · unfold Config.second; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · unfold Config.tables; unfold upTo at h; omega
  · unfold upTo; omega
  · intro i hi
    have e : c.second b = c.table + 4096 * (((b.start - c.data) / 4096 + 1) / 256) + 8 * (((b.start - c.data) / 4096 + 1) % 256) := by
      unfold Config.second; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e]
    unfold upTo at hi ⊢
    unfold Config.tables Config.listed
    generalize hp : (b.start - c.data) / 4096 = p
    have i256 : i < 256 := by omega
    refine ⟨i256, 512 * ((p + 1) / 256) + (p + 1) % 256 + i, by omega, by omega, by omega⟩

/-- A range that a request's command names is a part of its buffer, and the address in the list begins with a page. -/
theorem data_inside (z : c.Sizes) {word : Nat → Nat → Prop} {w : Nat → Nat} {b : Span} {s : Span} (l : Lies c b) (tl : Tells c w b)
    (tb : ∀ i, i < 512 * c.tables → ∀ v, (word (c.table + 8 * i) v → v = low (c.listed i)) ∧ (word (c.table + 8 * i + 4) v → v = high (c.listed i)))
    (h : Data word w (c.chip.size w) s) : b.start ≤ s.start ∧ s.start + s.length ≤ b.start + b.length := by
  unfold Data at h
  rw [tl.one, tl.two, tl.size] at h
  rcases h with rfl | ⟨h1, h2, rfl⟩ | ⟨i, lo, hi, h1, h2, h3, h4, rfl⟩
  · simp only; omega
  · have : c.second b = b.start + upTo b.start := by unfold Config.second; rw [ite_eq_right (by omega), ite_eq_left h2]
    rw [this]; simp only; omega
  · obtain ⟨p, -, -, -, e⟩ := second_lists z l h1
    obtain ⟨-, j, hj, ej, el⟩ := e i h2
    rw [ej] at h3 h4
    obtain rfl := (tb j hj lo).1 h3
    obtain rfl := (tb j hj hi).2 h4
    rw [wide_low_high, el]
    simp only; omega

/-- Every byte of a request's buffer is one that its command names. -/
theorem data_whole (z : c.Sizes) {word : Nat → Nat → Prop} {w : Nat → Nat} {b : Span} (l : Lies c b) (tl : Tells c w b)
    (tb : ∀ i, i < 512 * c.tables → word (c.table + 8 * i) (low (c.listed i)) ∧ word (c.table + 8 * i + 4) (high (c.listed i))) {x : Nat}
    (hx : b.Holds x) : ∃ s, Data word w (c.chip.size w) s ∧ s.Holds x := by
  unfold Data Span.Holds at *
  rw [tl.one, tl.two, tl.size]
  by_cases h1 : x < b.start + upTo b.start
  · exact ⟨_, .inl rfl, by simp only; omega⟩
  by_cases h2 : b.length ≤ upTo b.start + 4096
  · refine ⟨_, .inr (.inl ⟨by omega, h2, rfl⟩), ?_⟩
    have : c.second b = b.start + upTo b.start := by unfold Config.second; rw [ite_eq_right (by omega), ite_eq_left h2]
    rw [this]; simp only; omega
  · obtain ⟨p, -, -, -, e⟩ := second_lists z l (by omega)
    obtain ⟨-, j, hj, ej, el⟩ := e ((x - (b.start + upTo b.start)) / 4096) (by omega)
    obtain ⟨g1, g2⟩ := tb j hj
    refine ⟨_, .inr (.inr ⟨(x - (b.start + upTo b.start)) / 4096, _, _, by omega, by omega, by rw [ej]; exact g1, by rw [ej]; exact g2, rfl⟩), ?_⟩
    rw [wide_low_high, el]; simp only; omega

/-- The buffer of a job. -/
theorem Fit.lies {first count : Nat} {b : Span} (h : Fit c (.read first count b)) : Lies c b := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, -⟩ := h
  exact ⟨by rw [h3]; exact Nat.mul_pos h1 (Nat.two_pow_pos _), h4, h5, h6, h7⟩

/-- A part of the memory for rings, or of the buffers. -/
def Parts (c : Config) (s : Span) : Prop :=
  (∃ page, page < 6 + c.tables ∧ c.adminQueue + 4096 * page ≤ s.start ∧ s.start + s.length ≤ c.adminQueue + 4096 * page + 4096) ∨
    c.data ≤ s.start ∧ s.start + s.length ≤ c.data + 4096 * c.pages

theorem Parts.covers (z : c.Sizes) {s : Span} (h : Parts c s) : c.memory.grant.Covers s ∧ ¬ s.Past c.chip.reach := by
  have r := z.room
  have h1 := z.reached
  obtain ⟨-, -, -, b, hb, b1, b2⟩ := z.data
  rcases h with ⟨p, h1, h2, h3⟩ | h
  · refine ⟨.inl (.inr ?_), by unfold Span.Past; omega⟩
    show c.adminQueue ≤ _ ∧ _ ≤ c.adminQueue + _
    omega
  · exact ⟨.inr ⟨b, hb, .inr (by omega)⟩, by unfold Span.Past; omega⟩

theorem table_words {t : Trace} (h : Tabled c t) (i : Nat) (hi : i < 512 * c.tables) (v : Nat) :
    (t.Word (c.table + 8 * i) v → v = low (c.listed i)) ∧ (t.Word (c.table + 8 * i + 4) v → v = high (c.listed i)) := by
  obtain ⟨h1, h2⟩ := h i (by omega)
  exact ⟨wrote_word h1, wrote_word h2⟩

/-- What a command of a request leads to. -/
theorem move_touches (z : c.Sizes) {t : Trace} (tb : Tabled c t) {w : Nat → Nat} {b s : Span} (l : Lies c b) (tl : Tells c w b)
    (h : Data t.Word w (c.chip.size w) s ∨ Lists w (c.chip.size w) ∧ s = ⟨two w / 4096 * 4096, 4096⟩ ∨ Strange t.Word w (c.chip.size w)) :
    Parts c s := by
  have pl := places c
  have hb := z.base
  have hd := z.data
  rcases h with h | ⟨h, rfl⟩ | h
  · have := data_inside z l tl (table_words tb) h
    obtain ⟨-, -, l3, -, l5⟩ := l
    exact .inr (by omega)
  · unfold Lists at h
    rw [tl.one, tl.size] at h
    obtain ⟨p, e, h1, -⟩ := second_lists z l h
    rw [tl.two, e]
    exact .inl ⟨6 + p / 256, by omega, by simp only; omega, by simp only; omega⟩
  · exfalso
    unfold Strange Lists at h
    rw [tl.one, tl.two, tl.size] at h
    rcases h with h | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · have := l.2.2.2.1; omega
    · have : c.second b = b.start + upTo b.start := by unfold Config.second; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [this] at h3; unfold upTo at h3; omega
    · obtain ⟨p, e, g1, g2, g3⟩ := second_lists z l h1
      rcases h2 with h2 | h2 | ⟨i, lo, h2, h3, h4⟩
      · omega
      · have l2 := l.2.1
        have : upTo b.start = 4096 - b.start % 4096 := rfl
        omega
      · obtain ⟨-, j, hj, ej, el⟩ := g3 i h2
        rw [ej] at h3
        obtain rfl := (table_words tb j hj lo).1 h3
        rw [el] at h4
        unfold low upTo at h4; omega

/-- What the words of any request say. -/
theorem words_say {w : Nat → Nat} {key : Nat} {job : Job} (f : Fit c job) (h : ∀ k, k < 16 → w k = at_ (c.words key job) k) :
    bits (w 0) 8 8 = 0 ∧ Asks w job ∧ bits (w 0) 16 16 = key % 2 ^ 16 ∧ ∀ b ∈ job.buffers, Lies c b ∧ Tells c w b := by
  cases job with
  | read first count b =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := moves_tell (.inr rfl) ⟨f.1.1, f.1.2.1⟩ f.1.2.2.1 h
    exact ⟨h2, ⟨h3, h4, h5⟩, h6, fun b' hb => by cases List.mem_singleton.mp hb; exact ⟨Fit.lies f, h1⟩⟩
  | write first count b =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := moves_tell (.inl rfl) ⟨f.1.1, f.1.2.1⟩ f.1.2.2.1 h
    exact ⟨h2, ⟨h3, h4, h5⟩, h6, fun b' hb => by cases List.mem_singleton.mp hb; exact ⟨Fit.lies (first := first) (count := count) f, h1⟩⟩
  | flush =>
    have h0 := h 0 (by decide)
    simp only [Config.words, at_, List.getD_cons_zero] at h0
    refine ⟨?_, ?_, ?_, nofun⟩
    · rw [h0]; unfold bits; omega
    · show bits (w 0) 0 8 = 0; rw [h0]; unfold bits; omega
    · rw [h0]; unfold bits; omega

/-- What it may touch. -/
theorem named_parts (z : c.Sizes) {t : Trace} {p : Place} {s : Span} (h : Prepared c t p) (m : Named c.chip t p s) : Parts c s := by
  have pl := places c
  have d := z.depth
  cases p with
  | queue n base size =>
    cases m
    rcases h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact .inl ⟨0, by omega, by simp only; omega, by simp only; omega⟩
    · exact .inl ⟨2, by omega, by simp only; omega, by simp only; omega⟩
  | answers base size =>
    cases m
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨1, by omega, by simp only; omega, by simp only; omega⟩
    · exact .inl ⟨3, by omega, by simp only; omega, by simp only; omega⟩
  | page a =>
    cases m
    rcases h with rfl | rfl
    · exact .inl ⟨4, by omega, by simp only; omega, by simp only; omega⟩
    · exact .inl ⟨5, by omega, by simp only; omega, by simp only; omega⟩
  | command n a =>
    rcases h with ⟨rfl, i, rfl, hi, st⟩ | ⟨rfl, tb, i, rfl, hi, job, f, st⟩
    · rcases m with rfl | ⟨w, hw, m⟩
      · exact .inl ⟨0, by omega, by simp only; omega, by simp only; omega⟩
      · exact absurd (order_says z hi (st.command hw)).1 m
    · rcases m with rfl | ⟨w, hw, m⟩
      · exact .inl ⟨2, by omega, by simp only; omega, by simp only; omega⟩
      · obtain ⟨h1, h2, -, h4⟩ := words_say f (st.command hw)
        rw [ite_eq_right (by decide)] at m
        cases job with
        | flush => rw [ite_eq_left ⟨h1, h2⟩] at m; exact m.elim
        | read first count b =>
          have k : kind w = 2 := h2.1
          rw [ite_eq_right (by omega), ite_eq_left ⟨h1, .inr k⟩] at m
          obtain ⟨l, tl⟩ := h4 b (.head _)
          exact move_touches z tb l tl m
        | write first count b =>
          have k : kind w = 1 := h2.1
          rw [ite_eq_right (by omega), ite_eq_left ⟨h1, .inl k⟩] at m
          obtain ⟨l, tl⟩ := h4 b (.head _)
          exact move_touches z tb l tl m

theorem touches_parts (z : c.Sizes) {t : Trace} {p : Place} {s : Span} (h : Prepared c t p) (m : (hardware c.chip).Touches t p s) : Parts c s := by
  rcases m with m | ⟨s', m, past⟩
  · exact named_parts z h m
  · exact absurd past ((named_parts z h m).covers z).2

/-- What was prepared stays so. -/
theorem stays (z : c.Sizes) {e : Event} {t : Trace} {p : Place} (ha : Allows c e t) (h : Prepared c t p) : Prepared c (e :: t) p := by
  cases p with
  | command n a =>
    rcases h with ⟨h0, i, hi, o⟩ | ⟨h0, tb, i, hi, o⟩
    · exact .inl ⟨h0, i, hi, ordered_stays z ha o⟩
    · exact .inr ⟨h0, tabled_stays z ha tb, i, hi, queued_stays z ha o⟩
  | _ => exact h

/-- **The rules of the NVMe driver.** -/
def rules (z : c.Sizes) : (hardware c.chip).Rules c.memory.grant where
  Allows := Allows c
  Prepared := Prepared c
  begins k h := begins z k h
  moves k h m := moves z k h m
  stays ha _ := stays z ha
  touches _ h m := ((touches_parts z h m).covers z).1
  stores := by
    intro a words last t h
    have l := Stores.length h
    have p := (Stores.place z h).2
    have pl := places c
    have r := z.room
    have d := z.depth
    refine .inr ?_
    show c.adminQueue ≤ a ∧ a + 4 * words.length ≤ c.adminQueue + c.memory.grant.rings.length
    omega

end OdoDrive.Nvme
