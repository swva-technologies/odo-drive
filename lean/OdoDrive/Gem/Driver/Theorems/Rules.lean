-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Theorems
import OdoDrive.Gem.Driver.Spec

/-!
# How the GEM driver keeps its controller inside

The rules that the driver keeps (`rules`), for the general theorem in `OdoDrive.Confined.Theorems`.

**The memory is descriptors of one size,** and the driver writes only whole ones. `Okay` says what each may hold. It
looks at one descriptor and no other. The driver lets the controller run only when every descriptor was written
(`Filled`) and every register that leads to an address holds what it should (`Aimed`).
-/

namespace OdoDrive.Gem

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

/-! ## Numbers -/

theorem bit_eq (v n : Nat) : bit v n = decide (v / 2 ^ n % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq

theorem wide_low_high (x : Nat) : wide (low x) (high x) = x := by unfold wide low high; omega

/-- What the configuration gives, in numbers. -/
structure Config.Sizes (c : Config) : Prop where
  /-- Queues. -/
  queues : 1 ≤ c.queues ∧ c.queues ≤ 8
  /-- Descriptors. -/
  counts : (1 ≤ c.receives ∧ c.receives ≤ 256) ∧ 1 ≤ c.sends ∧ c.sends ≤ 256
  /-- Their size, and where the first one is. -/
  entry : (c.wide = true ∧ c.entry = 16 ∨ c.wide = false ∧ c.entry = 8) ∧ c.memory.grant.rings.start % c.entry = 0
  /-- All of them have room, and so has what is read ahead. -/
  room : c.memory.grant.rings.start + c.entry * (c.entries + c.ahead) ≤ c.memory.grant.rings.start + c.memory.grant.rings.length
  /-- They lie in one block. -/
  block : c.memory.grant.rings.start % 2 ^ 32 + c.memory.grant.rings.length ≤ 2 ^ 32
  /-- The size of a buffer. -/
  buffer : c.buffer % 64 = 0 ∧ 1536 ≤ c.buffer ∧ c.buffer ≤ 16320
  /-- The buffers are one range. -/
  data : c.data % 64 = 0 ∧ c.shares ≤ 1024 ∧ ∃ b ∈ c.memory.grant.buffers, b.start = c.data ∧ c.buffer * c.shares ≤ b.length ∧
    c.data % 2 ^ 32 + b.length ≤ 2 ^ 32
  /-- Addresses have 64 bits. -/
  reached : c.memory.grant.rings.start + c.memory.grant.rings.length ≤ 2 ^ 64 ∧ c.data + c.buffer * c.shares ≤ 2 ^ 64
  /-- Or 32, if the controller takes no longer ones. -/
  short : c.wide = false → c.memory.grant.rings.start + c.memory.grant.rings.length ≤ 2 ^ 32 ∧
    c.data + c.buffer * c.shares ≤ 2 ^ 32

theorem Config.Valid.sizes {c : Config} (v : c.Valid) : c.Sizes := by
  obtain ⟨b, hb, h1, h2, h3, h4, -⟩ := v.shares
  have hd : c.data = b.start := by simp [Config.data, hb]
  have r1 := v.memory.reached c.memory.grant.rings (.head _)
  have r2 := v.memory.reached b (by rw [hb]; exact .tail _ (.head _))
  have top : 2 ^ c.memory.addressBits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) v.memory.bits.2
  rw [Nat.mul_comm] at h4
  refine ⟨v.queues, ⟨v.rings.1, v.rings.2.1⟩, ⟨?_, v.rings.2.2.2⟩, ?_, v.block, ⟨v.buffer.1, v.buffer.2.1, v.buffer.2.2⟩,
    ⟨by rw [hd]; exact h1, h3.2, b, by rw [hb]; exact .head _, hd.symm, h4, by rw [hd]; exact h2⟩, ⟨by omega, by omega⟩, fun hs => ?_⟩
  · unfold Config.entry; cases c.wide <;> simp
  · have := v.rings.2.2.1
    rw [Nat.mul_comm] at this
    exact Nat.add_le_add_left this _
  · have e := v.short hs
    rw [e] at r1 r2; omega

section places

variable {c : Config} (z : c.Sizes)
include z

/-- Descriptors lie side by side, inside. -/
theorem Config.Sizes.place {i : Nat} (n : Nat) (hi : i + n ≤ c.entries + c.ahead) :
    c.place i = c.memory.grant.rings.start + c.entry * i ∧
      c.place i + c.entry * n ≤ c.memory.grant.rings.start + c.memory.grant.rings.length := by
  have h := z.room
  have : c.entry * i + c.entry * n ≤ c.entry * (c.entries + c.ahead) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hi
  exact ⟨rfl, by unfold Config.place; omega⟩

omit z in
/-- A share lies inside. -/
theorem share_place {k : Nat} (hk : k < c.shares) :
    (c.share k).start = c.data + c.buffer * k ∧ c.buffer * k + c.buffer ≤ c.buffer * c.shares := by
  refine ⟨rfl, ?_⟩
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk

theorem Config.Sizes.covers {k : Nat} (hk : k < c.shares) : ∃ b ∈ c.memory.grant.buffers, (c.share k).Within b := by
  obtain ⟨-, -, b, hb, h1, h2, -⟩ := z.data
  have := (share_place hk).2
  exact ⟨b, hb, .inr ⟨by unfold Config.share; simp only; omega, by unfold Config.share; simp only; omega⟩⟩

end places

theorem within_trans {a b d : Span} (h : a.Within b) (h' : b.Within d) (hb : b.length ≠ 0) : a.Within d := by
  unfold Span.Within at *; omega

/-! ## What the descriptors may hold -/

/-- What descriptor `i` may hold. `h` is the upper half of its address. -/
def Okay (c : Config) (i a b h : Nat) : Prop :=
  if i < c.receives then
    (i + 1 = c.receives → bit a 1) ∧ (¬ bit a 0 → ∃ k, k < c.shares ∧ wide (a / 4 * 4) h = (c.share k).start)
  else if i < c.receives + c.sends then
    (i + 1 = c.receives + c.sends → bit b 30) ∧
      (¬ bit b 31 → ∃ k, k < c.shares ∧ Span.Within ⟨wide a h, bits b 0 14⟩ (c.share k))
  else if i = c.receives + c.sends then bit a 0 ∧ bit a 1
  else bit b 31 ∧ bit b 30

/-- What is in descriptor `i` is what it may hold. -/
def Cell (c : Config) (t : Trace) (i : Nat) : Prop :=
  ∀ a b h, t.Word (c.place i) a → t.Word (c.place i + 4) b →
    (if c.wide then t.Word (c.place i + 8) h else h = 0) → Okay c i a b h

/-- The descriptors below this one hold what they may. -/
def FilledTo (c : Config) (t : Trace) (n : Nat) : Prop := ∀ i, i < n → Cell c t i

/-- Every one does. -/
abbrev Filled (c : Config) (t : Trace) : Prop := FilledTo c t c.entries

/-- The word by which a descriptor changes hands. -/
def Config.last (c : Config) (i : Nat) : Nat := if i < c.receives ∨ i = c.receives + c.sends then 0 else 1

/-! ## What the registers may hold -/

/-- What a register may hold. -/
def Aim (c : Config) (r v : Nat) : Prop :=
  (r = dma → v = c.transfers) ∧
  (∀ q, q < c.queues → r = receiveRing q → v = low (c.ring true q)) ∧
  (∀ q, q < c.queues → r = transmitRing q → v = low (c.ring false q)) ∧
  (c.wide = true → r = receiveHigh ∨ r = transmitHigh → v = high c.memory.grant.rings.start)

/-- This register holds what it may. -/
def Aims (c : Config) (t : Trace) (r : Nat) : Prop := ∀ v, Register t r v → Aim c r v

/-- Every register does. -/
def Aimed (c : Config) (t : Trace) : Prop := ∀ r, Aims c t r

/-- What was read of the controller's description of itself is in the trace. -/
structure Told (c : Config) (t : Trace) : Prop where
  /-- Which queues it has. -/
  queues : ∃ v, .read design v ∈ t ∧ ∀ q, 1 ≤ q → q < 16 → (bit v q ↔ q < c.queues)
  /-- How far it reads ahead. -/
  ahead : ∃ v, .read design10 v ∈ t ∧ ∀ receives, Gem.ahead v receives ≤ c.ahead

theorem Told.more {c : Config} {t : Trace} {e : Event} (h : Told c t) : Told c (e :: t) := by
  obtain ⟨⟨a, h1, h2⟩, b, h3, h4⟩ := h
  exact ⟨⟨a, .tail _ h1, h2⟩, b, .tail _ h3, h4⟩

/-- What the driver lets happen. -/
def Allows (c : Config) : Event → Trace → Prop
  | .store at_ ws last, _ => ∃ i a b h, i < c.entries ∧ at_ = c.place i ∧ ws = c.words a b h ∧ last = c.last i ∧
      Okay c i a b (if c.wide then h else 0)
  | .write r v, t => Aim c r v ∧ (r = control → bit v 2 ∨ bit v 3 → Told c t ∧ Filled c t ∧ Aimed c t)
  | _, _ => True

variable {c : Config}

theorem words_length (a b h : Nat) : 4 * (c.words a b h).length = c.entry := by
  unfold Config.words Config.entry; split <;> rfl

theorem words_first (a b h : Nat) : (c.words a b h)[0]? = some a ∧ (c.words a b h)[1]? = some b := by
  unfold Config.words; split <;> exact ⟨rfl, rfl⟩

/-- After a descriptor was stored, it holds what it may. -/
theorem cell_same {t : Trace} {i a b h last : Nat} (ok : Okay c i a b (if c.wide then h else 0)) :
    Cell c (.store (c.place i) (c.words a b h) last :: t) i := by
  intro a' b' h' h0 h1 h2
  have k0 := (Trace.word_stored (k := 0) (by unfold Config.words; split <;> simp)).mp h0
  have k1 := (Trace.word_stored (k := 1) (by unfold Config.words; split <;> simp)).mp h1
  rw [(words_first a b h).1] at k0
  rw [(words_first a b h).2] at k1
  cases k0; cases k1
  unfold Config.words at h2
  split at h2
  · next w =>
    simp only [ite_eq_left w] at h2 ok
    have k2 := (Trace.word_stored (k := 2) (by simp)).mp h2
    simp at k2; subst k2; exact ok
  · next w => rw [ite_eq_right w] at ok; subst h2; exact ok

/-- Two descriptors have nothing in common. -/
theorem place_apart {i j : Nat} (h : i ≠ j) : c.place i + c.entry ≤ c.place j ∨ c.place j + c.entry ≤ c.place i := by
  unfold Config.place
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  · right; rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem entry_ge : c.entry = if c.wide then 16 else 8 := rfl

theorem cell_other {t : Trace} {i j a b h last : Nat} (ne : i ≠ j) (hc : Cell c t i) :
    Cell c (.store (c.place j) (c.words a b h) last :: t) i := by
  have ap := place_apart (c := c) ne
  have l := words_length (c := c) a b h
  have e := entry_ge (c := c)
  have ge : 8 ≤ c.entry := by rw [e]; split <;> decide
  intro a' b' h' h0 h1 h2
  rw [Trace.word_apart (by omega)] at h0 h1
  refine hc a' b' h' h0 h1 ?_
  split at h2
  · next w =>
    rw [ite_eq_left w] at e
    rwa [ite_eq_left w, ← Trace.word_apart (a := c.place j) (words := c.words a b h) (last := last) (by omega)]
  · next w => rwa [ite_eq_right w]

theorem filled_stays {t : Trace} {n : Nat} {e : Event} (ha : Allows c e t) (h : FilledTo c t n) : FilledTo c (e :: t) n := by
  cases e with
  | store =>
    obtain ⟨i, a, b, h', -, rfl, rfl, -, ok⟩ := ha
    intro j hj
    by_cases e : j = i
    · subst e; exact cell_same ok
    · exact cell_other e (h j hj)
  | write | read | load | board => exact h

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
theorem runs_ready {t : Trace} (k : t.Kept (Allows c)) {v : Nat} (r : Register t control v) (b : bit v 2 ∨ bit v 3) :
    Told c t ∧ Filled c t ∧ Aimed c t := by
  induction t with
  | nil => have := r (by rfl); subst this; simp at b
  | cons e t ih =>
    obtain ⟨ha, k⟩ := k
    have stay : Told c t ∧ Filled c t ∧ Aimed c t → Told c (e :: t) ∧ Filled c (e :: t) ∧ Aimed c (e :: t) :=
      fun ⟨h1, h2, h3⟩ => ⟨h1.more, filled_stays ha h2, fun r => aims_stays ha (h3 r)⟩
    cases e with
    | store => exact stay (ih k (register_store.mp r))
    | read => exact stay (ih k (register_read.mp r))
    | load => exact stay (ih k (register_load.mp r))
    | board => exact stay (ih k (register_board.mp r))
    | write r' v' =>
      rw [register_write] at r
      split at r
      · next e => subst r; exact stay (ha.2 e b)
      · exact stay (ih k r)

/-! ## Where the controller can be -/

/-- Descriptor `i` is one of this ring. -/
def Config.Own (c : Config) (receives : Bool) (queue i : Nat) : Prop :=
  if queue = 0 then if receives then i < c.receives else c.receives ≤ i ∧ i < c.receives + c.sends
  else i = c.receives + c.sends + if receives then 0 else 1

/-- Where it can be. -/
def At (c : Config) (p : Place) : Prop :=
  p.queue < c.queues ∧ p.ring = c.ring p.receives p.queue ∧ ∃ i, c.Own p.receives p.queue i ∧ p.entry = c.place i

theorem Config.Own.small {b : Bool} {q i : Nat} (h : c.Own b q i) : i < c.entries := by
  unfold Config.Own at h; unfold Config.entries
  split at h
  · split at h <;> omega
  · split at h <;> omega

/-- The first descriptor of a ring. -/
theorem ring_first (z : c.Sizes) (b : Bool) (q : Nat) : ∃ i, c.Own b q i ∧ c.ring b q = c.place i := by
  have := z.counts
  refine ⟨_, ?_, rfl⟩
  unfold Config.Own
  split
  · cases b <;> simp <;> omega
  · rfl

theorem setup_bits (z : c.Sizes) : bit c.transfers 28 = false ∧ bit c.transfers 29 = false ∧ bit c.transfers 30 = c.wide ∧
    bits c.transfers 16 8 = c.buffer / 64 := by
  have := z.buffer
  unfold Config.transfers bits
  simp only [bit_eq]
  cases c.wide <;> simp <;> omega

theorem Aimed.size (z : c.Sizes) {t : Trace} (h : Aimed c t) {n : Nat} (hs : Size t n) : n = c.entry := by
  obtain ⟨d, h1, h2⟩ := hs
  obtain rfl := (h _ _ h1).1 rfl
  obtain ⟨b1, b2, b3, -⟩ := setup_bits z
  rw [b1, b2, b3] at h2
  simpa [Config.entry] using h2

theorem Aimed.high (z : c.Sizes) {t : Trace} (h : Aimed c t) {x n : Nat} (hs : High t x n) :
    if c.wide then t.Word (x + 8) n else n = 0 := by
  obtain ⟨d, h1, h2⟩ := hs
  obtain rfl := (h _ _ h1).1 rfl
  rwa [(setup_bits z).2.2.1] at h2

theorem Aimed.buffer (z : c.Sizes) {t : Trace} (h : Aimed c t) {n : Nat} (hs : BufferSize t 0 n) : n = c.buffer := by
  obtain ⟨units, h1, h2⟩ := hs
  rw [ite_eq_left rfl] at h1
  obtain ⟨d, h1, rfl⟩ := h1
  obtain rfl := (h _ _ h1).1 rfl
  rw [(setup_bits z).2.2.2] at h2
  have := z.buffer
  omega

/-- What the controller may use is prepared: it is at one of the known places, and all descriptors and registers hold what
they may. -/
def Prepared (c : Config) (t : Trace) (p : Place) : Prop := At c p ∧ Told c t ∧ Filled c t ∧ Aimed c t

/-- It begins only at such places. -/
theorem begins {t : Trace} (z : c.Sizes) (k : t.Kept (Allows c)) {p : Place} (h : hardware.Begins t p) : Prepared c t p := by
  obtain ⟨v, lo, d, hi, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨told, f, aim⟩ := runs_ready k h1 (by split at h2 <;> simp [h2])
  refine ⟨?_, told, f, aim⟩
  have hq : p.queue < c.queues := by
    rcases h3 with h3 | ⟨h3, h3'⟩
    · have := z.queues; omega
    · obtain ⟨w, w1, w2⟩ := told.queues
      by_cases h0 : p.queue = 0
      · have := z.queues; omega
      · exact (w2 _ (by omega) h3).mp (h3' w w1)
  have hq8 : p.queue < 8 := by have := z.queues; omega
  have hr : p.ring = c.ring p.receives p.queue := by
    obtain rfl := (aim _ _ h5).1 rfl
    have lo' : lo = low (c.ring p.receives p.queue) := by
      cases hp : p.receives with
      | true => rw [hp] at h4; exact (aim _ _ (h4 hq8)).2.1 _ hq rfl
      | false => rw [hp] at h4; exact (aim _ _ (h4 hq8)).2.2.1 _ hq rfl
    obtain ⟨i, hi1, hi2⟩ := ring_first z p.receives p.queue
    have in_ := z.place 1 (i := i) (by have := hi1.small; omega)
    have al : c.place i % 4 = 0 := by
      have e := z.entry
      unfold Config.place
      rcases e.1 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at e ⊢ <;> omega
    have bl := z.block
    have en : 8 ≤ c.entry := by rcases z.entry.1 with h | h <;> omega
    have hh : (if bit c.transfers 30 = true then hi else 0) = high (c.ring p.receives p.queue) := by
      rw [(setup_bits z).2.2.1, hi2]
      split
      · next w =>
        have : hi = high c.memory.grant.rings.start :=
          (aim _ _ h6).2.2.2 w (by cases p.receives <;> simp)
        rw [this]; unfold high; omega
      · next w =>
        have := z.short (by simpa using w)
        unfold high; omega
    rw [h7, hh, lo', hi2]
    unfold wide low high; omega
  refine ⟨hq, hr, ?_⟩
  rw [h8, hr]; exact ring_first z _ _

/-- What the words of a descriptor say. -/
theorem word_high (t : Trace) (x : Nat) : ∃ h, if c.wide then t.Word (x + 8) h else h = 0 := by
  split
  · exact word_exists t _
  · exact ⟨0, rfl⟩

/-- Addresses do not come to the end of their 4 GiB. -/
theorem runs_in {a n : Nat} {s : Span} (h : Runs a n s) {start length : Nat} (h1 : start ≤ a) (h2 : a + n ≤ start + length)
    (h3 : start % 2 ^ 32 + length ≤ 2 ^ 32) (h4 : a < start + length) : s = ⟨a, n⟩ ∨ s.length = 0 := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · right; simp only; omega

/-- The controller goes on only to places that are prepared. -/
theorem moves {t : Trace} (z : c.Sizes) {p q : Place} (h : Prepared c t p) (m : hardware.Moves t p q) : Prepared c t q := by
  obtain ⟨⟨hq, hr, i, hi, he⟩, told, f, aim⟩ := h
  refine ⟨?_, told, f, aim⟩
  obtain ⟨m1, m2, m3, word, size, hs, hw, m⟩ := m
  refine ⟨by omega, by rw [m1, m2, m3]; exact hr, ?_⟩
  rw [m1, m2]
  by_cases nb : bit word (if p.receives then 1 else 30) = true
  · rw [ite_eq_left nb] at m; rw [m, hr]; exact ring_first z _ _
  · rw [ite_eq_right nb] at m
    obtain rfl := aim.size z hs
    obtain ⟨a, ha⟩ := word_exists t (c.place i)
    obtain ⟨b, hb⟩ := word_exists t (c.place i + 4)
    obtain ⟨h', hh⟩ := word_high (c := c) t (c.place i)
    have okay : ∀ x y, t.Word (c.place i) x → t.Word (c.place i + 4) y → Okay c i x y h' := fun x y hx hy =>
      f i hi.small x y h' hx hy hh
    -- It is not the last one of its ring.
    have next : c.Own p.receives p.queue (i + 1) := by
      rw [he] at hw
      unfold Config.Own at hi ⊢
      cases hp : p.receives with
      | true =>
        simp only [hp, ite_true] at hw nb hi ⊢
        have ok := okay word b hw hb
        unfold Okay at ok
        split at hi
        · next q0 =>
          rw [ite_eq_left hi] at ok
          rw [ite_eq_left q0]
          have := z.counts
          refine Decidable.byContradiction fun x => nb (ok.1 (by omega))
        · next q0 =>
          subst hi
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at ok
          exact absurd ok.2 nb
      | false =>
        simp only [hp, Bool.false_eq_true, ite_false] at hw nb hi ⊢
        have ok := okay a word ha hw
        unfold Okay at ok
        split at hi
        · next q0 =>
          rw [ite_eq_right (by omega), ite_eq_left hi.2] at ok
          rw [ite_eq_left q0]
          exact Decidable.byContradiction fun x => nb (ok.1 (by omega))
        · next q0 =>
          subst hi
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at ok
          exact absurd ok.2 nb
    refine ⟨i + 1, next, ?_⟩
    have in_ := z.place 1 (i := i + 1) (by have := next.small; omega)
    have in0 := (z.place 1 (i := i) (by have := next.small; omega)).1
    have bl := z.block
    have en : 8 ≤ c.entry := by rcases z.entry.1 with h | h <;> omega
    have e1 : c.place (i + 1) = p.entry + c.entry := by rw [he]; unfold Config.place; rw [Nat.mul_succ]; omega
    rcases m with m | m
    · rw [m, e1]
    · rw [m, e1]; omega

/-- Nothing, some whole descriptors, or a part of a buffer. -/
def Parts (c : Config) (s : Span) : Prop :=
  s.length = 0 ∨ (∃ i n, s = ⟨c.place i, c.entry * (1 + n)⟩ ∧ s.Within c.memory.grant.rings) ∨ ∃ b ∈ c.memory.grant.buffers, s.Within b

/-- What it may touch. -/
theorem touches_parts {t : Trace} (z : c.Sizes) {p : Place} {s : Span} (h : Prepared c t p) (m : hardware.Touches t p s) :
    Parts c s := by
  obtain ⟨⟨hq, hr, i, hi, he⟩, told, f, aim⟩ := h
  have en : 8 ≤ c.entry := by rcases z.entry.1 with h | h <;> omega
  have none : s.length = 0 → Parts c s := .inl
  rcases m with ⟨size, n, hs, hn, hrun⟩ | ⟨a, b, h', h1, h2, h3, m⟩
  · obtain rfl := aim.size z hs
    obtain ⟨w, w1, w2⟩ := told.ahead
    have := Nat.le_trans (hn w w1) (w2 _)
    have in_ := z.place (1 + n) (i := i) (by have := hi.small; omega)
    have ge : c.entry * 1 ≤ c.entry * (1 + n) := Nat.mul_le_mul_left _ (by omega)
    rw [← he] at in_
    rcases runs_in hrun (by omega) in_.2 z.block (by omega) with rfl | h
    · exact .inr (.inl ⟨i, n, by rw [he], .inr ⟨by simp only; omega, in_.2⟩⟩)
    · exact none h
  · obtain ⟨-, -, r, hr1, hr2, hr3, hr4⟩ := z.data
    have ok := f i hi.small a b h' (he ▸ h1) (he ▸ h2) (he ▸ aim.high z h3)
    have bf := z.buffer
    -- A buffer in a share.
    have inside : ∀ {x l k}, k < c.shares → Runs x l s → (c.share k).start ≤ x → x + l ≤ (c.share k).start + c.buffer →
        l ≠ 0 → Parts c s := by
      intro x l k hk hrun h1 h2 h0
      obtain ⟨e1, e2⟩ := share_place hk
      rcases runs_in hrun (start := c.data) (length := r.length) (by omega) (by omega) hr4 (by omega) with rfl | h
      · obtain ⟨b, hb, w⟩ := z.covers hk
        exact .inr (.inr ⟨b, hb, within_trans (b := c.share k) (.inr ⟨h1, h2⟩) w (by show c.buffer ≠ 0; omega)⟩)
      · exact none h
    unfold Okay at ok
    unfold Config.Own at hi
    cases hp : p.receives with
    | true =>
      simp only [hp, ite_true] at m hi
      obtain ⟨own, size, hsize, hrun⟩ := m
      split at hi
      · next q0 =>
        rw [ite_eq_left hi] at ok
        rw [q0] at hsize
        obtain rfl := aim.buffer z hsize
        obtain ⟨k, hk, e⟩ := ok.2 own
        exact inside hk hrun (by omega) (by omega) (by omega)
      · subst hi
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at ok
        exact absurd ok.1 own
    | false =>
      simp only [hp, Bool.false_eq_true, ite_false] at m hi
      obtain ⟨own, hrun⟩ := m
      split at hi
      · next q0 =>
        rw [ite_eq_right (by omega), ite_eq_left hi.2] at ok
        obtain ⟨k, hk, w⟩ := ok.2 own
        by_cases h0 : bits b 0 14 = 0
        · rw [h0] at hrun
          refine none ?_
          rcases hrun with rfl | rfl
          · rfl
          · simp only; omega
        · rcases w with w | w
          · exact absurd w h0
          · exact inside hk hrun w.1 w.2 h0
      · subst hi
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at ok
        exact absurd ok.1 own

/-- **What it may touch lies in the memory that the driver was given.** -/
theorem touches {t : Trace} (z : c.Sizes) {p : Place} {s : Span} (h : Prepared c t p) (m : hardware.Touches t p s) :
    c.memory.grant.Covers s := by
  rcases touches_parts z h m with h | ⟨_, _, _, h⟩ | h
  · exact .inl (.inl h)
  · exact .inl h
  · exact .inr h

/-- What was prepared stays so. -/
theorem stays {e : Event} {t : Trace} {p : Place} (ha : Allows c e t) (h : Prepared c t p) : Prepared c (e :: t) p :=
  ⟨h.1, h.2.1.more, filled_stays ha h.2.2.1, fun r => aims_stays ha (h.2.2.2 r)⟩

/-- **The rules of the GEM driver.** -/
def rules (z : c.Sizes) : hardware.Rules c.memory.grant where
  Allows := Allows c
  Prepared := Prepared c
  begins k h := begins z k h
  moves _ h m := moves z h m
  stays ha _ := stays ha
  touches _ h m := touches z h m
  stores := by
    rintro a words last t ⟨i, x, y, h, hi, rfl, rfl, -, -⟩
    have := z.place 1 (i := i) (by omega)
    have l := words_length (c := c) x y h
    exact .inr ⟨by simp only; omega, by simp only; omega⟩

end OdoDrive.Gem
