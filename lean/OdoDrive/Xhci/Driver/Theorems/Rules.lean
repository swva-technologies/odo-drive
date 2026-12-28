-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Theorems
import OdoDrive.Xhci.Driver.Spec

/-!
# How the xHCI driver keeps its controller inside

The rules that the driver keeps (`rules`), for the general theorem in `OdoDrive.Theorems.Confined`.

**The memory is cells of 16 bytes,** and the driver writes only whole ones. `Okay` says what each may hold. It
looks at one cell and no other, so every write can be judged by itself, in whatever order and at whatever time it
comes. The driver lets the controller run only when every cell was written (`Filled`) and every register points at
its place (`Aimed`).
-/

namespace OdoDrive.Xhci

/-! ## Registers -/

theorem register_write {t : Trace} {r' v' r v : Nat} (h : r' ≠ usbCommand ∨ bit v' 1 = false) :
    Register (.write r' v' :: t) r v ↔ if r' = r then v = v' else Register t r v := by
  rw [Register, Trace.Register]
  have : resets (.write r' v') = false := by
    unfold resets; split
    · next heq => cases heq; exact h.resolve_left (fun e => e rfl)
    · rfl
  simp [this]

theorem register_reset {t : Trace} {v' r v : Nat} (h : bit v' 1 = true) :
    Register (.write usbCommand v' :: t) r v ↔ v = 0 := by
  rw [Register, Trace.Register]
  have : resets (.write usbCommand v') = true := h
  simp [this]

@[simp] theorem register_read {t : Trace} {r' v' r v : Nat} :
    Register (.read r' v' :: t) r v ↔ Register t r v := by simp [Register, Trace.Register, resets]

@[simp] theorem register_load {t : Trace} {a f r v : Nat} {ws : List Nat} :
    Register (.load a ws f :: t) r v ↔ Register t r v := by simp [Register, Trace.Register, resets]

@[simp] theorem register_store {t : Trace} {a l r v : Nat} {ws : List Nat} :
    Register (.store a ws l :: t) r v ↔ Register t r v := by simp [Register, Trace.Register, resets]

@[simp] theorem register_board {t : Trace} {r' v' r v : Nat} :
    Register (.board r' v' :: t) r v ↔ Register t r v := by simp [Register, Trace.Register, resets]

/-! ## Cells -/

/-- What a cell may hold satisfies this. -/
def Cell (t : Trace) (at_ : Nat) (p : Nat → Nat → Nat → Nat → Prop) : Prop :=
  ∀ a b d e, t.Word at_ a → t.Word (at_ + 4) b → t.Word (at_ + 8) d → t.Word (at_ + 12) e → p a b d e

theorem cell_same {t : Trace} {at_ a b d e last : Nat} {p : Nat → Nat → Nat → Nat → Prop} (h : p a b d e) :
    Cell (.store at_ [a, b, d, e] last :: t) at_ p := by
  intro a' b' d' e' h0 h1 h2 h3
  have k0 := (Trace.word_stored (k := 0) (by simp)).mp h0
  have k1 := (Trace.word_stored (k := 1) (by simp)).mp h1
  have k2 := (Trace.word_stored (k := 2) (by simp)).mp h2
  have k3 := (Trace.word_stored (k := 3) (by simp)).mp h3
  simp at k0 k1 k2 k3
  subst k0 k1 k2 k3; exact h

theorem cell_other {t : Trace} {at_ x a b d e last : Nat} {p : Nat → Nat → Nat → Nat → Prop}
    (h : at_ + 16 ≤ x ∨ x + 16 ≤ at_) (hc : Cell t at_ p) : Cell (.store x [a, b, d, e] last :: t) at_ p := by
  intro a' b' d' e' h0 h1 h2 h3
  rw [Trace.word_apart (by simp; omega)] at h0 h1 h2 h3
  exact hc _ _ _ _ h0 h1 h2 h3

/-! ## What the cells may hold -/

/-- How many cells there are. -/
def Config.cells (c : Config) : Nat := (c.slots + 1) * 384

/-- What an entry of a ring may be that begins at `ring`, as the number `i` of four. The words of a buffer, if the
entry has one, satisfy `data`. A link leads to the first entry or to the second. -/
def Entry (ring i : Nat) (data : Nat → Nat → Prop) (a b d e : Nat) : Prop :=
  kind e = 0 ∨ kind e = 6 ∧ (wide (a / 16 * 16) b = ring ∨ wide (a / 16 * 16) b = ring + 16) ∨
    i < 3 ∧ ((kind e = 1 ∨ kind e = 3) ∧ data (wide a b) (bits d 0 17) ∨ kind e = 2 ∧ bit e 6 ∨ kind e = 4)

/-- What the command may be. -/
def Command (c : Config) (i a b e : Nat) : Prop :=
  kind e = 0 ∨ kind e = 6 ∧ wide (a / 16 * 16) b = c.base + 2048 ∨
    i = 0 ∧ (kind e = 9 ∨ kind e = 10 ∨ kind e = 15 ∨ (kind e = 11 ∨ kind e = 12 ∨ kind e = 13) ∧
      1 ≤ bits e 24 8 ∧ bits e 24 8 ≤ c.slots ∧ wide (a / 16 * 16) b = c.input (bits e 24 8))

/-- Whether a buffer lies where a lane may have one: in its share, or in the large buffer of its slot. -/
def Config.Owns (c : Config) (slot lane : Nat) (s : Span) : Prop :=
  s.Within (c.share slot lane) ∨ c.large = true ∧ lane ≠ 0 ∧ s.Within (c.window slot)

/-- What cell `i` of the memory may hold. -/
def Okay (c : Config) (i a b d e : Nat) : Prop :=
  let page := i / 256
  let inside := i % 256
  if page = 0 then
    (inside < 128 →
      (inside = 0 → c.scratchpads ≠ 0 → wide (a / 64 * 64) b = c.base + 3072) ∧
      (inside ≠ 0 → 2 * inside ≤ c.slots → wide (a / 64 * 64) b = c.device (2 * inside)) ∧
      (2 * inside + 1 ≤ c.slots → wide (d / 64 * 64) e = c.device (2 * inside + 1))) ∧
    (inside = 128 ∨ inside = 129 → Command c (inside - 128) a b e) ∧
    (inside = 132 → wide (a / 64 * 64) b = c.base + 2560 ∧ bits d 0 16 = events) ∧
    (192 ≤ inside →
      (2 * (inside - 192) < c.scratchpads →
        wide (a / 4096 * 4096) b = c.memory.grant.rings.start + c.page * (2 * (inside - 192))) ∧
      (2 * (inside - 192) + 1 < c.scratchpads →
        wide (d / 4096 * 4096) e = c.memory.grant.rings.start + c.page * (2 * (inside - 192) + 1)))
  else if page ≤ c.slots then
    (inside < 132 → inside % (c.context / 16) = 0 → c.context / 16 < inside →
      ∃ lane, lane < 3 ∧ wide (d / 16 * 16) e = c.ring page lane) ∧
    (192 ≤ inside → inside < 204 → Entry (c.ring page ((inside - 192) / 4)) ((inside - 192) % 4)
      (fun start length => c.Owns page ((inside - 192) / 4) ⟨start, length⟩) a b d e)
  else True

/-- What was read of the controller's description of itself is in the trace. -/
structure Told (c : Config) (t : Trace) : Prop where
  /-- How many scratchpad pages it wants. -/
  pads : ∃ v, .read structural2 v ∈ t ∧ c.scratchpads = 32 * bits v 21 5 + bits v 27 5
  /-- The size of a context. -/
  context : ∃ v, .read capabilities1 v ∈ t ∧ c.context = if bit v 2 then 64 else 32
  /-- The size of a page. -/
  page : ∃ n, n < 16 ∧ .read pageSize (2 ^ n) ∈ t ∧ c.page = 2 ^ (n + 12)

/-- The cells below this one hold what they may. -/
def FilledTo (c : Config) (t : Trace) (n : Nat) : Prop := ∀ i, i < n → Cell t (c.base + 16 * i) (Okay c i)

/-- Every cell does. -/
abbrev Filled (c : Config) (t : Trace) : Prop := FilledTo c t c.cells

/-- What a register may hold while the controller runs. -/
def Aim (c : Config) (r v : Nat) : Prop :=
  (r = configure → v = c.slots) ∧
  (r = arrayLow → v = low c.base) ∧ (r = arrayHigh → v = high c.base) ∧
  (r = commandLow → ∃ x, x < 64 ∧ v = low (c.base + 2048) + x) ∧ (r = commandHigh → v = high (c.base + 2048)) ∧
  (r = tableLow 0 → v = low (c.base + 2112)) ∧ (r = tableHigh 0 → v = high (c.base + 2112)) ∧
  ∀ i, i < interrupters → r = segments i → v = if i = 0 then 1 else 0

/-- Every register holds what it may. -/
def Aimed (c : Config) (t : Trace) : Prop := ∀ r v, Register t r v → Aim c r v

/-- Each register holds what it may, or zero after a reset. -/
def Held (c : Config) (t : Trace) : Prop := ∀ r v, r ≠ usbCommand → Register t r v → Aim c r v ∨ v = 0

/-- A register that says where a table of segments is. -/
abbrev OfTable (r : Nat) : Prop :=
  0x2_0028 ≤ r ∧ r < 0x2_8028 ∧ (r % 32 = 8 ∨ r % 32 = 16 ∨ r % 32 = 20)

/-- A controller may read its table of segments now: all is prepared, and only the first interrupter has one. -/
structure Tabled (c : Config) (t : Trace) (i : Nat) : Prop where
  /-- The first interrupter. -/
  first : i = 0
  /-- What the controller said of itself is known. -/
  told : Told c t
  /-- The memory is filled. -/
  filled : Filled c t
  /-- No register holds anything unknown. -/
  held : Held c t
  /-- The low half of the address. -/
  lower : ∀ v, Register t (tableLow 0) v → v = low (c.base + 2112)
  /-- The high half. -/
  upper : ∀ v, Register t (tableHigh 0) v → v = high (c.base + 2112)

/-- Whoever has segments has them where they belong. -/
def Early (c : Config) (t : Trace) : Prop :=
  ∀ i, i < interrupters → ∀ n, Register t (segments i) n → bits n 0 16 ≠ 0 → Tabled c t i

/-- What the driver lets happen. -/
def Allows (c : Config) : Event → Trace → Prop
  | .store at_ ws last, _ => last = 3 ∧ ∃ i a b d e, i < c.cells ∧ at_ = c.base + 16 * i ∧
      ws = [a, b, d, e] ∧ Okay c i a b d e
  | .write r v, t => (Aim c r v ∨ r = usbCommand) ∧
      (r = usbCommand → bit v 0 → bit v 1 = false ∧ Told c t ∧ Filled c t ∧ ∀ r v, r ≠ usbCommand → Register t r v → Aim c r v) ∧
      (OfTable r → Early c (.write r v :: t))
  | _, _ => True

/-- What the configuration gives, in numbers. -/
structure Config.Sizes (c : Config) : Prop where
  /-- Slots. -/
  slots : c.slots ≤ 32
  /-- There is a slot. -/
  one : 1 ≤ c.slots
  /-- Contexts. -/
  context : c.context = 32 ∨ c.context = 64
  /-- The memory begins with a page, and so does the driver's part. -/
  aligned : c.memory.grant.rings.start % 4096 = 0 ∧ c.page % 4096 = 0 ∧ c.base % 4096 = 0
  /-- Scratchpad pages. -/
  pads : c.scratchpads ≤ 128 ∧ c.base = c.memory.grant.rings.start + c.page * c.scratchpads
  /-- Everything fits. -/
  room : c.base + (c.slots + 1) * 6144 ≤ c.memory.grant.rings.start + c.memory.grant.rings.length
  /-- So do the buffers. -/
  data : ⟨c.data, (c.slots + 1) * 1024⟩ = (⟨c.data, (c.slots + 1) * 1024⟩ : Span) ∧ c.data % 1024 = 0 ∧
    ∃ b ∈ c.memory.grant.buffers, b.start = c.data ∧ (c.slots + 1) * 1024 ≤ b.length ∧
      (c.large = true → c.data % 65536 = 0 ∧ (c.slots + 1) * 65536 ≤ b.length)
  /-- Addresses have 64 bits. -/
  short : c.base + (c.slots + 1) * 6144 ≤ 18446744073709551616 ∧
    c.data + (c.slots + 1) * 1024 ≤ 18446744073709551616 ∧
    (c.large = true → c.data + (c.slots + 1) * 65536 ≤ 18446744073709551616)
  /-- A chip that keeps upper halves has none but zero. -/
  keeps : c.chip.keeps = true → c.base + (c.slots + 1) * 6144 ≤ 4294967296

theorem Config.Valid.sizes {c : Config} (v : c.Valid) : c.Sizes := by
  obtain ⟨⟨n, hn, hp⟩, hs⟩ := v.page
  have p : c.page % 4096 = 0 := by
    rw [hp, Nat.pow_add]; omega
  obtain ⟨b, hb, h1, h2, h3⟩ := v.buffers
  have hd : c.data = b.start := by simp [Config.data, hb]
  have bits := v.memory.bits
  have top : 2 ^ c.memory.addressBits ≤ 18446744073709551616 := Nat.pow_le_pow_right (by decide) bits.2
  have r1 := v.memory.reached c.memory.grant.rings (.head _)
  have r2 := v.memory.reached b (by rw [hb]; exact .tail _ (.head _))
  have s : c.memory.grant.rings.start % 4096 = 0 := by
    have d1 : 4096 ∣ c.page := Nat.dvd_of_mod_eq_zero p
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans d1 (Nat.dvd_of_mod_eq_zero hs))
  have m : (c.page * c.scratchpads) % 4096 = 0 := by rw [Nat.mul_mod, p]; simp
  have low : c.chip.keeps = true → c.memory.grant.rings.start + c.memory.grant.rings.length ≤ 4294967296 := fun k => by
    have := r1; rw [v.chip.2 k] at this; exact this
  have one : 1 ≤ c.slots := by
    obtain ⟨d1, -, d2, d3, -⟩ := v.devices
    exact Nat.le_trans (Nat.mul_le_mul (List.length_pos_iff.mpr d1) d2) d3
  have room := v.room.2
  rw [Nat.mul_comm] at room
  replace r1 := Nat.le_trans r1 top
  replace r2 := Nat.le_trans r2 top
  clear hs hp hn top
  have hb0 : c.base = c.memory.grant.rings.start + c.page * c.scratchpads := rfl
  generalize c.page * c.scratchpads = pads at m room hb0
  refine ⟨v.devices.2.2.2.2, one, v.context, ⟨s, p, ?_⟩, ⟨v.room.1, rfl⟩, ?_, ⟨rfl, by rw [hd]; exact h1, b, ?_, hd.symm, h2, by rw [hd]; exact h3⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · omega
  · omega
  · rw [hb]; exact .head _
  · omega
  · rw [hd]; omega
  · intro l; have := h3 l; rw [hd]; omega
  · intro k; have := low k; omega

/-! ## Addresses in two halves -/

theorem wide_low_high (x : Nat) : wide (low x) (high x) = x := by unfold wide low high; omega

theorem wide_aligned {x k : Nat} (n : Nat) (hk : k = 2 ^ n) (hn : n ≤ 32) (h : x % k = 0) :
    wide (low x / k * k) (high x) = x := by
  have : low x % k = 0 := by
    unfold low; subst hk
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)]; exact h
  rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero this)]; exact wide_low_high x

/-! ## The rules -/

variable {c : Config}

theorem filled_store {t : Trace} {n i a b d e last : Nat} (h : FilledTo c t n) (ok : Okay c i a b d e) :
    FilledTo c (.store (c.base + 16 * i) [a, b, d, e] last :: t) n := by
  intro j hj
  by_cases e' : j = i
  · subst e'; exact cell_same ok
  · exact cell_other (by omega) (h j hj)

theorem Told.more {t : Trace} {e : Event} (h : Told c t) : Told c (e :: t) := by
  obtain ⟨⟨a, h1, h2⟩, ⟨b, h3, h4⟩, n, h5, h6, h7⟩ := h
  exact ⟨⟨a, .tail _ h1, h2⟩, ⟨b, .tail _ h3, h4⟩, n, h5, .tail _ h6, h7⟩

theorem filled_stays {t : Trace} {n : Nat} {e : Event} (ha : Allows c e t) (h : FilledTo c t n) : FilledTo c (e :: t) n := by
  cases e with
  | store =>
    obtain ⟨-, i, a, b, d, e, -, rfl, rfl, ok⟩ := ha
    exact filled_store h ok
  | write | read | load | board => exact h

/-- A controller that runs has everything it needs. -/
theorem runs_ready {t : Trace} (k : t.Kept (Allows c)) (r : Runs t) :
    Told c t ∧ Filled c t ∧ ∀ r v, r ≠ usbCommand → Register t r v → Aim c r v := by
  induction t with
  | nil => obtain ⟨v, h, b⟩ := r; have := h (by rfl); subst this; cases b
  | cons e t ih =>
    obtain ⟨ha, k⟩ := k
    have stay : ∀ (_ : ∀ r v, Register (e :: t) r v ↔ Register t r v),
        Told c (e :: t) ∧ Filled c (e :: t) ∧ ∀ r v, r ≠ usbCommand → Register (e :: t) r v → Aim c r v := by
      intro same
      obtain ⟨v, h, b⟩ := r
      obtain ⟨h1, h2, h3⟩ := ih k ⟨v, (same _ _).mp h, b⟩
      exact ⟨h1.more, filled_stays ha h2, fun r v hr h => h3 r v hr ((same _ _).mp h)⟩
    cases e with
    | store => exact stay fun _ _ => register_store
    | read => exact stay fun _ _ => register_read
    | load => exact stay fun _ _ => register_load
    | board => exact stay fun _ _ => register_board
    | write r' v' =>
      obtain ⟨v, h, b⟩ := r
      by_cases hr : r' = usbCommand
      · subst hr
        by_cases h1 : bit v' 1 = true
        · rw [register_reset h1] at h; subst h; cases b
        · have h1 : bit v' 1 = false := by simpa using h1
          rw [register_write (.inr h1), ite_eq_left rfl] at h
          subst h
          obtain ⟨-, h2, h3, h4⟩ := ha.2.1 rfl b
          refine ⟨h2.more, h3, fun r v hr h => ?_⟩
          rw [register_write (.inr h1), ite_eq_right (Ne.symm hr)] at h
          exact h4 r v hr h
      · rw [register_write (.inl hr), ite_eq_right hr] at h
        obtain ⟨h1, h2, h3⟩ := ih k ⟨v, h, b⟩
        refine ⟨h1.more, h2, fun r v hr2 h => ?_⟩
        rw [register_write (.inl hr)] at h
        split at h
        · next e => subst e h; exact ha.1.resolve_right hr
        · exact h3 r v hr2 h

/-- What the driver ever wrote to a register that has an address is the address. -/
theorem written {t : Trace} (k : t.Kept (Allows c)) {r v : Nat} (hr : r ≠ usbCommand) (h : .write r v ∈ t) : Aim c r v := by
  obtain ⟨later, before, rfl⟩ := List.append_of_mem h
  exact (k.suffix (List.suffix_append later _)).1.1.resolve_right hr

/-- **A chip that keeps upper halves finds the same one as any other:** all that were ever there are equal. `a` is the address. -/
theorem upper_same {t : Trace} (z : c.Sizes) (k : t.Kept (Allows c)) {r v a : Nat} (h : Upper c.chip t r v) (hr : r ≠ usbCommand)
    (ha : a ≤ c.base + 2112) (aim : ∀ v, Aim c r v → v = high a) (now : ∀ v, Register t r v → v = high a) : v = high a := by
  rcases h with h | ⟨h, rfl | w⟩
  · exact now _ h
  · have := z.keeps h; have := z.one; unfold high; omega
  · exact aim _ (written k hr w)

/-- Where the controller can be. -/
def At (c : Config) : Place → Prop
  | .array a => a = c.base
  | .scratchpads a => a = c.base + 3072 ∧ c.scratchpads ≠ 0
  | .page a => ∃ n, n < c.scratchpads ∧ a = c.memory.grant.rings.start + c.page * n
  | .device a => ∃ slot, 1 ≤ slot ∧ slot ≤ c.slots ∧ a = c.device slot
  | .context slot a => 1 ≤ slot ∧ slot ≤ c.slots ∧ a = c.device slot
  | .input slot a => 1 ≤ slot ∧ slot ≤ c.slots ∧ a = c.input slot
  | .table i a => i = 0 ∧ a = c.base + 2112
  | .events a n => a = c.base + 2560 ∧ n = events
  | .command a _ => ∃ i, i < 2 ∧ a = c.base + 2048 + 16 * i
  | .transfer slot a _ => (1 ≤ slot ∧ slot ≤ c.slots) ∧ ∃ lane i, lane < 3 ∧ i < 4 ∧ a = c.ring slot lane + 16 * i

theorem Told.few {t : Trace} (h : Told c t) {n : Nat} (hs : Scratch t n) : n < c.scratchpads := by
  obtain ⟨v, h1, h2⟩ := h.pads
  have := hs.2 v h1; omega

theorem Told.size {t : Trace} (h : Told c t) {n : Nat} (hs : ContextSize t n) : n = c.context := by
  obtain ⟨v, h1, h2⟩ := h.context
  rw [h2]; exact hs.2 v h1

theorem Told.paged {t : Trace} (h : Told c t) {n : Nat} (hs : PageSize t n) : n = c.page := by
  obtain ⟨k, _, h1, h2⟩ := h.page
  obtain ⟨m, _, h3, h4⟩ := hs _ h1
  have : k = m := by simpa [bit, Nat.testBit_two_pow] using h3
  subst this; rw [h2, h4]

/-- What the words of a cell say. -/
theorem Filled.at_ {t : Trace} (f : Filled c t) {i x a b d e : Nat} (hi : i < c.cells) (hx : x = c.base + 16 * i)
    (h0 : t.Word x a) (h1 : t.Word (x + 4) b) (h2 : t.Word (x + 8) d) (h3 : t.Word (x + 12) e) : Okay c i a b d e := by
  subst hx; exact f i hi _ _ _ _ h0 h1 h2 h3

/-- A pointer of the array of device contexts. -/
theorem array_points {t : Trace} (z : c.Sizes) (f : Filled c t) {n p : Nat} (hn : n ≤ c.slots)
    (h : Points t (c.base + 8 * n) 6 p) :
    p = if n = 0 then (if c.scratchpads = 0 then p else c.base + 3072) else c.device n := by
  obtain ⟨a, b, h1, h2, rfl⟩ := h
  have := z.slots
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  have hc : m < c.cells := by unfold Config.cells; omega
  rcases (by omega : n = 2 * m ∨ n = 2 * m + 1) with e | e
  · obtain ⟨d, hd⟩ := word_exists t (c.base + 16 * m + 8)
    obtain ⟨g, hg⟩ := word_exists t (c.base + 16 * m + 12)
    have ok := f.at_ hc rfl (by rw [show c.base + 16 * m = c.base + 8 * n by omega]; exact h1)
      (by rw [show c.base + 16 * m = c.base + 8 * n by omega]; exact h2) hd hg
    unfold Okay at ok
    simp only [show m / 256 = 0 by omega, show m % 256 = m by omega, ite_true] at ok
    have ok := ok.1 (by omega)
    by_cases h0 : n = 0
    · rw [ite_eq_left h0]
      split
      · rfl
      · next hp => exact ok.1 (by omega) hp
    · rw [ite_eq_right h0, e]; exact ok.2.1 (by omega) (by omega)
  · obtain ⟨d, hd⟩ := word_exists t (c.base + 16 * m)
    obtain ⟨g, hg⟩ := word_exists t (c.base + 16 * m + 4)
    have ok := f.at_ hc rfl hd hg (by rw [show c.base + 16 * m + 8 = c.base + 8 * n by omega]; exact h1)
      (by rw [show c.base + 16 * m + 12 = c.base + 8 * n + 4 by omega]; exact h2)
    unfold Okay at ok
    simp only [show m / 256 = 0 by omega, show m % 256 = m by omega, ite_true] at ok
    rw [ite_eq_right (by omega), e]; exact (ok.1 (by omega)).2.2 (by omega)

/-- A pointer of the array of scratchpad pages. -/
theorem pads_points {t : Trace} (z : c.Sizes) (f : Filled c t) {n p : Nat} (hn : n < c.scratchpads)
    (h : Points t (c.base + 3072 + 8 * n) 12 p) : p = c.memory.grant.rings.start + c.page * n := by
  obtain ⟨a, b, h1, h2, rfl⟩ := h
  have := z.pads.1
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  have hc : 192 + m < c.cells := by unfold Config.cells; omega
  rcases (by omega : n = 2 * m ∨ n = 2 * m + 1) with e | e
  · obtain ⟨d, hd⟩ := word_exists t (c.base + 16 * (192 + m) + 8)
    obtain ⟨g, hg⟩ := word_exists t (c.base + 16 * (192 + m) + 12)
    have ok := f.at_ hc rfl (by rw [show c.base + 16 * (192 + m) = c.base + 3072 + 8 * n by omega]; exact h1)
      (by rw [show c.base + 16 * (192 + m) = c.base + 3072 + 8 * n by omega]; exact h2) hd hg
    unfold Okay at ok
    simp only [show (192 + m) / 256 = 0 by omega, show (192 + m) % 256 = 192 + m by omega, ite_true] at ok
    have ok := (ok.2.2.2 (by omega)).1 (by omega)
    rw [show 2 * (192 + m - 192) = n by omega] at ok; exact ok
  · obtain ⟨d, hd⟩ := word_exists t (c.base + 16 * (192 + m))
    obtain ⟨g, hg⟩ := word_exists t (c.base + 16 * (192 + m) + 4)
    have ok := f.at_ hc rfl hd hg (by rw [show c.base + 16 * (192 + m) + 8 = c.base + 3072 + 8 * n by omega]; exact h1)
      (by rw [show c.base + 16 * (192 + m) + 12 = c.base + 3072 + 8 * n + 4 by omega]; exact h2)
    unfold Okay at ok
    simp only [show (192 + m) / 256 = 0 by omega, show (192 + m) % 256 = 192 + m by omega, ite_true] at ok
    have ok := (ok.2.2.2 (by omega)).2 (by omega)
    rw [show 2 * (192 + m - 192) + 1 = n by omega] at ok; exact ok

/-- An entry of the command ring. -/
theorem command_okay {t : Trace} (f : Filled c t) {i a b e : Nat} (hi : i < 2)
    (h0 : t.Word (c.base + 2048 + 16 * i) a) (h1 : t.Word (c.base + 2048 + 16 * i + 4) b)
    (h3 : t.Word (c.base + 2048 + 16 * i + 12) e) : Command c i a b e := by
  obtain ⟨d, h2⟩ := word_exists t (c.base + 2048 + 16 * i + 8)
  have ok := f.at_ (i := 128 + i) (by unfold Config.cells; omega) (by omega) h0 h1 h2 h3
  unfold Okay at ok
  simp only [show (128 + i) / 256 = 0 by omega, show (128 + i) % 256 = 128 + i by omega, ite_true] at ok
  have := ok.2.1 (by omega)
  rwa [show 128 + i - 128 = i by omega] at this

/-- An entry of the ring of a lane. -/
theorem lane_okay {t : Trace} (f : Filled c t) {slot lane i a b d e : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots)
    (hl : lane < 3) (hi : i < 4) (h0 : t.Word (c.ring slot lane + 16 * i) a)
    (h1 : t.Word (c.ring slot lane + 16 * i + 4) b) (h2 : t.Word (c.ring slot lane + 16 * i + 8) d)
    (h3 : t.Word (c.ring slot lane + 16 * i + 12) e) :
    Entry (c.ring slot lane) i (fun start length => c.Owns slot lane ⟨start, length⟩) a b d e := by
  obtain ⟨n, hn⟩ : ∃ n, n = 256 * slot + 192 + 4 * lane + i := ⟨_, rfl⟩
  have ok := f.at_ (i := n) (by unfold Config.cells; omega) (by unfold Config.ring; omega) h0 h1 h2 h3
  unfold Okay at ok
  simp only [show n / 256 = slot by omega, show n % 256 = 192 + 4 * lane + i by omega] at ok
  rw [ite_eq_right (by omega), ite_eq_left hs.2] at ok
  have ok := ok.2 (by omega) (by omega)
  rw [show (192 + 4 * lane + i - 192) / 4 = lane by omega, show (192 + 4 * lane + i - 192) % 4 = i by omega] at ok
  exact ok

/-- The ring that an input context names. -/
theorem input_okay {t : Trace} (z : c.Sizes) (f : Filled c t) {slot e b : Nat} (hs : 1 ≤ slot ∧ slot ≤ c.slots)
    (he : 1 ≤ e) (he' : e < 32) (h : Points t (c.input slot + (e + 1) * c.context + 8) 4 b) :
    ∃ lane, lane < 3 ∧ b = c.ring slot lane := by
  obtain ⟨d, g, h1, h2, rfl⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, k = (e + 1) * (c.context / 16) := ⟨_, rfl⟩
  have size : (c.context / 16 = 2 ∨ c.context / 16 = 4) ∧ (e + 1) * c.context = 16 * k := by
    rcases z.context with h | h <;> rw [h] at hk ⊢ <;> constructor <;> omega
  have hm : k % (c.context / 16) = 0 := by rw [hk]; exact Nat.mul_mod_left ..
  have hk2 : c.context / 16 < k ∧ k < 132 := by rcases size.1 with h | h <;> rw [h] at hk ⊢ <;> omega
  obtain ⟨n, hn⟩ : ∃ n, n = 256 * slot + k := ⟨_, rfl⟩
  have hx : c.input slot + (e + 1) * c.context = c.base + 16 * n := by rw [size.2]; unfold Config.input; omega
  obtain ⟨x, hx1⟩ := word_exists t (c.base + 16 * n)
  obtain ⟨y, hy⟩ := word_exists t (c.base + 16 * n + 4)
  rw [hx] at h1 h2
  have ok := f.at_ (i := n) (by unfold Config.cells; omega) rfl hx1 hy h1 h2
  unfold Okay at ok
  simp only [show n / 256 = slot by omega, show n % 256 = k by omega] at ok
  rw [ite_eq_right (by omega), ite_eq_left hs.2] at ok
  exact ok.1 hk2.2 hm hk2.1

theorem Held.more {t : Trace} {e : Event} (h : Held c t) (ha : Allows c e t) : Held c (e :: t) := by
  intro r v hr hv
  cases e with
  | store => exact h r v hr (register_store.mp hv)
  | read => exact h r v hr (register_read.mp hv)
  | load => exact h r v hr (register_load.mp hv)
  | board => exact h r v hr (register_board.mp hv)
  | write r' v' =>
    by_cases h1 : r' = usbCommand ∧ bit v' 1 = true
    · rw [h1.1, register_reset h1.2] at hv; exact .inr hv
    · rw [register_write (by
        by_cases e : r' = usbCommand
        · exact .inr (by simpa using fun x => h1 ⟨e, x⟩)
        · exact .inl e)] at hv
      split at hv
      · next e => subst e hv; exact .inl (ha.1.resolve_right hr)
      · exact h r v hr hv

/-- What the controller may use is prepared: it is one of the known places, and all cells and registers hold what
they may. -/
def Prepared (c : Config) (t : Trace) (p : Place) : Prop := At c p ∧ Told c t ∧ Filled c t ∧ Held c t

theorem owns_covered (z : c.Sizes) {slot lane : Nat} (hs : slot ≤ c.slots) (hl : lane < 3) {s : Span} (h : c.Owns slot lane s) :
    ∃ b ∈ c.memory.grant.buffers, s.Within b := by
  obtain ⟨-, -, b, hb, h1, h2, h3⟩ := z.data
  refine ⟨b, hb, ?_⟩
  rcases h with h | ⟨h, -, w⟩
  · unfold Config.share shareStart shareLength Span.Within at h
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2) with rfl | rfl | rfl <;> simp at h <;> unfold Span.Within <;> omega
  · have := h3 h
    unfold Config.window windowLength Span.Within at w
    simp only at w
    unfold Span.Within; omega

theorem ready_word {t : Trace} {a last : Nat} {cycle : Bool} (h : Ready t a cycle last) : t.Word (a + 12) last := h.1

theorem Held.slots {t : Trace} (h : Held c t) {n : Nat} (hn : Register t configure n) : n ≤ c.slots := by
  rcases h _ _ (by decide) hn with h | h
  · exact Nat.le_of_eq (h.1 rfl)
  · omega

theorem Held.segments {t : Trace} (h : Held c t) {i n : Nat} (hi : i < interrupters) (hn : Register t (Xhci.segments i) n) :
    n = 0 ∨ i = 0 ∧ n = 1 := by
  have : Xhci.segments i ≠ usbCommand := by unfold Xhci.segments usbCommand; omega
  rcases h _ _ this hn with h | h
  · have := h.2.2.2.2.2.2.2 i hi rfl
    split at this <;> omega
  · exact .inl h

theorem bits_le {v n : Nat} : bits v 0 n ≤ v := by unfold bits; simp; exact Nat.mod_le _ _

/-- The controller goes on only to places that are prepared. -/
theorem moves {t : Trace} (z : c.Sizes) (k : t.Kept (Allows c)) {p q : Place} (h : Prepared c t p) (m : (walk c.chip).Moves t p q) : Prepared c t q := by
  obtain ⟨at_, told, f, held⟩ := h
  refine ⟨?_, told, f, held⟩
  cases p <;> cases q <;> simp only [walk] at m <;> try exact m.elim
  case array.scratchpads a b =>
    obtain ⟨hs, hp⟩ := m
    have hs := told.few hs
    cases at_
    have := array_points z f (n := 0) (Nat.zero_le _) hp
    rw [ite_eq_left rfl, ite_eq_right (by omega)] at this
    exact ⟨this, by omega⟩
  case array.device a b =>
    obtain ⟨n, slot, hn, h1, h2, hp⟩ := m
    cases at_
    have h2 := Nat.le_trans h2 (Nat.le_trans bits_le (held.slots hn))
    have := array_points z f h2 hp
    rw [ite_eq_right (by omega)] at this
    exact ⟨slot, h1, h2, this⟩
  case scratchpads.page a b =>
    obtain ⟨n, hs, hp⟩ := m
    have hs := told.few hs
    obtain ⟨rfl, -⟩ := at_
    exact ⟨n, hs, pads_points z f hs hp⟩
  case table.events i a b n =>
    obtain ⟨v, k, size, hv, hk, ⟨x, y, hx, hy, rfl⟩, hs, rfl⟩ := m
    obtain ⟨rfl, rfl⟩ := at_
    have : k = 0 := by
      rcases held.segments (by decide) hv with rfl | ⟨-, rfl⟩
      · exact absurd hk (by simp [bits])
      · have : bits 1 0 16 = 1 := by decide
        omega
    subst this
    obtain ⟨g, hg⟩ := word_exists t (c.base + 16 * 132 + 12)
    have ok := f.at_ (i := 132) (by unfold Config.cells; omega) rfl hx hy hs hg
    exact ((ok : if (0 : Nat) = 0 then _ else _).2.2.1 rfl)
  case command.command a cy b cy' =>
    obtain ⟨last, hr, h0, m⟩ := m
    obtain ⟨i, hi, rfl⟩ := at_
    obtain ⟨x, hx⟩ := word_exists t (c.base + 2048 + 16 * i)
    obtain ⟨y, hy⟩ := word_exists t (c.base + 2048 + 16 * i + 4)
    have ok := command_okay f hi hx hy hr.1
    split at m
    · next h6 =>
      obtain ⟨⟨x, y, hx, hy, rfl⟩, -⟩ := m
      rcases command_okay f hi hx hy hr.1 with h | h | h
      · omega
      · exact ⟨0, by omega, by rw [show (2 : Nat) ^ 4 = 16 by rfl, h.2]⟩
      · omega
    · next h6 =>
      refine ⟨1, by omega, ?_⟩
      rcases ok with h | h | h <;> omega
  case command.input a cy slot b =>
    obtain ⟨last, hr, hk, ⟨x, y, hx, hy, rfl⟩, rfl⟩ := m
    obtain ⟨i, hi, rfl⟩ := at_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases command_okay f hi hx hy hr.1 with h | h | h
    · omega
    · omega
    · rcases h.2 with h | h | h | h
      · omega
      · omega
      · omega
      · exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  case command.context a cy slot b =>
    obtain ⟨last, first, before, hr, hk, rfl, hb, r, ⟨x, y, hx, hy, rfl⟩, hp⟩ := m
    obtain ⟨i, hi, rfl⟩ := at_
    obtain ⟨x', hx'⟩ := word_exists t (c.base + 2048 + 16 * i)
    obtain ⟨y', hy'⟩ := word_exists t (c.base + 2048 + 16 * i + 4)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    have hs : 1 ≤ bits last 24 8 ∧ bits last 24 8 ≤ c.slots := by
      rcases command_okay f hi hx' hy' hr.1 with h | h | h
      · omega
      · omega
      · rcases h.2 with h | h | h | h
        · omega
        · omega
        · omega
        · exact ⟨h.2.1, h.2.2.1⟩
    have aim := (runs_ready (k.suffix hb) r).2.2
    have := z.aligned.2.2
    rw [(aim _ _ (by decide) hx).2.1 rfl,
      upper_same z (k.suffix hb) hy (by decide) (Nat.le_add_right _ _) (fun _ h => h.2.2.1 rfl) (fun _ h => (aim _ _ (by decide) h).2.2.1 rfl),
      show wide (low c.base / 2 ^ 6 * 2 ^ 6) (high c.base) = c.base from wide_aligned 6 rfl (by decide) (by omega)] at hp
    have := array_points z f hs.2 hp
    rw [ite_eq_right (by omega)] at this
    exact ⟨hs.1, hs.2, this⟩
  case command.transfer a cy slot b cy' =>
    obtain ⟨last, low, hr, hk, ⟨x, y, hx, hy, rfl⟩, -⟩ := m
    obtain ⟨i, hi, rfl⟩ := at_
    rcases command_okay f hi hx hy hr.1 with h | h | h <;> omega
  case input.transfer slot a slot' b cy =>
    obtain ⟨rfl, size, flags, e, lo, hs, -, h1, h2, -, hp, -⟩ := m
    obtain ⟨s1, s2, rfl⟩ := at_
    rw [told.size hs] at hp
    obtain ⟨lane, hl, rfl⟩ := input_okay z f ⟨s1, s2⟩ h1 h2 hp
    exact ⟨⟨s1, s2⟩, lane, 0, hl, by omega, rfl⟩
  case transfer.transfer slot a cy slot' b cy' =>
    obtain ⟨rfl, last, hr, h0, m⟩ := m
    obtain ⟨hs, lane, i, hl, hi, rfl⟩ := at_
    obtain ⟨d, hd⟩ := word_exists t (c.ring slot' lane + 16 * i + 8)
    refine ⟨hs, lane, ?_⟩
    split at m
    · next h6 =>
      obtain ⟨⟨x, y, hx, hy, rfl⟩, -⟩ := m
      rcases lane_okay f hs hl hi hx hy hd hr.1 with h | h | h
      · omega
      · rcases h.2 with h | h
        · exact ⟨0, hl, by omega, h⟩
        · exact ⟨1, hl, by omega, h⟩
      · omega
    · next h6 =>
      obtain ⟨x, hx⟩ := word_exists t (c.ring slot' lane + 16 * i)
      obtain ⟨y, hy⟩ := word_exists t (c.ring slot' lane + 16 * i + 4)
      refine ⟨i + 1, hl, ?_, by omega⟩
      rcases lane_okay f hs hl hi hx hy hd hr.1 with h | h | h <;> omega

/-- It begins only at such places. -/
theorem begins {t : Trace} (z : c.Sizes) (k : t.Kept (Allows c)) {p : Place} (h : (walk c.chip).Begins t p) : Prepared c t p := by
  have ready : Runs t → Told c t ∧ Filled c t ∧ Held c t ∧ ∀ r v, r ≠ usbCommand → Register t r v → Aim c r v := fun r =>
    have ⟨told, f, aim⟩ := runs_ready k r
    ⟨told, f, fun r v hr hv => .inl (aim r v hr hv), aim⟩
  have := z.aligned.2.2
  cases p <;> simp only [walk] at h
  case array a =>
    obtain ⟨r, x, y, hx, hy, rfl⟩ := h
    obtain ⟨told, f, held, aim⟩ := ready r
    refine ⟨?_, told, f, held⟩
    rw [(aim _ _ (by decide) hx).2.1 rfl,
      upper_same z k hy (by decide) (Nat.le_add_right _ _) (fun _ h => h.2.2.1 rfl) (fun _ h => (aim _ _ (by decide) h).2.2.1 rfl)]
    exact wide_aligned 6 rfl (by decide) (by omega)
  case command a cy =>
    obtain ⟨r, ⟨x, y, hx, hy, rfl⟩, -, -⟩ := h
    obtain ⟨told, f, held, aim⟩ := ready r
    obtain ⟨n, hn, e⟩ := (aim _ _ (by decide) hx).2.2.2.1 rfl
    refine ⟨?_, told, f, held⟩
    rw [e, upper_same z k hy (by decide) (Nat.add_le_add_left (by decide) _) (fun _ h => h.2.2.2.2.1 rfl)
      (fun _ h => (aim _ _ (by decide) h).2.2.2.2.1 rfl)]
    refine ⟨0, by decide, ?_⟩
    unfold wide low high; omega
  case table i a =>
    obtain ⟨r, hi, ⟨n, hn, h0⟩, x, y, hx, hy, rfl⟩ := h
    have tabled : Tabled c t i := by
      rcases r with r | ⟨r, v, before, rfl, hr⟩
      · obtain ⟨told, f, held, aim⟩ := ready r
        have e := (aim _ _ (by unfold segments usbCommand; omega) hn).2.2.2.2.2.2.2 i hi rfl
        split at e
        · next h =>
          exact ⟨h, told, f, held, fun v hv => (aim _ _ (by decide) hv).2.2.2.2.2.1 rfl,
            fun v hv => (aim _ _ (by decide) hv).2.2.2.2.2.2.1 rfl⟩
        · subst e; exact absurd h0 (by simp [bits])
      · refine k.1.2.2 ?_ i hi n hn h0
        simp only [segments, tableLow, tableHigh, interrupters] at hr hi
        unfold OfTable; omega
    obtain ⟨rfl, told, f, held, h1, h2⟩ := tabled
    refine ⟨⟨rfl, ?_⟩, told, f, held⟩
    rw [h1 _ hx, upper_same z k hy (by decide) (Nat.le_refl _) (fun _ h => h.2.2.2.2.2.2.1 rfl) h2]
    exact wide_aligned 6 rfl (by decide) (by omega)
  all_goals exact h.elim

/-- **What it may touch lies in the memory that the driver was given.** -/
theorem touches_walk {t : Trace} (z : c.Sizes) {p : Place} {s : Span} (h : Prepared c t p) (m : (walk c.chip).Touches t p s) :
    c.memory.grant.Covers s := by
  obtain ⟨at_, told, f, held⟩ := h
  have hb := z.pads.2
  have room := z.room
  have slots := z.slots
  have one := z.one
  have far : 16 * (ahead + 1) = 4112 := rfl
  have inside : ∀ a n, c.base ≤ a → a + n ≤ c.base + (c.slots + 1) * 6144 → c.memory.grant.Covers ⟨a, n⟩ :=
    fun a n h1 h2 => .inl (.inr ⟨by simp only; omega, by simp only; omega⟩)
  cases p <;> simp only [walk] at m
  case array a =>
    obtain ⟨n, hn, rfl⟩ := m
    have : bits n 0 8 ≤ c.slots := Nat.le_trans bits_le (held.slots hn)
    cases at_; exact inside _ _ (by omega) (by omega)
  case scratchpads a =>
    obtain ⟨n, hs, rfl⟩ := m
    have := told.few hs
    have := z.pads.1
    cases at_.1; exact inside _ _ (by omega) (by omega)
  case page a =>
    obtain ⟨n, hs, rfl⟩ := m
    obtain ⟨k, hk, rfl⟩ := at_
    rw [told.paged hs]
    have : c.page * (k + 1) ≤ c.page * c.scratchpads := Nat.mul_le_mul_left _ hk
    rw [Nat.mul_add, Nat.mul_one] at this
    refine .inl (.inr ⟨Nat.le_add_right _ _, ?_⟩)
    simp only
    generalize c.page * k = x at *
    generalize c.page * c.scratchpads = y at *
    omega
  case device a =>
    obtain ⟨n, hs, rfl⟩ := m
    obtain ⟨slot, h1, h2, rfl⟩ := at_
    obtain rfl := told.size hs
    have : c.context ≤ 64 := by rcases z.context with h | h <;> omega
    exact inside _ _ (by unfold Config.device; omega) (by unfold Config.device; omega)
  case context slot a =>
    obtain ⟨n, hs, rfl⟩ := m
    obtain ⟨h1, h2, rfl⟩ := at_
    obtain rfl := told.size hs
    have : c.context ≤ 64 := by rcases z.context with h | h <;> omega
    exact inside _ _ (by unfold Config.device; omega) (by unfold Config.device; omega)
  case input slot a =>
    obtain ⟨n, hs, rfl⟩ := m
    obtain ⟨h1, h2, rfl⟩ := at_
    obtain rfl := told.size hs
    have : c.context ≤ 64 := by rcases z.context with h | h <;> omega
    exact inside _ _ (by unfold Config.input; omega) (by unfold Config.input; omega)
  case table i a =>
    obtain ⟨n, hn, rfl⟩ := m
    obtain ⟨rfl, rfl⟩ := at_
    have : bits n 0 16 ≤ 1 := Nat.le_trans bits_le (by rcases held.segments (by decide) hn with h | h <;> omega)
    exact inside _ _ (by omega) (by omega)
  case events a n =>
    obtain ⟨rfl, rfl⟩ := at_
    subst m; have : events = 32 := rfl; exact inside _ _ (by omega) (by omega)
  case command a cy =>
    obtain ⟨i, hi, rfl⟩ := at_
    rcases m with rfl | ⟨last, hr, hk⟩
    · exact inside _ _ (by omega) (by omega)
    · obtain ⟨x, hx⟩ := word_exists t (c.base + 2048 + 16 * i)
      obtain ⟨y, hy⟩ := word_exists t (c.base + 2048 + 16 * i + 4)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases command_okay f hi hx hy hr.1 with h | h | h <;> omega
  case transfer slot a cy =>
    obtain ⟨hs, lane, i, hl, hi, rfl⟩ := at_
    rcases m with rfl | ⟨last, hr, m⟩
    · exact inside _ _ (by unfold Config.ring; omega) (by unfold Config.ring; omega)
    · obtain ⟨x, hx⟩ := word_exists t (c.ring slot lane + 16 * i)
      obtain ⟨y, hy⟩ := word_exists t (c.ring slot lane + 16 * i + 4)
      obtain ⟨d, hd⟩ := word_exists t (c.ring slot lane + 16 * i + 8)
      rcases m with ⟨hk, h6, b, size, ⟨x, y, hx, hy, rfl⟩, hd, rfl⟩ | ⟨hk, h6⟩ | hk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases lane_okay f hs hl hi hx hy hd hr.1 with h | h | ⟨-, h | h | h⟩
        · omega
        · omega
        · exact .inr (owns_covered z hs.2 hl (by simpa using h.2))
        · omega
        · omega
      · rcases lane_okay f hs hl hi hx hy hd hr.1 with h | h | ⟨-, h | h | h⟩
        · omega
        · omega
        · omega
        · exact absurd h.2 h6
        · omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases lane_okay f hs hl hi hx hy hd hr.1 with h | h | h <;> omega

/-- It never comes to where its chip cannot go. -/
theorem never_past (v : c.Valid) {t : Trace} {p : Place} {s : Span} (h : Prepared c t p) (m : (walk c.chip).Touches t p s) :
    ¬ s.Past c.chip.reach := by
  rintro ⟨h0, h1⟩
  have top := Nat.pow_le_pow_right (n := 2) (by decide) v.chip.1
  rcases touches_walk v.sizes h m with w | ⟨b, hb, w⟩
  · have := v.memory.reached _ (.head _); unfold Span.Within at w; omega
  · have := v.memory.reached _ (.tail _ hb); unfold Span.Within at w; omega

/-- **So for what the chip does otherwise.** -/
theorem touches (v : c.Valid) {t : Trace} {p : Place} {s : Span} (h : Prepared c t p) (m : (hardware c.chip).Touches t p s) :
    c.memory.grant.Covers s := by
  rcases m with m | ⟨s', m, far⟩
  · exact touches_walk v.sizes h m
  · exact absurd far (never_past v h m)

/-- What was prepared stays so. -/
theorem stays {e : Event} {t : Trace} {p : Place} (ha : Allows c e t) (h : Prepared c t p) : Prepared c (e :: t) p :=
  ⟨h.1, h.2.1.more, filled_stays ha h.2.2.1, h.2.2.2.more ha⟩

/-- A store that is allowed is in the memory for rings. -/
theorem stores_rings (z : c.Sizes) {a last : Nat} {words : List Nat} {t : Trace} (h : Allows c (.store a words last) t) :
    Span.Within ⟨a, 4 * words.length⟩ c.memory.grant.rings := by
  obtain ⟨-, i, x, y, u, v, hi, rfl, rfl, -⟩ := h
  have := z.room
  have := z.pads.2
  unfold Config.cells at hi
  exact .inr ⟨by simp only; omega, by simp only [List.length_cons, List.length_nil]; omega⟩

/-- **The rules of the xHCI driver.** -/
def rules (v : c.Valid) : (hardware c.chip).Rules c.memory.grant where
  Allows := Allows c
  Prepared := Prepared c
  begins k h := begins v.sizes k h
  moves k h m := moves v.sizes k h m
  stays ha _ := stays ha
  touches _ h m := touches v h m
  stores h := stores_rings v.sizes h

end OdoDrive.Xhci
