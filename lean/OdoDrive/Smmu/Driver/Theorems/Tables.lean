-- SPDX-License-Identifier: MIT
import OdoDrive.Smmu.Driver.Theorems.Trace

/-!
# The tables of a device

Where each table is, what each descriptor says, and how the pieces that the driver writes make them. `says` is the
heart of it: a descriptor leads to the address that it is for, or to the next table for that address, or nowhere.
-/

namespace OdoDrive.Smmu

/-! ## Numbers -/

/-- What the configuration gives, in numbers. -/
structure Config.Sizes (c : Config) : Prop where
  /-- How many bits addresses have. -/
  bits : (32 ≤ c.memory.addressBits ∧ c.memory.addressBits ≤ 43) ∧ c.memory.addressBits ≤ c.chip.reach
  /-- What an entry can say. -/
  reach : c.chip.reach ∈ [32, 36, 40, 42, 44, 48]
  /-- What the SMMU is. -/
  chip : c.chip.preset = false ∧ 2 ≤ c.chip.orderBits ∧ c.depth ≤ c.chip.streamBits
  /-- How many streams there are. -/
  depth : 6 ≤ c.depth ∧ c.depth ≤ 20
  /-- How many devices. -/
  devices : 1 ≤ c.devices ∧ c.devices ≤ 16
  /-- The memory for rings begins with a page. -/
  base : c.table % 4096 = 0
  /-- And the table of streams with a multiple of its size. -/
  aligned : c.table % (64 * 2 ^ c.depth) = 0
  /-- Which is whole pages. -/
  whole : 64 * 2 ^ c.depth % 4096 = 0
  /-- So do the first tables. -/
  roots : ∀ key, c.root key % (8 * 2 ^ (c.memory.addressBits - 30)) = 0
  /-- A first table fits into its pages, and has some. -/
  count : 8 * 2 ^ (c.memory.addressBits - 30) ≤ 4096 * c.roots ∧ 1 ≤ c.roots ∧ 2 ^ 30 * 2 ^ (c.memory.addressBits - 30) = 2 ^ c.memory.addressBits
  /-- Everything has room. -/
  room : c.orders + 4096 ≤ c.table + c.memory.grant.rings.length
  /-- And lies where the SMMU can go. -/
  top : c.table + c.memory.grant.rings.length ≤ 2 ^ c.memory.addressBits ∧ 2 ^ c.memory.addressBits ≤ 2 ^ 43 ∧
    2 ^ c.memory.addressBits ≤ 2 ^ c.chip.reach
  /-- The memory for devices is one range, and apart from the other. -/
  data : c.memory.grant.buffers = [c.data] ∧ c.data.start + c.data.length ≤ 2 ^ c.memory.addressBits ∧ c.memory.grant.rings.Apart c.data

theorem room_sum {a s m d l : Nat} (h : s + 4096 * (m + 8 * d + 1) ≤ l) : a + s + 4096 * m + 4096 * (8 * d) + 4096 ≤ a + l :=
  Nat.le_trans (Nat.le_of_eq (by simp only [Nat.mul_add, Nat.add_assoc, Nat.mul_one])) (Nat.add_le_add_left h a)

theorem Config.Valid.sizes {c : Config} (v : c.Valid) : c.Sizes := by
  obtain ⟨data, hb⟩ := v.buffers
  have hd : c.data = data := by simp [Config.data, hb]
  have r1 := v.memory.reached c.memory.grant.rings (.head _)
  have r2 := v.memory.reached data (by rw [hb]; exact .tail _ (.head _))
  have ap := v.memory.apart
  rw [hb] at ap
  have ap := (List.pairwise_cons.mp ap).1 data (.head _)
  have b1 := v.memory.bits.1
  have b2 := v.bits
  have hdep := v.depth
  have whole : 64 * 2 ^ c.depth % 4096 = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdep.1
    rw [hk, Nat.pow_add]; omega
  have base : c.memory.grant.rings.start % 4096 = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero whole) (Nat.dvd_of_mod_eq_zero v.aligned.1))
  have cnt : (8 * 2 ^ (c.memory.addressBits - 30)) ∣ 4096 * c.roots ∧ 1 ≤ c.roots ∧
      2 ^ 30 * 2 ^ (c.memory.addressBits - 30) = 2 ^ c.memory.addressBits := by
    refine ⟨?_, Nat.one_le_two_pow, by rw [← Nat.pow_add]; congr 1; omega⟩
    unfold Config.roots
    generalize c.memory.addressBits = n at b1 b2 ⊢
    have : n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.dvd_of_mod_eq_zero (by simp)
  have room := v.room
  refine ⟨⟨⟨b1, b2.1⟩, b2.2⟩, v.reach, v.chip, hdep, v.devices, base, v.aligned.1, whole, fun key => ?_, ⟨Nat.le_of_dvd (by omega) cnt.1, cnt.2⟩, ?_,
    ⟨r1, Nat.pow_le_pow_right (by decide) b2.1, Nat.pow_le_pow_right (by decide) b2.2⟩, by rw [hd]; exact ⟨hb, r2, ap⟩⟩
  · refine Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans cnt.1 (Nat.dvd_of_mod_eq_zero v.aligned.2)) ?_)
    rw [← Nat.mul_assoc]; exact Nat.dvd_mul_right_of_dvd cnt.1 key
  · have e : (c.roots + 8) * c.devices = c.roots * c.devices + 8 * c.devices := Nat.add_mul ..
    unfold Config.orders Config.below Config.table
    rw [e] at room
    exact room_sum room

/-- Where the parts of the memory for rings are. -/
theorem Config.Sizes.places {c : Config} (z : c.Sizes) {key : Nat} (h : key < c.devices) :
    (c.table + 64 * 2 ^ c.depth ≤ c.root key ∧ c.root key + 4096 * c.roots ≤ c.below 0) ∧
      (c.below key = c.below 0 + 32768 * key ∧ c.orders = c.below 0 + 32768 * c.devices) ∧ c.root key % 4096 = 0 ∧ c.below 0 % 4096 = 0 := by
  have h1 : c.roots * key + c.roots ≤ c.roots * c.devices := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  have b := z.base
  have w := z.whole
  unfold Config.orders Config.below Config.root
  omega

/-- Two first tables share nothing. -/
theorem roots_apart {c : Config} {key other : Nat} (h : key ≠ other) :
    c.root key + 4096 * c.roots ≤ c.root other ∨ c.root other + 4096 * c.roots ≤ c.root key := by
  have go : ∀ {a b : Nat}, a < b → c.root a + 4096 * c.roots ≤ c.root b := fun {a b} h => by
    have : c.roots * a + c.roots ≤ c.roots * b := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
    unfold Config.root; omega
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact .inl (go h)
  · exact .inr (go h)

theorem bit_eq (v n : Nat) : bit v n = decide (v / 2 ^ n % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq

theorem wide_low_high (x : Nat) : wide (low x) (high x) = x := by unfold wide low high; omega

/-! ## Descriptors -/

/-- What a slot has to hold: two ranges of whole pages. -/
structure Slot.Fits (x : Slot) (c : Config) : Prop where
  /-- The rings. -/
  rings : x.start % 4096 = 0 ∧ x.length % 4096 = 0 ∧ 1 ≤ x.length ∧ x.start + x.length ≤ 2 ^ c.memory.addressBits
  /-- The buffers. -/
  data : x.data % 4096 = 0 ∧ x.size % 4096 = 0 ∧ 1 ≤ x.size ∧ x.data + x.size ≤ 2 ^ c.memory.addressBits

variable {c : Config} {x : Slot}

theorem hit_is {p n : Nat} (h : x.hit p n < 4) : x.edge (x.hit p n) / n = p / n := by
  unfold Slot.hit at h ⊢
  repeat' split at h
  all_goals simp_all

theorem hit_not {p n : Nat} (h : ¬ x.hit p n < 4) : ∀ k, k < 4 → x.edge k / n ≠ p / n := by
  intro k hk e
  apply h
  unfold Slot.hit
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  repeat' split
  all_goals first
    | decide
    | (rcases this with rfl | rfl | rfl | rfl <;> contradiction)

theorem spans : span 1 = 2 ^ 30 ∧ span 2 = 2 ^ 21 ∧ span 3 = 4096 := by decide

/-- A level that there is. -/
theorem level_cases {level : Nat} : 1 ≤ level ∧ level ≤ 3 → level = 1 ∨ level = 2 ∨ level = 3 := by omega

/-- A table of a device. -/
def TableOf (c : Config) (key : Nat) (x : Slot) (level first base count : Nat) : Prop :=
  (level = 1 ∧ first = 0 ∧ base = c.root key ∧ count = 2 ^ (c.memory.addressBits - 30)) ∨
    ∃ n, n < 8 ∧ level = levelOf n ∧ first = x.first n ∧ base = c.below key + 4096 * n ∧ count = 512

theorem edge_below (f : x.Fits c) (k : Nat) : x.edge k < 2 ^ c.memory.addressBits := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := f
  unfold Slot.edge
  repeat' split
  all_goals omega

/-- What a table is for. -/
theorem TableOf.region (z : c.Sizes) (f : x.Fits c) {key level first base count : Nat} (h : TableOf c key x level first base count) :
    (1 ≤ level ∧ level ≤ 3) ∧ first % span level = 0 ∧ ∀ i, i < count → (first + span level * i) % span level = 0 ∧
      first + span level * i + span level ≤ 2 ^ 43 := by
  have co := z.count.2.2
  have tp := z.top
  have b := z.bits
  rcases h with ⟨rfl, rfl, -, rfl⟩ | ⟨n, hn, rfl, rfl, -, rfl⟩
  · rw [spans.1]
    refine ⟨by omega, by omega, fun i hi => ⟨by omega, ?_⟩⟩
    generalize 2 ^ (c.memory.addressBits - 30) = m at *
    omega
  · unfold levelOf Slot.first
    split
    · next h4 =>
      have := edge_below f n
      rw [spans.2.1]
      refine ⟨by omega, by omega, fun i hi => ⟨by omega, ?_⟩⟩
      generalize x.edge n = e at *
      omega
    · next h4 =>
      have := edge_below f (n - 4)
      rw [spans.2.2]
      refine ⟨by omega, by omega, fun i hi => ⟨by omega, ?_⟩⟩
      generalize x.edge (n - 4) = e at *
      omega

/-- **What a descriptor says.** It leads to the address that it is for, or to a table for that address, or nowhere. -/
theorem says (z : c.Sizes) {key level p : Nat} (hk : key < c.devices) (hl : 1 ≤ level ∧ level ≤ 3) (hp : p % span level = 0)
    (ht : p + span level ≤ 2 ^ 43) :
    let d := c.descriptor key x level p
    high d < 2 ^ 16 ∧
      ((x.Covers p (span level) ∧ bit (low d) 0 = true ∧ (bit (low d) 1 = true ↔ level = 3) ∧ wide (low d) (high d) / span level * span level = p) ∨
        (level < 3 ∧ ¬ x.Covers p (span level) ∧ bit (low d) 0 = true ∧ bit (low d) 1 = true ∧
          TableOf c key x (level + 1) p (wide (low d) (high d) / 4096 * 4096) 512) ∨
        (¬ x.Covers p (span level) ∧ (level < 3 → ¬ x.hit p (span level) < 4) ∧ bit (low d) 0 = false)) := by
  intro d
  have pl := z.places hk
  have rm := z.room
  have tp := z.top
  rw [wide_low_high]
  simp only [bit_eq]
  by_cases h : x.Covers p (span level)
  · have e : d = p + (if level = 3 then 0x7ff else 0x7fd) := by show c.descriptor _ _ _ _ = _; unfold Config.descriptor; rw [ite_eq_left h]
    generalize d = d' at e
    subst e
    refine ⟨?_, .inl ⟨h, ?_⟩⟩
    · clear h; have : (if level = 3 then 0x7ff else 0x7fd) ≤ 0x7ff := by split <;> decide
      unfold high; omega
    · clear h
      rcases level_cases hl with rfl | rfl | rfl <;> simp only [spans, decide_eq_true_eq] at * <;> unfold low <;>
        simp only [Nat.reduceEqDiff, ite_true, ite_false, iff_true, iff_false] <;> omega
  · by_cases h' : level < 3 ∧ x.hit p (span level) < 4
    · have e : d = c.below key + 4096 * (4 * (level - 1) + x.hit p (span level)) + 3 := by
        show c.descriptor _ _ _ _ = _; unfold Config.descriptor; rw [ite_eq_right h, ite_eq_left h']
      have hh := hit_is h'.2
      generalize x.hit p (span level) = k at *
      generalize d = d' at e
      subst e
      have hk4 := h'.2
      refine ⟨by unfold high; omega, .inr (.inl ⟨h'.1, h, by simp only [decide_eq_true_eq]; unfold low; omega, by simp only [decide_eq_true_eq]; unfold low; omega,
        .inr ⟨4 * (level - 1) + k, by omega, ?_, ?_, by omega, rfl⟩⟩)⟩
      · unfold levelOf; have := h'.1; split <;> omega
      · unfold Slot.first
        have : level = 1 ∨ level = 2 := by omega
        rcases this with rfl | rfl <;> simp only [spans] at *
        · rw [ite_eq_left (by omega), show 4 * (1 - 1) + k = k by omega, hh]; omega
        · rw [ite_eq_right (by omega), show 4 * (2 - 1) + k - 4 = k by omega, hh]; omega
    · have e : d = 0 := by show c.descriptor _ _ _ _ = _; unfold Config.descriptor; rw [ite_eq_right h, ite_eq_right h']
      rw [e]
      exact ⟨by decide, .inr (.inr ⟨h, fun x y => h' ⟨x, y⟩, by decide⟩)⟩

/-- A descriptor of the driver has no bits that are not described. -/
theorem tame (z : c.Sizes) {key level p : Nat} (hk : key < c.devices) (hl : 1 ≤ level ∧ level ≤ 3) (hp : p % span level = 0)
    (ht : p + span level ≤ 2 ^ 43) : ¬ Odd level (low (c.descriptor key x level p)) (high (c.descriptor key x level p)) := by
  have pl := z.places hk
  have hh := (says (x := x) z hk hl hp ht).1
  unfold Odd Tame
  simp only [bit_eq, decide_eq_true_eq, decide_eq_false_iff_not]
  by_cases h1 : x.Covers p (span level)
  · have e : c.descriptor key x level p = p + (if level = 3 then 0x7ff else 0x7fd) := by unfold Config.descriptor; rw [ite_eq_left h1]
    rw [e] at hh ⊢
    rcases level_cases hl with rfl | rfl | rfl <;> simp only [spans] at hp ht hh ⊢ <;> unfold low high bits at * <;>
      simp only [Nat.reduceEqDiff, ite_true, ite_false] at * <;> omega
  · by_cases h2 : level < 3 ∧ x.hit p (span level) < 4
    · have e : c.descriptor key x level p = c.below key + 4096 * (4 * (level - 1) + x.hit p (span level)) + 3 := by
        unfold Config.descriptor; rw [ite_eq_right h1, ite_eq_left h2]
      have hb : c.below key % 4096 = 0 := by omega
      rw [e] at hh ⊢
      have hd : (c.below key + 4096 * (4 * (level - 1) + x.hit p (span level))) % 4096 = 0 := by omega
      generalize c.below key + 4096 * (4 * (level - 1) + x.hit p (span level)) = d at *
      clear pl
      unfold low high bits at *
      omega
    · have e : c.descriptor key x level p = 0 := by unfold Config.descriptor; rw [ite_eq_right h1, ite_eq_right h2]
      rw [e]
      simp [low, high, bits]

/-! ## The pieces -/

/-- Where a piece of a device's tables is. -/
def Config.spot (c : Config) (key n : Nat) : Nat := if n < 64 * c.roots then c.root key + 64 * n else c.below key + 64 * (n - 64 * c.roots)
/-- The level of its table. -/
def Config.rung (c : Config) (n : Nat) : Nat := if n < 64 * c.roots then 1 else levelOf ((n - 64 * c.roots) / 64)
/-- What it is for. -/
def Config.from_ (c : Config) (x : Slot) (n : Nat) : Nat :=
  if n < 64 * c.roots then 2 ^ 33 * n else x.first ((n - 64 * c.roots) / 64) + 8 * span (c.rung n) * ((n - 64 * c.roots) % 64)

theorem piece_is (key n : Nat) : c.piece key x n = .store (c.spot key n) (c.eight key x (c.rung n) (c.from_ x n)) 0 := by
  unfold Config.piece Config.spot Config.from_ Config.rung
  split <;> rfl

/-- The driver wrote the first so many pieces. -/
def Drawn (c : Config) (t : Trace) (key : Nat) (x : Slot) (m : Nat) : Prop := ∀ n, n < m → ∀ j, j < 8 →
  t.Wrote (c.spot key n + 8 * j) (low (c.descriptor key x (c.rung n) (c.from_ x n + span (c.rung n) * j))) ∧
    t.Wrote (c.spot key n + 8 * j + 4) (high (c.descriptor key x (c.rung n) (c.from_ x n + span (c.rung n) * j)))

/-- Where the pieces are. -/
theorem spot_place (z : c.Sizes) {key n : Nat} (hk : key < c.devices) (hn : n < c.pieces) : c.spot key n % 64 = 0 ∧
    ((c.root key ≤ c.spot key n ∧ c.spot key n + 64 ≤ c.root key + 4096 * c.roots) ∨
      c.below key ≤ c.spot key n ∧ c.spot key n + 64 ≤ c.below key + 32768) := by
  have pl := z.places hk
  unfold Config.pieces at hn
  unfold Config.spot
  split <;> omega

/-- Two pieces of one device share nothing. -/
theorem spots_apart (z : c.Sizes) {key n m : Nat} (hk : key < c.devices) (hn : n < c.pieces) (hm : m < c.pieces) (h : n ≠ m) :
    c.spot key n + 64 ≤ c.spot key m ∨ c.spot key m + 64 ≤ c.spot key n := by
  have pl := z.places hk
  unfold Config.pieces at hn hm
  unfold Config.spot
  split <;> split <;> omega

variable {t : Trace} {e : Event}

theorem Drawn.stays {key m : Nat} (h : Drawn c t key x m) (he : ∀ n, n < m → ∀ j, j < 16 → Misses e (c.spot key n + 4 * j)) :
    Drawn c (e :: t) key x m := fun n hn j hj => by
  obtain ⟨h1, h2⟩ := h n hn j hj
  have g1 := he n hn (2 * j) (by omega)
  have g2 := he n hn (2 * j + 1) (by omega)
  rw [show c.spot key n + 4 * (2 * j) = c.spot key n + 8 * j by omega] at g1
  rw [show c.spot key n + 4 * (2 * j + 1) = c.spot key n + 8 * j + 4 by omega] at g2
  exact ⟨(misses_wrote g1).mpr h1, (misses_wrote g2).mpr h2⟩

/-- One piece more. -/
theorem Drawn.more (z : c.Sizes) {key m l : Nat} (hk : key < c.devices) (hm : m < c.pieces) (h : Drawn c t key x m) :
    Drawn c (.store (c.spot key m) (c.eight key x (c.rung m) (c.from_ x m)) l :: t) key x (m + 1) := by
  intro n hn j hj
  by_cases e : n = m
  · subst e
    generalize c.rung n = r
    generalize c.from_ x n = p
    generalize c.spot key n = a
    rw [show a + 8 * j = a + 4 * (2 * j) by omega, show a + 4 * (2 * j) + 4 = a + 4 * (2 * j + 1) by omega]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨wrote_same ?_, wrote_same ?_⟩ <;> simp [Config.eight, Nat.mul_comm]
  · have ap := spots_apart z hk (show n < c.pieces by omega) hm e
    refine h.stays (e := .store _ _ l) (fun n' hn' j hj a ws l' he => ?_) n (by omega) j hj
    cases he
    have := spots_apart z hk (show n' < c.pieces by omega) hm (show n' ≠ m by omega)
    show _ ∨ c.spot key m + 4 * 16 ≤ _
    omega

/-- Each descriptor of a table is in a piece. -/
theorem TableOf.piece (z : c.Sizes) {key level first base count i : Nat} (h : TableOf c key x level first base count) (hi : i < count) :
    ∃ n j, n < c.pieces ∧ j < 8 ∧ base + 8 * i = c.spot key n + 8 * j ∧ level = c.rung n ∧
      first + span level * i = c.from_ x n + span (c.rung n) * j := by
  have co := z.count.1
  unfold Config.pieces
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨n, hn, rfl, rfl, rfl, rfl⟩
  · generalize 2 ^ (c.memory.addressBits - 30) = m at *
    have h1 : i / 8 < 64 * c.roots := by omega
    refine ⟨i / 8, i % 8, by omega, by omega, ?_, ?_, ?_⟩
    · unfold Config.spot; rw [ite_eq_left h1]; omega
    · unfold Config.rung; rw [ite_eq_left h1]
    · unfold Config.from_ Config.rung; rw [ite_eq_left h1, ite_eq_left h1, spans.1]; omega
  · have h1 : ¬ 64 * c.roots + 64 * n + i / 8 < 64 * c.roots := by omega
    have h2 : (64 * c.roots + 64 * n + i / 8 - 64 * c.roots) / 64 = n := by omega
    have h3 : (64 * c.roots + 64 * n + i / 8 - 64 * c.roots) % 64 = i / 8 := by omega
    have h4 : c.rung (64 * c.roots + 64 * n + i / 8) = levelOf n := by unfold Config.rung; rw [ite_eq_right h1, h2]
    refine ⟨64 * c.roots + 64 * n + i / 8, i % 8, by omega, by omega, ?_, h4.symm, ?_⟩
    · unfold Config.spot; rw [ite_eq_right h1]; omega
    · unfold Config.from_; rw [ite_eq_right h1, h4, h2, h3]
      have : levelOf n = 2 ∨ levelOf n = 3 := by unfold levelOf; split <;> simp
      rcases this with h | h <;> rw [h] <;> simp only [spans] <;> omega

/-- Where the words of a table are. -/
theorem TableOf.place (z : c.Sizes) {key level first base count : Nat} (h : TableOf c key x level first base count) :
    (c.root key ≤ base ∧ base + 8 * count ≤ c.root key + 4096 * c.roots) ∨ c.below key ≤ base ∧ base + 8 * count ≤ c.below key + 32768 := by
  have co := z.count.1
  rcases h with ⟨-, -, rfl, rfl⟩ | ⟨n, hn, -, -, rfl, rfl⟩ <;> omega

end OdoDrive.Smmu
