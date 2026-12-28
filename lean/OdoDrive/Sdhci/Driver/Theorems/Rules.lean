-- SPDX-License-Identifier: MIT
import OdoDrive.Confined.Theorems
import OdoDrive.Sdhci.Driver.Spec

/-!
# How the SD card driver keeps its controller inside

The rules that the driver keeps (`rules`), for the general theorem in `OdoDrive.Confined.Theorems`. It
writes nothing to shared memory but whole tables of descriptors, always at the same place, whose last entry
is marked as the end. And it sends a command with data only after it turned DMA off, or after it wrote
the address of the table to the controller.
-/

namespace OdoDrive.Sdhci

/-! ## Registers -/

theorem register_set {t : Trace} {r' v' r v : Nat} (h : r' = clockControl → bit v' 24 = false) :
    Register (.write r' v' :: t) r v ↔ if r' = r then v = v'
      else if r' = command ∧ bit v' 21 ∧ r ∈ moving then True else Register t r v := by
  rw [Register]
  have : resets (.write r' v') = false := by
    unfold resets; split
    · next heq => cases heq; exact h rfl
    · rfl
  simp [this]

theorem register_write {t : Trace} {r' v' r v : Nat} (h : r' ≠ clockControl) :
    Register (.write r' v' :: t) r v ↔ if r' = r then v = v'
      else if r' = command ∧ bit v' 21 ∧ r ∈ moving then True else Register t r v :=
  register_set fun e => absurd e h

@[simp] theorem register_read {t : Trace} {r' v' r v : Nat} :
    Register (.read r' v' :: t) r v ↔ Register t r v := by simp [Register, resets]

@[simp] theorem register_load {t : Trace} {a f r v : Nat} {ws : List Nat} :
    Register (.load a ws f :: t) r v ↔ Register t r v := by simp [Register, resets]

@[simp] theorem register_store {t : Trace} {a l r v : Nat} {ws : List Nat} :
    Register (.store a ws l :: t) r v ↔ Register t r v := by simp [Register, resets]

@[simp] theorem register_board {t : Trace} {r' v' r v : Nat} :
    Register (.board r' v' :: t) r v ↔ Register t r v := by simp [Register, resets]

/-! ## The table -/

theorem descriptor_length (wide last : Bool) (b : Span) :
    (descriptor wide last b).length = if wide then 3 else 2 := by
  unfold descriptor; cases wide <;> rfl

theorem table_length (wide : Bool) (l : List Span) :
    (table wide l).length = l.length * if wide then 3 else 2 := by
  induction l with
  | nil => simp [table]
  | cons b l ih => rw [table, List.length_append, descriptor_length, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Word `k` of entry `i` of a table. -/
theorem table_word (wide : Bool) (l : List Span) (i k : Nat) (hi : i < l.length)
    (hk : k < if wide then 3 else 2) :
    (table wide l)[i * (if wide then 3 else 2) + k]? = (descriptor wide (i + 1 == l.length) l[i])[k]? := by
  induction l generalizing i with
  | nil => cases hi
  | cons b l ih =>
    rw [table]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by rw [descriptor_length]; exact hk)]
      cases l <;> simp
    | succ i =>
      rw [List.getElem?_append_right (by rw [descriptor_length, Nat.succ_mul]; omega), descriptor_length,
        show (i + 1) * (if wide then 3 else 2) + k - (if wide then 3 else 2) =
          i * (if wide then 3 else 2) + k by rw [Nat.succ_mul]; omega,
        ih i (by simpa using hi)]
      simp

theorem length_read {n x : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 65536) (hx : x = 0x21 ∨ x = 0x23) :
    lengthOf (x + 65536 * (n % 65536)) = n := by
  unfold lengthOf bits
  split <;> omega

/-- After a table was stored, each of its entries is sound. -/
theorem sound_stored {c : Config} {t : Trace} {l : List Span} {last n i : Nat}
    (named : ∀ b ∈ l, Named c b) (hi : i < l.length) (hn : i + 1 = n → n = l.length) :
    Sound c (.store c.memory.grant.rings.start (table c.wide l) last :: t) n i := by
  rintro word address ⟨low, high, h1, h2, h3, rfl⟩
  have b := named l[i] (List.getElem_mem hi)
  have hlen : (i + 1) * (if c.wide then 3 else 2) ≤ (table c.wide l).length := by
    rw [table_length]; exact Nat.mul_le_mul_right _ hi
  have at_ : ∀ k v, k < (if c.wide then 3 else 2) →
      Trace.Word (.store c.memory.grant.rings.start (table c.wide l) last :: t) ((entry c i).entry + 4 * k) v →
      (descriptor c.wide (i + 1 == l.length) l[i])[k]? = some v := by
    intro k v hk hv
    rw [← table_word c.wide l i k hi hk]
    rw [Nat.succ_mul] at hlen
    refine (Trace.word_stored (t := t) (a := c.memory.grant.rings.start) (last := last) (by omega)).mp ?_
    rw [show c.memory.grant.rings.start + 4 * (i * (if c.wide then 3 else 2) + k) = (entry c i).entry + 4 * k by
      unfold entry; cases c.wide <;> simp <;> omega]
    exact hv
  have d0 := at_ 0 word (by split <;> decide) h1
  have d1 := at_ 1 low (by split <;> decide) h2
  have hs := b.start
  have hx : ∃ x, (x = 0x21 ∨ x = 0x23) ∧ word = x + 65536 * (l[i].length % 65536) ∧
      (i + 1 = l.length → x = 0x23) := by
    unfold descriptor at d0
    refine ⟨if i + 1 = l.length then 0x23 else 0x21, by split <;> simp, ?_, fun h => by simp [h]⟩
    cases hw : c.wide <;> simp [hw] at d0 <;> exact d0.symm
  obtain ⟨x, hx, rfl, hend⟩ := hx
  have ha : OdoDrive.wide low high = l[i].start := by
    cases hw : c.wide with
    | false =>
      simp only [entry, hw, Bool.false_eq_true, ite_false] at h3 hs
      simp [descriptor, hw] at d1
      unfold OdoDrive.wide; omega
    | true =>
      simp only [entry, hw, ite_true] at h3 hs
      have d2 := at_ 2 high (by simp [hw]) (by simpa [entry, hw] using h3)
      simp [descriptor, hw] at d1 d2
      unfold OdoDrive.wide; omega
  refine ⟨by unfold bits; omega, ?_, ?_, fun h => ?_⟩
  · rw [ha, length_read b.length.1 b.length.2 hx]; exact b.covered
  · rw [ha, length_read b.length.1 b.length.2 hx]; exact b.unbroken
  · rw [hend (by omega)]
    show Nat.testBit _ 1 = true
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp; omega

/-- An entry after the end of a new table is as it was. -/
theorem reads_apart {c : Config} {t : Trace} {l : List Span} {last i word address : Nat}
    (hi : l.length ≤ i)
    (h : (entry c i).Reads (.store c.memory.grant.rings.start (table c.wide l) last :: t) word address) :
    (entry c i).Reads t word address := by
  obtain ⟨low, high, h1, h2, h3, h4⟩ := h
  have hle : c.memory.grant.rings.start + 4 * (table c.wide l).length ≤ (entry c i).entry := by
    rw [table_length]
    have := Nat.mul_le_mul_right (if c.wide then 12 else 8) hi
    unfold entry
    cases hw : c.wide <;> simp [hw] at this ⊢ <;> omega
  refine ⟨low, high, (Trace.word_apart (by omega)).mp h1, (Trace.word_apart (by omega)).mp h2, ?_, h4⟩
  split at h3
  · next hw => rw [ite_eq_left hw]; exact (Trace.word_apart (by omega)).mp h3
  · next hw => rw [ite_eq_right hw]; exact h3

/-! ## The rules -/

/-- An event that is no store leaves words as they are. -/
theorem word_kept {e : Event} {t : Trace} (h : ∀ a ws l, e ≠ .store a ws l) (x v : Nat) :
    Trace.Word (e :: t) x v ↔ Trace.Word t x v := by
  cases e with
  | store a ws l => exact absurd rfl (h a ws l)
  | _ => exact Iff.rfl

theorem reads_kept {e : Event} {t : Trace} (h : ∀ a ws l, e ≠ .store a ws l) {p : Place} {w a : Nat}
    (r : p.Reads (e :: t) w a) : p.Reads t w a := by
  obtain ⟨low, high, h1, h2, h3, h4⟩ := r
  refine ⟨low, high, (word_kept h _ _).mp h1, (word_kept h _ _).mp h2, ?_, h4⟩
  split at h3
  · next hw => rw [ite_eq_left hw]; exact (word_kept h _ _).mp h3
  · next hw => rw [ite_eq_right hw]; exact h3

theorem entries_kept {c : Config} {e : Event} {t : Trace} {n : Nat}
    (h : ∀ a ws l, e ≠ .store a ws l) (k : Entries c t n) : Entries c (e :: t) n :=
  ⟨k.1, k.2.1, fun i hi w a r => k.2.2 i hi w a (reads_kept h r)⟩

/-- A new table is sound. -/
theorem entries_stored {c : Config} {t : Trace} {l : List Span} {last : Nat} (h0 : l ≠ [])
    (h1 : l.length ≤ c.entries) (h2 : ∀ b ∈ l, Named c b) :
    Entries c (.store c.memory.grant.rings.start (table c.wide l) last :: t) l.length :=
  ⟨List.length_pos_iff.mpr h0, h1, fun _ hi => sound_stored h2 hi fun _ => rfl⟩

/-- The entries that were in use stay sound when the driver writes a table over them. -/
theorem entries_stay {c : Config} {e : Event} {t : Trace} {n : Nat} (h : allows c e t)
    (k : Entries c t n) : ∃ m, n ≤ m ∧ Entries c (e :: t) m := by
  cases e with
  | store a words last =>
    obtain ⟨rfl, l, h0, h1, rfl, h2⟩ := h
    have new := entries_stored (t := t) (last := last) h0 h1 h2
    by_cases hl : l.length < n
    · refine ⟨n, Nat.le_refl _, k.1, k.2.1, fun i hi => ?_⟩
      by_cases hil : i < l.length
      · exact sound_stored h2 hil (by omega)
      · exact fun w a r => k.2.2 i hi w a (reads_apart (by omega) r)
    · exact ⟨_, by omega, new⟩
  | _ => exact ⟨n, Nat.le_refl _, entries_kept (by intro _ _ _ h; cases h) k⟩

/-- **The rules of the driver,** for the general theorem. -/
def rules (c : Config) (valid : c.Valid) : (hardware c.reach).Rules c.memory.grant where
  Allows := allows c
  Prepared t p := ∃ n i, i < n ∧ Entries c t n ∧ p = entry c i
  begins := by
    rintro t p k ⟨v, control, control2, low, high, rest, rfl, h1, h3, h4, h5, h6, h7, h8⟩
    rcases k.1 rfl h1 with h | ⟨a, n, hn⟩
    · rw [h] at h3; cases h3
    · refine ⟨n, 0, hn.1, entries_kept (by intro _ _ _ h; cases h) hn, ?_⟩
      have e1 := a.control _ h4
      obtain ⟨e2, e2'⟩ := a.control2 _ h5
      have e3 := a.low _ h6
      have e4 := a.high _ h7
      unfold entry
      cases hw : c.wide with
      | false =>
        have hr := valid.memory.reached c.memory.grant.rings (.head _)
        rw [valid.short hw] at hr
        have ht := valid.table
        simp only [hw, Bool.false_eq_true, ite_false] at e1 ht
        rcases h8 with h | ⟨h, -⟩ | h | h | ⟨-, h⟩ | ⟨h, -⟩
        · omega
        · omega
        · rw [e2] at h; cases h
        · rw [e2'] at h; cases h
        · rw [h, e3, Nat.mod_eq_of_lt (by omega)]; simp; rfl
        · omega
      | true =>
        simp only [hw, ite_true] at e1
        rcases h8 with h | ⟨-, h⟩ | h | h | ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · have := valid.reach.2 hw; omega
        · rw [e2] at h; cases h
        · rw [e2'] at h; cases h
        · omega
        · rw [h, e3, e4]
          congr 1
          unfold OdoDrive.wide; omega
  moves := by
    rintro t p q - ⟨n, i, hi, hn, rfl⟩ ⟨w, a, r, hq, -, hend, he⟩
    obtain ⟨h1, -, -, h3⟩ := hn.2.2 i hi w a r
    rw [ite_eq_right (by omega)] at he
    refine ⟨n, i + 1, Nat.lt_of_le_of_ne hi fun h => hend (h3 h), hn, ?_⟩
    obtain ⟨qe, qw⟩ := q
    simp only at hq he
    subst hq he
    unfold entry Place.size
    simp only [Nat.succ_mul, Nat.add_assoc]
    rfl
  stays := by
    rintro e t p h - ⟨n, i, hi, hn, rfl⟩
    obtain ⟨m, hm, k⟩ := entries_stay h hn
    exact ⟨m, i, by omega, k, rfl⟩
  touches := by
    suffices all : ∀ {t p s}, (∃ n i, i < n ∧ Entries c t n ∧ p = entry c i) → Moved t p s → c.memory.grant.Covers s by
      rintro t p s - h (m | ⟨s', m, h0, h1⟩)
      · exact all h m
      · refine absurd h1 (Nat.not_lt.mpr (Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide) valid.reach.1)))
        rcases all h m with w | ⟨b, hb, w⟩
        · have := valid.memory.reached _ (.head _); unfold Span.Within at w; omega
        · have := valid.memory.reached _ (.tail _ hb); unfold Span.Within at w; omega
    rintro t p s ⟨n, i, hi, hn, rfl⟩ (rfl | ⟨w, a, r, -, -, rfl | h⟩)
    · refine .inl (.inr ?_)
      have ht := valid.table.2.1
      have h2 : (i + 1) * (if c.wide then 12 else 8) ≤ c.entries * (if c.wide then 12 else 8) :=
        Nat.mul_le_mul_right _ (Nat.le_trans hi hn.2.1)
      rw [Nat.succ_mul] at h2
      unfold entry Place.size
      simp only
      omega
    · exact (hn.2.2 i hi w a r).2.1
    · exact absurd (hn.2.2 i hi w a r).2.2.1 h
  stores := by
    rintro a words last t ⟨rfl, l, -, h1, rfl, -⟩
    refine .inr ⟨Nat.le_refl _, Nat.add_le_add_left ?_ _⟩
    have ht := valid.table.2.1
    have h2 : l.length * (if c.wide then 12 else 8) ≤ c.entries * (if c.wide then 12 else 8) :=
      Nat.mul_le_mul_right _ h1
    simp only [table_length]
    cases hw : c.wide <;> simp only [hw, ite_true, Bool.false_eq_true, ite_false] at ht h2 ⊢ <;> omega

end OdoDrive.Sdhci
