-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Configuration.Refinement
import OdoDrive.Usb.Pipes.Impl
import OdoDrive.Usb.Pipes.Spec

/-!
# The core finds the endpoints of a disk as the specification says
-/

namespace OdoDrive.Core.Usb

open OdoDrive.Usb (byteOf Pipes descriptors endpointWord pipeWord burstWord OpensDisk Bulk)

theorem pipe_ne (d : List UInt8) : pipeWord d ≠ 0 := by
  unfold pipeWord endpointWord
  rw [UInt64.add_assoc, UInt64.add_assoc]
  refine big_word ?_
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]; omega

theorem pipeAt_is (m : M) (at_ : UInt64) (h2 : (at_ + 2).toNat < 512) (h3 : (at_ + 3).toNat < 512)
    (h4 : (at_ + 4).toNat < 512) (h5 : (at_ + 5).toNat < 512) (d : List UInt8) (e2 : byte m (at_ + 2) h2 = (d.getD 2 0).toUInt64)
    (e3 : byte m (at_ + 3) h3 = (d.getD 3 0).toUInt64) (e4 : byte m (at_ + 4) h4 = (d.getD 4 0).toUInt64)
    (e5 : byte m (at_ + 5) h5 = (d.getD 5 0).toUInt64) : pipeAt m at_ h2 h3 h4 h5 = if Bulk d then pipeWord d else 0 := by
  unfold pipeAt
  rw [e2, e3, e4, e5]
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  unfold Bulk
  have a := (d.getD 4 0).toNat_lt
  have b := (d.getD 5 0).toNat_lt
  simp only [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj, ← UInt8.toNat_inj, UInt64.toNat_mod, UInt8.toNat_mod,
    UInt8.toNat_toUInt64, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, UInt8.reduceToNat]
  rw [Nat.mod_eq_of_lt (show 256 * (d.getD 5 0).toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show (d.getD 4 0).toNat + 256 * (d.getD 5 0).toNat < 2 ^ 64 by omega)]

theorem diskAt_is (m : M) (at_ : UInt64) (h3 : (at_ + 3).toNat < 512)
    (h5 : (at_ + 5).toNat < 512) (h6 : (at_ + 6).toNat < 512) (h7 : (at_ + 7).toNat < 512) (d : List UInt8)
    (e3 : byte m (at_ + 3) h3 = (d.getD 3 0).toUInt64) (e5 : byte m (at_ + 5) h5 = (d.getD 5 0).toUInt64)
    (e6 : byte m (at_ + 6) h6 = (d.getD 6 0).toUInt64) (e7 : byte m (at_ + 7) h7 = (d.getD 7 0).toUInt64) (l : 9 ≤ d.length) :
    diskAt m at_ h3 h5 h6 h7 = if (m.words 37 = 0 ∧ m.words 38 = 0) ∧ OpensDisk d then 1 else 0 := by
  unfold diskAt OpensDisk
  rw [e3, e5, e6, e7]
  simp only [wide_eq (b := 0) (c := 0) rfl, wide_eq (b := 8) (c := 8) rfl, wide_eq (b := 6) (c := 6) rfl, wide_eq (b := 80) (c := 80) rfl, l, true_and]
  rfl

/-- Everything but what the pass writes is as before. -/
def Aside (w : Nat → UInt64) (m : M) : Prop := ∀ j, j ∉ [37, 38] → m.words j = w j

/-- What the pass leaves. -/
def Piped (w : Nat → UInt64) (p : Pipes) (most : Nat) (m : M) : Prop :=
  Aside w m ∧ m.words 37 = p.out ∧ m.words 38 = p.into ∧ m.rounds ≤ most

theorem pipes_does (m : M) (count : UInt64) :
    Piped m.words (OdoDrive.Usb.readPipes (sentBytes m.words (min count.toNat 512))) (m.rounds + 256) (readPipes m count) := by
  unfold readPipes OdoDrive.Usb.readPipes
  dsimp only
  have hl : (if count < 512 then count else 512 : UInt64).toNat = min count.toNat 512 := by
    split
    · next h => rw [UInt64.lt_iff_toNat_lt] at h; simp only [UInt64.reduceToNat] at h; omega
    · next h => rw [UInt64.lt_iff_toNat_lt] at h; simp only [UInt64.reduceToNat] at h ⊢; omega
  generalize min count.toNat 512 = N at hl
  generalize hF : (descriptors (sentBytes m.words N)).foldl Pipes.see ⟨0, 0, 0⟩ = F
  refine loop_rule (size := 1056) (known := Reads)
    (inv := fun left at_ open_ last' m' => last'.toNat = N ∧ last'.toNat - at_.toNat ≤ 2 * left.toNat ∧ m'.rounds + left.toNat = m.rounds + 256 ∧
      Aside m.words m' ∧ (descriptors (onward m.words at_.toNat last'.toNat)).foldl Pipes.see ⟨open_, m'.words 37, m'.words 38⟩ = F)
    (result := Piped m.words F (m.rounds + 256)) ?_ ?_ 256 0 0 _ _ _ ?_
  · intro left at_ open_ last' m' h0 known ⟨i1, i2, i3, i4, i7⟩
    have h0' : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    have l1 : (left - 1).toNat = left.toNat - 1 := room_less h0
    have known : at_.toNat ≤ last'.toNat ∧ last'.toNat ≤ 512 := known
    have len := onward_length m.words at_.toNat last'.toNat
    have sub : (last' - at_).toNat = last'.toNat - at_.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr known.1)
    have B : ∀ (k : UInt64) (h : (at_ + k).toNat < 512), at_.toNat + k.toNat < last'.toNat →
        byte m'.tick (at_ + k) h = ((onward m.words at_.toNat last'.toNat).getD k.toNat 0).toUInt64 := fun k h lt => by
      have e : (at_ + k).toNat = at_.toNat + k.toNat := toNat_add_of_le (z := last') (by omega)
      rw [byte_is, onward_get _ lt, e]
      show (byteOf (m'.words _) _).toUInt64 = _
      rw [i4 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
    have stop : ¬ (2 ≤ (last' - at_).toNat ∧ 2 ≤ ((onward m.words at_.toNat last'.toNat).getD 0 0).toNat ∧
        ((onward m.words at_.toNat last'.toNat).getD 0 0).toNat ≤ (last' - at_).toNat) → Piped m.words F (m.rounds + 256) m'.tick := fun c => by
      rw [descriptors_nil (by rw [len, ← sub]; exact c)] at i7
      subst i7
      exact ⟨i4, rfl, rfl, by show m'.rounds + 1 ≤ _; omega⟩
    by_cases c2 : 2 ≤ last' - at_
    · have c2' : 2 ≤ (last' - at_).toNat := UInt64.le_iff_toNat_le.mp c2
      rw [dite_eq_left c2]
      have b0 : byte m'.tick at_ (by omega : at_.toNat < 512) = ((onward m.words at_.toNat last'.toNat).getD 0 0).toUInt64 := by
        have := B 0 (by simpa using (by omega : at_.toNat < 512)) (by simp; omega)
        simpa using this
      have p0 : at_.toNat < 512 := by omega
      by_cases c3 : 2 ≤ byte m'.tick at_ p0 ∧ byte m'.tick at_ p0 ≤ last' - at_
      · rw [dite_eq_left c3]
        have c3a := UInt64.le_iff_toNat_le.mp c3.1
        have c3b := UInt64.le_iff_toNat_le.mp c3.2
        have ln : ((onward m.words at_.toNat last'.toNat).getD 0 0).toNat = (byte m'.tick at_ p0).toNat := by rw [b0, UInt8.toNat_toUInt64]
        simp only [UInt64.reduceToNat] at c3a
        rw [descriptors_cons (by rw [ln, len]; omega), ln] at i7
        have dl : ((onward m.words at_.toNat last'.toNat).take (byte m'.tick at_ p0).toNat).length = (byte m'.tick at_ p0).toNat := by rw [List.length_take, len]; omega
        have D : ∀ k, k < (byte m'.tick at_ p0).toNat → ((onward m.words at_.toNat last'.toNat).take (byte m'.tick at_ p0).toNat).getD k 0 = (onward m.words at_.toNat last'.toNat).getD k 0 :=
          fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hk, List.getD_eq_getElem?_getD]
        have next : (onward m.words at_.toNat last'.toNat).drop (byte m'.tick at_ p0).toNat = onward m.words (at_ + (byte m'.tick at_ p0)).toNat last'.toNat := by
          unfold onward; rw [List.drop_drop, show (at_ + (byte m'.tick at_ p0)).toNat = at_.toNat + (byte m'.tick at_ p0).toNat from toNat_add_of_le (z := last') (by omega)]
        have an : (at_ + (byte m'.tick at_ p0)).toNat = at_.toNat + (byte m'.tick at_ p0).toNat := toNat_add_of_le (z := last') (by omega)
        rw [next, List.foldl_cons] at i7
        generalize ht : (onward m.words at_.toNat last'.toNat).take (byte m'.tick at_ p0).toNat = d at *
        have E : ∀ (k : UInt64) (h : (at_ + k).toNat < 512), k.toNat < (byte m'.tick at_ p0).toNat → byte m'.tick (at_ + k) h = (d.getD k.toNat 0).toUInt64 := fun k h lt => by
          rw [B k h (by omega), D _ lt]
        have go : ∀ (m'' : M) (o' : UInt64), Aside m.words m'' → m''.rounds = m'.rounds + 1 →
            Pipes.see ⟨open_, m'.words 37, m'.words 38⟩ d = ⟨o', m''.words 37, m''.words 38⟩ →
            last'.toNat = N ∧ last'.toNat - (at_ + (byte m'.tick at_ p0)).toNat ≤ 2 * (left - 1).toNat ∧ m''.rounds + (left - 1).toNat = m.rounds + 256 ∧
              Aside m.words m'' ∧ (descriptors (onward m.words (at_ + (byte m'.tick at_ p0)).toNat last'.toNat)).foldl Pipes.see ⟨o', m''.words 37, m''.words 38⟩ = F :=
          fun m'' o' g1 g2 g3 => ⟨i1, by omega, by omega, g1, by rw [← g3]; exact i7⟩
        have side : ∀ (m'' : M) (a v : UInt64) (h : a.toNat < 1056), a.toNat ∈ [37, 38] → Aside m.words m'' → Aside m.words (m''.set a v h) :=
          fun m'' a v h ha g j hj => by rw [Mem.words_set, ite_eq_right (by rintro rfl; exact hj ha)]; exact g j hj
        have e1 := E 1 (by have : (at_ + 1).toNat = at_.toNat + 1 := toNat_add_of_le (z := last') (by simp; omega)
                           omega) (by simp; omega)
        have is4 := wide_eq (a := d.getD 1 0) (b := 4) (c := 4) rfl
        have is5 := wide_eq (a := d.getD 1 0) (b := 5) (c := 5) rfl
        have is48 := wide_eq (a := d.getD 1 0) (b := 48) (c := 48) rfl
        rw [show (d.getD 1 0).toUInt64 = _ from e1.symm] at is4 is5 is48
        unfold Pipes.see at go
        by_cases t4 : d.getD 1 0 = 4
        · rw [ite_eq_left (is4.mpr t4)]
          rw [ite_eq_left t4] at go
          by_cases h9 : 9 ≤ (byte m'.tick at_ p0)
          · rw [dite_eq_left h9]
            have h9' := UInt64.le_iff_toNat_le.mp h9
            simp only [UInt64.reduceToNat] at h9'
            rw [diskAt_is _ _ _ _ _ _ d (E 3 _ (by simp; omega)) (E 5 _ (by simp; omega)) (E 6 _ (by simp; omega)) (E 7 _ (by simp; omega)) (by omega)]
            exact go m'.tick _ i4 rfl rfl
          · rw [dite_eq_right h9]
            rw [UInt64.le_iff_toNat_le] at h9
            simp only [UInt64.reduceToNat] at h9
            exact go m'.tick 0 i4 rfl (by rw [ite_eq_right fun c => h9 (by have := c.2.1; omega)]; rfl)
        rw [ite_eq_right (mt is4.mp t4)]
        rw [ite_eq_right t4] at go
        by_cases h7 : d.getD 1 0 = 5 ∧ 7 ≤ (byte m'.tick at_ p0)
        · rw [dite_eq_left ⟨is5.mpr h7.1, h7.2⟩]
          have h7' := UInt64.le_iff_toNat_le.mp h7.2
          simp only [UInt64.reduceToNat] at h7'
          rw [ite_eq_left (show d.getD 1 0 = 5 ∧ 7 ≤ d.length from ⟨h7.1, by omega⟩)] at go
          by_cases o0 : open_ = 0
          · rw [ite_eq_left o0]; exact go m'.tick _ i4 rfl (by rw [ite_eq_left o0]; rfl)
          rw [ite_eq_right o0]
          rw [ite_eq_right o0] at go
          rw [pipeAt_is _ _ _ _ _ _ d (E 2 _ (by simp; omega)) (E 3 _ (by simp; omega)) (E 4 _ (by simp; omega)) (E 5 _ (by simp; omega))]
          by_cases t : Bulk d
          · rw [ite_eq_left t, ite_eq_right (pipe_ne d)]
            rw [ite_eq_right (not_not_intro t)] at go
            have small : byte m'.tick (at_ + 2) (by
                have : (at_ + 2).toNat = at_.toNat + 2 := toNat_add_of_le (z := last') (by simp; omega)
                omega) < 128 ↔ d.getD 2 0 < 128 := by
              rw [E 2 _ (by simp; omega), UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; rfl
            by_cases s : d.getD 2 0 < 128
            · rw [ite_eq_left (small.mpr s)]
              rw [ite_eq_left s] at go
              by_cases c : m'.words 37 = 0
              · rw [ite_eq_left (show m'.tick.get 37 (by decide) = 0 from c)]
                exact go _ 2 (side _ _ _ _ (by decide) i4) rfl (by rw [ite_eq_left c]; rfl)
              · rw [ite_eq_right (show ¬ m'.tick.get 37 (by decide) = 0 from c)]
                exact go m'.tick 1 i4 rfl (by rw [ite_eq_right c]; rfl)
            · rw [ite_eq_right (mt small.mp s)]
              rw [ite_eq_right s] at go
              by_cases c : m'.words 38 = 0
              · rw [ite_eq_left (show m'.tick.get 38 (by decide) = 0 from c)]
                exact go _ 3 (side _ _ _ _ (by decide) i4) rfl (by rw [ite_eq_left c]; rfl)
              · rw [ite_eq_right (show ¬ m'.tick.get 38 (by decide) = 0 from c)]
                exact go m'.tick 1 i4 rfl (by rw [ite_eq_right c]; rfl)
          · rw [ite_eq_right t, ite_eq_left rfl]
            exact go m'.tick 1 i4 rfl (by rw [ite_eq_left t]; rfl)
        rw [dite_eq_right (fun h => h7 ⟨is5.mp h.1, h.2⟩)]
        have h7n : ¬ (d.getD 1 0 = 5 ∧ 7 ≤ d.length) := fun t => h7 ⟨t.1, UInt64.le_iff_toNat_le.mpr (by have := t.2; simp only [UInt64.reduceToNat]; omega)⟩
        rw [ite_eq_right h7n] at go
        by_cases h6 : d.getD 1 0 = 48 ∧ 6 ≤ (byte m'.tick at_ p0)
        · rw [dite_eq_left ⟨is48.mpr h6.1, h6.2⟩]
          have h6' := UInt64.le_iff_toNat_le.mp h6.2
          simp only [UInt64.reduceToNat] at h6'
          rw [ite_eq_left (show d.getD 1 0 = 48 ∧ 6 ≤ d.length from ⟨h6.1, by omega⟩)] at go
          rw [E 2 _ (by simp; omega)]
          by_cases o2 : open_ = 2
          · rw [ite_eq_left o2]
            exact go _ 1 (side _ _ _ _ (by decide) i4) rfl (by rw [ite_eq_left o2]; rfl)
          rw [ite_eq_right o2]
          rw [ite_eq_right o2] at go
          by_cases o3 : open_ = 3
          · rw [ite_eq_left o3]
            exact go _ 1 (side _ _ _ _ (by decide) i4) rfl (by rw [ite_eq_left o3]; rfl)
          rw [ite_eq_right o3]
          exact go m'.tick _ i4 rfl (by rw [ite_eq_right o3]; rfl)
        · rw [dite_eq_right (fun h => h6 ⟨is48.mp h.1, h.2⟩)]
          have h6n : ¬ (d.getD 1 0 = 48 ∧ 6 ≤ d.length) := fun t => h6 ⟨t.1, UInt64.le_iff_toNat_le.mpr (by have := t.2; simp only [UInt64.reduceToNat]; omega)⟩
          exact go m'.tick _ i4 rfl (by rw [ite_eq_right h6n]; rfl)
      · rw [dite_eq_right c3]
        refine stop fun h => c3 ?_
        rw [b0, UInt64.le_iff_toNat_le, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]
        exact ⟨h.2.1, h.2.2⟩
    · rw [dite_eq_right c2]
      rw [UInt64.le_iff_toNat_le] at c2
      exact stop fun h => c2 h.1
  · intro at_ open_ last' m' known ⟨i1, i2, i3, i4, i7⟩
    have known : at_.toNat ≤ last'.toNat ∧ last'.toNat ≤ 512 := known
    simp only [UInt64.reduceToNat] at i2 i3
    rw [descriptors_nil (by rw [onward_length]; omega)] at i7
    subst i7
    exact ⟨i4, rfl, rfl, by omega⟩
  · refine ⟨hl, ?_, rfl, fun j hj => ?_, ?_⟩
    · have := known_last count; simp only [UInt64.reduceToNat]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      simp only [Mem.words_set]
      exact (ite_eq_right hj.2).trans (ite_eq_right hj.1)
    · rw [← hF, hl]; unfold onward; rfl

/-- **The core finds what the specification says,** and changes no other word. -/
theorem readPipes_does (m : M) (count : UInt64) :
    (readPipes m count).words = (fun j =>
        if j = 38 then (OdoDrive.Usb.readPipes (sentBytes m.words (min count.toNat 512))).into
        else if j = 37 then (OdoDrive.Usb.readPipes (sentBytes m.words (min count.toNat 512))).out
        else m.words j) ∧ (readPipes m count).rounds ≤ m.rounds + 256 := by
  obtain ⟨a, b, c, d⟩ := pipes_does m count
  refine ⟨funext fun j => ?_, d⟩
  by_cases e : j = 38
  · subst e; exact c
  by_cases f : j = 37
  · subst f; exact b
  rw [ite_eq_right e, ite_eq_right f]
  exact a j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)

end OdoDrive.Core.Usb
