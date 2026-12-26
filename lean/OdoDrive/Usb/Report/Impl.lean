-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl
import OdoDrive.Words.Impl

/-!
# Reports of keyboards and mice: the core

What is held is one word, so a report is read without a loop, and only what goes up or down goes through the
shared loop.
-/

namespace OdoDrive.Core.Usb

/-- The memory of the core that knows devices. Its acts begin at word 1024, and word 32 counts them. -/
abbrev M := Mem 1056

/-- Whether a byte of a report is a key of its own. -/
@[inline] def own (k : UInt64) : Bool := 4 ≤ k && (k < 224 || 231 < k)

/-- Whether a byte says that the keyboard cannot tell. -/
@[inline] def lost (k : UInt64) : Bool := 1 ≤ k && k ≤ 3

/-- Whether any key of a report says so. -/
@[inline] def unsure (r : UInt64) : Bool :=
  lost (r / 65536 % 256) || (lost (r / 16777216 % 256) || (lost (r / 4294967296 % 256) ||
    (lost (r / 1099511627776 % 256) || (lost (r / 281474976710656 % 256) || lost (r / 72057594037927936)))))

/-- What a keyboard's report says is held, each key once. -/
def pressed (r : UInt64) : UInt64 :=
  let a := r / 65536 % 256
  let b := r / 16777216 % 256
  let c := r / 4294967296 % 256
  let d := r / 1099511627776 % 256
  let e := r / 281474976710656 % 256
  let f := r / 72057594037927936
  let a' := if own a then a else 0
  let b' := if own b && b != a then b else 0
  let c' := if own c && (c != a && c != b) then c else 0
  let d' := if own d && (d != a && (d != b && d != c)) then d else 0
  let e' := if own e && (e != a && (e != b && (e != c && e != d))) then e else 0
  let f' := if own f && (f != a && (f != b && (f != c && (f != d && f != e)))) then f else 0
  r % 256 + 65536 * a' + 16777216 * b' + 4294967296 * c' + 1099511627776 * d' + 281474976710656 * e' +
    72057594037927936 * f'

/-- Whether a key is among six. -/
@[inline] def among (keys k : UInt64) : Bool :=
  keys % 256 = k || (keys / 256 % 256 = k || (keys / 65536 % 256 = k || (keys / 16777216 % 256 = k ||
    (keys / 4294967296 % 256 = k || keys / 1099511627776 % 256 = k))))

/-- What a loop knows that writes acts: there is room for one in each round that is left. -/
abbrev Room : Known := fun left _ _ count => count.toNat + left.toNat ≤ 32

theorem room_place {left count : UInt64} (h0 : left ≠ 0) (h : count.toNat + left.toNat ≤ 32) :
    (1024 + count).toNat = 1024 + count.toNat ∧ 1024 + count.toNat < 1056 := by
  have : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  exact ⟨toNat_add_of_le (z := 1056) (by simp; omega), by omega⟩

theorem room_less {left : UInt64} (h0 : left ≠ 0) : (left - 1).toNat = left.toNat - 1 :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
    have : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    simp; omega))

theorem room_next {left count : UInt64} (h0 : left ≠ 0) (h : count.toNat + left.toNat ≤ 32) :
    (count + 1).toNat + (left - 1).toNat ≤ 32 := by
  have : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  have e : (count + 1).toNat = count.toNat + 1 := toNat_add_of_le (z := 1056) (by simp; omega)
  rw [room_less h0, e]; omega

theorem room_stay {left count : UInt64} (h0 : left ≠ 0) (h : count.toNat + left.toNat ≤ 32) :
    count.toNat + (left - 1).toNat ≤ 32 := by rw [room_less h0]; omega

/-- Writes an act for each low bit of `a` that `b` does not have. The first is `code`. -/
def bitsGone (m : M) (n a b code : UInt64) : M :=
  let count := m.get 32 (by decide)
  if h : count ≤ 18 ∧ n ≤ 8 then
    loop Room n a b count m (by
        have h1 := UInt64.le_iff_toNat_le.mp h.1
        have h2 := UInt64.le_iff_toNat_le.mp h.2
        simp at h1 h2; omega)
      (fun left a b count m h0 known =>
        if a % 2 = 1 ∧ b % 2 = 0 then
          .again (a / 2) (b / 2) (count + 1) (m.set (1024 + count) (code + (n - left)) (by
            have := room_place h0 known; rw [this.1]; exact this.2)) (room_next h0 known)
        else .again (a / 2) (b / 2) count m (room_stay h0 known))
      (fun _ _ count m _ => m.set 32 count (by decide))
  else m

/-- Writes an act for each of the six keys in `a` that is not in `b`. -/
def keysGone (m : M) (a b code : UInt64) : M :=
  let count := m.get 32 (by decide)
  if h : count ≤ 26 then
    loop Room 6 a b count m (by have h1 := UInt64.le_iff_toNat_le.mp h; simp at h1 ⊢; omega)
      (fun _ a b count m h0 known =>
        if a % 256 ≠ 0 ∧ among b (a % 256) = false then
          .again (a / 256) b (count + 1) (m.set (1024 + count) (code + a % 256) (by
            have := room_place h0 known; rw [this.1]; exact this.2)) (room_next h0 known)
        else .again (a / 256) b count m (room_stay h0 known))
      (fun _ _ count m _ => m.set 32 count (by decide))
  else m

/-- Writes the acts between what a keyboard held and what it holds. -/
def keyActs (m : M) (held now : UInt64) : M :=
  let m := keysGone (bitsGone m 8 (held % 256) (now % 256) 480) (held / 65536) (now / 65536) 256
  keysGone (bitsGone m 8 (now % 256) (held % 256) 736) (now / 65536) (held / 65536) 512

/-- The same for a mouse. -/
def buttonActs (m : M) (held now : UInt64) : M :=
  bitsGone (bitsGone m 3 held now 257) 3 now held 513

/-- Writes the move that a mouse's report tells. -/
def moveAct (m : M) (r : UInt64) : M :=
  let way := r / 256 % 65536
  if way = 0 then m
  else
    let count := m.get 32 (by decide)
    if h : count < 32 then
      (m.set (1024 + count) (65536 + way) (by
        have h := UInt64.lt_iff_toNat_lt.mp h
        have : (1024 + count).toNat = 1024 + count.toNat := toNat_add_of_le (z := 1056) (by simp at h ⊢; omega)
        rw [this]; simp at h ⊢; omega)).set 32 (count + 1) (by decide)
    else m

end OdoDrive.Core.Usb
