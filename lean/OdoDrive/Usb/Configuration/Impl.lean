-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Report.Impl

/-!
# The descriptors of a configuration: the core

One pass over what the device sent. Each round looks at one descriptor, and the bytes are read where they are.
-/

namespace OdoDrive.Core.Usb

theorem byte_place {k : UInt64} (h : k.toNat < 512) : (896 + k / 8).toNat = 896 + k.toNat / 8 ∧ 896 + k.toNat / 8 < 1056 := by
  have d : (k / 8).toNat = k.toNat / 8 := UInt64.toNat_div _ _
  refine ⟨?_, by omega⟩
  rw [← d]; exact toNat_add_of_le (z := 1056) (by rw [d]; simp; omega)

/-- A byte of what the device sent. -/
@[inline] def byte (m : M) (k : UInt64) (h : k.toNat < 512) : UInt64 :=
  (m.get (896 + k / 8) (by have := byte_place h; rw [this.1]; exact this.2)) >>> (8 * (k % 8)) % 256

/-- What the reader knows: where it is, and that this lies before the end. -/
abbrev Reads : Known := fun _ at_ _ last => at_.toNat ≤ last.toNat ∧ last.toNat ≤ 512

theorem reads_more {at_ last n : UInt64} (h : at_.toNat ≤ last.toNat ∧ last.toNat ≤ 512) (e : n ≤ last - at_) :
    (at_ + n).toNat = at_.toNat + n.toNat ∧ at_.toNat + n.toNat ≤ last.toNat := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h.1)] at e
  exact ⟨toNat_add_of_le (z := last) (by omega), by omega⟩

theorem reads_byte {at_ last n k : UInt64} (h : at_.toNat ≤ last.toNat ∧ last.toNat ≤ 512) (e : n ≤ last - at_)
    (hk : k < n) : (at_ + k).toNat < 512 := by
  have b := reads_more h e
  rw [UInt64.lt_iff_toNat_lt] at hk
  have : (at_ + k).toNat = at_.toNat + k.toNat := toNat_add_of_le (z := last) (by omega)
  omega

/-- The endpoint that a descriptor names, if it sends by interrupts, or 0. The descriptor has seven bytes or more. -/
@[inline] def endpointAt (m : M) (at_ : UInt64) (h2 : (at_ + 2).toNat < 512) (h3 : (at_ + 3).toNat < 512)
    (h4 : (at_ + 4).toNat < 512) (h5 : (at_ + 5).toNat < 512) : UInt64 :=
  let address := byte m (at_ + 2) h2
  let kind := byte m (at_ + 3) h3
  let packet := (byte m (at_ + 4) h4 + 256 * byte m (at_ + 5) h5) % 2048
  if 128 ≤ address ∧ kind % 4 = 3 ∧ 1 ≤ address % 16 ∧ 1 ≤ packet ∧ packet ≤ 1024 then
    9223372036854775808 + 65536 * (address % 16) + 4294967296 * packet
  else 0

/-- What a descriptor of an interface opens: 512, its number, and 256 for a keyboard, or 0 if it is no keyboard and no
mouse. The descriptor has nine bytes or more. -/
@[inline] def openedAt (m : M) (at_ : UInt64) (h2 : (at_ + 2).toNat < 512) (h3 : (at_ + 3).toNat < 512)
    (h5 : (at_ + 5).toNat < 512) (h6 : (at_ + 6).toNat < 512) (h7 : (at_ + 7).toNat < 512) : UInt64 :=
  let way := byte m (at_ + 7) h7
  if byte m (at_ + 3) h3 = 0 ∧ byte m (at_ + 5) h5 = 3 ∧ byte m (at_ + 6) h6 = 1 ∧ (way = 1 ∨ way = 2) then
    512 + byte m (at_ + 2) h2 + (if way = 1 then 256 else 0)
  else 0

/-- Notes the endpoint of a hub, if it is the first one. -/
@[inline] def noteHub (m : M) (e : UInt64) : M := if m.get 39 (by decide) = 0 then m.set 39 e (by decide) else m

/-- Notes a keyboard or a mouse, if it is one of the first two. -/
@[inline] def noteBoot (m : M) (e : UInt64) : M :=
  if m.get 37 (by decide) = 0 then m.set 37 e (by decide)
  else if m.get 38 (by decide) = 0 then m.set 38 e (by decide)
  else m

/-- Reads the descriptors in the first bytes of what the device sent. Words 37 and 38 get the keyboards and mice, and
word 39 the endpoint of a hub. -/
def readConfiguration (m : M) (count : UInt64) : M :=
  let last := if count < 512 then count else 512
  loop Reads 256 0 0 last (((m.set 37 0 (by decide)).set 38 0 (by decide)).set 39 0 (by decide)) (by
      show (0 : UInt64).toNat ≤ (if count < 512 then count else 512).toNat ∧ (if count < 512 then count else 512).toNat ≤ 512
      refine ⟨Nat.zero_le _, ?_⟩
      split
      · next h => rw [UInt64.lt_iff_toNat_lt] at h; exact Nat.le_of_lt h
      · exact Nat.le_refl _)
    (fun _ at_ open_ last m _ known =>
      if h2 : 2 ≤ last - at_ then
        have b2 := fun {k : UInt64} (h : k < 2) => reads_byte known h2 h
        let length := byte m at_ (by have := b2 (k := 0) (by decide); simpa using this)
        if h : 2 ≤ length ∧ length ≤ last - at_ then
          have b := fun {k : UInt64} (hk : k < length) => reads_byte known h.2 hk
          have up := fun {k n : UInt64} (hn : n ≤ length) (hk : k < n) => b (UInt64.lt_of_lt_of_le hk hn)
          have on : Reads 0 (at_ + length) 0 last := by have := reads_more known h.2; exact ⟨by omega, known.2⟩
          let type := byte m (at_ + 1) (b2 (by decide))
          if type = 4 then
            if h9 : 9 ≤ length then
              .again (at_ + length) (openedAt m at_ (up h9 (by decide)) (up h9 (by decide)) (up h9 (by decide)) (up h9 (by decide))
                (up h9 (by decide))) last m on
            else .again (at_ + length) 0 last m on
          else if h7 : type = 5 ∧ 7 ≤ length then
            let e := endpointAt m at_ (up h7.2 (by decide)) (up h7.2 (by decide)) (up h7.2 (by decide)) (up h7.2 (by decide))
            if e = 0 then .again (at_ + length) open_ last m on
            else if open_ = 0 then .again (at_ + length) 0 last (noteHub m e) on
            else .again (at_ + length) 0 last (noteBoot (noteHub m e) (e + open_ % 512)) on
          else .again (at_ + length) open_ last m on
        else .stop m
      else .stop m)
    (fun _ _ _ m _ => m)

end OdoDrive.Core.Usb
