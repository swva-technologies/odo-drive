-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Configuration.Impl

/-!
# The two endpoints of a USB disk: the core

One pass over what the device sent, as in `OdoDrive.Usb.Configuration.Impl`. Words 37 and 38 get the two endpoints.
-/

namespace OdoDrive.Core.Usb

/-- The endpoint that a descriptor names, if it moves data in bulk, or 0. The descriptor has seven bytes or more. -/
@[inline] def pipeAt (m : M) (at_ : UInt64) (h2 : (at_ + 2).toNat < 512) (h3 : (at_ + 3).toNat < 512)
    (h4 : (at_ + 4).toNat < 512) (h5 : (at_ + 5).toNat < 512) : UInt64 :=
  let address := byte m (at_ + 2) h2
  let kind := byte m (at_ + 3) h3
  let packet := (byte m (at_ + 4) h4 + 256 * byte m (at_ + 5) h5) % 2048
  if kind % 4 = 2 ∧ 1 ≤ address % 16 ∧ 1 ≤ packet ∧ packet ≤ 1024 then
    9223372036854775808 + 65536 * (address % 16) + 4294967296 * packet + 512
  else 0

/-- Whether a descriptor of an interface opens a disk, and none was found before. The descriptor has nine bytes or more. -/
@[inline] def diskAt (m : M) (at_ : UInt64) (h3 : (at_ + 3).toNat < 512)
    (h5 : (at_ + 5).toNat < 512) (h6 : (at_ + 6).toNat < 512) (h7 : (at_ + 7).toNat < 512) : UInt64 :=
  if (m.get 37 (by decide) = 0 ∧ m.get 38 (by decide) = 0) ∧ byte m (at_ + 3) h3 = 0 ∧ byte m (at_ + 5) h5 = 8 ∧
      byte m (at_ + 6) h6 = 6 ∧ byte m (at_ + 7) h7 = 80 then 1 else 0

/-- Reads the descriptors in the first bytes of what the device sent. Words 37 and 38 get the endpoints of a disk. -/
def readPipes (m : M) (count : UInt64) : M :=
  let last := if count < 512 then count else 512
  loop Reads 256 0 0 last ((m.set 37 0 (by decide)).set 38 0 (by decide)) (by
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
              .again (at_ + length) (diskAt m at_ (up h9 (by decide)) (up h9 (by decide)) (up h9 (by decide)) (up h9 (by decide))) last m on
            else .again (at_ + length) 0 last m on
          else if h7 : type = 5 ∧ 7 ≤ length then
            if open_ = 0 then .again (at_ + length) open_ last m on
            else
              let e := pipeAt m at_ (up h7.2 (by decide)) (up h7.2 (by decide)) (up h7.2 (by decide)) (up h7.2 (by decide))
              if e = 0 then .again (at_ + length) 1 last m on
              else if byte m (at_ + 2) (up h7.2 (by decide)) < 128 then
                if m.get 37 (by decide) = 0 then .again (at_ + length) 2 last (m.set 37 e (by decide)) on
                else .again (at_ + length) 1 last m on
              else if m.get 38 (by decide) = 0 then .again (at_ + length) 3 last (m.set 38 e (by decide)) on
              else .again (at_ + length) 1 last m on
          else if h6 : type = 48 ∧ 6 ≤ length then
            let burst := 281474976710656 * (byte m (at_ + 2) (up h6.2 (by decide)) % 16)
            if open_ = 2 then
              let e := m.get 37 (by decide) + burst
              .again (at_ + length) 1 last (m.set 37 e (by decide)) on
            else if open_ = 3 then
              let e := m.get 38 (by decide) + burst
              .again (at_ + length) 1 last (m.set 38 e (by decide)) on
            else .again (at_ + length) open_ last m on
          else .again (at_ + length) open_ last m on
        else .stop m
      else .stop m)
    (fun _ _ _ m _ => m)

end OdoDrive.Core.Usb
