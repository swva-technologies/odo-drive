-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# Whether a driver can use its memory

What the judges of more than one controller ask of the memory that the caller gives, when its buffers are one range.
-/

namespace OdoDrive

/-- How memory is shared, as one number: the size of a line of the cache that needs care, or 0. -/
def sharingOf (n : Nat) : Sharing := if n = 0 then .same else .lines n

namespace Grant

/-- Where a device's memory has to end, by the bits that its addresses have. The end of the 64 bits is left free, so that
no sum in a driver goes over it. -/
def roof (addressBits : Nat) : Nat := if addressBits = 64 then 2 ^ 64 - 2 ^ 18 else 2 ^ addressBits

/-- Whether a range is made of whole lines that divide 256 bytes, if there are lines. -/
def Lined (sharing : Sharing) (s : Span) : Prop :=
  match sharing with
  | .same => True
  | .lines n => 4 ≤ n ∧ 256 % n = 0 ∧ s.start % n = 0 ∧ s.length % n = 0

instance (sharing : Sharing) (s : Span) : Decidable (Lined sharing s) := by unfold Lined; split <;> infer_instance

/-- Whether a driver can use this memory, with buffers in this range. -/
def sound (m : Memory) (data : Span) : Prop :=
  let rings := m.grant.rings
  (32 ≤ m.addressBits ∧ m.addressBits ≤ 64) ∧ rings.start + rings.length ≤ roof m.addressBits ∧
    data.start + data.length ≤ roof m.addressBits ∧
    (rings.start + rings.length ≤ data.start ∨ data.start + data.length ≤ rings.start) ∧
    Lined m.rings rings ∧ Lined m.buffers data

instance (m : Memory) (data : Span) : Decidable (sound m data) := by unfold sound; infer_instance

end Grant

end OdoDrive
