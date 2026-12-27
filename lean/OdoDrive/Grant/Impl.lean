-- SPDX-License-Identifier: MIT

/-!
# Whether a driver can use its memory: the code

It is built into the judges, and is no core of its own.
-/

namespace OdoDrive.Core.Grant

/-- Whether a range is made of whole lines that divide 256 bytes, if there are lines. -/
@[inline] def lined (line start length : UInt64) : Bool :=
  if line = 0 then true else 4 ≤ line && (256 % line = 0 && (start % line = 0 && length % line = 0))

/-- Whether a range ends at a place or before. No sum is made that can go over. -/
@[inline] def under (start length top : UInt64) : Bool := length ≤ top && start ≤ top - length

/-- Whether a driver can use this memory: the rings from `start` on, the buffers from `data` on, and the sizes of the lines of
both. -/
@[inline] def sound (bits start length data size rings buffers : UInt64) : Bool :=
  if 32 ≤ bits ∧ bits ≤ 64 then
    let top := if bits = 64 then 18446744073709289472 else (1 : UInt64) <<< bits
    under start length top && (under data size top && ((start + length ≤ data || data + size ≤ start) &&
      (lined rings start length && lined buffers data size)))
  else false

end OdoDrive.Core.Grant
