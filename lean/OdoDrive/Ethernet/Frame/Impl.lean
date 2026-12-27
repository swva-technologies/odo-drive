-- SPDX-License-Identifier: MIT

/-!
# A frame that came in: the code

It is built into the core of each driver for a network controller, and is no core of its own.
-/

namespace OdoDrive.Core.Ethernet

/-- Whether a frame of this length, whole or not, can be in a buffer of this size. -/
@[inline] def fits (whole : Bool) (length buffer : UInt64) : Bool := whole && (14 ≤ length && length ≤ buffer)

end OdoDrive.Core.Ethernet
