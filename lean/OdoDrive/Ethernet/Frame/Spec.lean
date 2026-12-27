-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# A frame that came in

What a controller of any family says of a frame is a claim. `accept` says whether it can be true, and how long the
frame then is.
-/

namespace OdoDrive.Ethernet

/-- The header of a frame: two addresses and a type. -/
abbrev header : Nat := 14

/-- The length of a frame that the controller claims to have put into a buffer of this size. `none` if it is not whole,
has no header, or would not have fitted. -/
def accept (buffer : Nat) (claim : Claim) : Option Nat :=
  if claim.whole = true ∧ header ≤ claim.length ∧ claim.length ≤ buffer then some claim.length else none

end OdoDrive.Ethernet
