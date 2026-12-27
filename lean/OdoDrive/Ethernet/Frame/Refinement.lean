-- SPDX-License-Identifier: MIT
import OdoDrive.Ethernet.Frame.Impl
import OdoDrive.Ethernet.Frame.Spec

/-!
# A frame that came in: the code answers what the specification says
-/

namespace OdoDrive.Core.Ethernet

/-- **The code and the specification agree.** -/
theorem fits_eq (whole : Bool) (length buffer : UInt64) :
    OdoDrive.Ethernet.accept buffer.toNat ⟨whole, length.toNat⟩ =
      if fits whole length buffer = true then some length.toNat else none := by
  unfold fits OdoDrive.Ethernet.accept
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le]
  rfl

end OdoDrive.Core.Ethernet
