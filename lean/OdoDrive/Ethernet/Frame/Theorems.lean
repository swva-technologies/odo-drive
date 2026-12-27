-- SPDX-License-Identifier: MIT
import OdoDrive.Ethernet.Frame.Spec

/-!
# No frame is longer than its buffer
-/

namespace OdoDrive.Ethernet

/-- **A frame is accepted exactly if it is whole, has a header and fits,** whatever the controller says. -/
theorem accept_keeps : Frame.Promise accept where
  right buffer claim n := by
    unfold accept
    split
    · next h =>
      simp only [Option.some.injEq]
      exact ⟨fun e => by subst e; exact ⟨h.1, rfl, h.2⟩, fun e => e.2.1.symm⟩
    · next h =>
      refine ⟨nofun, fun e => absurd ?_ h⟩
      obtain ⟨h1, rfl, h2⟩ := e; exact ⟨h1, h2⟩

end OdoDrive.Ethernet
