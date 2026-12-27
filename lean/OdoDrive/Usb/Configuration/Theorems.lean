-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Configuration.Spec

/-!
# The reader of a configuration keeps its promise
-/

namespace OdoDrive.Usb

/-- **The reader finds what the device states,** and at most two of them. -/
theorem configuration_keeps : Configuration.Promise functions readBoots := ⟨fun _ => rfl⟩

end OdoDrive.Usb
