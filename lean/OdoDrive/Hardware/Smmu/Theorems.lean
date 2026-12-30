-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Smmu.Spec
import DmaIsolation.Arm.SmmuV3.Theorems

/-!
# What is proved of the Arm SMMU's model

The theorems are `DmaIsolation.Arm.SmmuV3.Theorems` in the package `dma-isolation` (decision D105). This file only names them in
`OdoDrive.Smmu`. It proves nothing.
-/

namespace OdoDrive.Smmu

export DmaIsolation.Arm.SmmuV3 (
  Flushes.confirms Flushes.forgets Flushes.forgetsAddresses Forgets.mono HeldDescriptor.held HeldDescriptor.now HeldEntry.held
  Strange.cons at_walks at_walks_of decode_congr decode_flush_addresses decode_flush_entries decode_flush_sync
  forgotten_unreached page_forgotten since_cons since_nil)

end OdoDrive.Smmu
