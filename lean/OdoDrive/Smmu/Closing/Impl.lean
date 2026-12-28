-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl

/-!
# Shutting an SMMU: the core

It says what to do next. `OdoDrive.Smmu.close` says what it has to answer.
-/

namespace OdoDrive.Core.Smmu.Closing

/-- The memory of this core. -/
abbrev M := Mem 8

/-- Leaves an answer. -/
@[inline] def answer (m : M) (kind register value : UInt64) : M :=
  ((m.set 5 kind (by decide)).set 6 register (by decide)).set 7 value (by decide)

/-- Says what has to happen next. -/
@[export odo_drive_smmu_close]
def close (m : M) : M :=
  let bypass := m.get 0 (by decide)
  if bypass / 1048576 % 4096 ≠ 1 then
    if bypass / 2147483648 % 2 = 1 then answer m 1 0 0 else answer m 2 0x44 0x80100000
  else if m.get 1 (by decide) ≠ 0 then
    if m.get 2 (by decide) = m.get 1 (by decide) then answer m 2 0x20 0 else answer m 1 0 0
  else if m.get 3 (by decide) ≠ 0 then
    if m.get 4 (by decide) = m.get 3 (by decide) then answer m 2 0x50 0 else answer m 1 0 0
  else if m.get 2 (by decide) ≠ 0 || m.get 4 (by decide) ≠ 0 then answer m 1 0 0
  else answer m 0 0 0

end OdoDrive.Core.Smmu.Closing
