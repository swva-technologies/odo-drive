-- SPDX-License-Identifier: MIT
import OdoDrive.Pl011.Driver.Impl

/-!
# The judge of a serial port: the core

It looks at what the caller and the port say and leaves the driver as it is at the start. `OdoDrive.Pl011.judged` says what it has to answer.
-/

namespace OdoDrive.Core.Pl011

/-- Leaves the driver at its start. -/
def begin_ (m : M) (depth divisor drain settle refill : UInt64) : M :=
  let m := ((m.set 8 depth (by decide)).set 9 (divisor / 64) (by decide)).set 10 (divisor % 64) (by decide)
  let m := ((m.set 11 drain (by decide)).set 12 settle (by decide)).set 13 refill (by decide)
  let m := ((m.set 16 0 (by decide)).set 17 0 (by decide)).set 18 0 (by decide)
  let m := ((m.set 19 0 (by decide)).set 20 0 (by decide)).set 21 0 (by decide)
  (((m.set 22 0 (by decide)).set 23 0 (by decide)).set 24 0 (by decide)).set 68 0 (by decide)

/-- Judges a port. -/
@[export odo_drive_pl011_judge]
def judge (m : M) : M :=
  let clock := m.get 80 (by decide)
  let speed := m.get 81 (by decide)
  let id := if m.get 82 (by decide) = 1 then m.get 83 (by decide)
    else m.get 84 (by decide) % 256 + 256 * (m.get 85 (by decide) % 256) + 65536 * (m.get 86 (by decide) % 256) + 16777216 * (m.get 87 (by decide) % 256)
  let old := m.get 88 (by decide) % 65536
  if id % 1048576 ≠ 0x41011 then m.set 68 1 (by decide)
  else if clock = 0 || (4294967296 ≤ clock || speed = 0) then m.set 68 2 (by decide)
  else
    let divisor := (8 * clock / speed + 1) / 2
    if divisor < 64 || 4194240 < divisor then m.set 68 2 (by decide)
    else
      let depth := if 3 ≤ id / 1048576 % 16 then 32 else 16
      let settle := 192000000 * (old + 1) / clock + 1
      begin_ m depth divisor ((depth + 1) * settle) settle ((depth + 1) * 2500000 * divisor / clock + 1)

end OdoDrive.Core.Pl011
