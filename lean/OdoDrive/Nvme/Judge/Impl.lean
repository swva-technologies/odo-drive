-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Impl
import OdoDrive.Nvme.Driver.Impl

/-!
# The NVMe judge: the core

It looks at what the caller and the controller say and leaves the driver as it is at the start. `OdoDrive.Nvme.judged`
says what it has to answer.
-/

namespace OdoDrive.Core.Nvme

/-- Whether the controller has queues like these. -/
@[inline] def deep (depth first : UInt64) : Bool :=
  depth % 16 = 0 && (16 ≤ depth && (depth ≤ 64 && depth ≤ first % 65536 + 1))

/-- Whether the driver can use this memory. -/
def sound (m : M) : Bool :=
  Grant.sound (m.get 12 (by decide)) (m.get 8 (by decide)) (m.get 9 (by decide)) (m.get 20 (by decide)) (m.get 21 (by decide))
    (m.get 10 (by decide)) (m.get 11 (by decide)) && (m.get 8 (by decide) ≤ 18446744073172680704 && m.get 20 (by decide) ≤ 18446744073172680704)

/-- Whether it has room for everything. -/
def roomy (m : M) (pages : UInt64) : Bool :=
  4096 * (6 + (pages + 255) / 256) ≤ m.get 9 (by decide) && (m.get 8 (by decide) % 4096 = 0 && (m.get 20 (by decide) % 4096 = 0 && 1 ≤ pages))

/-- What the loop over the places of the queue knows. -/
abbrev Rest : Known := fun left _ _ _ => left.toNat ≤ 512

/-- There are no requests. -/
@[inline] def clean (m : M) : M :=
  loop Rest 512 0 0 0 m (by decide)
    (fun left _ _ _ m h0 known =>
      have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have e : (127 + left).toNat = 127 + left.toNat := toNat_add_of_le (z := 640) (by simp; omega)
      .again 0 0 0 (m.set (127 + left) 0 (by rw [e]; simp; omega)) (by
        have e2 : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
        show (left - 1).toNat ≤ 512
        omega))
    (fun _ _ _ m _ => m)

/-- Writes what the judge found and the driver's words at the start, but for the places of the queue. -/
def prepared (m : M) (stride pages patience : UInt64) : M :=
  let m := ((m.set 14 stride (by decide)).set 17 pages (by decide)).set 18 patience (by decide)
  let m := (((m.set 30 0 (by decide)).set 31 0 (by decide)).set 32 0 (by decide)).set 33 0 (by decide)
  let m := (((m.set 34 0 (by decide)).set 35 0 (by decide)).set 36 0 (by decide)).set 37 0 (by decide)
  let m := (((m.set 38 0 (by decide)).set 39 0 (by decide)).set 40 0 (by decide)).set 41 0 (by decide)
  ((m.set 42 0 (by decide)).set 43 0 (by decide)).set 57 0 (by decide)

/-- Why not. -/
@[inline] def because (m : M) (n : UInt64) : M := m.set 57 n (by decide)

/-- Judges a controller and its memory. -/
@[export odo_drive_nvme_judge]
def judge (m : M) : M :=
  let first := m.get 64 (by decide)
  let more := m.get 65 (by decide)
  let shift := m.get 15 (by decide)
  let pages := least 65536 (m.get 21 (by decide) / 4096)
  if (set more 32 && more / 65536 % 16 = 0) = false then because m 1
  else if deep (m.get 16 (by decide)) first = false then because m 2
  else if (9 ≤ shift && shift ≤ 12 : Bool) = false then because m 3
  else if m.get 13 (by decide) < m.get 12 (by decide) then because m 4
  else if sound m = false then because m 5
  else if roomy m pages = false then because m 6
  else clean (prepared m (more % 16) pages ((first / 16777216 % 256 + 1) * 500000))

end OdoDrive.Core.Nvme
