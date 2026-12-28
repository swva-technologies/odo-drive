-- SPDX-License-Identifier: MIT
import OdoDrive.Grant.Impl
import OdoDrive.Smmu.Driver.Impl

/-!
# The judge of an SMMU: the core

It looks at what the caller and the SMMU say and leaves the driver as it is at the start. `OdoDrive.Smmu.judged`
says what it has to answer.
-/

namespace OdoDrive.Core.Smmu

/-- Whether bit `n` of a value is set, where `power` is 2 to the `n`. -/
@[inline] def set (value power : UInt64) : Bool := value / power % 2 = 1

/-- Whether the SMMU has what the driver needs. -/
def able (can has long : UInt64) : Bool :=
  set can 1 && (set can 8 && (can / 2097152 % 4 ≠ 3 && (can / 16777216 % 4 ≠ 2 && (2 ≤ has / 2097152 % 32 && (has / 536870912 % 4 = 0 && set long 16)))))

/-- Whether it is shut. -/
def shut (m : M) : Bool :=
  m.get 67 (by decide) = 0 && (m.get 68 (by decide) = 0 && (m.get 69 (by decide) / 1048576 % 4096 = 1 && (m.get 70 (by decide) = 0 && m.get 71 (by decide) = 0)))

/-- How many bits its addresses have. -/
@[inline] def reachOf (n : UInt64) : UInt64 :=
  if n = 0 then 32 else if n = 1 then 36 else if n = 2 then 40 else if n = 3 then 42 else if n = 4 then 44 else 48

/-- Whether the driver can use this memory. -/
def sound (m : M) : Bool :=
  Grant.sound (m.get 12 (by decide)) (m.get 8 (by decide)) (m.get 9 (by decide)) (m.get 20 (by decide)) (m.get 21 (by decide))
    (m.get 10 (by decide)) (m.get 11 (by decide))

/-- Whether it has room for everything, at the right places. -/
def roomy (m : M) : Bool :=
  let pages := roots m
  let start := m.get 8 (by decide)
  let streams := (64 : UInt64) <<< m.get 15 (by decide)
  streams + 4096 * ((pages + 8) * m.get 16 (by decide) + 1) ≤ m.get 9 (by decide) && (start % streams = 0 && (start + streams) % (4096 * pages) = 0)

/-- What the loop over the places knows. -/
abbrev Rest : Known := fun left _ _ _ => left.toNat ≤ 136

/-- There are no requests. -/
@[inline] def clean (m : M) : M :=
  loop Rest 136 0 0 0 m (by decide)
    (fun left _ _ _ m h0 known =>
      have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have e : (127 + left).toNat = 127 + left.toNat := toNat_add_of_le (z := 264) (by simp; omega)
      .again 0 0 0 (m.set (127 + left) 0 (by rw [e]; simp; omega)) (by
        have e2 : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
        show (left - 1).toNat ≤ 136
        omega))
    (fun _ _ _ m _ => m)

/-- Writes what the judge found and the driver's words at the start, but for the places. -/
def prepared (m : M) (reach ats : UInt64) : M :=
  let m := (m.set 13 reach (by decide)).set 14 ats (by decide)
  let m := (((m.set 30 0 (by decide)).set 31 0 (by decide)).set 32 0 (by decide)).set 33 0 (by decide)
  let m := (((m.set 34 0 (by decide)).set 35 0 (by decide)).set 36 0 (by decide)).set 37 0 (by decide)
  (m.set 38 0 (by decide)).set 57 0 (by decide)

/-- Why not. -/
@[inline] def because (m : M) (n : UInt64) : M := m.set 57 n (by decide)

/-- Judges an SMMU and its memory. -/
@[export odo_drive_smmu_judge]
def judge (m : M) : M :=
  let can := m.get 64 (by decide)
  let has := m.get 65 (by decide)
  let long := m.get 66 (by decide)
  let bits := m.get 12 (by decide)
  let depth := m.get 15 (by decide)
  let devices := m.get 16 (by decide)
  let reach := reachOf (long % 8)
  if able can has long = false then because m 1
  else if (6 ≤ depth && (depth ≤ 20 && depth ≤ has % 64) : Bool) = false then because m 2
  else if (1 ≤ devices && devices ≤ 16 : Bool) = false then because m 3
  else if m.get 17 (by decide) = 1 && !set can 16 then because m 4
  else if (bits ≤ 43 && bits ≤ reach : Bool) = false then because m 5
  else if shut m = false then because m 6
  else if sound m = false then because m 7
  else if roomy m = false then because m 8
  else clean (prepared m reach (can / 1024 % 2))

end OdoDrive.Core.Smmu
