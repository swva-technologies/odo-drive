-- SPDX-License-Identifier: MIT
import OdoDrive.Gem.Driver.Impl
import OdoDrive.Grant.Impl

/-!
# The GEM judge: the core

It looks at what the caller and the controller say and leaves the driver as it is at the start. `OdoDrive.Gem.judged`
says what it has to answer.
-/

namespace OdoDrive.Core.Gem

/-- How many queues there are. -/
@[inline] def queuesOf (says : UInt64) : UInt64 :=
  let others := says / 2 % 32768
  if others = 0 then 1 else if others = 1 then 2 else if others = 3 then 3 else if others = 7 then 4 else if others = 15 then 5
  else if others = 31 then 6 else if others = 63 then 7 else if others = 127 then 8 else 0

/-- How the clock is divided. -/
@[inline] def dividerOf (clock : UInt64) : UInt64 :=
  if clock ≤ 20 then 0 else if clock ≤ 40 then 1 else if clock ≤ 80 then 2 else if clock ≤ 120 then 3
  else if clock ≤ 160 then 4 else if clock ≤ 240 then 5 else if clock ≤ 320 then 6 else 7

/-- How far the controller reads ahead, by four bits. -/
@[inline] def far4 (n : UInt64) : UInt64 := if n = 0 then 0 else (1 : UInt64) <<< n

/-- Whether a fix has room in the registers, if there is one with this number. -/
@[inline] def fine (m : M) (i : UInt64) (h : i.toNat < 4) : Bool :=
  if i < m.get 22 (by decide) then
    have e : ∀ n : UInt64, n.toNat < 4 → (72 + 4 * i + n).toNat < (3232 : UInt64).toNat := fun n hn => by
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
    m.get (72 + 4 * i + 1) (e 1 (by decide)) < 65536 && (m.get (72 + 4 * i + 2) (e 2 (by decide)) < 65536 &&
      m.get (72 + 4 * i + 3) (e 3 (by decide)) < 65536)
  else true

/-- Whether lines of this size, if there are lines, divide a size. -/
@[inline] def divides (line size : UInt64) : Bool := if line = 0 then true else size % line = 0

/-- Whether the rings and the buffers have the sizes that the driver can use. -/
def sizes (m : M) : Bool :=
  let receives := m.get 23 (by decide)
  let sends := m.get 24 (by decide)
  let buffer := m.get 25 (by decide)
  1 ≤ receives && (receives ≤ 256 && (1 ≤ sends && (sends ≤ 256 && (buffer % 64 = 0 && (1536 ≤ buffer && buffer ≤ 16320)))))

/-- Whether what the board part says has room in the registers. -/
def board (m : M) : Bool :=
  let clock := m.get 21 (by decide)
  m.get 19 (by decide) < 4294967296 && (m.get 20 (by decide) < 32 && (1 ≤ clock && (clock ≤ 560 && (m.get 22 (by decide) ≤ 4 &&
    (fine m 0 (by decide) && (fine m 1 (by decide) && (fine m 2 (by decide) && fine m 3 (by decide))))))))

/-- Whether the driver can use this memory, with descriptors of this size. -/
def sound (m : M) (entry : UInt64) : Bool :=
  Grant.sound (m.get 12 (by decide)) (m.get 8 (by decide)) (m.get 9 (by decide)) (m.get 28 (by decide)) (m.get 29 (by decide))
    (m.get 10 (by decide)) (m.get 11 (by decide)) && (m.get 28 (by decide) ≤ 18446744073675997184 &&
      (divides (m.get 10 (by decide)) entry && divides (m.get 11 (by decide)) (m.get 25 (by decide))))

/-- Whether a range lies within one block of 4 GiB. -/
@[inline] def oneBlock (start length : UInt64) : Bool := Grant.under (start % 4294967296) length 4294967296

/-- Whether the memory has room for everything. -/
def roomy (m : M) (entry ahead : UInt64) : Bool :=
  let start := m.get 8 (by decide)
  let length := m.get 9 (by decide)
  let data := m.get 28 (by decide)
  let size := m.get 29 (by decide)
  (m.get 23 (by decide) + m.get 24 (by decide) + 2 + ahead) * entry ≤ length && (start % entry = 0 && (oneBlock start length &&
    (data % 64 = 0 && (oneBlock data size && m.get 25 (by decide) ≤ size))))

/-- What the loop over the requests and the marks knows. -/
abbrev Rest : Known := fun left _ _ _ => left.toNat ≤ 3072

/-- There are no requests and no marks. -/
@[inline] def clean (m : M) : M :=
  loop Rest 3072 0 0 0 m (by decide)
    (fun left _ _ _ m h0 known =>
      have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have e : (159 + left).toNat = 159 + left.toNat := toNat_add_of_le (z := 3232) (by simp; omega)
      .again 0 0 0 (m.set (159 + left) 0 (by rw [e]; simp; omega)) (by
        have e2 : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
        show (left - 1).toNat ≤ 3072
        omega))
    (fun _ _ _ m _ => m)

/-- Writes what the judge found and the driver's words at the start, but for the requests and the marks. -/
def prepared (m : M) (wide queues ahead clears bus pins divider shares : UInt64) : M :=
  let m := (((m.set 13 wide (by decide)).set 14 queues (by decide)).set 15 ahead (by decide)).set 16 clears (by decide)
  let m := (((m.set 17 bus (by decide)).set 18 pins (by decide)).set 21 divider (by decide)).set 26 shares (by decide)
  let m := (((m.set 30 5 (by decide)).set 31 0 (by decide)).set 32 0 (by decide)).set 33 0 (by decide)
  let m := (((m.set 34 0 (by decide)).set 35 0 (by decide)).set 36 0 (by decide)).set 37 0 (by decide)
  let m := (((m.set 38 0 (by decide)).set 39 0 (by decide)).set 40 0 (by decide)).set 41 0 (by decide)
  (((((m.set 42 0 (by decide)).set 43 0 (by decide)).set 44 0 (by decide)).set 45 0 (by decide)).set 46 0 (by decide)).set 57 0 (by decide)

/-- Why not. -/
@[inline] def because (m : M) (n : UInt64) : M := m.set 57 n (by decide)

/-- Judges a controller and its memory. -/
@[export odo_drive_gem_judge]
def judge (m : M) : M :=
  let says := m.get 64 (by decide)
  let first := m.get 65 (by decide)
  let reads := m.get 66 (by decide)
  let queues := queuesOf says
  let one := far4 (reads / 256 % 16)
  let two := far4 (reads / 4096 % 16)
  let ahead := if one ≤ two then two else one
  let wide : UInt64 := if 32 < m.get 12 (by decide) then 1 else 0
  let entry : UInt64 := if 32 < m.get 12 (by decide) then 16 else 8
  let width := first / 33554432 % 8
  if queues = 0 then because m 1
  else if wide = 1 ∧ set says 8388608 = false then because m 2
  else if sizes m = false then because m 3
  else if board m = false then because m 4
  else if sound m entry = false then because m 5
  else if roomy m entry ahead = false then because m 6
  else
    let shares := m.get 29 (by decide) / m.get 25 (by decide)
    let divider := dividerOf (m.get 21 (by decide))
    clean (prepared m wide queues ahead (first / 8388608 % 2) (if width = 4 then 2 else if width = 2 then 1 else 0) (first / 512 % 2) divider
      (if 1024 ≤ shares then 1024 else shares))

end OdoDrive.Core.Gem
