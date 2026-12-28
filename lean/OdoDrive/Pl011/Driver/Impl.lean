-- SPDX-License-Identifier: MIT
import OdoDrive.Plain.Impl

/-!
# The driver of a serial port: the core

The code that runs. The end of `OdoDrive.Pl011.Driver.Spec` says what each word of its memory means, and `Refinement` proves that a step answers what the
specification says. Its one loop goes over the bytes that are sent, 32 at most.
-/

namespace OdoDrive.Core.Pl011

open Plain

/-- The memory of this core. -/
abbrev M := Mem 200

/-- A time so late that it never comes. -/
abbrev never : UInt64 := 0xffffffffffffffff

/-- What the driver asked for. -/
@[inline] def asking (m : M) (n : UInt64) : M := m.set 17 n (by decide)
/-- When the caller has to call again. -/
@[inline] def wake (m : M) (t : UInt64) : M := m.set 22 t (by decide)
/-- There are no actions. -/
@[inline] def quiet (m : M) : M := finish m 96 96 (by decide)
/-- Asks for a register and does nothing else. -/
@[inline] def ask (m : M) (register : UInt64) : M := finish (read m 96 register (by decide)) 96 99 (by decide)

/-- What the loop over the bytes knows: how many are left, and how many are written. -/
abbrev Bytes : Known := fun left done _ _ => left.toNat + done.toNat ≤ 32

theorem less {left : UInt64} (h0 : left ≠ 0) : left.toNat ≠ 0 ∧ (left - 1).toNat = left.toNat - 1 := by
  have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  exact ⟨hl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))⟩

theorem byte_place {n : UInt64} (h : n.toNat ≤ 32) : (32 + n).toNat = 32 + n.toNat ∧ (96 + 3 * n).toNat = 96 + 3 * n.toNat ∧ (n + 1).toNat = n.toNat + 1 := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega

/-- Asks for the first `count` bytes to be sent, and after that for the interrupts to be `mask`, if it is not 0. -/
def send (m : M) (count mask : UInt64) (h : count.toNat ≤ 32) : M :=
  loop Bytes count 0 mask 0 m (by simpa using h)
    (fun left done mask _ m h0 known =>
      have hl := less h0
      have hp := byte_place (n := done) (by omega)
      let b := m.get (32 + done) (by rw [hp.1]; simp; omega) % 256
      .again (done + 1) mask 0 (write m (96 + 3 * done) 0 b (by rw [hp.2.1]; simp; omega)) (by
        show (left - 1).toNat + (done + 1).toNat ≤ 32
        rw [hl.2, hp.2.2]; omega))
    (fun done mask _ m known =>
      have hd : done.toNat ≤ 32 := by simpa using known
      have hp := byte_place hd
      if mask = 0 then finish m 96 (96 + 3 * done) (by decide)
      else finish (write m (96 + 3 * done) 0x38 mask (by rw [hp.2.1]; simp; omega)) 96 (96 + 3 * done + 3) (by decide))

/-- The end of a call in which there is room for so many characters. The caller wants to be called at `at_` at the latest. -/
def close (m : M) (room at_ : UInt64) (h : (m.get 24 (by decide)).toNat ≤ 32) : M :=
  let count := m.get 24 (by decide)
  let was := m.get 19 (by decide)
  let more := m.get 23 (by decide)
  let end_ := m.get 21 (by decide) + m.get 13 (by decide)
  if hr : count ≤ room then
    if more = 1 then
      send (((((asking m 0).set 19 1 (by decide)).set 69 1 (by decide)).set 70 count (by decide)).set 22 (if at_ ≤ end_ then at_ else end_) (by decide)) count
        (if was = 1 then 0 else 0x70) h
    else send (((((asking m 0).set 19 0 (by decide)).set 69 1 (by decide)).set 70 count (by decide)).set 22 at_ (by decide)) count (if was = 1 then 0x50 else 0) h
  else
    send (((((asking m 0).set 19 1 (by decide)).set 69 1 (by decide)).set 70 room (by decide)).set 22 (if at_ ≤ end_ then at_ else end_) (by decide)) room
      (if was = 1 then 0 else 0x70) (by have := mt UInt64.le_iff_toNat_le.mpr hr; have h : count.toNat ≤ 32 := h; omega)

/-- Sets the port up. -/
def settings (m : M) : M :=
  let whole := m.get 9 (by decide)
  let fraction := m.get 10 (by decide)
  let m := write m 96 0x2c 0 (by decide)
  let m := write m 99 0x48 0 (by decide)
  let m := write m 102 0x24 whole (by decide)
  let m := write m 105 0x28 fraction (by decide)
  let m := write m 108 0x2c 0x70 (by decide)
  let m := write m 111 0x34 0x10 (by decide)
  let m := write m 114 0x38 0x50 (by decide)
  let m := write m 117 0x44 0x7ff (by decide)
  finish (write m 120 0x30 0xf01 (by decide)) 96 123 (by decide)

/-- The caller calls, at this time. -/
def call (m : M) (now : UInt64) : M :=
  let phase := m.get 16 (by decide)
  let until_ := m.get 18 (by decide)
  let drain := m.get 11 (by decide)
  let m := m.set 21 now (by decide)
  if phase = 0 then
    finish (read (write (((asking m 1).set 16 1 (by decide)).set 18 (now + drain) (by decide)) 96 0x38 0 (by decide)) 99 0x18 (by decide)) 96 102 (by decide)
  else if phase = 1 then ask (asking m 1) 0x18
  else if phase = 2 then
    if until_ ≤ now then settings (wake (((asking m 0).set 16 3 (by decide)).set 19 0 (by decide)) now)
    else quiet (wake (asking m 0) until_)
  else finish (read (write ((asking m 2).set 20 64 (by decide)) 96 0x44 0x7d0 (by decide)) 99 0x18 (by decide)) 96 102 (by decide)

/-- Whether bit `n` of a value is set, where `power` is 2 to the `n`. -/
@[inline] def set (value power : UInt64) : Bool := value / power % 2 = 1

/-- Firmware's characters may still be on their way. -/
def drained (m : M) (v : UInt64) : M :=
  let until_ := m.get 18 (by decide)
  let now := m.get 21 (by decide)
  let next := now + m.get 12 (by decide)
  if set v 8 && now < until_ then quiet (wake (asking m 0) (if until_ ≤ next then until_ else next))
  else finish (write (wake (((asking m 0).set 16 2 (by decide)).set 18 next (by decide)) next) 96 0x30 0 (by decide)) 96 99 (by decide)

/-- This is how full the queues are. -/
def looked (m : M) (v : UInt64) (h : (m.get 24 (by decide)).toNat ≤ 32) : M :=
  let left := m.get 20 (by decide)
  if !set v 16 && 0 < left then ask ((asking m 3).set 20 (left - 1) (by decide)) 0
  else
    let at_ := if set v 16 then never else m.get 21 (by decide)
    if m.get 24 (by decide) = 0 then close m 0 at_ h
    else if set v 128 then close m (m.get 8 (by decide)) at_ h
    else ask (asking (wake m at_) 4) 0x3c

/-- A character came. -/
def heard (m : M) (v : UInt64) : M :=
  let m := (m.set 69 2 (by decide)).set 70 (v % 256) (by decide)
  let m := m.set 71 (if set v 1024 then 2 else if set v 512 || set v 256 then 1 else 0) (by decide)
  ask (asking (m.set 72 (if set v 2048 then 1 else 0) (by decide)) 2) 0x18

/-- A register held this. -/
def value (m : M) (v : UInt64) (h : (m.get 24 (by decide)).toNat ≤ 32) : M :=
  let asked := m.get 17 (by decide)
  let depth := m.get 8 (by decide)
  if asked = 1 then drained m v
  else if asked = 2 then looked m v h
  else if asked = 3 then heard m v
  else if asked = 4 then close m (if set v 32 then depth - depth / 8 else 0) (m.get 22 (by decide)) h
  else quiet m

/-- Whether the numbers have room. -/
def fits (m : M) : Bool :=
  m.get 8 (by decide) ≤ 32 && (m.get 9 (by decide) < 65536 && (m.get 10 (by decide) < 64 && (m.get 11 (by decide) < 4611686018427387904 &&
    (m.get 12 (by decide) < 4611686018427387904 && (m.get 13 (by decide) < 4611686018427387904 && m.get 21 (by decide) < 9223372036854775808)))))

/-- One step. -/
@[export odo_drive_pl011_step]
def step (m : M) : M :=
  let kind := m.get 64 (by decide)
  let v := m.get 65 (by decide)
  if h : fits m = true ∧ m.get 24 (by decide) ≤ 32 then
    if kind = 0 then
      if v < 9223372036854775808 then call ((m.set 68 1 (by decide)).set 69 0 (by decide)) v else m.set 68 0 (by decide)
    else if kind = 1 then value ((m.set 68 1 (by decide)).set 69 0 (by decide)) v (UInt64.le_iff_toNat_le.mp h.2)
    else m.set 68 0 (by decide)
  else m.set 68 0 (by decide)

end OdoDrive.Core.Pl011
