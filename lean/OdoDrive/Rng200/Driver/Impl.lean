-- SPDX-License-Identifier: MIT
import OdoDrive.Plain.Impl

/-!
# The driver of the random number generator RNG200: the core

The code that runs. The end of `OdoDrive.Rng200.Driver.Spec` says what each word of its memory means, and `Refinement` proves that a step answers what the
specification says. It has no loop.
-/

namespace OdoDrive.Core.Rng200

open Plain

/-- The memory of this core. -/
abbrev M := Mem 88

/-- What the driver asked for. -/
@[inline] def asking (m : M) (n : UInt64) : M := m.set 9 n (by decide)
/-- When the caller has to call again. -/
@[inline] def wake (m : M) (t : UInt64) : M := m.set 22 t (by decide)
/-- There are no actions. -/
@[inline] def quiet (m : M) : M := finish m 56 56 (by decide)
/-- Asks for a register and does nothing else. -/
@[inline] def ask (m : M) (n register : UInt64) : M := finish (read (asking m n) 56 register (by decide)) 56 59 (by decide)

/-- Starts the chip anew. -/
def restart (m : M) (again : UInt64) : M :=
  let speed := m.get 10 (by decide)
  let queue := m.get 11 (by decide)
  let source := m.get 12 (by decide)
  let now := m.get 19 (by decide)
  let m := ((((asking m 0).set 8 1 (by decide)).set 13 0 (by decide)).set 14 32 (by decide)).set 15 0 (by decide)
  let m := wake (((m.set 17 now (by decide)).set 18 again (by decide)).set 24 0 (by decide)) (now + 500)
  let m := write m 56 0x00 speed (by decide)
  let m := write m 59 0x1c 0 (by decide)
  let m := write m 62 0x18 0xffffffff (by decide)
  let m := write m 65 0x08 (source + 1) (by decide)
  let m := write m 68 0x04 (queue + 1) (by decide)
  let m := write m 71 0x04 queue (by decide)
  let m := write m 74 0x08 source (by decide)
  let m := write m 77 0x10 0x40000 (by decide)
  finish (write m 80 0x00 (speed + 1) (by decide)) 56 83 (by decide)

/-- The earlier one of two times. -/
@[inline] def sooner (a b : UInt64) : UInt64 := if a ≤ b then a else b

/-- The chip failed. -/
def fail (m : M) : M :=
  let again := m.get 18 (by decide)
  let now := m.get 19 (by decide)
  let m := m.set 31 2 (by decide)
  if again ≤ now then restart m (now + 1000000)
  else quiet (wake ((((asking m 0).set 8 2 (by decide)).set 15 0 (by decide)).set 24 0 (by decide)) (sooner again (now + 1000000)))

/-- There is nothing to do now. -/
@[inline] def rest (m : M) : M :=
  let next := m.get 19 (by decide) + 500
  quiet (wake (asking m 0) next)

/-- The caller calls, at this time. -/
def call (m : M) (now : UInt64) : M :=
  let phase := m.get 8 (by decide)
  let again := m.get 18 (by decide)
  let m := m.set 19 now (by decide)
  if phase = 0 then ask m 1 0x00
  else if phase = 2 then if again ≤ now then restart m (now + 1000000) else quiet (wake (asking m 0) (sooner again (now + 1000000)))
  else ask m 4 0x18

/-- Whether the chip says that its noise is not random. -/
@[inline] def bad (v : UInt64) : Bool := v / 32 % 2 = 1 || v / 2147483648 % 2 = 1

/-- Nothing came. That is no failure before a second has passed. -/
def missed (m : M) : M := if m.get 17 (by decide) + 1000000 ≤ m.get 19 (by decide) then fail m else rest m

/-- So many words are there. -/
def fetch (m : M) (there : UInt64) : M :=
  let room := m.get 23 (by decide)
  if there = 0 then missed m
  else if room = 0 then rest m
  else
    let n := sooner (sooner there 16) room
    let more := if n < there then 1 else 0
    ask (((m.set 20 (n - 1) (by decide)).set 21 more (by decide)).set 24 0 (by decide)) 7 0x20

theorem word_place {n : UInt64} (h : n < 16) : (32 + n).toNat = 32 + n.toNat := by
  have h : n.toNat < 16 := h
  simp only [UInt64.toNat_add, UInt64.reduceToNat]; omega

/-- Holds this word back, and gives the one before it out or throws it away. -/
def keep (m : M) (v : UInt64) : M :=
  let count := m.get 24 (by decide)
  let skip := m.get 14 (by decide)
  let held := m.get 16 (by decide)
  if m.get 15 (by decide) = 1 then
    if skip = 0 then
      if h : count < 16 then ((m.set (32 + count) held (by rw [word_place h]; have h : count.toNat < 16 := h; simp; omega)).set 24 (count + 1) (by decide)).set 16 v (by decide)
      else m
    else (m.set 14 (skip - 1) (by decide)).set 16 v (by decide)
  else (m.set 15 1 (by decide)).set 16 v (by decide)

/-- A word came. -/
def take (m : M) (v : UInt64) : M :=
  let left := m.get 20 (by decide)
  let now := m.get 19 (by decide)
  if m.get 15 (by decide) = 1 && m.get 16 (by decide) = v then fail m
  else if left = 0 then ask ((keep m v).set 17 now (by decide)) 8 0x18
  else ask ((keep m v).set 20 (left - 1) (by decide)) 7 0x20

/-- The words are good. -/
def give (m : M) : M :=
  let count := m.get 24 (by decide)
  let now := m.get 19 (by decide)
  let next := if m.get 21 (by decide) = 1 then now else now + 500
  quiet (wake ((((asking m 0).set 24 0 (by decide)).set 31 1 (by decide)).set 48 count (by decide)) next)

/-- A register held this. -/
def value (m : M) (v : UInt64) : M :=
  let asked := m.get 9 (by decide)
  if asked = 1 then ask (m.set 10 (v / 8192 % 524288 * 8192) (by decide)) 2 0x04
  else if asked = 2 then ask (m.set 11 (v / 2 % 2147483648 * 2) (by decide)) 3 0x08
  else if asked = 3 then restart (m.set 12 (v / 2 % 2147483648 * 2) (by decide)) 0
  else if asked = 4 then if bad v then fail m else if m.get 13 (by decide) = 1 then ask m 6 0x24 else ask m 5 0x0c
  else if asked = 5 then if 16 < v then ask (m.set 13 1 (by decide)) 6 0x24 else missed m
  else if asked = 6 then fetch m (v % 256)
  else if asked = 7 then take m v
  else if asked = 8 then if bad v then fail m else give m
  else quiet m

/-- Whether the numbers have room. -/
def fits (m : M) : Bool :=
  m.get 10 (by decide) < 4294967295 && (m.get 11 (by decide) < 4294967295 && (m.get 12 (by decide) < 4294967295 &&
    (m.get 19 (by decide) < 9223372036854775808 && (m.get 17 (by decide) < 9223372036854775808 && (m.get 24 (by decide) ≤ 16 &&
      (m.get 9 (by decide) ≠ 7 || (m.get 20 (by decide) < 16 && m.get 24 (by decide) + m.get 20 (by decide) < 16)))))))

/-- One step. -/
@[export odo_drive_rng200_step]
def step (m : M) : M :=
  let kind := m.get 28 (by decide)
  let v := m.get 29 (by decide)
  if fits m then
    if kind = 0 then
      if v < 9223372036854775808 then call ((m.set 30 1 (by decide)).set 31 0 (by decide)) v else m.set 30 0 (by decide)
    else if kind = 1 then value ((m.set 30 1 (by decide)).set 31 0 (by decide)) v
    else m.set 30 0 (by decide)
  else m.set 30 0 (by decide)

end OdoDrive.Core.Rng200
