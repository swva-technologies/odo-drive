-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl
import OdoDrive.Words.Impl

/-!
# The windows for one device: the core

It lists what has to be written to the bridge. `OdoDrive.Bridge.planned` says what it has to answer.
-/

namespace OdoDrive.Core.Bridge

/-- The core's memory. -/
abbrev M := Mem 176

/-- Lists a write to a register, at the place `p`. -/
@[inline] def put (m : M) (p register value : UInt64) (h : p.toNat + 3 ≤ 176) : M :=
  have h1 : (p + 1).toNat = p.toNat + 1 := toNat_add_of_le (z := 176) (by simp; omega)
  have h2 : (p + 2).toNat = p.toNat + 2 := toNat_add_of_le (z := 176) (by simp; omega)
  ((m.set p (1 + 4294967296 * register) (by simp; omega)).set (p + 1) value (by rw [h1]; simp; omega)).set (p + 2) 0
    (by rw [h2]; simp; omega)

/-- Shuts all windows. -/
def shut (m : M) : M :=
  let m := put m 8 0x402c 0 (by decide)
  let m := put m 11 0x4034 0 (by decide)
  let m := put m 14 0x403c 0 (by decide)
  let m := put m 17 0x40d4 0 (by decide)
  let m := put m 20 0x40dc 0 (by decide)
  let m := put m 23 0x40e4 0 (by decide)
  let m := put m 26 0x40ec 0 (by decide)
  let m := put m 29 0x40f4 0 (by decide)
  let m := put m 32 0x40fc 0 (by decide)
  put m 35 0x4104 0 (by decide)

/-- Opens window `n` for the block of `2 ^ shift` bytes from `start` on. -/
def opening (m : M) (n start shift : UInt64) (h : n.toNat < 10) : M :=
  let main := start - m.get 172 (by decide)
  let p := 38 + 12 * n
  let target := if n < 3 then 0x402c + 8 * n else 0x40bc + 8 * n
  let place := if n < 3 then 0x40ac + 8 * n else 0x40f4 + 8 * n
  let code := if shift ≤ 15 then shift + 16 else shift - 15
  have e : p.toNat = 38 + 12 * n.toNat := by simp only [p, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have k : ∀ x : UInt64, x.toNat ≤ 9 → (p + x).toNat = 38 + 12 * n.toNat + x.toNat := fun x hx => by rw [UInt64.toNat_add]; omega
  let m := put m p (target + 4) (start / 4294967296) (by omega)
  let m := put m (p + 3) (place + 4) (main / 4294967296) (by rw [k 3 (by decide)]; simp; omega)
  let m := put m (p + 6) place (main % 4294967296 + 1) (by rw [k 6 (by decide)]; simp; omega)
  put m (p + 9) target (start % 4294967296 + code) (by rw [k 9 (by decide)]; simp; omega)

/-- What the looks at a range know: nothing. -/
abbrev Any : Known := fun _ _ _ _ => True

/-- Says that the windows do not suffice. -/
@[inline] def no (m : M) : M := m.set 174 0 (by decide)

/-- Cuts the range from `a` up to `b` into blocks, opens a window for each, from window `n` on, and leaves how many are open. -/
def range (m : M) (a b n : UInt64) : M :=
  loop Any 50 a b n m trivial
    (fun left a b n m _ _ =>
      let shift := 12 + (50 - left) / 2
      let size : UInt64 := 1 <<< shift
      if a < b then
        if left % 2 = 0 then
          if a / size % 2 = 1 then
            if h : n < 10 then .again (a + size) b (n + 1) (opening m n a shift (UInt64.lt_iff_toNat_lt.mp h)) trivial else .stop (no m)
          else .again a b n m trivial
        else
          if b / size % 2 = 1 then
            if h : n < 10 then .again a (b - size) (n + 1) (opening m n (b - size) shift (UInt64.lt_iff_toNat_lt.mp h)) trivial else .stop (no m)
          else .again a b n m trivial
      else .again a b n m trivial)
    (fun a b n m _ => if b ≤ a then m.set 173 n (by decide) else no m)

/-- Whether windows can have this range. No sum is made that can go over. -/
@[inline] def sane (above start length : UInt64) : Bool :=
  start % 4096 = 0 && (length % 4096 = 0 && (length ≤ 18446744073709551615 - start && above ≤ start))

/-- Ends the list, whose last action is to read a register. Says whether the device has its memory. -/
@[inline] def finish (m : M) (n answer : UInt64) (h : n.toNat ≤ 10) : M :=
  let p := 38 + 12 * n
  have e : p.toNat = 38 + 12 * n.toNat := by simp only [p, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega
  have h1 : (p + 1).toNat = p.toNat + 1 := toNat_add_of_le (z := 176) (by simp; omega)
  have h2 : (p + 2).toNat = p.toNat + 2 := toNat_add_of_le (z := 176) (by simp; omega)
  let m := ((m.set p (2 + 4294967296 * 0x402c) (by simp; omega)).set (p + 1) 0 (by rw [h1]; simp; omega)).set (p + 2) 0 (by rw [h2]; simp; omega)
  ((m.set 0 8 (by decide)).set 1 (p + 3) (by decide)).set 174 answer (by decide)

/-- Ends the list after both ranges. -/
def ending (m : M) : M :=
  if m.get 174 (by decide) = 1 then
    let n := m.get 173 (by decide)
    if h : n ≤ 10 then finish m n 1 (UInt64.le_iff_toNat_le.mp h) else finish m 0 0 (by decide)
  else finish m 0 0 (by decide)

/-- Lists what has to be written to the bridge. -/
@[export odo_drive_bridge_plan]
def plan (m : M) : M :=
  let above := m.get 172 (by decide)
  let start := m.get 168 (by decide)
  let length := m.get 169 (by decide)
  let data := m.get 170 (by decide)
  let size := m.get 171 (by decide)
  let m := (shut m).set 174 1 (by decide)
  if above % 68719476736 = 0 && (sane above start length && sane above data size) then
    let m := range m start (start + length) 0
    if m.get 174 (by decide) = 1 then ending (range m data (data + size) (m.get 173 (by decide)))
    else finish m 0 0 (by decide)
  else finish m 0 0 (by decide)

end OdoDrive.Core.Bridge
