-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Impl

/-!
# The xHCI judge: the core

It looks at what the caller and the controller say and leaves the driver as it is at the start. `OdoDrive.Xhci.judged`
says what it has to answer.
-/

namespace OdoDrive.Core.Xhci

/-- What the loop over the ports knows: the next one is among the 32 words of the table. -/
abbrev Among : Known := fun left i _ _ => left.toNat + i.toNat ≤ 32

/-- Whether the ports rise and the controller has them all. Word 56 gets 1 if so, and 0 if not. -/
@[inline] def rising (m : M) (count top : UInt64) (h : count.toNat ≤ 32) : M :=
  loop Among count 0 0 0 m (by simpa using h)
    (fun left i last _ m h0 known =>
      have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have e : (96 + i).toNat = 96 + i.toNat := toNat_add_of_le (z := 880) (by simp; omega)
      let p := m.get (96 + i) (by rw [e]; simp; omega) % 256
      if last < p ∧ p ≤ top then
        .again (i + 1) p 0 m (by
          have e1 : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 880) (by simp; omega)
          have e2 : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
          show (left - 1).toNat + (i + 1).toNat ≤ 32
          rw [e1, e2]; omega)
      else .stop (m.set 56 0 (by decide)))
    (fun _ _ _ m _ => m.set 56 1 (by decide))

/-- Every lane is as it is at the start. -/
@[inline] def clean (m : M) : M :=
  loop (fun _ _ _ _ => True) 132 0 0 0 m trivial
    (fun left _ _ _ m _ _ => .again 0 0 0 (fresh m (left - 1)) trivial)
    (fun _ _ _ m _ => m)

/-- Whether a number is one of the 16 powers of two that name a size of pages. -/
@[inline] def one (v : UInt64) : Bool :=
  v = 1 || (v = 2 || (v = 4 || (v = 8 || (v = 16 || (v = 32 || (v = 64 || (v = 128 || (v = 256 || (v = 512 ||
    (v = 1024 || (v = 2048 || (v = 4096 || (v = 8192 || (v = 16384 || v = 32768))))))))))))))

/-- Whether a range is made of whole lines that divide 256 bytes, if there are lines. -/
@[inline] def lined (line start length : UInt64) : Bool :=
  if line = 0 then true else 4 ≤ line && (256 % line = 0 && (start % line = 0 && length % line = 0))

/-- Whether a range ends at a place or before. No sum is made that can go over. -/
@[inline] def under (start length top : UInt64) : Bool := length ≤ top && start ≤ top - length

/-- Whether the driver can use this memory. -/
def sound (m : M) : Bool :=
  let bits := m.get 12 (by decide)
  let start := m.get 8 (by decide)
  let length := m.get 9 (by decide)
  let data := m.get 21 (by decide)
  let size := m.get 22 (by decide)
  if 32 ≤ bits ∧ bits ≤ 64 then
    let top := if bits = 64 then 18446744073709289472 else (1 : UInt64) <<< bits
    under start length top && (under data size top && ((start + length ≤ data || data + size ≤ start) &&
      (lined (m.get 10 (by decide)) start length && lined (m.get 11 (by decide)) data size)))
  else false

/-- Writes what the judge found and the driver's words at the start, but for the lanes. -/
def prepared (m : M) (slots page pads size : UInt64) : M :=
  let begin := m.get 8 (by decide) + page * pads
  let wide := if 32 < m.get 12 (by decide) then 1 else 0
  let m := (((((m.set 13 wide (by decide)).set 14 slots (by decide)).set 17 size (by decide)).set 18 page (by decide)).set 19 pads
    (by decide)).set 23 begin (by decide)
  let m := ((((m.set 24 6 (by decide)).set 25 0 (by decide)).set 26 0 (by decide)).set 27 0 (by decide)).set 28 0 (by decide)
  let m := ((((m.set 29 0 (by decide)).set 30 0 (by decide)).set 31 0 (by decide)).set 32 0 (by decide)).set 33 0 (by decide)
  let m := shapeless m
  let m := ((((m.set 44 1 (by decide)).set 45 0 (by decide)).set 46 1 (by decide)).set 47 0 (by decide)).set 48 0 (by decide)
  (((m.set 49 0 (by decide)).set 50 0 (by decide)).set 51 0 (by decide)).set 52 0 (by decide)

/-- The controller can be served. The driver is as it is at the start. -/
def accept (m : M) (slots page pads size : UInt64) : M := (clean (prepared m slots page pads size)).set 57 0 (by decide)

/-- Why not. -/
@[inline] def because (m : M) (n : UInt64) : M := m.set 57 n (by decide)

/-- Judges a controller and its memory. -/
@[export odo_drive_xhci_judge]
def judge (m : M) : M :=
  let says := m.get 72 (by decide)
  let more := m.get 73 (by decide)
  let can := m.get 74 (by decide)
  let unit := m.get 75 (by decide)
  let count := m.get 15 (by decide)
  let per := m.get 16 (by decide)
  if h : count = 0 ∨ 32 < count then because m 1
  else
    let m := rising m count (says / 16777216 % 256) (by
      have := mt Or.inr h; rw [UInt64.lt_iff_toNat_lt] at this; simpa using this)
    let slots := count * per
    let pads := 32 * (more / 2097152 % 32) + more / 134217728 % 32
    if m.get 56 (by decide) = 0 then because m 1
    else if per = 0 ∨ 32 < per ∨ 32 < slots ∨ says % 256 < slots then because m 2
    else if one unit = false then because m 3
    else if 32 < m.get 12 (by decide) ∧ set can 1 = false then because m 4
    else if 128 < pads then because m 5
    else if sound m = false then because m 6
    else
      let page := 4096 * unit
      if m.get 9 (by decide) < page * pads + (slots + 1) * 6144 ∨ m.get 8 (by decide) % page ≠ 0 ∨
          m.get 22 (by decide) < (slots + 1) * 1024 ∨ m.get 21 (by decide) % 1024 ≠ 0 then because m 7
      else accept m slots page pads (if set can 4 then 64 else 32)

end OdoDrive.Core.Xhci
