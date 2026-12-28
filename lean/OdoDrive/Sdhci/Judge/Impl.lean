-- SPDX-License-Identifier: MIT
import OdoDrive.Sdhci.Driver.Impl

/-!
# The judge: the core

The code that runs. `judge` decides whether a controller can be served, and leaves the driver's memory as it is
at the start. `OdoDrive.Sdhci.Driver.Spec` says what each word means, and `OdoDrive.Sdhci.Judge.Refinement`
proves that the judge answers what the specification says.
-/

namespace OdoDrive.Core.Sdhci

/-! ## The judge -/

/-- Whether a range ends where addresses do, or before. `top` is the last address. -/
@[inline] def reached (start length top : UInt64) : Bool :=
  if length = 0 then start = 0 || start - 1 ≤ top else length - 1 ≤ top && start ≤ top - (length - 1)

/-- Whether two ranges share no byte. -/
@[inline] def apart (a x b y : UInt64) : Bool :=
  if x = 0 then true else if y = 0 then true
  else if a ≤ b then x ≤ b - a else y ≤ a - b

/-- Whether a range is made of whole lines, if there are lines. -/
@[inline] def whole (start length line : UInt64) : Bool :=
  if line = 0 then true else 4 ≤ line && start % line = 0 && length % line = 0

/-- What the loop over the ranges and those before each knows. -/
abbrev Judging (n : UInt64) : Known := fun _ i j _ => j.toNat ≤ i.toNat ∧ i.toNat < n.toNat ∧ n.toNat ≤ 16

/-- Looks at the first `n` ranges, of which one is for the table and the others for buffers: word 44 gets 1
if the memory is sound. -/
@[inline] def sound (m : M) (n top : UInt64) (h : 0 < n.toNat ∧ n.toNat ≤ 16) : M :=
  loop (Judging n) (n * n) 0 0 0 (m.set 44 0 (by decide)) ⟨by decide, h.1, h.2⟩
    (fun _ i j _ m _ known =>
      have p := place_two (base := 64) (i := i) (by decide) (by omega)
      have q := place_two (base := 64) (i := j) (by decide) (by omega)
      let start := m.get (64 + (i + i)) (by simp; simp at p; omega)
      let length := m.get (64 + (i + i) + 1) (by simp; simp at p; omega)
      have hi : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
      have hj : (j + 1).toNat = j.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
      if hij : j < i then
        if apart start length (m.get (64 + (j + j)) (by simp; simp at q; omega))
            (m.get (64 + (j + j) + 1) (by simp; simp at q; omega)) then
          .again i (j + 1) 0 m ⟨by rw [hj]; exact hij, known.2.1, known.2.2⟩
        else .stop m
      else if reached start length top &&
          whole start length (if i = 0 then m.get 9 (by decide) else m.get 10 (by decide)) then
        if hn : i + 1 < n then .again (i + 1) 0 0 m ⟨by simp, hn, known.2.2⟩ else .stop (m.set 44 1 (by decide))
      else .stop m)
    (fun _ _ _ m _ => m)

/-- The driver as it is at the start. -/
def fresh (m : M) : M :=
  let m := (((m.set 18 0 (by decide)).set 19 0 (by decide)).set 20 0 (by decide)).set 21 0 (by decide)
  let m := (((m.set 22 10000 (by decide)).set 23 0 (by decide)).set 24 0 (by decide)).set 25 0 (by decide)
  let m := (((m.set 26 0 (by decide)).set 27 0 (by decide)).set 28 0 (by decide)).set 29 0 (by decide)
  let m := (((m.set 30 0 (by decide)).set 31 0 (by decide)).set 32 0 (by decide)).set 33 0 (by decide)
  let m := ((m.set 34 0 (by decide)).set 35 0 (by decide)).set 36 0 (by decide)
  ((m.set 37 0 (by decide)).set 38 0 (by decide)).set 39 0 (by decide)

/-- The controller can be served, in this way. -/
def accept (m : M) (wide entries clock fast low top : UInt64) : M :=
  ((((fresh m).set 12 wide (by decide)).set 13 entries (by decide)).set 15 clock (by decide)).set 16 fast (by decide)
    |>.set 47 low (by decide) |>.set 55 top (by decide) |>.set 51 0 (by decide)

/-- Judges a controller and its memory, and leaves the driver as it is at the start. Word 51 has the number of
the refusal, or 0. -/
@[export odo_drive_sd_judge]
def judge (m : M) : M :=
  let says := m.get 48 (by decide)
  let version := m.get 49 (by decide)
  let wish := m.get 50 (by decide)
  let clock := if wish = 0 then says / 256 % 256 else wish
  let reach := m.get 11 (by decide)
  let ranges := m.get 8 (by decide)
  let modes := m.get 52 (by decide)
  let low := if m.get 53 (by decide) = 1 ∧ (set modes 1 ∨ set modes 2) then 1 else 0
  let top := if set modes 2 then 1 else 0
  if h : 15 < ranges ∨ 8 < m.get 17 (by decide) then m.set 51 1 (by decide)
  else if version / 65536 % 256 < 2 then m.set 51 2 (by decide)
  else if ¬ set says 0x80000 then m.set 51 3 (by decide)
  else if ¬ set says 0x1000000 then m.set 51 4 (by decide)
  else if ¬ (1 ≤ clock ∧ clock ≤ 800) then m.set 51 5 (by decide)
  else if m.get 54 (by decide) < reach ∨ 32 < reach ∧ ¬ set says 0x10000000 then m.set 51 6 (by decide)
  else if ¬ (32 ≤ reach ∧ reach ≤ 64) then m.set 51 7 (by decide)
  else
    have hr : ranges.toNat ≤ 15 := by
      have := mt Or.inl h; rw [UInt64.lt_iff_toNat_lt] at this; simp at this; omega
    have hn : (ranges + 1).toNat = ranges.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
    let m := sound m (ranges + 1) (never >>> (64 - reach)) (by omega)
    if m.get 44 (by decide) = 1 then
      let entries := m.get 65 (by decide) / (if 32 < reach then 12 else 8)
      let entries := if entries < 128 then entries else 128
      if entries = 0 ∨ m.get 64 (by decide) % (if 32 < reach then 8 else 4) ≠ 0 then m.set 51 8 (by decide)
      else accept m (if 32 < reach then 1 else 0) entries clock (if set says 0x200000 then 1 else 0) low top
    else m.set 51 7 (by decide)

end OdoDrive.Core.Sdhci
