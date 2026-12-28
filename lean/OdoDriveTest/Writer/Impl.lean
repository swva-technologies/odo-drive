-- SPDX-License-Identifier: MIT
import OdoDrive.Actions.Impl
import OdoDrive.Words.Impl

/-!
# A core for the test program

It writes the list that a script asks for, with the writers that the drivers' cores build in. So the test
program can hold them, compiled, against the specification, before there is a driver. Nothing else
links it, and nothing is proved of it: of the writers it uses, `OdoDrive.Actions.Refinement` has the
proof.

The script lies in the same memory. Each step has four words: what to do, and up to three numbers. The
first eight are the kinds of action, with their fields in the order of `Action`, but for a store,
which has the number of its words in place of them. 9 puts word `k` of the next store in its place.
-/

namespace OdoDrive.Test

open OdoDrive.Core
open OdoDrive.Core.Actions (Room)

variable {size : UInt64}

/-- Goes on if the list has room for `n` more words. -/
@[inline] def withRoom (m : Mem size) (n : UInt64) (next : Room m n.toNat → Mem size) : Mem size :=
  if h8 : 8 ≤ size then
    if h : n ≤ size ∧ m.get 1 (Nat.lt_of_lt_of_le (by decide) (UInt64.le_iff_toNat_le.mp h8)) ≤ size - n then
      next (by
        have h2 := UInt64.le_iff_toNat_le.mp h.2
        have h1 := UInt64.le_iff_toNat_le.mp h.1
        rw [UInt64.toNat_sub_of_le _ _ h.1] at h2
        simp only [Mem.get_eq, UInt64.reduceToNat] at h2
        exact ⟨UInt64.le_iff_toNat_le.mp h8, by omega⟩)
    else m
  else m

/-- Adds a store of `count` words. -/
@[inline] def withStore (m : Mem size) (a count last : UInt64) : Mem size :=
  if hc : count ≤ 65536 then
    withRoom m (3 + count) fun h => Actions.store m a count last (by
      have : (3 + count).toNat = 3 + count.toNat := by
        have : count.toNat ≤ 65536 := hc
        rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rwa [this] at h)
  else m

/-- Puts a word of a store in its place. -/
@[inline] def withWord (m : Mem size) (k v : UInt64) : Mem size :=
  if hk : k ≤ 65536 then
    withRoom m (4 + k) fun h => Actions.word m k v (by
      have : (4 + k).toNat = 4 + k.toNat := by
        have : k.toNat ≤ 65536 := hk
        rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rwa [this] at h)
  else m

/-- One step of a script. -/
@[inline] def step (m : Mem size) (what a b d : UInt64) : Mem size :=
  if what = 1 then withRoom m 3 fun h => Actions.write m a b h
  else if what = 2 then withRoom m 3 fun h => Actions.read m a h
  else if what = 3 then withStore m a b d
  else if what = 4 then withRoom m 3 fun h => Actions.load m a b d h
  else if what = 5 then withRoom m 3 fun h => Actions.board m a b h
  else if what = 6 then withRoom m 3 fun h => Actions.clean m a b h
  else if what = 7 then withRoom m 3 fun h => Actions.refresh m a b h
  else if what = 8 then withRoom m 3 fun h => Actions.paced m a b d h
  else if what = 9 then withWord m a b
  else m

/-- Writes the list that the `count` steps from word `script` on ask for. -/
@[export odo_drive_test_list]
def list (size script count : UInt64) (m : Mem size) : Mem size :=
  if h : 8 ≤ size ∧ count ≤ 65536 ∧ inside script (4 * count) 0 size = true then
    loop (fun left i _ _ => i.toNat + 4 * left.toNat ≤ size.toNat) count script 0 0
      (Actions.start m (UInt64.le_iff_toNat_le.mp h.1))
      (by
        obtain ⟨-, h1, h2⟩ := h
        have h1 : count.toNat ≤ 65536 := h1
        have h2 := ((inside_iff _ _ _ _).mp h2).2
        rw [UInt64.toNat_mul] at h2
        simp only [UInt64.reduceToNat] at h2
        omega)
      (fun left i _ _ m h0 h =>
        have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
        have e (k : UInt64) (hk : k.toNat ≤ 4) : (i + k).toNat = i.toNat + k.toNat :=
          toNat_add_of_le (z := size) (by omega)
        have e1 := e 1 (by decide)
        have e2 := e 2 (by decide)
        have e3 := e 3 (by decide)
        have e4 := e 4 (by decide)
        have hp : (left - 1).toNat = left.toNat - 1 :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp only [UInt64.reduceToNat]; omega))
        let what := m.get i (by omega)
        let a := m.get (i + 1) (by simp only [UInt64.reduceToNat] at e1; omega)
        let b := m.get (i + 2) (by simp only [UInt64.reduceToNat] at e2; omega)
        let d := m.get (i + 3) (by simp only [UInt64.reduceToNat] at e3; omega)
        .again (i + 4) 0 0 (step m what a b d) (by simp only [UInt64.reduceToNat] at e4; omega))
      fun _ _ _ m _ => m
  else m

end OdoDrive.Test
