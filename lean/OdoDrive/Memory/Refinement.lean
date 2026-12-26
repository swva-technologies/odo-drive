-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl

/-!
# What a load, a store and the shared loop do

The facts that the proofs of the cores use. No code needs them, so they are not beside the code in
`OdoDrive.Memory.Impl`.
-/

namespace OdoDrive.Core

namespace Mem

variable {size : UInt64}

@[simp] theorem words_set (m : Mem size) (i v : UInt64) (h : i.toNat < size.toNat) (j : Nat) :
    (m.set i v h).words j = if j = i.toNat then v else m.words j := rfl

@[simp] theorem rounds_set (m : Mem size) (i v : UInt64) (h : i.toNat < size.toNat) :
    (m.set i v h).rounds = m.rounds := rfl

end Mem

/-- What holds before the first round and is kept by each holds of the result. A driver's core uses this to
prove what its loops do, and with `m.rounds` in `inv`, how often they go round. -/
theorem loop_rule {size : UInt64} {α : Type} {known : Known}
    (inv : UInt64 → UInt64 → UInt64 → UInt64 → Mem size → Prop) (result : α → Prop)
    {round : (left a b d : UInt64) → Mem size → left ≠ 0 → known left a b d →
      Round size known α (left - 1)}
    {done : (a b d : UInt64) → Mem size → known 0 a b d → α}
    (again : ∀ left a b d m h0 h, inv left a b d m →
      match round left a b d m.tick h0 h with
      | .again a b d m _ => inv (left - 1) a b d m
      | .stop r => result r)
    (last : ∀ a b d m h, inv 0 a b d m → result (done a b d m h))
    (left a b d : UInt64) (m : Mem size) (h : known left a b d) (start : inv left a b d m) :
    result (loop known left a b d m h round done) := by
  generalize hn : left.toNat = n
  induction n generalizing left a b d m with
  | zero =>
    obtain rfl : left = 0 := UInt64.toNat_inj.mp hn
    rw [loop]
    exact last a b d m h start
  | succ n ih =>
    have h0 : left ≠ 0 := fun e => by rw [e] at hn; cases hn
    rw [loop, dite_eq_right h0]
    have r := again left a b d m h0 h start
    revert r
    cases round left a b d m.tick h0 h with
    | again a b d m h =>
      intro r
      refine ih (left - 1) a b d m h r ?_
      have := left.toNat_lt
      simp only [UInt64.toNat_sub, UInt64.toNat_one]
      omega
    | stop => exact id

end OdoDrive.Core
