-- SPDX-License-Identifier: MIT

/-!
# The memory a core works on, and the shared loop

A core keeps everything in 64-bit words that belong to its caller. In the model that memory is a
function from places to words. In the compiled code it is a bare `uint64_t *` with no header in front of
it, `Mem.get` is one load and `Mem.set` is one store. No device can reach this memory.

These `extern` definitions are trusted: nothing proves that the C text does what the Lean
definition beside it says. Two facts make them right.

* **Bounds.** Load and store take a proof that the place is inside the memory, so an access outside does
  not elaborate.
* **One owner.** A store in place is right only if nothing else still uses the old contents. Lean's
  compiler shares a value by changing its reference count. The audit of the compiled form refuses that,
  and a core that did it would not link.

**Work is counted by the code that runs.** `loop` raises the count of rounds in `Mem`, which exists in the
model only, and it is the only recursion that the audit lets a core have. The method is Cada's and
lean-boot's.
-/

namespace OdoDrive.Core

/-- The memory of a core: `size` words. In the compiled code, their address. -/
structure Mem (size : UInt64) where
  /-- What they hold, in the model only. -/
  words : Nat → UInt64
  /-- How many rounds loops have made, in the model only. -/
  rounds : Nat

namespace Mem

variable {size : UInt64}

/-- Loads word `i`. -/
@[extern c inline "((uint64_t const *)#2)[#3]"]
def get (m : @& Mem size) (i : UInt64) (_h : i.toNat < size.toNat) : UInt64 := m.words i.toNat

/-- Stores `v` at word `i`. -/
@[extern c inline "(((uint64_t *)#2)[#3] = #4, #2)"]
def set (m : Mem size) (i v : UInt64) (_h : i.toNat < size.toNat) : Mem size :=
  { m with words := fun j => if j = i.toNat then v else m.words j }

/-- Counts one round. Nothing happens when it runs. -/
@[extern c inline "#2"]
def tick (m : Mem size) : Mem size := { m with rounds := m.rounds + 1 }

@[simp] theorem get_eq (m : Mem size) (i : UInt64) (h : i.toNat < size.toNat) :
    m.get i h = m.words i.toNat := rfl

end Mem

/-- What a loop knows before a round that leaves `left` others, of its three words. -/
abbrev Known := (left a b d : UInt64) → Prop

/-- What a round of a loop decides. The compiled code never builds one. -/
inductive Round (size : UInt64) (known : Known) (α : Type) (left : UInt64) where
  /-- Go round again, with these words. -/
  | again (a b d : UInt64) (m : Mem size) (h : known left a b d)
  /-- Stop with this result. -/
  | stop (result : α)

/-- The shared loop. It goes round until `round` stops it, and at most `left` times. A round is given what
the loop knows of its words, so that it can reach memory without a check. After the last
one, `done` goes on from the loop's words. -/
@[specialize] def loop {size : UInt64} {α : Type} (known : Known) (left a b d : UInt64)
    (m : Mem size) (h : known left a b d)
    (round : (left a b d : UInt64) → Mem size → left ≠ 0 → known left a b d →
      Round size known α (left - 1))
    (done : (a b d : UInt64) → Mem size → known 0 a b d → α) : α :=
  if h0 : left = 0 then done a b d m (h0 ▸ h)
  else match round left a b d m.tick h0 h with
    | .again a b d m h => loop known (left - 1) a b d m h round done
    | .stop result => result
termination_by left.toNat
decreasing_by
  have : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  have := left.toNat_lt
  simp only [UInt64.toNat_sub, UInt64.toNat_one]
  omega

end OdoDrive.Core
