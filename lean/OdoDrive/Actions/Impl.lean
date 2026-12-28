-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl

/-!
# Lists of actions: the core

The code that writes a list of actions into a core's memory, and the code that reads it back for the Rust
part. `OdoDrive.Actions.Spec` says what the words mean. `OdoDrive.Actions.Refinement` proves that
what was written is what is read.

The writers are for the cores of the drivers, which build them in. Each takes a proof that there is room,
so none can fail. The reader is a call of its own. It takes any memory at all, so its Rust face has nothing
to promise.
-/

namespace OdoDrive.Core.Actions

variable {size : UInt64}

/-! ## Writing -/

/-- There is room for `n` more words after the list. -/
abbrev Room (m : Mem size) (n : Nat) : Prop :=
  8 ≤ size.toNat ∧ (m.words 1).toNat + n ≤ size.toNat

theorem lt_size {i : UInt64} (h : 8 ≤ size.toNat) (hi : i.toNat < 8) : i.toNat < size.toNat :=
  Nat.lt_of_lt_of_le hi h

theorem toNat_after {e k : UInt64} {n : Nat} (h : e.toNat + n ≤ size.toNat) (hk : k.toNat ≤ n) :
    (e + k).toNat = e.toNat + k.toNat := by
  have := size.toNat_lt
  rw [UInt64.toNat_add]; omega

/-- Begins an empty list. -/
@[inline] def start (m : Mem size) (h : 8 ≤ size.toNat) : Mem size :=
  (m.set 0 8 (lt_size h (by decide))).set 1 8 (lt_size h (by decide))

/-- Adds an action of three words, which `more` words that are already there belong to. -/
@[inline] def push (m : Mem size) (w a b more : UInt64) (h : Room m (3 + more.toNat)) : Mem size :=
  let e := m.get 1 (lt_size h.1 (by decide))
  have h1 : (e + 1).toNat = _ := toNat_after h.2 (by simp; omega)
  have h2 : (e + 2).toNat = _ := toNat_after h.2 (by simp; omega)
  let m := m.set e w (by have := h.2; simp only [e, Mem.get_eq, UInt64.reduceToNat]; omega)
  let m := m.set (e + 1) a (by
    have := h.2; rw [h1]; simp only [e, Mem.get_eq, UInt64.reduceToNat]; omega)
  let m := m.set (e + 2) b (by
    have := h.2; rw [h2]; simp only [e, Mem.get_eq, UInt64.reduceToNat]; omega)
  m.set 1 (e + 3 + more) (lt_size h.1 (by decide))

/-- Asks for a value to be written to a register of the controller. -/
@[inline] def write (m : Mem size) (register value : UInt64) (h : Room m 3) : Mem size :=
  push m ((1 : UInt64) + (register <<< 32)) value 0 0 h

/-- Asks for a register of the controller to be read. -/
@[inline] def read (m : Mem size) (register : UInt64) (h : Room m 3) : Mem size :=
  push m ((2 : UInt64) + (register <<< 32)) 0 0 0 h

/-- Puts word `k` of the descriptor that the next `store` is about in its place. -/
@[inline] def word (m : Mem size) (k value : UInt64) (h : Room m (4 + k.toNat)) : Mem size :=
  let e := m.get 1 (lt_size h.1 (by decide))
  m.set (e + 3 + k) value (by
    have := h.2
    have h1 : (e + 3).toNat = _ := toNat_after h.2 (by simp; omega)
    simp only [e, Mem.get_eq, UInt64.reduceToNat] at h1 ⊢
    have := size.toNat_lt
    rw [UInt64.toNat_add, h1]; omega)

/-- Asks for a descriptor of `count` words to be stored, whose words `word` has put in their places. -/
@[inline] def store (m : Mem size) (address count last : UInt64) (h : Room m (3 + count.toNat)) :
    Mem size :=
  push m ((3 : UInt64) + (last <<< 8) + (count <<< 32)) address 0 count h

/-- Asks for a descriptor to be loaded. -/
@[inline] def load (m : Mem size) (address count first : UInt64) (h : Room m 3) : Mem size :=
  push m ((4 : UInt64) + (first <<< 8) + (count <<< 32)) address 0 0 h

/-- Asks for a value to be written to a register of the board. -/
@[inline] def board (m : Mem size) (register value : UInt64) (h : Room m 3) : Mem size :=
  push m ((5 : UInt64) + (register <<< 32)) value 0 0 h

/-- Asks for a buffer to be made visible to the device. -/
@[inline] def clean (m : Mem size) (address length : UInt64) (h : Room m 3) : Mem size :=
  push m 6 address length 0 h

/-- Asks for a buffer to be made visible to the processor. -/
@[inline] def refresh (m : Mem size) (address length : UInt64) (h : Room m 3) : Mem size :=
  push m 7 address length 0 h

/-- Asks for a value to be written to a register of the controller, and for a pause after it. -/
@[inline] def paced (m : Mem size) (register value pause : UInt64) (h : Room m 3) : Mem size :=
  push m ((8 : UInt64) + (register <<< 32)) value pause 0 h

/-! ## Reading -/

/-- Leaves an action in parts in words 2 to 7, and goes on to the place `past`. -/
@[inline] def leave (m : Mem size) (h : 8 ≤ size.toNat)
    (kind small big a b own past : UInt64) : Mem size :=
  let m := m.set 2 kind (lt_size h (by decide))
  let m := m.set 3 small (lt_size h (by decide))
  let m := m.set 4 big (lt_size h (by decide))
  let m := m.set 5 a (lt_size h (by decide))
  let m := m.set 6 b (lt_size h (by decide))
  let m := m.set 7 own (lt_size h (by decide))
  m.set 0 past (lt_size h (by decide))

/-- Reads the next action. Word 2 gets its kind, 0 at the end of the list, and 255 if there is no list.
Memory of fewer than 8 words is left as it is. -/
@[export odo_drive_actions_next]
def next (size : UInt64) (m : Mem size) : Mem size :=
  if h : 8 ≤ size then
    have h : 8 ≤ size.toNat := UInt64.le_iff_toNat_le.mp h
    let i := m.get 0 (lt_size h (by decide))
    let e := m.get 1 (lt_size h (by decide))
    if i = e then m.set 2 0 (lt_size h (by decide))
    else if hi : 8 ≤ i ∧ i ≤ e ∧ e ≤ size ∧ 3 ≤ e - i then
      have hs : i.toNat + 3 ≤ size.toNat := by
        obtain ⟨-, h1, h2, h3⟩ := hi
        have h3 : 3 ≤ (e - i).toNat := h3
        rw [UInt64.toNat_sub_of_le _ _ h1] at h3
        have h2 : e.toNat ≤ size.toNat := h2
        omega
      have h1 : (i + 1).toNat = i.toNat + 1 := toNat_after hs (by decide)
      have h2 : (i + 2).toNat = i.toNat + 2 := toNat_after hs (by decide)
      let w := m.get i (by omega)
      let a := m.get (i + 1) (by omega)
      let b := m.get (i + 2) (by omega)
      let kind := w &&& 0xff
      let small := (w >>> 8) &&& 0xffffff
      let big := w >>> 32
      if kind = 3 then
        if big ≤ e - i - 3 then leave m h kind small big a b (i + 3) (i + 3 + big)
        else m.set 2 255 (lt_size h (by decide))
      else if kind - 1 < 8 then leave m h kind small big a b (i + 3) (i + 3)
      else m.set 2 255 (lt_size h (by decide))
    else m.set 2 255 (lt_size h (by decide))
  else m

end OdoDrive.Core.Actions
