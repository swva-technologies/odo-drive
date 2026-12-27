-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# Reports of keyboards and mice

What a report means, as acts of a user: a key goes down only when the report before did not have it, and up
only when this one does not. Everything here is total, so a report may hold anything.

The end of this file says how the cores write the same things as words.
-/

namespace OdoDrive.Usb

/-- The acts between what was held and what is held now. What goes up comes first. -/
def changes (held now : List UInt8) : List Act :=
  (held.filter fun k => !now.contains k).map .up ++ (now.filter fun k => !held.contains k).map .down

/-- The acts that a keyboard's report calls for. -/
def keyboard (held report : List UInt8) : List Act :=
  match keys report with
  | some now => changes held now
  | none => []

/-- The acts that a mouse's report calls for. The move comes last. -/
def mouse (held report : List UInt8) : List Act :=
  (match buttons report with
    | some now => changes held now
    | none => []) ++ (motion report).toList.map fun (x, y) => .move x y

/-- The device is gone, so everything goes up. -/
def unplugged (held : List UInt8) : List Act := held.map .up

/-! ## As words -/

/-- A byte of a word, the lowest first. -/
def byteOf (w : UInt64) (i : Nat) : UInt8 := (w.toNat / 2 ^ (8 * i) % 256).toUInt8

/-- The first bytes of a word. -/
def bytesOf (w : UInt64) (count : Nat) : List UInt8 := (List.range count).map (byteOf w)

/-- The keys that a word holds. It has a bit for each of the keys 224 to 231 in the lowest byte, and other keys
in the six highest bytes, where 0 is no key. -/
def keysOf (w : UInt64) : List UInt8 :=
  ((List.range 8).filter fun i => bit w.toNat i).map (fun i => 224 + i.toUInt8) ++
    ((List.range 6).map fun i => byteOf w (i + 2)).filter (· ≠ 0)

/-- The buttons that a word holds: its three lowest bits. -/
def buttonsOf (w : UInt64) : List UInt8 :=
  ((List.range 3).filter fun i => bit w.toNat i).map fun i => 1 + i.toUInt8

/-- An act as a word. -/
def Act.word : Act → UInt64
  | .up k => 256 + k.toUInt64
  | .down k => 512 + k.toUInt64
  | .move x y => 65536 + (Int8.ofInt x).toUInt8.toUInt64 + 256 * (Int8.ofInt y).toUInt8.toUInt64

/-- The key at one of the six places of a keyboard's report, or 0 if it is none, or if it was at a place before. -/
def kept (r : UInt64) (i : Nat) : UInt8 :=
  let k := byteOf r (i + 2)
  if (4 ≤ k ∧ (k < 224 ∨ 231 < k)) ∧ ∀ j < i, byteOf r (j + 2) ≠ k then k else 0

/-- One of the numbers 1 to 3 is among the keys, so the keyboard says that it cannot tell. -/
def Unsure (r : UInt64) : Prop := ∃ i < 6, 1 ≤ byteOf r (i + 2) ∧ byteOf r (i + 2) ≤ 3

instance (r : UInt64) : Decidable (Unsure r) := by unfold Unsure; infer_instance

/-- What a keyboard's report says is held, as a word. -/
def pressed (r : UInt64) : UInt64 :=
  (r.toNat % 256 + (((((kept r 0).toNat * 2 ^ 16 + (kept r 1).toNat * 2 ^ 24) + (kept r 2).toNat * 2 ^ 32) +
    (kept r 3).toNat * 2 ^ 40) + (kept r 4).toNat * 2 ^ 48) + (kept r 5).toNat * 2 ^ 56).toUInt64

/-- The low bits of `a` that `b` does not have, up to a number of them. -/
def lowBits (a b n : Nat) : List Nat := (List.range n).filter fun i => bit a i && !bit b i

/-- The keys in `a` that are not in `b`. -/
def others (a b : UInt64) (n : Nat) : List UInt8 :=
  ((List.range n).map fun i => (a.toNat / 256 ^ i % 256).toUInt8).filter
    fun k => k ≠ 0 && !((List.range 6).map fun i => (b.toNat / 256 ^ i % 256).toUInt8).contains k

/-- The acts between two words that say what a keyboard holds. -/
def keyChanges (held now : UInt64) : List Act :=
  (lowBits (held % 256).toNat (now % 256).toNat 8).map (fun i => .up (224 + i.toUInt8)) ++
    ((others (held / 65536) (now / 65536) 6).map .up ++
      ((lowBits (now % 256).toNat (held % 256).toNat 8).map (fun i => .down (224 + i.toUInt8)) ++
        (others (now / 65536) (held / 65536) 6).map .down))

/-- The acts between two words that say what a mouse holds. -/
def buttonChanges (held now : UInt64) : List Act :=
  (lowBits held.toNat now.toNat 3).map (fun i => .up (1 + i.toUInt8)) ++
    (lowBits now.toNat held.toNat 3).map (fun i => .down (1 + i.toUInt8))

/-- The move that a mouse's report tells, if it moved. -/
def moveWord (r : UInt64) : List Act :=
  if r / 256 % 65536 = 0 then [] else [.move (byteOf r 1).toInt8.toInt (byteOf r 2).toInt8.toInt]

end OdoDrive.Usb
