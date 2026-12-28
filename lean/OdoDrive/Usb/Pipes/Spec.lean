-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Configuration.Spec

/-!
# The two endpoints of a USB disk

A disk says in its configuration that it takes SCSI commands over two endpoints that move data in bulk: the first way of
USB's mass storage class, which nearly every stick and disk still has. This reader takes those two out of the
descriptors, which may hold anything. A USB 3 device says after each endpoint how many packets it takes at once.
-/

namespace OdoDrive.Usb

/-- What is found so far. -/
structure Pipes where
  /-- 0: not in the interface of a disk. 1: in it. 2: right after the endpoint that takes data. 3: right after the one that
  sends. -/
  at_ : UInt64
  /-- The endpoint that takes data, as a word, or 0. -/
  out : UInt64
  /-- The one that sends, or 0. -/
  into : UInt64
  deriving DecidableEq

/-- Whether a descriptor is that of the interface of a disk: its first form, class 8 for storage, 6 for SCSI commands and 80 for the
bulk-only way. -/
def OpensDisk (d : List UInt8) : Prop :=
  9 ≤ d.length ∧ d.getD 3 0 = 0 ∧ d.getD 5 0 = 8 ∧ d.getD 6 0 = 6 ∧ d.getD 7 0 = 80

instance (d : List UInt8) : Decidable (OpensDisk d) := inferInstanceAs (Decidable (_ ∧ _))

/-- Whether a descriptor of an endpoint is that of one that moves data in bulk. -/
def Bulk (d : List UInt8) : Prop :=
  d.getD 3 0 % 4 = 2 ∧ 1 ≤ (d.getD 2 0).toNat % 16 ∧
    1 ≤ ((d.getD 4 0).toNat + 256 * (d.getD 5 0).toNat) % 2048 ∧ ((d.getD 4 0).toNat + 256 * (d.getD 5 0).toNat) % 2048 ≤ 1024

instance (d : List UInt8) : Decidable (Bulk d) := inferInstanceAs (Decidable (_ ∧ _))

/-- The endpoint of a disk as a word: `endpointWord`, with bit 9 for a disk. From bit 48 on it says how many packets more than
one it takes at once. -/
def pipeWord (d : List UInt8) : UInt64 := endpointWord d + 512

/-- So many packets more. -/
def burstWord (d : List UInt8) : UInt64 := 281474976710656 * ((d.getD 2 0).toUInt64 % 16)

/-- One descriptor more. Only the first disk counts, and in it the first endpoint of each kind. -/
def Pipes.see (p : Pipes) (d : List UInt8) : Pipes :=
  if d.getD 1 0 = 4 then { p with at_ := if (p.out = 0 ∧ p.into = 0) ∧ OpensDisk d then 1 else 0 }
  else if d.getD 1 0 = 5 ∧ 7 ≤ d.length then
    if p.at_ = 0 then p
    else if ¬ Bulk d then { p with at_ := 1 }
    else if d.getD 2 0 < 128 then
      if p.out = 0 then { p with at_ := 2, out := pipeWord d } else { p with at_ := 1 }
    else if p.into = 0 then { p with at_ := 3, into := pipeWord d } else { p with at_ := 1 }
  else if d.getD 1 0 = 48 ∧ 6 ≤ d.length then
    if p.at_ = 2 then { p with at_ := 1, out := p.out + burstWord d }
    else if p.at_ = 3 then { p with at_ := 1, into := p.into + burstWord d }
    else p
  else p

/-- What the reader finds in what a device sent. -/
def readPipes (bytes : List UInt8) : Pipes := (descriptors bytes).foldl Pipes.see ⟨0, 0, 0⟩

end OdoDrive.Usb
