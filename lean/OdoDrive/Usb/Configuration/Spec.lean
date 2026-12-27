-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# The descriptors of a configuration

A device answers with a list of descriptors that may hold anything. The reader takes two things out of it: the
keyboards and mice that speak the boot protocol, and for a hub the endpoint at which it tells of changes.
-/

namespace OdoDrive.Usb

/-- How many keyboards and mice one device may be. -/
abbrev functions : Nat := 2

/-- The keyboards and mice in what a device sent. -/
def readBoots (bytes : List UInt8) : List Boot := (boots none (descriptors bytes)).take functions

/-- Whether a descriptor is that of an endpoint that sends to the host by interrupts. -/
def Tells (d : List UInt8) : Prop :=
  d.getD 1 0 = 5 ∧ 7 ≤ d.length ∧ 128 ≤ d.getD 2 0 ∧ d.getD 3 0 % 4 = 3 ∧ 1 ≤ (d.getD 2 0).toNat % 16 ∧
    1 ≤ ((d.getD 4 0).toNat + 256 * (d.getD 5 0).toNat) % 2048 ∧ ((d.getD 4 0).toNat + 256 * (d.getD 5 0).toNat) % 2048 ≤ 1024

instance (d : List UInt8) : Decidable (Tells d) := by unfold Tells; infer_instance

/-- An endpoint as a word: its number from bit 16 on, its largest packet from bit 32 on, and bit 63, which says that
there is one. -/
def endpointWord (d : List UInt8) : UInt64 :=
  9223372036854775808 + 65536 * ((d.getD 2 0).toUInt64 % 16) +
    4294967296 * (((d.getD 4 0).toUInt64 + 256 * (d.getD 5 0).toUInt64) % 2048)

/-- The first such endpoint of a hub, as a word, or 0. -/
def readHub (bytes : List UInt8) : UInt64 :=
  match (descriptors bytes).find? fun d => Tells d with
  | some d => endpointWord d
  | none => 0

/-- A keyboard or a mouse as a word: that of its endpoint, with its interface in the lowest byte and bit 8 for a
keyboard. -/
def Boot.word (b : Boot) : UInt64 :=
  9223372036854775808 + b.interface.toUInt64 + (if b.keyboard then 256 else 0) + 65536 * b.endpoint.toUInt64 +
    4294967296 * b.packet.toUInt64

/-- The keyboard or mouse at a place, as a word, or 0. -/
def bootWord (bytes : List UInt8) (n : Nat) : UInt64 :=
  match (readBoots bytes)[n]? with
  | some b => b.word
  | none => 0

end OdoDrive.Usb
