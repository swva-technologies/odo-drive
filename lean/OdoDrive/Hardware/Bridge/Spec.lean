-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Bus.Spec

/-!
# What the devices behind a PCI Express bridge reach

A device on PCI Express reads and writes memory by itself. All of that goes through the bridge above it, and Broadcom's bridge in the
BCM2712 has ten windows for it. Each says which addresses of the bus lead to which part of the main memory. What lies in
none of them leads nowhere.

Broadcom has published no manual. The registers are those of Linux's `pcie-brcmstb.c`, which sets all ten on this chip
(`set_inbound_win_registers`, `brcm_pcie_encode_ibar_size`). That the bridge refuses what lies in no window is assumption A10 of
`docs/THREAT_MODEL.md`.

Where Linux leaves something open, this takes the side of the device: a window whose size has a code that Linux does not use
leads everywhere, and one is open whatever its bit for access says.
-/

namespace OdoDrive.Bridge

/-- How many windows there are. -/
abbrev windows : Nat := 10

/-- The register with the size and the lower half of the bus address of a window. The upper half is in the next one. -/
def target (n : Nat) : Nat := if n < 3 then 0x402c + 8 * n else 0x40bc + 8 * n

/-- The register with the lower half of the address in the main memory where a window begins, in whole pages. Bit 0 allows access. The
upper half is in the next one. -/
def place (n : Nat) : Nat := if n < 3 then 0x40ac + 8 * n else 0x40f4 + 8 * n

/-- The size of a window in bytes, from bits 0 to 4 of `target`: 64 KiB to 64 GiB, 4 KiB to 32 KiB, or no window. `none` where nothing
is known. -/
def sizeOf (code : Nat) : Option Nat :=
  if code = 0 then some 0 else if code ≤ 21 then some (2 ^ (code + 15)) else if 28 ≤ code then some (2 ^ (code - 16)) else none

/-- With these registers, window `n` leads from this address of the bus to this one of the main memory. -/
def Leads (registers : Nat → Nat) (n bus main : Nat) : Prop :=
  match sizeOf (bits (registers (target n)) 0 5) with
  | none => True
  | some size => size ≠ 0 ∧ bus / size = wide (registers (target n)) (registers (target n + 4)) / size ∧
      main = wide (registers (place n)) (registers (place n + 4)) / 4096 * 4096 + bus % size

/-- Some window does. -/
def Reaches (registers : Nat → Nat) (bus main : Nat) : Prop := ∃ n, n < windows ∧ Leads registers n bus main

end OdoDrive.Bridge
