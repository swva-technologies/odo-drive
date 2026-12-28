-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Bus.Spec

/-!
# A serial port of the kind PL011

From Arm's manual DDI 0183G. The port has two queues of characters, one for each direction. It reaches no memory by itself. It can ask a DMA
controller beside it to do so, if the register `dma` lets it.

What the port says is input like any other. `space` is what may be concluded from it about the queue for sending.
-/

namespace OdoDrive.Pl011

/-- The register that takes the next character to send and gives the next one that came (`UARTDR`). -/
abbrev data : Nat := 0x00
/-- How full the queues are, and whether the port sends (`UARTFR`). -/
abbrev flags : Nat := 0x18
/-- By what the clock is divided: the whole part (`UARTIBRD`). -/
abbrev whole : Nat := 0x24
/-- And 64ths of one (`UARTFBRD`). -/
abbrev fraction : Nat := 0x28
/-- The shape of a character, and whether the queues are in use (`UARTLCR_H`). -/
abbrev shape : Nat := 0x2c
/-- What runs (`UARTCR`). -/
abbrev control : Nat := 0x30
/-- How full a queue is when it interrupts (`UARTIFLS`). -/
abbrev levels : Nat := 0x34
/-- Which interrupts are on (`UARTIMSC`). -/
abbrev interrupts : Nat := 0x38
/-- What has happened, whether its interrupt is on or not (`UARTRIS`). -/
abbrev happened : Nat := 0x3c
/-- A bit that is written here ends its interrupt (`UARTICR`). -/
abbrev clear : Nat := 0x44
/-- What the port may ask of a DMA controller (`UARTDMACR`). -/
abbrev dma : Nat := 0x48
/-- The first of four registers that say what the port is (`UARTPeriphID0`). Each has 8 bits. -/
abbrev identity : Nat := 0xfe0

/-- The registers that the driver uses after it has judged the port. -/
def registers : List Nat := [data, flags, whole, fraction, shape, control, levels, interrupts, happened, clear, dma]

/-- What was last written to a register, if anything was. -/
def last (register : Nat) : Trace → Option Nat
  | [] => none
  | .write r v :: t => if r = register then some v else last register t
  | _ :: t => last register t

/-- **How many characters the queue for sending has room for at least,** in a port whose queues hold `depth` characters. In `flags`, bit 7 says
that it is empty. In `happened`, bit 5 says that it holds no more than `levels` says, whose three lowest bits are 0 for one eighth. A character
that is written takes a place, and those that the port sends only make room. After a change to the queues nothing is known. -/
def space (depth : Nat) : Trace → Nat
  | [] => 0
  | .write r _ :: t => if r = data then space depth t - 1 else if r = shape ∨ r = levels then 0 else space depth t
  | .read r v :: t =>
    if r = flags ∧ bit v 7 then depth
    else if r = happened ∧ bit v 5 ∧ (last levels t).any (bits · 0 3 = 0) then depth - depth / 8
    else space depth t
  | _ :: t => space depth t

/-- How a character came. -/
inductive Quality where
  /-- As it was sent, as far as the port can tell. -/
  | good
  /-- Its end or its parity is wrong, so the byte may be too. -/
  | damaged
  /-- It is none: the line was low for longer than a character lasts. The sender did that on purpose, or the line is cut. -/
  | break_
  deriving DecidableEq, Repr

/-- A character that came. -/
structure Heard where
  /-- The byte. -/
  byte : Nat
  /-- How it came. -/
  quality : Quality
  /-- Whether others that came around it are lost, because the queue was full. -/
  lost : Bool
  deriving DecidableEq, Repr

/-- What a value of `data` says: the byte in bits 0 to 7, and above it that the end was wrong, the parity, a break, and that characters are lost. -/
def heard (v : Nat) : Heard where
  byte := bits v 0 8
  quality := if bit v 10 then .break_ else if bit v 9 || bit v 8 then .damaged else .good
  lost := bit v 11

/-- The number that says what a port is, from its four registers. -/
def identityOf (a b c d : Nat) : Nat := bits a 0 8 + 2 ^ 8 * bits b 0 8 + 2 ^ 16 * bits c 0 8 + 2 ^ 24 * bits d 0 8

/-- It is a PL011 made by Arm: part 0x011 in bits 0 to 11 and maker 0x41 in bits 12 to 19. -/
def IsPl011 (id : Nat) : Prop := bits id 0 20 = 0x41011

instance (id : Nat) : Decidable (IsPl011 id) := inferInstanceAs (Decidable (_ = _))

/-- How many characters each queue holds, by the revision in bits 20 to 23: 32 from r1p5 on, and 16 before. -/
def depthOf (id : Nat) : Nat := if 3 ≤ bits id 20 4 then 32 else 16

end OdoDrive.Pl011
