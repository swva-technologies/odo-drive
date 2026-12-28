-- SPDX-License-Identifier: MIT
import OdoDrive.Hardware.Bus.Spec

/-!
# What an SD host controller follows

From the SD Host Controller Simplified Specification, version 3.00 (ADMA2, and the registers of
section 2.2). A controller of version 4 is used in its version 3 mode.

A data command makes the controller walk one table of descriptors (ADMA2). Each entry names one
buffer or the next entry. The older way, SDMA, takes one address and goes on from there by
itself; the driver never uses it, so here it means "anywhere".
-/

namespace OdoDrive.Sdhci

/-! ## Registers, by their offset -/

/-- Transfer Mode: bit 0 is DMA, bit 4 is card to memory. -/
def transferMode : Nat := 0x0c
/-- Command: bits 8 to 13 are the command's number, bit 5 says that data follow. -/
def command : Nat := 0x0e
/-- Block Count. -/
def blockCount : Nat := 0x06
/-- Argument. -/
def argument : Nat := 0x08
/-- Host Control 1: bits 3 and 4 select the kind of DMA. -/
def hostControl : Nat := 0x28
/-- Software Reset: bit 0 is everything, bit 2 is the data line and its DMA. -/
def softwareReset : Nat := 0x2f
/-- Normal Interrupt Status: bit 1 is Transfer Complete. -/
def status : Nat := 0x30
/-- Host Control 2: bit 12 turns on version 4 mode, bit 10 longer descriptor lengths. -/
def hostControl2 : Nat := 0x3e
/-- ADMA System Address, low half. -/
def tableLow : Nat := 0x58
/-- ADMA System Address, high half. -/
def tableHigh : Nat := 0x5c

/-! These say nothing about memory. Block Size holds the boundary at which SDMA stops, which is not used. -/

/-- Block Size: how many bytes a block has. -/
def blockSize : Nat := 0x04
/-- Power Control: the supply of the card. -/
def power : Nat := 0x29
/-- Clock Control: bit 0 turns the clock on, bit 1 says that it is stable, bit 2 gives it to the card. -/
def clockControl : Nat := 0x2c
/-- Timeout Control: how long the controller waits for data. -/
def timeout : Nat := 0x2e
/-- Which events `status` shows. -/
def statusEnable : Nat := 0x34
/-- Which errors it shows. -/
def errorEnable : Nat := 0x36
/-- Which events raise an interrupt. -/
def signals : Nat := 0x38
/-- Which errors do. -/
def errorSignals : Nat := 0x3a

/-- The registers whose part in this is known. The address for SDMA, at 0, is not among them. -/
def registers : List Nat :=
  [transferMode, command, blockCount, argument, hostControl, softwareReset, status, hostControl2, tableLow, tableHigh,
    blockSize, power, clockControl, timeout, statusEnable, errorEnable, signals, errorSignals]

/-- A reset of everything puts every register back to zero. -/
def resets : Event → Bool
  | .write 0x2f v => bit v 0
  | _ => false

/-- The registers that the controller moves on by itself while it carries out a command with data: how
many blocks are left, and where in the table it is. -/
def moving : List Nat := [blockCount, tableLow, tableHigh]

/-- What a register may hold: what was last written, if anything was. Nothing is known at the start, nor
of a register in `moving` once a command with data was sent. -/
def Register : Trace → (register value : Nat) → Prop
  | [], _, _ => True
  | e :: t, r, v =>
    if resets e then v = 0
    else match e with
      | .write r' v' =>
        if r' = r then v = v'
        else if r' = command ∧ bit v' 5 ∧ r ∈ moving then True
        else Register t r v
      | _ => Register t r v

/-- An entry of the descriptor table. -/
structure Place where
  /-- Its address. -/
  entry : Nat
  /-- Whether addresses have 64 bits. An entry has then 12 bytes, otherwise 8. -/
  wide : Bool

/-- How many bytes an entry has. -/
def Place.size (p : Place) : Nat := if p.wide then 12 else 8

/-- The entry's first word may be this one, and the address in it this one. -/
def Place.Reads (t : Trace) (p : Place) (word address : Nat) : Prop :=
  ∃ low high, t.Word p.entry word ∧ t.Word (p.entry + 4) low ∧
    (if p.wide then t.Word (p.entry + 8) high else high = 0) ∧ address = OdoDrive.wide low high

/-- How many bytes the entry with this first word names. Zero stands for 65,536. -/
def lengthOf (word : Nat) : Nat := if bits word 16 16 = 0 then 65536 else bits word 16 16

/-- How far a controller goes with the bytes of one entry: 128 MiB. The standard has no such limit, but the
controllers of Synopsys do, and Linux never gives them an entry that lies across a multiple of it. -/
def stretch : Nat := 134217728

/-- These bytes do not lie across a multiple of `stretch`. -/
def Unbroken (s : Span) : Prop := s.start % stretch + s.length ≤ stretch

/-- The controller shows that no data are on their way any more. `hardware` uses it twice. -/
def Over (e : Event) (t : Trace) : Prop :=
  -- Transfer Complete, which was cleared after the command before this one.
  (∃ v, e = .read status v ∧ bit v 1 ∧ ∃ before c since, t = since ++ .write command c :: before ∧
    bit c 5 ∧ (∀ e ∈ since, ∀ c', e ≠ .write command c') ∧
    ∃ older v' between, before = between ++ .write status v' :: older ∧ bit v' 1 ∧
      ∀ e ∈ between, ∀ c', e ≠ .write command c') ∨
  -- Or a reset that has ended, of everything or of the data line.
  ∃ v v' since before n, (n = 0 ∨ n = 2) ∧ e = .read softwareReset v ∧ ¬ bit v n ∧
    t = since ++ .write softwareReset v' :: before ∧ bit v' n ∧
    ∀ e ∈ since, ∀ c', e ≠ .write command c'

/-- What the controller reads or writes at an entry of the table. -/
def Moved (t : Trace) (p : Place) (s : Span) : Prop :=
  s = ⟨p.entry, p.size⟩ ∨
    ∃ word address, p.Reads t word address ∧ bit word 0 ∧ bits word 4 2 = 2 ∧
      -- What a controller does with an entry that lies across a multiple of `stretch` is not known.
      (s = ⟨address, lengthOf word⟩ ∨ ¬ Unbroken ⟨address, lengthOf word⟩)

/-- What an SD host controller follows. `reach` is how many bits of an address it can use. Some use only 32 and say in their
registers that they take long addresses. -/
def hardware (reach : Nat) : Hardware where
  Place := Place
  Begins t p := ∃ c mode control control2 low high rest,
    t = .write command c :: rest ∧ bit c 5 ∧
    Register rest transferMode mode ∧ bit mode 0 ∧
    Register rest hostControl control ∧ Register rest hostControl2 control2 ∧
    Register rest tableLow low ∧ Register rest tableHigh high ∧
    -- Any way but the two kinds of ADMA2 may begin anywhere.
    -- So may long descriptors in a controller that cannot use long addresses.
    (bits control 3 2 < 2 ∨ bits control 3 2 = 3 ∧ reach ≤ 32 ∨ bit control2 12 ∨ bit control2 10 ∨
      bits control 3 2 = 2 ∧ p = ⟨low, false⟩ ∨
      bits control 3 2 = 3 ∧ p = ⟨OdoDrive.wide low high, true⟩)
  Moves t p q := ∃ word address, p.Reads t word address ∧ q.wide = p.wide ∧
    -- Bit 0 is Valid, bit 1 is End, and bits 4 and 5 say what the entry is: 3 is a link.
    bit word 0 ∧ ¬ bit word 1 ∧
      q.entry = if bits word 4 2 = 3 then address else p.entry + p.size
  Touches t p s := Moved t p s ∨ ∃ s', Moved t p s' ∧ s'.Past reach
  Writes _ := False
  Owner _ _ _ _ := False
  Done e t _ := Over e t
  -- It walks the table while data move, and at no other time.
  Leaves e t _ := Over e t
  Uses _ p s := s = ⟨p.entry, p.size⟩
  Known r := r ∈ registers

end OdoDrive.Sdhci
