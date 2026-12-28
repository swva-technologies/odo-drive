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

/-! ## Registers, by their offset

The standard's registers have 8, 16, 32 or 64 bits. Here they are the words of 32 bits that hold them, because the driver
reads and writes nothing smaller: some controllers take no other access. A write to a word writes every register in it, so
there is nothing to say of what the others in it keep. A number of a bit is that in the word. -/

/-- Block Size in bits 0 to 11, and Block Count in bits 16 to 31. Bits 12 to 14 hold the boundary at which SDMA stops, which
is not used. -/
def block : Nat := 0x04
/-- Argument. -/
def argument : Nat := 0x08
/-- Transfer Mode in the lower half: bit 0 is DMA, bit 1 many blocks, bit 4 card to memory. Command in the upper: bit 21 says
that data follow, and bits 24 to 29 are the command's number. Writing it sends the command. -/
def command : Nat := 0x0c
/-- Host Control 1 in bits 0 to 7: bits 3 and 4 select the kind of DMA. Power Control, the supply of the card, in bits 8
to 15. -/
def hostControl : Nat := 0x28
/-- Clock Control in the lower half: bit 0 turns the clock on, bit 1 says that it is stable, bit 2 gives it to the card, and
bits 6 to 15 divide it. Timeout Control, how long the controller waits for data, in bits 16 to 19. Software Reset in the
last 8: bit 24 is everything, bit 26 the data line and its DMA. -/
def clockControl : Nat := 0x2c
/-- Normal Interrupt Status in the lower half: bit 1 is Transfer Complete. Writing a one clears a bit. Error Interrupt Status
in the upper. -/
def status : Nat := 0x30
/-- Which events and errors `status` shows. -/
def statusEnable : Nat := 0x34
/-- Which of them raise an interrupt. -/
def signals : Nat := 0x38
/-- Host Control 2 in the upper half: bit 28 turns on version 4 mode, bit 26 longer descriptor lengths. The lower half is
only read. -/
def hostControl2 : Nat := 0x3c
/-- ADMA System Address, low half. -/
def tableLow : Nat := 0x58
/-- ADMA System Address, high half. -/
def tableHigh : Nat := 0x5c

/-- The registers whose part in this is known. The address for SDMA, at 0, is not among them. -/
def registers : List Nat :=
  [block, argument, command, hostControl, clockControl, status, statusEnable, signals, hostControl2, tableLow, tableHigh]

/-- A reset of everything puts every register back to zero. -/
def resets : Event → Bool
  | .write 0x2c v => bit v 24
  | _ => false

/-- The registers that the controller moves on by itself while it carries out a command with data: how
many blocks are left, and where in the table it is. -/
def moving : List Nat := [block, tableLow, tableHigh]

/-- What a register may hold: what was last written, if anything was. Nothing is known at the start, nor
of a register in `moving` once a command with data was sent. -/
def Register : Trace → (register value : Nat) → Prop
  | [], _, _ => True
  | e :: t, r, v =>
    if resets e then v = 0
    else match e with
      | .write r' v' =>
        if r' = r then v = v'
        else if r' = command ∧ bit v' 21 ∧ r ∈ moving then True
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
    bit c 21 ∧ (∀ e ∈ since, ∀ c', e ≠ .write command c') ∧
    ∃ older v' between, before = between ++ .write status v' :: older ∧ bit v' 1 ∧
      ∀ e ∈ between, ∀ c', e ≠ .write command c') ∨
  -- Or a reset that has ended, of everything or of the data line.
  ∃ v v' since before n, (n = 24 ∨ n = 26) ∧ e = .read clockControl v ∧ ¬ bit v n ∧
    t = since ++ .write clockControl v' :: before ∧ bit v' n ∧
    ∀ e ∈ since, ∀ c', e ≠ .write command c' ∧ e ≠ .write clockControl c'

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
  Begins t p := ∃ c control control2 low high rest,
    t = .write command c :: rest ∧ bit c 21 ∧ bit c 0 ∧
    Register rest hostControl control ∧ Register rest hostControl2 control2 ∧
    Register rest tableLow low ∧ Register rest tableHigh high ∧
    -- Any way but the two kinds of ADMA2 may begin anywhere.
    -- So may long descriptors in a controller that cannot use long addresses.
    (bits control 3 2 < 2 ∨ bits control 3 2 = 3 ∧ reach ≤ 32 ∨ bit control2 28 ∨ bit control2 26 ∨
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
