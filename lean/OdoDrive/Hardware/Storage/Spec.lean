-- SPDX-License-Identifier: MIT

/-!
# What a USB disk understands, and how it answers

From "Universal Serial Bus Mass Storage Class, Bulk-Only Transport", revision 1.0, and for the SCSI commands inside of it from
the names and places in Linux's `include/scsi/scsi_proto.h` and QEMU's `hw/scsi`. `docs/SOURCES.md` says which part comes from where.

A command goes to the disk in 31 bytes, then its data moves in one direction if it has any, and then the disk answers with 13
bytes. Each of the three is a transfer of its own. The numbers of the wrapping have their lowest byte first, and those of a SCSI
command their highest.

**What the driver has no use for is not described.** Such a command is `.other` here, and the driver promises never to send one: a
disk may do anything then, up to erasing itself.
-/

namespace OdoDrive.Storage

/-- A number of some bytes, the highest first. -/
def big (bytes : List UInt8) : Nat := bytes.foldl (fun n b => 256 * n + b.toNat) 0

/-- A number of some bytes, the lowest first. -/
def little (bytes : List UInt8) : Nat := bytes.foldr (fun b n => b.toNat + 256 * n) 0

/-- What a command asks for. -/
inductive Task where
  /-- Say whether there is a medium that can be read (Test Unit Ready). -/
  | test
  /-- Say why the last command failed, in at most so many bytes (Request Sense). -/
  | sense (length : Nat)
  /-- Say what you are, in at most so many bytes (Inquiry). -/
  | identify (length : Nat)
  /-- Say what the last block is, and how large each is, in 8 bytes (Read Capacity). -/
  | size
  /-- The same in at most so many bytes, with 8 of them for the last block. -/
  | wideSize (length : Nat)
  /-- Read blocks. -/
  | read (first count : Nat)
  /-- Write blocks. -/
  | write (first count : Nat)
  /-- Keep all that was written before through a loss of power (Synchronize Cache, for the whole disk). -/
  | flush
  /-- Anything else. -/
  | other
  deriving DecidableEq

/-- What a SCSI command asks for. One has 6, 10 or 16 bytes. The second byte has options, which this driver never sets. -/
def taskOf (code : List UInt8) : Task :=
  let b := fun i => code.getD i 0
  let part := fun i n => big ((code.drop i).take n)
  if code.length = 6 ∧ b 1 = 0 ∧ b 5 = 0 then
    if b 0 = 0x00 ∧ part 2 3 = 0 then .test
    else if b 0 = 0x03 ∧ part 2 2 = 0 then .sense (part 4 1)
    else if b 0 = 0x12 ∧ b 2 = 0 then .identify (part 3 2)
    else .other
  else if code.length = 10 ∧ b 1 = 0 ∧ b 6 = 0 ∧ b 9 = 0 then
    if b 0 = 0x25 ∧ part 2 7 = 0 then .size
    else if b 0 = 0x28 then .read (part 2 4) (part 7 2)
    else if b 0 = 0x2a then .write (part 2 4) (part 7 2)
    else if b 0 = 0x35 ∧ part 2 7 = 0 then .flush
    else .other
  else if code.length = 16 ∧ b 14 = 0 ∧ b 15 = 0 then
    if b 0 = 0x9e ∧ b 1 = 0x10 ∧ part 2 8 = 0 then .wideSize (part 10 4)
    else if b 0 = 0x88 ∧ b 1 = 0 then .read (part 2 8) (part 10 4)
    else if b 0 = 0x8a ∧ b 1 = 0 then .write (part 2 8) (part 10 4)
    else .other
  else .other

/-- A command as the disk gets it. -/
structure Command where
  /-- A number that the answer repeats. -/
  tag : Nat
  /-- How many bytes of data belong to it. -/
  length : Nat
  /-- Whether the disk sends them. -/
  sends : Bool
  /-- What it asks for. -/
  task : Task
  deriving DecidableEq

/-- What 31 bytes mean to a disk, if they are a command for its first unit: the signature `USBC`, the tag, the length, the
direction in bit 7, the unit, the length of the SCSI command, and that command, followed by zeros. -/
def commandOf (bytes : List UInt8) : Option Command :=
  let n := (bytes.getD 14 0).toNat
  if bytes.length = 31 ∧ little (bytes.take 4) = 0x43425355 ∧ (bytes.getD 12 0 = 0 ∨ bytes.getD 12 0 = 128) ∧ bytes.getD 13 0 = 0 ∧
      n ≤ 16 ∧ ∀ b ∈ bytes.drop (15 + n), b = 0 then
    some ⟨little ((bytes.drop 4).take 4), little ((bytes.drop 8).take 4), bytes.getD 12 0 = 128, taskOf ((bytes.drop 15).take n)⟩
  else none

/-- How the disk answers. -/
structure Reply where
  /-- The number of the command. -/
  tag : Nat
  /-- How many bytes of its data were not used. -/
  residue : Nat
  /-- 0: all is well. 1: the command failed, and Request Sense says why. 2: the disk is confused and has to be reset. -/
  status : Nat
  deriving DecidableEq

/-- What 13 bytes from a disk mean, if they are an answer: the signature `USBS`, the tag, the bytes that are left, and the status. -/
def replyOf (bytes : List UInt8) : Option Reply :=
  if bytes.length = 13 ∧ little (bytes.take 4) = 0x53425355 then
    some ⟨little ((bytes.drop 4).take 4), little ((bytes.drop 8).take 4), (bytes.getD 12 0).toNat⟩
  else none

end OdoDrive.Storage
