-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl

/-!
# One USB disk: the core

The code that runs. It follows `OdoDrive.Usb.Disk.Spec` line by line, and the tables there say what each word means. It has no loop.
-/

namespace OdoDrive.Core.Usb.Disk

/-- The words of a disk. -/
abbrev M := Mem 80

/-- A word. -/
@[inline] def word (m : M) (a : UInt64) (h : a.toNat < 80 := by decide) : UInt64 := m.get a h

/-- Another value there. -/
@[inline] def put (m : M) (a v : UInt64) (h : a.toNat < 80 := by decide) : M := m.set a v h

/-- A time that never comes. -/
abbrev never : UInt64 := 0xffffffffffffffff

/-- So long after a time. -/
@[inline] def later (time wait : UInt64) : UInt64 := if never - wait < time then never else time + wait

/-! ## Commands -/

/-- Four bytes, the other way round. -/
@[inline] def turn (x : UInt64) : UInt64 :=
  16777216 * (x % 256) + 65536 * (x / 256 % 256) + 256 * (x / 65536 % 256) + x / 16777216 % 256

/-- Whether a request needs one of the long commands. -/
@[inline] def long (m : M) : Bool := 4294967296 ≤ word m 16

/-- How many bytes of data a command has. -/
@[inline] def wanted (m : M) (c : UInt64) : UInt64 :=
  if c = 1 then 36 else if c = 2 then 0 else if c = 3 then 18 else if c = 4 then 8 else if c = 5 then 32
  else if word m 15 = 3 then 0 else word m 17 * word m 12

/-- Whether they go to the disk. -/
@[inline] def out (m : M) (c : UInt64) : Bool := c = 6 ∧ word m 15 = 2

/-- The first byte of a command, and 256 times how many it has. -/
@[inline] def opening (m : M) (c : UInt64) : UInt64 :=
  if c = 1 then 0x612 else if c = 2 then 0x600 else if c = 3 then 0x603 else if c = 4 then 0xa25 else if c = 5 then 0x109e
  else if word m 15 = 3 then 0xa35
  else if word m 15 = 2 then if long m then 0x108a else 0xa2a
  else if long m then 0x1088 else 0xa28

/-- Its bytes 1 to 8. -/
@[inline] def middle (m : M) (c : UInt64) : UInt64 :=
  if c = 1 then 36 * 16777216 else if c = 3 then 18 * 16777216 else if c = 5 then 16
  else if c = 6 ∧ word m 15 ≠ 3 then
    if long m then 256 * turn (word m 16 / 4294967296) + 1099511627776 * (turn (word m 16) % 16777216)
    else 256 * turn (word m 16) + 281474976710656 * (word m 17 / 256 % 256) + 72057594037927936 * (word m 17 % 256)
  else 0

/-- Its bytes 9 to 15. -/
@[inline] def closing (m : M) (c : UInt64) : UInt64 :=
  if c = 5 then 32 * 4294967296
  else if (c = 6 ∧ word m 15 ≠ 3) ∧ long m then word m 16 % 256 + 256 * turn (word m 17)
  else 0

/-- A transfer for the xHCI driver: which of the two endpoints (1 takes data, 2 sends it), and how much. A small one has its place among the
small buffers of the slot, and a larger one has the large buffer, as in `OdoDrive.Xhci.Config.place`. -/
def order (m : M) (lane length : UInt64) : M :=
  let slot := word m 2
  let place := if length ≤ 256 then word m 23 + 1024 * slot + 256 + 256 * lane else word m 23 + 65536 * slot
  put (put (put (put (put (put m 64 7) 65 slot) 66 lane) 68 place) 69 length) 20 1

/-- The command that comes next begins. -/
def start (m : M) : M :=
  let c := word m 4
  let tag := (word m 8 + 1) % 4294967296
  let want := wanted m c
  let open_ := opening m c
  let way := if out m c then 0 else 549755813888
  let middle := middle m c
  let closing := closing m c
  let due := later (word m 0) (word m 22)
  let m := put (put (put (put m 8 tag) 10 want) 11 0) 7 due
  let m := put (put (put (put m 32 (0x43425355 + 4294967296 * tag))
    33 (want + way + 281474976710656 * (open_ / 256) + 72057594037927936 * (open_ % 256))) 34 middle) 35 closing
  put (order m 1 31) 5 1

/-- The open transfer goes to the xHCI driver. -/
@[inline] def hand (m : M) : M :=
  let wrapped := if word m 5 = 1 then 1 else 0
  put (put (put m 20 0) 30 1) 31 wrapped

/-! ## Endings -/

/-- The disk breaks the rules, and is given up. -/
@[inline] def give (m : M) : M := put (put m 3 2) 27 2

/-- The driver leaves the device alone. -/
@[inline] def leave (m : M) : M := put (put m 3 4) 4 0

/-- What the caller asked for is over. -/
def answer (m : M) (news detail : UInt64) : M :=
  put (put (put (put m 24 news) 25 detail) 15 0) 26 1

/-- The disk says how large it is. The driver takes blocks of 512, 1024, 2048 and 4096 bytes. -/
def sized (m : M) (last size : UInt64) : M :=
  if (size = 512 ∨ size = 1024 ∨ size = 2048 ∨ size = 4096) ∧ last < 281474976710656 then
    put (put (put (put (put (put m 12 size) 13 (last + 1)) 14 1) 24 1) 27 1) 4 0
  else leave m

/-- Why did that command fail? -/
@[inline] def why (m : M) (c : UInt64) : M := put (put m 9 c) 4 3

/-- It is asked again whether the disk is ready, after a while. -/
@[inline] def retry (m : M) (wait : UInt64) : M := put (put m 6 (later (word m 0) wait)) 4 2

/-- The disk said why a command failed. The first two words of what it sent are in the words 18 and 19. The keys 2 and 6 say that there is no
medium, or perhaps another one. -/
def explained (m : M) : M :=
  let key := word m 18 / 65536 % 16
  let code := word m 19 / 4294967296 % 65536
  let wait : UInt64 := if key = 6 then 100000 else 1000000
  if word m 9 = 6 then
    if key = 2 ∨ key = 6 then answer (retry m wait) 3 (key + 256 * code) else answer (put m 4 0) 3 (key + 256 * code)
  else retry m wait

/-- A command is over. `failed` says what the disk says of it, and `whole` whether all of its data has moved. -/
def concluded (m : M) (failed : Bool) (whole : Bool) : M :=
  let c := word m 4
  let w := word m 18
  if c = 1 then
    -- The lowest five bits are 0 for a disk, and the other three if it is there.
    if failed ∨ word m 11 < 5 ∨ w % 256 ≠ 0 then leave m else put m 4 2
  else if c = 2 then if failed then why m 2 else put m 4 4
  else if c = 3 then
    if failed ∨ word m 11 < 14 then give m else explained m
  else if c = 4 then
    if failed then why m 4
    else if word m 11 < 8 then give m
    else if w % 4294967296 = 4294967295 then put m 4 5
    else sized m (turn (w % 4294967296)) (turn (w / 4294967296))
  else if c = 5 then
    if failed then why m 5
    else if word m 11 < 12 then give m
    else sized m (4294967296 * turn (w % 4294967296) + turn (w / 4294967296)) (turn (word m 19 % 4294967296))
  else if failed then why m 6
  else if whole then answer (put m 4 0) 2 0
  else answer (put m 4 0) 3 8589934592

/-- The answer of the disk is there. It has 13 bytes: `USBS`, the tag, how much is left, and the status. -/
def replied (m : M) (moved : UInt64) : M :=
  let a := word m 48
  let b := word m 49
  let status := b / 4294967296 % 256
  if moved ≠ 13 ∨ a % 4294967296 ≠ 0x53425355 ∨ a / 4294967296 ≠ word m 8 ∨ 2 ≤ status then give m
  else concluded m (status = 1) (b % 4294967296 = 0 ∧ word m 11 = word m 10)

/-- The open transfer is over. -/
def ended (m : M) (ok : Bool) (moved : UInt64) : M :=
  let part := word m 5
  let m := put (put m 5 0) 26 1
  if word m 3 ≠ 1 then m
  else if !ok then give m
  else if part = 1 then
    if moved ≠ 31 then give m
    else if word m 10 = 0 then put (order m 2 13) 5 3
    else put (order m (if out m (word m 4) then 1 else 2) (word m 10)) 5 2
  else if part = 2 then
    let a := word m 48
    let b := word m 49
    let m := put (put (put m 11 moved) 18 a) 19 b
    put (order m 2 13) 5 3
  else replied m moved

/-! ## Calls -/

/-- What a disk that is gone, or was given up, still has to say. -/
def bury (m : M) : M :=
  if word m 5 ≠ 0 then m
  else if word m 15 ≠ 0 then answer m 3 4294967296
  else if word m 3 ≠ 3 then m
  else if word m 14 ≠ 0 then put (put (put m 24 4) 14 0) 26 1
  else put (put m 3 0) 1 0

/-- It is now this late. -/
def time (m : M) (now : UInt64) : M :=
  let now := if now < word m 0 then word m 0 else now
  let m := put m 0 now
  if word m 3 = 2 ∨ word m 3 = 3 then
    -- What was not handed over must not go to the next device in this slot.
    bury (if word m 20 ≠ 0 then put (put m 20 0) 5 0 else m)
  else if word m 3 ≠ 1 then m
  else if word m 5 ≠ 0 then if word m 7 ≤ now then give m else if word m 20 ≠ 0 then hand m else m
  else if word m 4 = 0 then m
  else if word m 4 = 2 ∧ word m 14 ≠ 0 then put (put (put m 24 4) 14 0) 26 1
  else if word m 6 ≤ now then hand (start m)
  else m

/-- There is a disk to be used. It is taken if there is none. -/
def plug (m : M) (id slot : UInt64) : M :=
  if word m 3 = 0 ∧ id ≠ 0 then
    put (put (put (put (put (put m 1 id) 2 (slot % 64)) 3 1) 4 1) 6 0) 28 1
  else m

/-- The device with this number is gone. -/
def gone (m : M) (id : UInt64) : M :=
  if word m 3 ≠ 0 ∧ word m 1 = id then put m 3 3 else m

/-- The xHCI driver has news of a transfer, as in `OdoDrive.Usb.Devices.news`. While a buffer is not free, it is not over. -/
def news (m : M) (kind key moved : UInt64) : M :=
  let lane := if word m 5 = 1 ∨ word m 5 = 2 ∧ out m (word m 4) then 1 else 2
  if word m 5 = 0 ∨ word m 20 ≠ 0 ∨ key ≠ 4 * word m 2 + lane ∨ ¬ (kind = 2 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6) then m
  else ended m (kind = 6) moved

/-- The caller wants something: 1 to read, 2 to write and 3 to flush. At most 64 KiB can move at once. -/
def submit (m : M) (job first count : UInt64) : M :=
  let blocks := word m 13
  if (word m 3 = 1 ∧ word m 14 ≠ 0 ∧ word m 4 = 0 ∧ word m 5 = 0 ∧ word m 15 = 0) ∧
      (job = 3 ∨ (job = 1 ∨ job = 2) ∧ 1 ≤ count ∧ count ≤ 65536 / word m 12 ∧ count ≤ blocks ∧ first ≤ blocks - count) then
    put (put (put (put (put (put (put m 15 job) 16 first) 17 count) 4 6) 6 0) 24 5) 26 1
  else put m 24 6

/-- When there is something to do again, if nothing is heard before. -/
@[inline] def waits (m : M) : UInt64 :=
  if word m 3 ≠ 1 then never
  else if word m 20 ≠ 0 then word m 0
  else if word m 5 ≠ 0 then word m 7
  else if word m 4 ≠ 0 then word m 6
  else never

/-- A call, in the words from 40 on. 0: the time. 1: a disk, its number and its slot. 2: it is gone. 3: news of a transfer. 4: a request. -/
@[export odo_drive_usb_disk_step]
def step (m : M) : M :=
  let kind := word m 40
  let a := word m 41
  let b := word m 42
  let c := word m 43
  let m := put (put (put (put (put (put m 24 0) 26 0) 27 0) 28 0) 30 0) 31 0
  let m :=
    if kind = 0 then time m a
    else if kind = 1 then plug m a b
    else if kind = 2 then gone m a
    else if kind = 3 then news m a b c
    else if kind = 4 then submit m a b c
    else m
  put m 29 (waits m)

end OdoDrive.Core.Usb.Disk
