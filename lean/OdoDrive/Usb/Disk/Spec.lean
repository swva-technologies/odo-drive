-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec

/-!
# One USB disk

What the driver says to a disk, as one function `step` on the words that it remembers. It is told that
`OdoDrive.Usb.Devices` has a disk that can be used, what became of its transfers, the time, and what the caller wants. It answers with at most
one transfer, in the words that the xHCI driver takes (`OdoDrive.Xhci.callOf`), and with at most one piece of news.

**A command** is up to three transfers, one after the other: the command, its data, and the disk's answer. Each waits for the end of the one before.

**Before a disk is ready** the driver asks what it is, whether it has a medium, and how large that is. If there is no medium, it asks
again each second.

**A failed command** is followed by the question why. If the medium may be another one now, that is said, and everything begins again.

**A disk that breaks the rules** is given up: one that answers something else than an answer, does not take what it should, or takes too long. `OdoDrive.Usb.Devices`
is told so. It takes the device out and sets it up again, a few times.

**What the caller asks for is over only when no transfer is open.** So a buffer never comes back while the disk can still write there.
-/

namespace OdoDrive.Usb.Disk

/-- What the driver remembers, and what it is told. -/
abbrev Words := Nat → UInt64

/-- Another value at a place. -/
def put (s : Words) (a v : UInt64) : Words := fun j => if j = a.toNat then v else s j

namespace At
/-- The latest time that the driver was told. -/
abbrev now : UInt64 := 0
/-- The number of the device, or 0. -/
abbrev id : UInt64 := 1
/-- Its slot in the controller. -/
abbrev slot : UInt64 := 2
/-- How it is. 0: there is no device. 1: it works. 2: it failed, and is still to be taken out. 3: it is gone. 4: it is no disk
that the driver can use. -/
abbrev stage : UInt64 := 3
/-- The command that is open or comes next. 0: none. 1: what it is. 2: whether it is ready. 3: why the last one failed. 4: how large it
is. 5: the same for a large disk. 6: what the caller asked for. -/
abbrev command : UInt64 := 4
/-- The transfer that is open. 0: none. 1: the command. 2: its data. 3: the answer. -/
abbrev part : UInt64 := 5
/-- The next command does not come before this time. -/
abbrev rest : UInt64 := 6
/-- The open command has to be over at this time. -/
abbrev due : UInt64 := 7
/-- The number of the last command. -/
abbrev tag : UInt64 := 8
/-- Which command failed, if the open one asks why. -/
abbrev cause : UInt64 := 9
/-- How many bytes of data the command has. -/
abbrev want : UInt64 := 10
/-- How many of them have moved. -/
abbrev moved : UInt64 := 11
/-- How large a block is. -/
abbrev size : UInt64 := 12
/-- How many blocks there are. -/
abbrev blocks : UInt64 := 13
/-- Whether the caller was told so. -/
abbrev ready : UInt64 := 14
/-- What the caller asked for. 0: nothing. 1: read. 2: write. 3: flush. -/
abbrev job : UInt64 := 15
/-- From which block on. -/
abbrev first : UInt64 := 16
/-- How many blocks. -/
abbrev count : UInt64 := 17
/-- Whether the open transfer is still to be handed over. -/
abbrev held : UInt64 := 20
/-- How long a command may take. -/
abbrev limit : UInt64 := 22
/-- Where the buffers begin. -/
abbrev data : UInt64 := 23
/-- The news. 0: none. 1: the disk is ready. 2: what the caller asked for is done. 3: it failed. 4: the disk is not ready any more. 5: a
request was taken. 6: it was refused. -/
abbrev news : UInt64 := 24
/-- Why it failed. What the disk said: the key, from bit 8 on the code, and from bit 16 on the second code. Or 2 ^ 32: the disk is
gone or broke the rules. Or 2 ^ 33: it said that all is well, but data is missing. -/
abbrev detail : UInt64 := 25
/-- Whether there is something to do at once. -/
abbrev again : UInt64 := 26
/-- What the driver says of the disk to `OdoDrive.Usb.Devices`. 0: nothing. 1: it works. 2: it failed. -/
abbrev verdict : UInt64 := 27
/-- Whether a new device was taken. -/
abbrev taken : UInt64 := 28
/-- When there is something to do again. -/
abbrev wake : UInt64 := 29
/-- Whether there is a transfer for the xHCI driver. -/
abbrev some : UInt64 := 30
/-- Whether the four words from 32 on have to be in its buffer before. -/
abbrev wrapped : UInt64 := 31
end At

/-- A word. -/
def get (s : Words) (a : UInt64) : UInt64 := s a.toNat

/-- A time that never comes. -/
abbrev never : UInt64 := 0xffffffffffffffff

/-- So long after a time. -/
def later (time wait : UInt64) : UInt64 := if never - wait < time then never else time + wait

/-! ## Commands -/

/-- Four bytes, the other way round. -/
def turn (x : UInt64) : UInt64 :=
  16777216 * (x % 256) + 65536 * (x / 256 % 256) + 256 * (x / 65536 % 256) + x / 16777216 % 256

/-- Whether a request needs one of the long commands. -/
def Long (s : Words) : Prop := 4294967296 ≤ get s At.first

instance (s : Words) : Decidable (Long s) := inferInstanceAs (Decidable (_ ≤ _))

/-- How many bytes of data a command has. -/
def wanted (s : Words) (c : UInt64) : UInt64 :=
  if c = 1 then 36 else if c = 2 then 0 else if c = 3 then 18 else if c = 4 then 8 else if c = 5 then 32
  else if get s At.job = 3 then 0 else get s At.count * get s At.size

/-- Whether they go to the disk. -/
def Out (s : Words) (c : UInt64) : Prop := c = 6 ∧ get s At.job = 2

instance (s : Words) (c : UInt64) : Decidable (Out s c) := inferInstanceAs (Decidable (_ ∧ _))

/-- The first byte of a command, and 256 times how many it has. -/
def opening (s : Words) (c : UInt64) : UInt64 :=
  if c = 1 then 0x612 else if c = 2 then 0x600 else if c = 3 then 0x603 else if c = 4 then 0xa25 else if c = 5 then 0x109e
  else if get s At.job = 3 then 0xa35
  else if get s At.job = 2 then if Long s then 0x108a else 0xa2a
  else if Long s then 0x1088 else 0xa28

/-- Its bytes 1 to 8. -/
def middle (s : Words) (c : UInt64) : UInt64 :=
  if c = 1 then 36 * 16777216 else if c = 3 then 18 * 16777216 else if c = 5 then 16
  else if c = 6 ∧ get s At.job ≠ 3 then
    if Long s then 256 * turn (get s At.first / 4294967296) + 1099511627776 * (turn (get s At.first) % 16777216)
    else 256 * turn (get s At.first) + 281474976710656 * (get s At.count / 256 % 256) + 72057594037927936 * (get s At.count % 256)
  else 0

/-- Its bytes 9 to 15. -/
def closing (s : Words) (c : UInt64) : UInt64 :=
  if c = 5 then 32 * 4294967296
  else if (c = 6 ∧ get s At.job ≠ 3) ∧ Long s then get s At.first % 256 + 256 * turn (get s At.count)
  else 0

/-- A transfer for the xHCI driver: which of the two endpoints (1 takes data, 2 sends it), and how much. A small one has its place among the
small buffers of the slot, and a larger one has the large buffer, as in `OdoDrive.Xhci.Config.place`. It is handed over with the next time. -/
def order (s : Words) (lane length : UInt64) : Words :=
  let slot := get s At.slot
  let place := if length ≤ 256 then get s At.data + 1024 * slot + 256 + 256 * lane else get s At.data + 65536 * slot
  put (put (put (put (put (put s 64 7) 65 slot) 66 lane) 68 place) 69 length) At.held 1

/-- The command that comes next begins. -/
def start (s : Words) : Words :=
  let c := get s At.command
  let tag := (get s At.tag + 1) % 4294967296
  let want := wanted s c
  let open_ := opening s c
  let way := if Out s c then 0 else 549755813888
  let middle := middle s c
  let closing := closing s c
  let due := later (get s At.now) (get s At.limit)
  let s := put (put (put (put s At.tag tag) At.want want) At.moved 0) At.due due
  let s := put (put (put (put s 32 (0x43425355 + 4294967296 * tag))
    33 (want + way + 281474976710656 * (open_ / 256) + 72057594037927936 * (open_ % 256))) 34 middle) 35 closing
  put (order s 1 31) At.part 1

/-- The open transfer goes to the xHCI driver. -/
def hand (s : Words) : Words :=
  let wrapped := if get s At.part = 1 then 1 else 0
  put (put (put s At.held 0) At.some 1) At.wrapped wrapped

/-! ## Endings -/

/-- The disk breaks the rules, and is given up. -/
def give (s : Words) : Words := put (put s At.stage 2) At.verdict 2

/-- The driver leaves the device alone. -/
def leave (s : Words) : Words := put (put s At.stage 4) At.command 0

/-- What the caller asked for is over. -/
def answer (s : Words) (news detail : UInt64) : Words :=
  put (put (put (put s At.news news) At.detail detail) At.job 0) At.again 1

/-- The disk says how large it is. The driver takes blocks of 512, 1024, 2048 and 4096 bytes. -/
def sized (s : Words) (last size : UInt64) : Words :=
  if (size = 512 ∨ size = 1024 ∨ size = 2048 ∨ size = 4096) ∧ last < 281474976710656 then
    put (put (put (put (put (put s At.size size) At.blocks (last + 1)) At.ready 1) At.news 1) At.verdict 1) At.command 0
  else leave s

/-- Why did that command fail? -/
def why (s : Words) (c : UInt64) : Words := put (put s At.cause c) At.command 3

/-- It is asked again whether the disk is ready, after a while. -/
def retry (s : Words) (wait : UInt64) : Words := put (put s At.rest (later (get s At.now) wait)) At.command 2

/-- The disk said why a command failed. The first two words of what it sent are in the words 18 and 19. The keys 2 and 6 say that there is no
medium, or perhaps another one. -/
def explained (s : Words) : Words :=
  let key := get s 18 / 65536 % 16
  let code := get s 19 / 4294967296 % 65536
  let wait : UInt64 := if key = 6 then 100000 else 1000000
  if get s At.cause = 6 then
    if key = 2 ∨ key = 6 then answer (retry s wait) 3 (key + 256 * code) else answer (put s At.command 0) 3 (key + 256 * code)
  else retry s wait

/-- A command is over. `failed` says what the disk says of it, and `whole` whether all of its data has moved. -/
def concluded (s : Words) (failed : Bool) (whole : Bool) : Words :=
  let c := get s At.command
  let w := get s 18
  if c = 1 then
    -- The lowest five bits are 0 for a disk, and the other three if it is there.
    if failed ∨ get s At.moved < 5 ∨ w % 256 ≠ 0 then leave s else put s At.command 2
  else if c = 2 then if failed then why s 2 else put s At.command 4
  else if c = 3 then
    if failed ∨ get s At.moved < 14 then give s else explained s
  else if c = 4 then
    if failed then why s 4
    else if get s At.moved < 8 then give s
    else if w % 4294967296 = 4294967295 then put s At.command 5
    else sized s (turn (w % 4294967296)) (turn (w / 4294967296))
  else if c = 5 then
    if failed then why s 5
    else if get s At.moved < 12 then give s
    else sized s (4294967296 * turn (w % 4294967296) + turn (w / 4294967296)) (turn (get s 19 % 4294967296))
  else if failed then why s 6
  else if whole then answer (put s At.command 0) 2 0
  else answer (put s At.command 0) 3 8589934592

/-- The answer of the disk is there. It has 13 bytes: `USBS`, the tag, how much is left, and the status. -/
def replied (s : Words) (moved : UInt64) : Words :=
  let a := s 48
  let b := s 49
  let status := b / 4294967296 % 256
  if moved ≠ 13 ∨ a % 4294967296 ≠ 0x53425355 ∨ a / 4294967296 ≠ get s At.tag ∨ 2 ≤ status then give s
  else concluded s (status = 1) (b % 4294967296 = 0 ∧ get s At.moved = get s At.want)

/-- The open transfer is over. -/
def ended (s : Words) (ok : Bool) (moved : UInt64) : Words :=
  let part := get s At.part
  let s := put (put s At.part 0) At.again 1
  if get s At.stage ≠ 1 then s
  else if !ok then give s
  else if part = 1 then
    if moved ≠ 31 then give s
    else if get s At.want = 0 then put (order s 2 13) At.part 3
    else put (order s (if Out s (get s At.command) then 1 else 2) (get s At.want)) At.part 2
  else if part = 2 then
    let a := s 48
    let b := s 49
    let s := put (put (put s At.moved moved) 18 a) 19 b
    put (order s 2 13) At.part 3
  else replied s moved

/-! ## Calls -/

/-- What a disk that is gone, or was given up, still has to say. -/
def bury (s : Words) : Words :=
  if get s At.part ≠ 0 then s
  else if get s At.job ≠ 0 then answer s 3 4294967296
  else if get s At.stage ≠ 3 then s
  else if get s At.ready ≠ 0 then put (put (put s At.news 4) At.ready 0) At.again 1
  else put (put s At.stage 0) At.id 0

/-- It is now this late. -/
def time (s : Words) (now : UInt64) : Words :=
  let now := if now < get s At.now then get s At.now else now
  let s := put s At.now now
  if get s At.stage = 2 ∨ get s At.stage = 3 then
    -- What was not handed over must not go to the next device in this slot.
    bury (if get s At.held ≠ 0 then put (put s At.held 0) At.part 0 else s)
  else if get s At.stage ≠ 1 then s
  else if get s At.part ≠ 0 then if get s At.due ≤ now then give s else if get s At.held ≠ 0 then hand s else s
  else if get s At.command = 0 then s
  else if get s At.command = 2 ∧ get s At.ready ≠ 0 then put (put (put s At.news 4) At.ready 0) At.again 1
  else if get s At.rest ≤ now then hand (start s)
  else s

/-- There is a disk to be used. It is taken if there is none. -/
def plug (s : Words) (id slot : UInt64) : Words :=
  if get s At.stage = 0 ∧ id ≠ 0 then
    put (put (put (put (put (put s At.id id) At.slot (slot % 64)) At.stage 1) At.command 1) At.rest 0) At.taken 1
  else s

/-- The device with this number is gone. -/
def gone (s : Words) (id : UInt64) : Words :=
  if get s At.stage ≠ 0 ∧ get s At.id = id then put s At.stage 3 else s

/-- The xHCI driver has news of a transfer, as in `OdoDrive.Usb.Devices.news`. While a buffer is not free, it is not over. -/
def news (s : Words) (kind key moved : UInt64) : Words :=
  let lane := if get s At.part = 1 ∨ get s At.part = 2 ∧ Out s (get s At.command) then 1 else 2
  if get s At.part = 0 ∨ get s At.held ≠ 0 ∨ key ≠ 4 * get s At.slot + lane ∨ ¬ (kind = 2 ∨ kind = 4 ∨ kind = 5 ∨ kind = 6) then s
  else ended s (kind = 6) moved

/-- The caller wants something: 1 to read, 2 to write and 3 to flush. At most 64 KiB can move at once. -/
def submit (s : Words) (job first count : UInt64) : Words :=
  let blocks := get s At.blocks
  if (get s At.stage = 1 ∧ get s At.ready ≠ 0 ∧ get s At.command = 0 ∧ get s At.part = 0 ∧ get s At.job = 0) ∧
      (job = 3 ∨ (job = 1 ∨ job = 2) ∧ 1 ≤ count ∧ count ≤ 65536 / get s At.size ∧ count ≤ blocks ∧ first ≤ blocks - count) then
    put (put (put (put (put (put (put s At.job job) At.first first) At.count count) At.command 6) At.rest 0) At.news 5) At.again 1
  else put s At.news 6

/-- When there is something to do again, if nothing is heard before. -/
def waits (s : Words) : UInt64 :=
  if get s At.stage ≠ 1 then never
  else if get s At.held ≠ 0 then get s At.now
  else if get s At.part ≠ 0 then get s At.due
  else if get s At.command ≠ 0 then get s At.rest
  else never

/-- A call, in the words from 40 on. 0: the time. 1: a disk, its number and its slot. 2: it is gone. 3: news of a transfer. 4: a request. -/
def step (s : Words) : Words :=
  let kind := s 40
  let a := s 41
  let b := s 42
  let c := s 43
  let s := put (put (put (put (put (put s At.news 0) At.again 0) At.verdict 0) At.taken 0) At.some 0) At.wrapped 0
  let s :=
    if kind = 0 then time s a
    else if kind = 1 then plug s a b
    else if kind = 2 then gone s a
    else if kind = 3 then news s a b c
    else if kind = 4 then submit s a b c
    else s
  put s At.wake (waits s)

/-! ## As a machine -/

/-- Eight bytes as a word, the lowest first. -/
def packed (bytes : Nat → UInt8) (i : Nat) : UInt64 :=
  let b := fun k => (bytes (8 * i + k)).toNat
  UInt64.ofNat (b 0 + 256 * b 1 + 65536 * b 2 + 16777216 * b 3 + 4294967296 * b 4 + 1099511627776 * b 5 + 281474976710656 * b 6 +
    72057594037927936 * b 7)

/-- The words with a call in them. -/
def called (s : Words) (kind a b c : UInt64) : Words := put (put (put (put s 40 kind) 41 a) 42 b) 43 c

/-- And with what a disk sent. -/
def filled (s : Words) (bytes : Nat → UInt8) : Words := fun j => if 48 ≤ j ∧ j < 56 then packed bytes (j - 48) else s j

/-- The words for what the driver is told. -/
def told (s : Words) : Told → Words
  | .time now => called s 0 now 0 0
  | .plug id slot => called s 1 id slot 0
  | .gone id => called s 2 id 0 0
  | .ended out moved bytes =>
    called (filled s bytes) 3 (if moved = none then 5 else 6) (4 * get s At.slot + (if out then 1 else 2)) (moved.getD 0)
  | .wants (.read first count) => called s 4 1 first count
  | .wants (.write first count) => called s 4 2 first count
  | .wants .flush => called s 4 3 0 0

/-- The 31 bytes in the words from 32 on. -/
def bytesOf (s : Words) : List UInt8 := (List.range 31).map fun i => UInt8.ofNat ((s (32 + i / 8)).toNat / 256 ^ (i % 8))

/-- What the caller hears, by its word. -/
def tidingOf (s : Words) : Option Tiding :=
  if get s At.news = 0 then none else if get s At.news = 1 then some (.ready (get s At.size).toNat (get s At.blocks).toNat)
  else if get s At.news = 2 then some .done else if get s At.news = 3 then some .failed else if get s At.news = 4 then some .unready
  else if get s At.news = 5 then some .taken else some .refused

/-- What the driver says, by its words. -/
def says (s : Words) : Says where
  transfer := if get s At.some = 0 then none else
    some ⟨(s 65).toNat, s 66 = 1, (s 69).toNat, if get s At.wrapped = 0 then none else some (bytesOf s)⟩
  tiding := tidingOf s
  took := get s At.taken = 1
  gaveUp := get s At.verdict = 2

/-- The driver of a disk. News that a transfer was accepted, or is over while its buffer is not free, change nothing, and are left out. -/
abbrev store : Store where
  State := Words
  start limit := put (fun _ => 0) At.limit limit
  step s what := (step (told s what), says (step (told s what)))
  wake s := (get s At.wake).toNat

end OdoDrive.Usb.Disk
