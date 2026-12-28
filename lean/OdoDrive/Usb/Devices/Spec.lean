-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Configuration.Spec
import OdoDrive.Usb.Pipes.Spec
import OdoDrive.Usb.Report.Spec

/-!
# The devices of one controller

What the driver does about hubs, keyboards, mice and disks, as one function `step` on the words that it remembers. It
is told what the xHCI driver says: a port changed, some work is over, the controller was started again. It
answers with acts of a user, and with at most one piece of work for the xHCI driver, in the words that
driver takes (`OdoDrive.Xhci.callOf`).

**There is a table of 32 devices,** and each port of the controller owns as many places in it as it may have devices.
So a port can never take the room of another one.

**One device is set up at a time,** in the stages below, and it has a limited time for all of them together.

**News give no work at once.** They change what the driver remembers, and only a call that says the time gives work to
the xHCI driver. So whoever carries messages between the two never has to keep more than one piece of work.

**One place is looked at in a call.** After anything has changed, a round over all 32 places follows, and in each the
driver does what is to be done there. So a call has little work, whatever the devices say.

**A device that is gone is marked first,** and with it everything that was plugged into it, because each place knows
all hubs above it. The round then takes the marked ones out one after the other. What they held goes up, and
the controller gets its slot back. No new device is taken before that is done.

**A device that fails** is taken out in the same way, and then set up again, at most three times without a report in
between. After that it is left alone until it is plugged in again.

**What is served:** devices of the three speeds of USB 2, up to five hubs in a row, at most two keyboards and mice in
one device, and disks. A device that is a keyboard or a mouse is not a disk, too. At the speeds of USB 3 only disks are served, and
only at a port of the controller. Everything else is left alone.

**A disk** gets no work from here once it is set up. The driver says that it can be used, and later that it is gone, and
`OdoDrive.Usb.Disk` does the rest. It says here whether the disk works. The disk is said to be gone before its slot is given back.
-/

namespace OdoDrive.Usb.Devices

/-- What the driver remembers, and what it is told. The tables below say what each word means. -/
abbrev Words := Nat → UInt64

/-- Another value at a place. -/
def put (s : Words) (a v : UInt64) : Words := fun j => if j = a.toNat then v else s j

/-! ## Words that are there once -/

namespace At
/-- The latest time that the driver was told. -/
abbrev now : UInt64 := 0
/-- The places that are marked: each bit is a device that is gone. -/
abbrev gone : UInt64 := 1
/-- The place to look at next. -/
abbrev cursor : UInt64 := 2
/-- How many places this round still has. -/
abbrev left : UInt64 := 3
/-- The work that the xHCI driver has. 0: none. 1: the next stage of a device. 2: the status of a hub's port. 3: a
change of that port is acknowledged. 4: a slot is given back. -/
abbrev busy : UInt64 := 4
/-- The place that it is for. -/
abbrev who : UInt64 := 5
/-- The place of the device that is being set up, plus 1, or 0. -/
abbrev cur : UInt64 := 6
/-- Since when. -/
abbrev since : UInt64 := 7
/-- How many devices there were. -/
abbrev serial : UInt64 := 8
/-- 0: the controller does not run. 1: the xHCI driver has work. 2: it can take work. -/
abbrev up : UInt64 := 9
/-- Of the marked places, those whose device failed. -/
abbrev failed : UInt64 := 10
/-- How many ports there are. -/
abbrev ports : UInt64 := 11
/-- How many devices each may have. -/
abbrev perPort : UInt64 := 12
/-- Where the buffers begin. -/
abbrev data : UInt64 := 13
/-- How long it may take to set up a device. -/
abbrev limit : UInt64 := 14
/-- The ports of the controller at which a device waits to be taken. -/
abbrev wanted : UInt64 := 15
/-- The places that are empty until their device is set up again. -/
abbrev back : UInt64 := 16
/-- Work for the xHCI driver: 13 words from here on. -/
abbrev order : UInt64 := 17
/-- Whether there is something to do at once. -/
abbrev again : UInt64 := 30
/-- When there is something to do again. -/
abbrev wake : UInt64 := 31
/-- How many acts there are. -/
abbrev acts : UInt64 := 32
/-- The number of the device that they come from. -/
abbrev id : UInt64 := 33
/-- Whether that is a keyboard. -/
abbrev typed : UInt64 := 34
/-- Whether there is work for the xHCI driver. -/
abbrev some : UInt64 := 35
/-- Whether disks are served (0 no). -/
abbrev disks : UInt64 := 36
/-- The first keyboard or mouse that a configuration has. -/
abbrev first : UInt64 := 37
/-- The second one. -/
abbrev second : UInt64 := 38
/-- The endpoint of a hub that it has. -/
abbrev tells : UInt64 := 39
/-- The slot and lane of the latest work, as in a ticket. -/
abbrev asked : UInt64 := 40
/-- The place that was searched for last. -/
abbrev found : UInt64 := 41
/-- Whether there is news of a disk. 0: none. 1: it can be used. 2: it is gone. Its number is in word 33. -/
abbrev disk : UInt64 := 42
/-- Its slot. -/
abbrev slot : UInt64 := 43
end At

/-- A word that is there once. -/
def get (s : Words) (a : UInt64) : UInt64 := s a.toNat

/-! ## Words of a device -/

namespace Of
/-- The number of the device, or 0. -/
abbrev id : UInt64 := 0
/-- A bit for its place, and for that of each hub above it. -/
abbrev above : UInt64 := 1
/-- The place of the hub that it is plugged into, plus 1, or 0. -/
abbrev parent : UInt64 := 2
/-- The port of that hub. -/
abbrev port : UInt64 := 3
/-- How far it is. 0: it waits for its turn. 1 to 14: the next stage, as in `perform`. 15: it is ready. 16: it
is left alone. -/
abbrev stage : UInt64 := 4
/-- It is not looked at before this time. -/
abbrev rest : UInt64 := 5
/-- Its slot in the controller, or 0. -/
abbrev slot : UInt64 := 6
/-- Its speed. 1: 12 Mbit/s. 2: 1.5 Mbit/s. 3: 480 Mbit/s. 4 and 5: 5 and 10 Gbit/s. -/
abbrev speed : UInt64 := 7
/-- The way to it: four bits for the port of each hub. -/
abbrev route : UInt64 := 8
/-- The slot and port of the hub that translates for it. -/
abbrev translator : UInt64 := 9
/-- How often it was set up. -/
abbrev tries : UInt64 := 10
/-- The largest packet of its control endpoint. -/
abbrev packet : UInt64 := 11
/-- Whether it is a hub. -/
abbrev hub : UInt64 := 12
/-- How many ports that has. -/
abbrev count : UInt64 := 13
/-- How long it thinks before it translates. -/
abbrev think : UInt64 := 14
/-- The number of its configuration. -/
abbrev value : UInt64 := 15
/-- Its first endpoint, as `Boot.word`. -/
abbrev first : UInt64 := 16
/-- Its second one. -/
abbrev second : UInt64 := 17
/-- What its first function holds, as `keysOf` or `buttonsOf` reads it. For a disk, whether it was said that it can be used. -/
abbrev held : UInt64 := 18
/-- What its second one holds. -/
abbrev held2 : UInt64 := 19
/-- Whether its first endpoint has to be asked (1) or was asked (2). -/
abbrev lane : UInt64 := 20
/-- So for the second one. -/
abbrev lane2 : UInt64 := 21
/-- Of a hub: the ports that have news. -/
abbrev changes : UInt64 := 22
/-- Of a hub: the port to look at next, and 256 times the change of it that has to be acknowledged. -/
abbrev look : UInt64 := 23
end Of

/-- Where a word of a device is. -/
def place (i f : UInt64) : UInt64 := 128 + 24 * (i % 32) + f

/-- A word of a device. -/
def of (s : Words) (i f : UInt64) : UInt64 := s (place i f).toNat

/-- Another word of it. -/
def give (s : Words) (i f v : UInt64) : Words := put s (place i f) v

/-- The number of a port of the controller. -/
def portNumber (s : Words) (p : UInt64) : UInt64 := s (64 + p % 32).toNat

/-- The latest status of a port of the controller. -/
def portStatus (s : Words) (p : UInt64) : UInt64 := s (96 + p % 32).toNat

/-- The place of the device that has a slot, plus 1, or 0. -/
def holder (s : Words) (slot : UInt64) : UInt64 := s (960 + slot % 64).toNat

/-- Another one. -/
def hold (s : Words) (slot v : UInt64) : Words := put s (960 + slot % 64) v

/-- The bytes that a device sent, of which there are at most 512. -/
def sent (s : Words) (count : UInt64) : List UInt8 :=
  (List.range (min count.toNat 512)).map fun i => byteOf (s (896 + i / 8)) (i % 8)

/-! ## Small things -/

/-- A time that never comes. -/
abbrev never : UInt64 := 0xffffffffffffffff

/-- So long after a time. -/
def later (time wait : UInt64) : UInt64 := if never - wait < time then never else time + wait

/-- The bit of a place. -/
def one (i : UInt64) : UInt64 := 1 <<< (i % 32)

/-- Whether a mask has the bit of a place. -/
def has (mask i : UInt64) : Bool := mask &&& one i ≠ 0

/-- A mask without the bit of a place. -/
def drop (mask i : UInt64) : UInt64 := if has mask i then mask - one i else mask

/-- Whether a device, or a hub above it, is marked as gone. -/
def dying (s : Words) (i : UInt64) : Bool := of s i Of.above &&& get s At.gone ≠ 0

/-- Whether a place is taken. -/
def used (s : Words) (i : UInt64) : Bool := of s i Of.id ≠ 0 || has (get s At.back) i

/-- A new round over all places begins. -/
def restart (s : Words) : Words := put s At.left 32

/-- There is something to do at this time. -/
def soon (s : Words) (t : UInt64) : Words := if t < get s At.wake then put s At.wake t else s

/-- The device is gone. -/
def lose (s : Words) (i : UInt64) : Words :=
  restart (put (put s At.gone (get s At.gone ||| one i)) At.failed (drop (get s At.failed) i))

/-- The device failed. It goes, and comes back. -/
def fail (s : Words) (i : UInt64) : Words :=
  restart (put (put s At.gone (get s At.gone ||| one i)) At.failed (get s At.failed ||| one i))

/-- The first place for which something holds, or 32. -/
def search (p : UInt64 → Bool) : UInt64 := (((List.range 32).find? fun i => p i.toUInt64).getD 32).toUInt64

/-- The place of the device at a port of a hub, or at port `p` of the controller, or 32. -/
def find (s : Words) (p parent port : UInt64) : UInt64 :=
  search fun i => i / get s At.perPort = p && (used s i && (!dying s i && (of s i Of.parent = parent && of s i Of.port = port)))

/-- A free place of a port of the controller, or 32. -/
def unused (s : Words) (p : UInt64) : UInt64 := search fun i => i / get s At.perPort = p && !used s i

/-! ## Work for the xHCI driver -/

/-- Gives it some work. `key` is what its ticket will say about slot and lane. -/
def order (s : Words) (key what a b c d e : UInt64) : Words :=
  put (put (put (put (put (put (put (put s 17 what) 18 a) 19 b) 20 c) 21 d) 22 e) At.asked key) At.some 1

/-- The eight bytes that begin a control transfer. -/
def setup (type request value index length : UInt64) : UInt64 :=
  type + 256 * request + 65536 * value + 4294967296 * index + 281474976710656 * length

/-- A control transfer without data. -/
def control (s : Words) (slot q : UInt64) : Words := order s (4 * slot) 5 slot 0 q 0 0

/-- One that reads. -/
def fetch (s : Words) (slot q length : UInt64) : Words :=
  order s (4 * slot) 6 slot 0 q (get s At.data + 1024 * slot) length

/-- The device is asked for its next report. -/
def listen (s : Words) (i lane : UInt64) : Words :=
  let slot := of s i Of.slot
  let packet := (if lane = 1 then of s i Of.first else of s i Of.second) / 4294967296 % 2048
  give (order s (4 * slot + lane) 7 slot lane 0 (get s At.data + 1024 * slot + 256 + 256 * lane) (if packet < 256 then packet else 256))
    i (if lane = 1 then Of.lane else Of.lane2) 2

/-- The number that the controller has for an endpoint which sends. -/
def index (f : UInt64) : UInt64 := if f = 0 then 0 else 2 * (f / 65536 % 16) + 1

/-- Whether an endpoint is one of a disk. -/
def store (f : UInt64) : Bool := f / 512 % 2 = 1

/-- What the controller has to know of an endpoint: its largest packet, from bit 16 on its kind, and from bit 24 on how many packets
more it takes at once, which only the speeds of USB 3 have. -/
def ability (f kind speed : UInt64) : UInt64 :=
  f / 4294967296 % 2048 + 65536 * kind + 16777216 * (if 4 ≤ speed then f / 281474976710656 % 16 else 0)

/-- A command for the device, with what the controller has to know about it. With `all`, that is its endpoints too.
Each that sends reports is asked every 2 ^ 6 times 125 microseconds, which is 8 ms. A disk's first endpoint takes data, and its number is one less. -/
def command (s : Words) (kind i : UInt64) (all : Bool) : Words :=
  let first := if all then of s i Of.first else 0
  let second := if all then of s i Of.second else 0
  let disk := store first
  let index1 := if disk then index first - 1 else index first
  let top := if index1 < index second then index second else index1
  let slot := of s i Of.slot
  let p := i / get s At.perPort
  let s := order s 0 4 kind slot
    (of s i Of.route % 1048576 + 1048576 * of s i Of.speed + 67108864 * (if all then of s i Of.hub else 0) +
      134217728 * (if top = 0 then 1 else top))
    (65536 * portNumber s p + 16777216 * (if all then of s i Of.count else 0))
    (of s i Of.translator + 65536 * (if all then of s i Of.think else 0))
  let every := if disk then 0 else 6
  put (put (put (put (put (put (put s 23 (of s i Of.packet)) 24 index1) 25 every) 26 (ability first (if disk then 2 else 7) (of s i Of.speed)))
    27 (index second)) 28 every) 29 (ability second (if disk then 6 else 7) (of s i Of.speed))

/-- Notes what the work is for. -/
def busied (s : Words) (work i : UInt64) : Words := put (put s At.busy work) At.who i

/-- The next stage of a device begins. -/
def perform (s : Words) (i : UInt64) : Words :=
  let stage := of s i Of.stage
  let slot := of s i Of.slot
  let hub := of s (of s i Of.parent - 1) Of.slot
  let port := of s i Of.port
  let s :=
    -- 1: its port is reset.
    if stage = 1 then
      if of s i Of.parent = 0 then order s 0 3 (i / get s At.perPort) 0 0 0 0 else control s hub (setup 0x23 3 4 port 0)
    -- 2: the hub says whether that is over.
    else if stage = 2 then fetch s hub (setup 0xa3 0 0 port 4) 4
    -- 3: it gets a slot. 4: it gets an address.
    else if stage = 3 then order (command s 9 i false) 0 4 9 0 0 0 0
    else if stage = 4 then command s 11 i false
    -- 5: it says what it is. 6: the controller learns the size of its packets.
    else if stage = 5 then fetch s slot (setup 0x80 6 0x100 0 8) 8
    else if stage = 6 then command s 13 i false
    -- 7: it says what it has.
    else if stage = 7 then fetch s slot (setup 0x80 6 0x200 0 512) 512
    -- 8 and 11: the controller learns its endpoints. 9: the device is switched on.
    else if stage = 8 ∨ stage = 11 then command s 12 i true
    else if stage = 9 then control s slot (setup 0 9 (of s i Of.value) 0 0)
    -- 10: a hub says how many ports it has. 12: one of them gets power.
    else if stage = 10 then fetch s slot (setup 0xa0 6 0x2900 0 8) 8
    else if stage = 12 then control s slot (setup 0x23 3 8 (of s i Of.look) 0)
    -- 13 and 14: a keyboard or a mouse is told to speak the boot protocol.
    else if stage = 13 then control s slot (setup 0x21 11 0 (of s i Of.first % 256) 0)
    else control s slot (setup 0x21 11 0 (of s i Of.second % 256) 0)
  busied s 1 i

/-! ## New devices -/

/-- How many hubs a way goes through. -/
def tier (route : UInt64) : UInt64 :=
  if route = 0 then 0 else if route < 16 then 1 else if route < 256 then 2 else if route < 4096 then 3
  else if route < 65536 then 4 else 5

/-- The way to a port of a hub that is itself at the end of a way. -/
def through (route port : UInt64) : UInt64 := route + port <<< (4 * tier route)

/-- A device appears at a place. -/
def create (s : Words) (i parent port tries : UInt64) : Words :=
  let above := if parent = 0 then one i else of s (parent - 1) Of.above ||| one i
  let route := if parent = 0 then 0 else through (of s (parent - 1) Of.route) port
  let serial := get s At.serial + 1
  let s := put (put s At.serial serial) At.back (drop (get s At.back) i)
  let s := give (give (give (give s i Of.id serial) i Of.above above) i Of.parent parent) i Of.port port
  let s := give (give (give (give s i Of.stage (if tries < 3 then 0 else 16)) i Of.rest 0) i Of.slot 0) i Of.speed 0
  let s := give (give (give (give s i Of.route route) i Of.translator 0) i Of.tries tries) i Of.packet 0
  let s := give (give (give (give s i Of.hub 0) i Of.count 0) i Of.think 0) i Of.value 0
  let s := give (give (give (give s i Of.first 0) i Of.second 0) i Of.held 0) i Of.held2 0
  let s := give (give (give (give s i Of.lane 0) i Of.lane2 0) i Of.changes 0) i Of.look 0
  restart s

/-- So many devices may there be. -/
abbrev most : UInt64 := 0x4000000000000000

/-! ## Answers -/

/-- The device goes on with this stage, after some time. -/
def goes (s : Words) (i stage wait : UInt64) : Words :=
  give (give s i Of.stage stage) i Of.rest (later (get s At.now) wait)

/-- The driver has set it up, and will ask its endpoints, unless it is a disk. All ports of a hub are looked at once. -/
def ready (s : Words) (i : UInt64) : Words :=
  let disk := store (of s i Of.first)
  let s := give (give s i Of.lane (if disk then 0 else 1)) i Of.lane2 (if disk ∨ of s i Of.second = 0 then 0 else 1)
  let s := if of s i Of.hub = 0 then s
    else give (give s i Of.changes ((2 <<< (of s i Of.count % 16)) - 2)) i Of.look 1
  goes (put s At.cur 0) i 15 0

/-- The driver leaves the device alone. -/
def leave (s : Words) (i : UInt64) : Words := goes (put s At.cur 0) i 16 0

/-- A new speed, with what follows from it. A device of an older speed behind a hub of 480 Mbit/s needs a translator. -/
def quick (s : Words) (i speed : UInt64) : Words :=
  let parent := of s i Of.parent
  let hub := parent - 1
  let translator := if parent = 0 ∨ 3 ≤ speed then 0
    else if of s hub Of.speed = 3 then of s hub Of.slot + 256 * of s i Of.port
    else of s hub Of.translator
  give (give (give s i Of.speed speed) i Of.translator translator) i Of.packet (if 4 ≤ speed then 512 else if speed = 3 then 64 else 8)

/-- Whether an endpoint for data in bulk has the largest packet that its speed asks for. -/
def suits (f speed : UInt64) : Bool :=
  let packet := f / 4294967296 % 2048
  if 4 ≤ speed then packet = 1024 else if speed = 3 then packet = 512 else packet ≤ 64

/-- The device may be a disk. If it is none, it is left alone. -/
def stored (s : Words) (i moved : UInt64) : Words :=
  let p := readPipes (sent s moved)
  let s := put (put s At.first p.out) At.second p.into
  let speed := of s i Of.speed
  if get s At.disks = 0 ∨ get s At.first = 0 ∨ get s At.second = 0 ∨ suits (get s At.first) speed = false ∨ suits (get s At.second) speed = false then
    leave s i
  else goes (give (give s i Of.first (get s At.first)) i Of.second (get s At.second)) i 8 0

/-- What a device says of its configuration. -/
def configured (s : Words) (i moved : UInt64) : Words :=
  let w := s 896
  let bytes := sent s moved
  let s := put (put (put s At.first (bootWord bytes 0)) At.second (bootWord bytes 1)) At.tells (readHub bytes)
  if moved < 9 ∨ w % 256 < 9 ∨ w / 256 % 256 ≠ 2 then fail s i
  else
    let s := give s i Of.value (w / 1099511627776 % 256)
    if of s i Of.hub ≠ 0 then
      if get s At.tells = 0 then leave s i else goes (give s i Of.first (get s At.tells)) i 9 0
    else if get s At.first = 0 ∨ 4 ≤ of s i Of.speed then stored s i moved
    else goes (give (give s i Of.first (get s At.first)) i Of.second (get s At.second)) i 8 0

/-- A stage of the device is over. `granted` is the slot that the controller gave last. -/
def advance (s : Words) (i moved granted : UInt64) : Words :=
  let stage := of s i Of.stage
  let w := s 896
  if stage = 1 then
    if of s i Of.parent = 0 then
      let speed := portStatus s (i / get s At.perPort) / 1024 % 16
      if 1 ≤ speed ∧ (speed ≤ 3 ∨ speed ≤ 5 ∧ get s At.disks ≠ 0) then goes (quick s i speed) i 3 50000 else leave s i
    else goes s i 2 20000
  else if stage = 2 then
    -- Bit 4 says that the port is still being reset, and bit 1 that the device can be used.
    if moved < 4 then fail s i
    else if w / 16 % 2 = 1 then goes s i 2 10000
    else if w / 2 % 2 = 0 then fail s i
    else goes (quick s i (if w / 512 % 2 = 1 then 2 else if w / 1024 % 2 = 1 then 3 else 1)) i 3 20000
  else if stage = 3 then goes (hold (give s i Of.slot granted) granted (i % 32 + 1)) i 4 0
  else if stage = 4 then goes s i 5 10000
  else if stage = 5 then
    let packet := w / 72057594037927936
    -- At the speeds of USB 3 the size is always 512, and the device says 9, since 2 ^ 9 is that.
    if 4 ≤ of s i Of.speed then
      if moved < 8 ∨ w / 256 % 256 ≠ 1 ∨ packet ≠ 9 then fail s i
      else if w / 4294967296 % 256 = 9 then leave s i
      else goes s i 7 0
    else if moved < 8 ∨ w / 256 % 256 ≠ 1 ∨ (packet ≠ 8 ∧ packet ≠ 16 ∧ packet ≠ 32 ∧ packet ≠ 64) then fail s i
    else
      let old := of s i Of.packet
      goes (give (give s i Of.packet packet) i Of.hub (if w / 4294967296 % 256 = 9 then 1 else 0)) i (if packet = old then 7 else 6) 0
  else if stage = 6 then goes s i 7 0
  else if stage = 7 then configured s i moved
  else if stage = 8 then goes s i 9 0
  else if stage = 9 then
    if of s i Of.hub = 0 ∧ store (of s i Of.first) = true then ready s i
    else goes s i (if of s i Of.hub = 0 then 13 else 10) 0
  else if stage = 10 then
    let count := w / 65536 % 256
    if moved < 8 ∨ count = 0 then leave s i
    else goes (give (give (give s i Of.count (if count < 15 then count else 15)) i Of.think (w / 536870912 % 4)) i Of.look 1) i 11 0
  else if stage = 11 then goes s i 12 0
  else if stage = 12 then
    let n := of s i Of.look
    if n < of s i Of.count then goes (give s i Of.look (n + 1)) i 12 0 else ready s i
  else if stage = 13 ∧ of s i Of.second ≠ 0 then goes s i 14 0
  else ready s i

/-- The number of the lowest of five bits. -/
def lowest (c : UInt64) : UInt64 :=
  if c % 2 = 1 then 0 else if c / 2 % 2 = 1 then 1 else if c / 4 % 2 = 1 then 2 else if c / 8 % 2 = 1 then 3 else 4

/-- The port of the hub has no news any more. -/
def seen (s : Words) (h port : UInt64) : Words := give s h Of.changes (drop (of s h Of.changes) port)

/-- A hub has said how one of its ports is. In the word, bit 0 is a device, bit 1 that it can be used, and the bits 16
to 20 are changes. The driver acknowledges them one after the other and asks again. What it then hears has no
change left, and only that decides whether a device is taken. -/
def heard (s : Words) (h moved : UInt64) : Words :=
  let w := s 896
  let port := of s h Of.look % 16
  let child := find s (h / get s At.perPort) (h % 32 + 1) port
  let change := w / 65536 % 32
  let s := put s At.found child
  let s := give s h Of.rest (later (get s At.now) 1000)
  if moved < 4 then fail s h
  else if change ≠ 0 then
    let s := if change % 2 = 1 ∧ child < 32 then lose s child else s
    give s h Of.look (port + 256 * (16 + lowest change))
  else if w % 2 = 0 then seen (if child < 32 then lose s child else s) h port
  else if child < 32 then
    let stage := of s child Of.stage
    if 3 ≤ stage ∧ stage ≤ 15 ∧ w / 2 % 2 = 0 then lose s child else seen s h port
  else if get s At.gone ≠ 0 then s
  else if 5 ≤ tier (of s h Of.route) ∨ most ≤ get s At.serial then seen s h port
  else
    let i := unused s (h / get s At.perPort)
    let s := put s At.found i
    if i < 32 then seen (create s i (h % 32 + 1) port 0) h port
    -- There is no room. The port is looked at again after a second.
    else give s h Of.rest (later (get s At.now) 1000000)

/-- The place of the device whose control endpoint the open work uses. For the first two stages it is that of the hub. -/
def target (s : Words) : UInt64 :=
  let i := get s At.who
  let stage := of s i Of.stage
  if get s At.busy = 1 ∧ (stage = 1 ∨ stage = 2) ∧ of s i Of.parent ≠ 0 then of s i Of.parent - 1 else i

/-- The open work is over. -/
def answered (s : Words) (ok : Bool) (moved granted : UInt64) : Words :=
  let work := get s At.busy
  let i := get s At.who
  let blame := target s
  let s := restart (put s At.busy 0)
  if work = 0 then s
  else if work = 4 then give (hold s (of s i Of.slot) 0) i Of.slot 0
  else if dying s i then
    if work = 1 ∧ of s i Of.stage = 3 ∧ ok then hold (give s i Of.slot granted) granted (i % 32 + 1) else s
  else if !ok then fail s blame
  else if work = 1 then advance s i moved granted
  else if work = 2 then heard s i moved
  else give s i Of.rest (later (get s At.now) 1000)

/-- Writes acts, and who did them. -/
def tell (s : Words) (i : UInt64) (typed : Bool) (acts : List Act) : Words := fun j =>
  if j = 32 then acts.length.toUInt64
  else if j = 33 then of s i Of.id
  else if j = 34 then (if typed then 1 else 0)
  else if 1024 ≤ j then ((acts[j - 1024]?).map Act.word).getD (s j) else s j

/-- A keyboard or a mouse has sent a report. The place of what it holds is `at_`. The next look is at this device, and
asks it for the next one. -/
def report (s : Words) (i lane moved : UInt64) : Words :=
  let f := if lane = 1 then of s i Of.first else of s i Of.second
  let at_ := if lane = 1 then Of.held else Of.held2
  let old := of s i at_
  let w := s 896
  let s :=
    if f / 256 % 2 = 1 then
      let new := if moved < 8 ∨ Unsure w then old else pressed w
      give (tell s i true (keyChanges old new)) i at_ new
    else
      let new := if moved < 3 then old else w % 8
      give (tell s i false (buttonChanges old new ++ if moved < 3 then [] else moveWord w)) i at_ new
  restart (put (give (give s i Of.tries 0) i (if lane = 1 then Of.lane else Of.lane2) 1) At.cursor (i % 32))

/-- A disk works, so a later failure is a first one. -/
def praised (s : Words) (i : UInt64) : Words := if dying s i then s else give s i Of.tries 0

/-- An endpoint has news. Those of a disk are only looked at to see whether it failed. -/
def reported (s : Words) (i lane : UInt64) (ok : Bool) (moved : UInt64) : Words :=
  if dying s i then s
  else if !ok then fail s i
  else if of s i Of.hub ≠ 0 then
    let news := if moved = 0 then 0 else if moved = 1 then s 896 % 256 else s 896 % 65536
    let all := (2 <<< (of s i Of.count % 16)) - 2
    restart (give (give (give s i Of.changes (of s i Of.changes ||| (news &&& all))) i Of.lane 1) i Of.tries 0)
  else if store (of s i Of.first) then s
  else report s i lane moved

/-- The device from which this news comes: its place, or 32. -/
def speaker (s : Words) (kind ticket : UInt64) : UInt64 :=
  let key := if kind = 2 then get s At.asked else ticket % 256
  if key % 4 = 0 then target s
  else if holder s (key / 4) = 0 then 32 else holder s (key / 4) - 1

/-- The xHCI driver has news, as that driver's own words say it. 2: the work was not taken. 3 and 5: it failed. 6: it is
done. Two more are what `OdoDrive.Usb.Disk` says of a disk. 16: it works. 17: it failed. -/
def news (s : Words) (kind ticket moved granted : UInt64) : Words :=
  let key := if kind = 2 then get s At.asked else ticket % 256
  if kind = 2 ∨ kind = 3 ∨ kind = 5 ∨ kind = 6 ∨ kind = 16 ∨ kind = 17 then
    if key % 4 = 0 then if kind = 16 ∨ kind = 17 then s else answered s (kind = 6) moved granted
    else if holder s (key / 4) = 0 then s
    else if kind = 16 then praised s (holder s (key / 4) - 1)
    else reported s (holder s (key / 4) - 1) (key % 4) (kind = 6) moved
  else s

/-! ## Ports of the controller -/

/-- A port of the controller has this status. In it, bit 0 is a device, bit 1 that it can be used, and bit 17 that
another one was plugged in. -/
def port (s : Words) (p status : UInt64) : Words :=
  if get s At.ports ≤ p then s
  else
    let s := restart (put s (96 + p % 32) status)
    let i := find s p 0 0
    let s := put s At.found i
    let stage := of s i Of.stage
    let new := status % 2 = 0 ∨ status / 131072 % 2 = 1
    let unusable := 3 ≤ stage ∧ stage ≤ 15 ∧ status / 2 % 2 = 0
    let wanted := if status % 2 = 1 then drop (get s At.wanted) p ||| one p else drop (get s At.wanted) p
    if i < 32 then if new ∨ unusable then put (lose s i) At.wanted wanted else s
    else put s At.wanted wanted

/-- The xHCI driver runs, or not. When the controller stands still, all devices are gone. -/
def controller (s : Words) (phase work : UInt64) : Words :=
  let up := if phase ≠ 5 then 0 else if work = 0 then 2 else 1
  let old := get s At.up
  let s := put s At.up up
  if up = 0 ∧ old ≠ 0 then restart (put (put (put s At.gone 0xffffffff) At.failed 0) At.wanted 0)
  else if up = 2 ∧ old ≠ 2 then restart s
  else s

/-! ## Rounds -/

/-- On to the next place. After the last one there is more to do if a device was marked. -/
def next (s : Words) : Words :=
  let left := get s At.left - 1
  put (put (put s At.cursor ((get s At.cursor + 1) % 32)) At.left left) At.again (if left = 0 ∧ get s At.gone = 0 then 0 else 1)

/-- There is more to do at this place. -/
def stay (s : Words) : Words := put s At.again 1

/-- Says of a disk that it can be used (1), or that it is gone (2), and notes that. -/
def announce (s : Words) (i what : UInt64) : Words :=
  stay (give (put (put (put s At.disk what) At.id (of s i Of.id)) At.slot (of s i Of.slot)) i Of.held (if what = 1 then 1 else 0))

/-- Takes out a device that is gone, step by step. -/
def bury (s : Words) (i : UInt64) : Words :=
  if of s i Of.held ≠ 0 ∧ store (of s i Of.first) = true then announce s i 2
  else if of s i Of.held ≠ 0 ∨ of s i Of.held2 ≠ 0 then
    let second := of s i Of.held = 0
    let f := if second then of s i Of.second else of s i Of.first
    let at_ := if second then Of.held2 else Of.held
    let old := of s i at_
    stay (give (tell s i (f / 256 % 2 = 1) (if f / 256 % 2 = 1 then keyChanges old 0 else buttonChanges old 0)) i at_ 0)
  -- The open work may be to get a slot for it.
  else if get s At.busy ≠ 0 ∧ get s At.who = i then put s At.again 0
  else if of s i Of.slot ≠ 0 then
    -- The controller gets the slot back as soon as it can take work.
    if get s At.busy = 0 ∧ get s At.up = 2 then stay (busied (command s 10 i false) 4 i) else put s At.again 0
  else
    let again := of s i Of.id ≠ 0 && has (get s At.failed) i || has (get s At.back) i
    let back := if again && of s i Of.above &&& get s At.gone = one i then drop (get s At.back) i ||| one i
      else drop (get s At.back) i
    let s := if get s At.cur = i % 32 + 1 then put s At.cur 0 else s
    next (give (put s At.back back) i Of.id 0)

/-- Looks at a hub. -/
def nurse (s : Words) (i : UInt64) : Words :=
  let look := of s i Of.look
  let port := look % 16
  let slot := of s i Of.slot
  if get s At.now < of s i Of.rest then next (soon s (of s i Of.rest))
  else if look / 256 ≠ 0 then stay (busied (control (give s i Of.look port) slot (setup 0x23 1 (look / 256) port 0)) 3 i)
  else if has (of s i Of.changes) port then stay (busied (fetch s slot (setup 0xa3 0 0 port 4) 4) 2 i)
  else stay (give s i Of.look (if 15 ≤ port then 1 else port + 1))

/-- Looks at a place whose device is not marked. -/
def visit (s : Words) (i : UInt64) : Words :=
  let gone := get s At.gone
  if of s i Of.id = 0 then
    if gone = 0 ∧ has (get s At.back) i ∧ get s At.serial < most then
      stay (create s i (of s i Of.parent) (of s i Of.port) (of s i Of.tries + 1))
    else next s
  else
    let stage := of s i Of.stage
    let free := get s At.busy = 0 ∧ get s At.up = 2
    if stage = 0 then
      if gone = 0 ∧ get s At.cur = 0 then
        stay (goes (put (put s At.cur (i % 32 + 1)) At.since (get s At.now)) i 1 100000)
      else next s
    else if stage < 15 then
      if get s At.cur ≠ i % 32 + 1 then next s
      else
        let s := soon s (later (get s At.since) (get s At.limit))
        if get s At.now < of s i Of.rest then next (soon s (of s i Of.rest))
        else if free then stay (perform s i)
        else next s
    else if stage = 15 ∧ get s At.up ≠ 0 then
      if store (of s i Of.first) = true ∧ of s i Of.held = 0 then announce s i 1
      else if of s i Of.lane = 1 ∧ (of s i Of.hub = 0 ∨ of s i Of.changes = 0) then stay (listen s i 1)
      else if of s i Of.lane2 = 1 then stay (listen s i 2)
      else if (of s i Of.hub ≠ 0 ∧ of s i Of.changes ≠ 0) ∧ gone = 0 ∧ free then nurse s i
      else next s
    else next s

/-- Looks at a port of the controller at which a device waits, and at the place with the same number. -/
def welcome (s : Words) (p : UInt64) : Words :=
  let known := find s p 0 0
  let s := put s At.found known
  if known < 32 ∨ most ≤ get s At.serial then stay (put s At.wanted (drop (get s At.wanted) p))
  else
    let i := unused s p
    let s := put s At.found i
    if i < 32 then stay (create (put s At.wanted (drop (get s At.wanted) p)) i 0 0 0)
    else visit s p

/-- Looks at one place. -/
def tend (s : Words) (i : UInt64) : Words :=
  if dying s i then bury s i
  else if (get s At.gone = 0 ∧ i < get s At.ports) ∧ has (get s At.wanted) i then welcome s i
  else visit s i

/-- It is now this late. -/
def time (s : Words) (now : UInt64) : Words :=
  let now := if now < get s At.now then get s At.now else now
  let s := put s At.now now
  let cur := get s At.cur
  if cur ≠ 0 ∧ dying s (cur - 1) = false ∧ later (get s At.since) (get s At.limit) ≤ now then stay (fail s (cur - 1))
  else
    let s := if get s At.wake ≤ now then restart (put s At.wake never) else s
    if get s At.left ≠ 0 then tend s (get s At.cursor)
    -- The round is over, so nothing that is marked is left.
    else if get s At.gone ≠ 0 then stay (restart (put (put s At.gone 0) At.failed 0))
    else put s At.again 0

/-! ## One call -/

/-- A call, in the words from 48 on. 0: the time. 1: a port and its status. 2: news of the xHCI driver, with the slot
that the controller gave last. 3: that driver's phase and open work. -/
def step (s : Words) : Words :=
  let a := s 49
  let b := s 50
  let s := put (put (put (put s At.again 0) At.acts 0) At.some 0) At.disk 0
  if s 48 = 0 then time s a
  else if s 48 = 1 then stay (port s a b)
  else if s 48 = 2 then stay (news s a b (s 51) (s 52))
  else if s 48 = 3 then stay (controller s a b)
  else s

/-! ## As one of the machines of the promises -/

/-- An act from its word. -/
def actOf (w : UInt64) : Act :=
  if w / 65536 = 1 then .move (byteOf w 0).toInt8.toInt (byteOf w 1).toInt8.toInt
  else if w / 256 = 2 then .down (byteOf w 0) else .up (byteOf w 0)

/-- The acts that a call left, each with its device. -/
def told (s : Words) : List (Nat × Act) :=
  (List.range (get s At.acts).toNat).map fun i => ((get s At.id).toNat, actOf (s (1024 + i)))

/-- The words of a call, and what a device sent. -/
def calling (s : Words) (kind : UInt64) (call data : List Nat) : Words := fun j =>
  if j = 48 then kind
  else if 49 ≤ j ∧ j < 53 then .ofNat (call.getD (j - 49) 0)
  else if 896 ≤ j ∧ j < 960 then .ofNat (data.getD (j - 896) 0)
  else s j

/-- Whether the driver serves the device at this place. -/
def serving (s : Words) (i : UInt64) : Bool := of s i Of.id ≠ 0 && !dying s i

/-- The device at a place. -/
def deviceAt (s : Words) (i : UInt64) : Device where
  id := (of s i Of.id).toNat
  hub := if of s i Of.parent = 0 then none else some (of s (of s i Of.parent - 1) Of.id).toNat
  port := (i / get s At.perPort).toNat

/-- The places. -/
def places : List UInt64 := (List.range 32).map (·.toUInt64)

/-- How the devices start: nothing is known but the ports, how many devices each may have, where the buffers are,
the time that a device gets, and whether disks are served. -/
def Fresh (perPort limit : Nat) (s : Words) : Prop :=
  (get s At.ports).toNat ≤ 32 ∧ 1 ≤ perPort ∧ (get s At.ports).toNat * perPort ≤ 32 ∧
    (get s At.perPort).toNat = perPort ∧ (get s At.limit).toNat = limit ∧
    ∀ j, j ∉ [11, 12, 13, 14, 36] → ¬ (64 ≤ j ∧ j < 96) → s j = 0

/-- The devices of a controller. News of the xHCI driver are heard as news of the device that they are about: the first
four numbers are the words of the call, and the others are what the device sent. -/
abbrev machine (perPort limit : Nat) : Machine where
  State := Words
  start := Fresh perPort limit
  hear s d what :=
    let s' := calling s 2 what (what.drop 4)
    let i := speaker s (s' 49) (s' 50)
    if i < 32 ∧ (of s i Of.id).toNat = d then (step s', told (step s')) else (s, [])
  port s p what :=
    if p < 32 then
      let s' := step (calling s 1 (p :: what) [])
      (s', told s')
    else (s, [])
  time s now :=
    let s' := step (calling s 0 [min now (2 ^ 64 - 1)] [])
    (s', told s')
  controller s what := step (calling s 3 what [])
  serves s := (places.filter (serving s)).map (deviceAt s)
  setting s :=
    let cur := get s At.cur
    if cur ≠ 0 ∧ dying s (cur - 1) = false then
      some ((of s (cur - 1) Of.id).toNat, (get s At.since).toNat) else none
  view s d := (places.filter fun i => (of s i Of.id).toNat = d).flatMap fun i =>
    (List.range 24).map fun f => (s ((place i 0).toNat + f)).toNat
  -- Not while a device is about to leave or to come back: then the driver looks at the port again.
  full s p := p < (get s At.ports).toNat && (unused s p.toUInt64 = 32 && (get s At.gone = 0 && get s At.back = 0))

end OdoDrive.Usb.Devices
