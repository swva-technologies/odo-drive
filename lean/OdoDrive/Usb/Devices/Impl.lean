-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Pipes.Impl

/-!
# The devices of one controller: the core

The code that runs. It follows `OdoDrive.Usb.Devices.Spec` line by line, and the tables there say what each word means. The
only loops are the two searches for a place, the reader of a configuration and the writers of acts.
-/

namespace OdoDrive.Core.Usb

/-- A word that is there once. -/
@[inline] def word (m : M) (a : UInt64) (h : a.toNat < 1056 := by decide) : UInt64 := m.get a h

/-- Another value there. -/
@[inline] def put (m : M) (a v : UInt64) (h : a.toNat < 1056 := by decide) : M := m.set a v h

theorem of_place (i : UInt64) {f : UInt64} (h : f.toNat < 24) :
    (128 + 24 * (i % 32) + f).toNat = 128 + 24 * (i.toNat % 32) + f.toNat := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]; omega

/-- A word of a device. -/
@[inline] def of (m : M) (i f : UInt64) (h : f.toNat < 24 := by decide) : UInt64 :=
  m.get (128 + 24 * (i % 32) + f) (by rw [of_place i h]; simp; omega)

/-- Another word of it. -/
@[inline] def give (m : M) (i f v : UInt64) (h : f.toNat < 24 := by decide) : M :=
  m.set (128 + 24 * (i % 32) + f) v (by rw [of_place i h]; simp; omega)

theorem small_place (b i : UInt64) {n : UInt64} (hb : b.toNat ≤ 960) (h0 : 0 < n.toNat) (h : n.toNat ≤ 64) :
    (b + i % n).toNat = b.toNat + i.toNat % n.toNat ∧ b.toNat + i.toNat % n.toNat < 1056 := by
  have := Nat.mod_lt i.toNat h0
  simp only [UInt64.toNat_add, UInt64.toNat_mod]; omega

/-- The number of a port of the controller. -/
@[inline] def portNumber (m : M) (p : UInt64) : UInt64 :=
  m.get (64 + p % 32) (by have := small_place 64 p (n := 32) (by decide) (by decide) (by decide); rw [this.1]; exact this.2)

/-- The latest status of a port of the controller. -/
@[inline] def portStatus (m : M) (p : UInt64) : UInt64 :=
  m.get (96 + p % 32) (by have := small_place 96 p (n := 32) (by decide) (by decide) (by decide); rw [this.1]; exact this.2)

/-- Another one. -/
@[inline] def giveStatus (m : M) (p v : UInt64) : M :=
  m.set (96 + p % 32) v (by have := small_place 96 p (n := 32) (by decide) (by decide) (by decide); rw [this.1]; exact this.2)

/-- The place of the device that has a slot, plus 1, or 0. -/
@[inline] def holder (m : M) (slot : UInt64) : UInt64 :=
  m.get (960 + slot % 64) (by have := small_place 960 slot (n := 64) (by decide) (by decide) (by decide); rw [this.1]; exact this.2)

/-- Another one. -/
@[inline] def hold (m : M) (slot v : UInt64) : M :=
  m.set (960 + slot % 64) v (by have := small_place 960 slot (n := 64) (by decide) (by decide) (by decide); rw [this.1]; exact this.2)


/-- A time that never comes. -/
abbrev never : UInt64 := 0xffffffffffffffff

/-- So long after a time. -/
@[inline] def later (time wait : UInt64) : UInt64 := if never - wait < time then never else time + wait

/-- The bit of a place. -/
@[inline] def one (i : UInt64) : UInt64 := 1 <<< (i % 32)

/-- Whether a mask has the bit of a place. -/
@[inline] def has (mask i : UInt64) : Bool := mask &&& one i ≠ 0

/-- A mask without the bit of a place. -/
@[inline] def drop (mask i : UInt64) : UInt64 := if has mask i then mask - one i else mask

/-- Whether a device, or a hub above it, is marked as gone. -/
@[inline] def dying (m : M) (i : UInt64) : Bool := of m i 1 &&& word m 1 ≠ 0

/-- Whether a place is taken. -/
@[inline] def used (m : M) (i : UInt64) : Bool := of m i 0 ≠ 0 || has (word m 16) i

/-- A new round over all places begins. -/
@[inline] def restart (m : M) : M := put m 3 32

/-- There is something to do at this time. -/
@[inline] def soon (m : M) (t : UInt64) : M := if t < word m 31 then put m 31 t else m

/-- The device is gone. -/
def lose (m : M) (i : UInt64) : M :=
  let failed := drop (word m 10) i
  restart (put (put m 1 (word m 1 ||| one i)) 10 failed)

/-- The device failed. It goes, and comes back. -/
def fail (m : M) (i : UInt64) : M :=
  let failed := word m 10 ||| one i
  restart (put (put m 1 (word m 1 ||| one i)) 10 failed)

/-- Searches the device at a port of a hub, or at port `p` of the controller. Word 41 gets its place, or 32. -/
def find (m : M) (p parent port : UInt64) : M :=
  loop (fun _ _ _ _ => True) 32 0 0 0 m trivial
    (fun _ i _ _ m _ _ =>
      if i / word m 12 = p && (used m i && (!dying m i && (of m i 2 = parent && of m i 3 = port))) then .stop (put m 41 i)
      else .again (i + 1) 0 0 m trivial)
    (fun _ _ _ m _ => put m 41 32)

/-- Searches a free place of a port of the controller. Word 41 gets it, or 32. -/
def unused (m : M) (p : UInt64) : M :=
  loop (fun _ _ _ _ => True) 32 0 0 0 m trivial
    (fun _ i _ _ m _ _ =>
      if i / word m 12 = p && !used m i then .stop (put m 41 i) else .again (i + 1) 0 0 m trivial)
    (fun _ _ _ m _ => put m 41 32)

/-! ## Work for the xHCI driver -/

/-- Gives it some work. `key` is what its ticket will say about slot and lane. -/
def order (m : M) (key what a b c d e : UInt64) : M :=
  put (put (put (put (put (put (put (put m 17 what) 18 a) 19 b) 20 c) 21 d) 22 e) 40 key) 35 1

/-- The eight bytes that begin a control transfer. -/
@[inline] def setup (type request value index length : UInt64) : UInt64 :=
  type + 256 * request + 65536 * value + 4294967296 * index + 281474976710656 * length

/-- A control transfer without data. -/
@[inline] def control (m : M) (slot q : UInt64) : M := order m (4 * slot) 5 slot 0 q 0 0

/-- One that reads. -/
def fetch (m : M) (slot q length : UInt64) : M :=
  order m (4 * slot) 6 slot 0 q (word m 13 + 1024 * slot) length

/-- The device is asked for its next report. -/
def listen (m : M) (i lane : UInt64) : M :=
  let slot := of m i 6
  let packet := (if lane = 1 then of m i 16 else of m i 17) / 4294967296 % 2048
  give (order m (4 * slot + lane) 7 slot lane 0 (word m 13 + 1024 * slot + 256 + 256 * lane) (if packet < 256 then packet else 256))
    i (if lane = 1 then 20 else 21) 2 (by split <;> decide)

/-- The number that the controller has for an endpoint which sends. -/
@[inline] def index (f : UInt64) : UInt64 := if f = 0 then 0 else 2 * (f / 65536 % 16) + 1

/-- Whether an endpoint is one of a disk. -/
@[inline] def store (f : UInt64) : Bool := f / 512 % 2 = 1

/-- What the controller has to know of an endpoint. -/
@[inline] def ability (f kind speed : UInt64) : UInt64 :=
  f / 4294967296 % 2048 + 65536 * kind + 16777216 * (if 4 ≤ speed then f / 281474976710656 % 16 else 0)

/-- A command for the device, with what the controller has to know about it. With `all`, that is its endpoints too.
Each that sends reports is asked every 2 ^ 6 times 125 microseconds, which is 8 ms. -/
def command (m : M) (kind i : UInt64) (all : Bool) : M :=
  let first := if all then of m i 16 else 0
  let second := if all then of m i 17 else 0
  let disk := store first
  let index1 := if disk then index first - 1 else index first
  let top := if index1 < index second then index second else index1
  let slot := of m i 6
  let p := i / word m 12
  let m := order m 0 4 kind slot
    (of m i 8 % 1048576 + 1048576 * of m i 7 + 67108864 * (if all then of m i 12 else 0) +
      134217728 * (if top = 0 then 1 else top))
    (65536 * portNumber m p + 16777216 * (if all then of m i 13 else 0))
    (of m i 9 + 65536 * (if all then of m i 14 else 0))
  let every := if disk then 0 else 6
  let speed := of m i 7
  put (put (put (put (put (put (put m 23 (of m i 11)) 24 index1) 25 every) 26 (ability first (if disk then 2 else 7) speed))
    27 (index second)) 28 every) 29 (ability second (if disk then 6 else 7) speed)

/-- Notes what the work is for. -/
@[inline] def busied (m : M) (work i : UInt64) : M := put (put m 4 work) 5 i

/-- The next stage of a device begins. -/
def perform (m : M) (i : UInt64) : M :=
  let stage := of m i 4
  let slot := of m i 6
  let hub := of m (of m i 2 - 1) 6
  let port := of m i 3
  let m :=
    -- 1: its port is reset.
    if stage = 1 then
      if of m i 2 = 0 then order m 0 3 (i / word m 12) 0 0 0 0 else control m hub (setup 0x23 3 4 port 0)
    -- 2: the hub says whether that is over.
    else if stage = 2 then fetch m hub (setup 0xa3 0 0 port 4) 4
    -- 3: it gets a slot. 4: it gets an address.
    else if stage = 3 then order (command m 9 i false) 0 4 9 0 0 0 0
    else if stage = 4 then command m 11 i false
    -- 5: it says what it is. 6: the controller learns the size of its packets.
    else if stage = 5 then fetch m slot (setup 0x80 6 0x100 0 8) 8
    else if stage = 6 then command m 13 i false
    -- 7: it says what it has.
    else if stage = 7 then fetch m slot (setup 0x80 6 0x200 0 512) 512
    -- 8 and 11: the controller learns its endpoints. 9: the device is switched on.
    else if stage = 8 ∨ stage = 11 then command m 12 i true
    else if stage = 9 then control m slot (setup 0 9 (of m i 15) 0 0)
    -- 10: a hub says how many ports it has. 12: one of them gets power.
    else if stage = 10 then fetch m slot (setup 0xa0 6 0x2900 0 8) 8
    else if stage = 12 then control m slot (setup 0x23 3 8 (of m i 23) 0)
    -- 13 and 14: a keyboard or a mouse is told to speak the boot protocol.
    else if stage = 13 then control m slot (setup 0x21 11 0 (of m i 16 % 256) 0)
    else control m slot (setup 0x21 11 0 (of m i 17 % 256) 0)
  busied m 1 i

/-! ## New devices -/

/-- How many hubs a way goes through. -/
@[inline] def tier (route : UInt64) : UInt64 :=
  if route = 0 then 0 else if route < 16 then 1 else if route < 256 then 2 else if route < 4096 then 3
  else if route < 65536 then 4 else 5

/-- The way to a port of a hub that is itself at the end of a way. -/
@[inline] def through (route port : UInt64) : UInt64 := route + port <<< (4 * tier route)

/-- A device appears at a place. -/
def create (m : M) (i parent port tries : UInt64) : M :=
  let above := if parent = 0 then one i else of m (parent - 1) 1 ||| one i
  let route := if parent = 0 then 0 else through (of m (parent - 1) 8) port
  let serial := word m 8 + 1
  let back := drop (word m 16) i
  let m := put (put m 8 serial) 16 back
  let m := give (give (give (give m i 0 serial) i 1 above) i 2 parent) i 3 port
  let m := give (give (give (give m i 4 (if tries < 3 then 0 else 16)) i 5 0) i 6 0) i 7 0
  let m := give (give (give (give m i 8 route) i 9 0) i 10 tries) i 11 0
  let m := give (give (give (give m i 12 0) i 13 0) i 14 0) i 15 0
  let m := give (give (give (give m i 16 0) i 17 0) i 18 0) i 19 0
  let m := give (give (give (give m i 20 0) i 21 0) i 22 0) i 23 0
  restart m

/-- So many devices may there be. -/
abbrev most : UInt64 := 0x4000000000000000

/-! ## Answers -/

/-- The device goes on with this stage, after some time. -/
@[inline] def goes (m : M) (i stage wait : UInt64) : M :=
  let rest := later (word m 0) wait
  give (give m i 4 stage) i 5 rest

/-- The driver has set it up, and will ask its endpoints. All ports of a hub are looked at once. -/
def ready (m : M) (i : UInt64) : M :=
  let disk := store (of m i 16)
  let second := if disk ∨ of m i 17 = 0 then 0 else 1
  let m := give (give m i 20 (if disk then 0 else 1)) i 21 second
  let m := if of m i 12 = 0 then m
    else give (give m i 22 ((2 <<< (of m i 13 % 16)) - 2)) i 23 1
  goes (put m 6 0) i 15 0

/-- The driver leaves the device alone. -/
@[inline] def leave (m : M) (i : UInt64) : M := goes (put m 6 0) i 16 0

/-- A new speed, with what follows from it. A device of an older speed behind a hub of 480 Mbit/m needs a translator. -/
def quick (m : M) (i speed : UInt64) : M :=
  let parent := of m i 2
  let hub := parent - 1
  let translator := if parent = 0 ∨ 3 ≤ speed then 0
    else if of m hub 7 = 3 then of m hub 6 + 256 * of m i 3
    else of m hub 9
  give (give (give m i 7 speed) i 9 translator) i 11 (if 4 ≤ speed then 512 else if speed = 3 then 64 else 8)

/-- Whether an endpoint for data in bulk has the largest packet that its speed asks for. -/
@[inline] def suits (f speed : UInt64) : Bool :=
  let packet := f / 4294967296 % 2048
  if 4 ≤ speed then packet = 1024 else if speed = 3 then packet = 512 else packet ≤ 64

/-- The device may be a disk. If it is none, it is left alone. -/
def stored (m : M) (i moved : UInt64) : M :=
  let m := readPipes m moved
  let speed := of m i 7
  if word m 36 = 0 ∨ word m 37 = 0 ∨ word m 38 = 0 ∨ suits (word m 37) speed = false ∨ suits (word m 38) speed = false then leave m i
  else
    let second := word m 38
    goes (give (give m i 16 (word m 37)) i 17 second) i 8 0

/-- What a device says of its configuration. -/
def configured (m : M) (i moved : UInt64) : M :=
  let w := word m 896
  let m := readConfiguration m moved
  if moved < 9 ∨ w % 256 < 9 ∨ w / 256 % 256 ≠ 2 then fail m i
  else
    let m := give m i 15 (w / 1099511627776 % 256)
    if of m i 12 ≠ 0 then
      if word m 39 = 0 then leave m i else goes (give m i 16 (word m 39)) i 9 0
    else if word m 37 = 0 ∨ 4 ≤ of m i 7 then stored m i moved
    else
      let second := word m 38
      goes (give (give m i 16 (word m 37)) i 17 second) i 8 0

/-- A stage of the device is over. `granted` is the slot that the controller gave last. -/
def advance (m : M) (i moved granted : UInt64) : M :=
  let stage := of m i 4
  let w := word m 896
  if stage = 1 then
    if of m i 2 = 0 then
      let speed := portStatus m (i / word m 12) / 1024 % 16
      if 1 ≤ speed ∧ (speed ≤ 3 ∨ speed ≤ 5 ∧ word m 36 ≠ 0) then goes (quick m i speed) i 3 50000 else leave m i
    else goes m i 2 20000
  else if stage = 2 then
    -- Bit 4 says that the port is still being reset, and bit 1 that the device can be used.
    if moved < 4 then fail m i
    else if w / 16 % 2 = 1 then goes m i 2 10000
    else if w / 2 % 2 = 0 then fail m i
    else goes (quick m i (if w / 512 % 2 = 1 then 2 else if w / 1024 % 2 = 1 then 3 else 1)) i 3 20000
  else if stage = 3 then goes (hold (give m i 6 granted) granted (i % 32 + 1)) i 4 0
  else if stage = 4 then goes m i 5 10000
  else if stage = 5 then
    let packet := w / 72057594037927936
    -- At the speeds of USB 3 the size is always 512, and the device says 9, since 2 ^ 9 is that.
    if 4 ≤ of m i 7 then
      if moved < 8 ∨ w / 256 % 256 ≠ 1 ∨ packet ≠ 9 then fail m i
      else if w / 4294967296 % 256 = 9 then leave m i
      else goes m i 7 0
    else if moved < 8 ∨ w / 256 % 256 ≠ 1 ∨ (packet ≠ 8 ∧ packet ≠ 16 ∧ packet ≠ 32 ∧ packet ≠ 64) then fail m i
    else
      let old := of m i 11
      goes (give (give m i 11 packet) i 12 (if w / 4294967296 % 256 = 9 then 1 else 0)) i (if packet = old then 7 else 6) 0
  else if stage = 6 then goes m i 7 0
  else if stage = 7 then configured m i moved
  else if stage = 8 then goes m i 9 0
  else if stage = 9 then
    if of m i 12 = 0 ∧ store (of m i 16) = true then ready m i
    else goes m i (if of m i 12 = 0 then 13 else 10) 0
  else if stage = 10 then
    let count := w / 65536 % 256
    if moved < 8 ∨ count = 0 then leave m i
    else goes (give (give (give m i 13 (if count < 15 then count else 15)) i 14 (w / 536870912 % 4)) i 23 1) i 11 0
  else if stage = 11 then goes m i 12 0
  else if stage = 12 then
    let n := of m i 23
    if n < of m i 13 then goes (give m i 23 (n + 1)) i 12 0 else ready m i
  else if stage = 13 ∧ of m i 17 ≠ 0 then goes m i 14 0
  else ready m i

/-- The number of the lowest of five bits. -/
@[inline] def lowest (c : UInt64) : UInt64 :=
  if c % 2 = 1 then 0 else if c / 2 % 2 = 1 then 1 else if c / 4 % 2 = 1 then 2 else if c / 8 % 2 = 1 then 3 else 4

/-- The port of the hub has no news any more. -/
@[inline] def seen (m : M) (h port : UInt64) : M := give m h 22 (drop (of m h 22) port)

/-- A hub has said how one of its ports is. In the word, bit 0 is a device, bit 1 that it can be used, and the bits 16
to 20 are changes. The driver acknowledges them one after the other and asks again. What it then hears has no
change left, and only that decides whether a device is taken. -/
def heard (m : M) (h moved : UInt64) : M :=
  let w := word m 896
  let port := of m h 23 % 16
  let change := w / 65536 % 32
  let m := find m (h / word m 12) (h % 32 + 1) port
  let child := word m 41
  let m := give m h 5 (later (word m 0) 1000)
  if moved < 4 then fail m h
  else if change ≠ 0 then
    let m := if change % 2 = 1 ∧ child < 32 then lose m child else m
    give m h 23 (port + 256 * (16 + lowest change))
  else if w % 2 = 0 then seen (if child < 32 then lose m child else m) h port
  else if child < 32 then
    let stage := of m child 4
    if 3 ≤ stage ∧ stage ≤ 15 ∧ w / 2 % 2 = 0 then lose m child else seen m h port
  else if word m 1 ≠ 0 then m
  else if 5 ≤ tier (of m h 8) ∨ most ≤ word m 8 then seen m h port
  else
    let m := unused m (h / word m 12)
    let i := word m 41
    if i < 32 then seen (create m i (h % 32 + 1) port 0) h port
    -- There is no room. The port is looked at again after a second.
    else give m h 5 (later (word m 0) 1000000)

/-- The place of the device whose control endpoint the open work uses. For the first two stages it is that of the hub. -/
def target (m : M) : UInt64 :=
  let i := word m 5
  let stage := of m i 4
  if word m 4 = 1 ∧ (stage = 1 ∨ stage = 2) ∧ of m i 2 ≠ 0 then of m i 2 - 1 else i

/-- The open work is over. -/
def answered (m : M) (ok : Bool) (moved granted : UInt64) : M :=
  let work := word m 4
  let i := word m 5
  let blame := target m
  let m := restart (put m 4 0)
  if work = 0 then m
  else if work = 4 then give (hold m (of m i 6) 0) i 6 0
  else if dying m i then
    if work = 1 ∧ of m i 4 = 3 ∧ ok then hold (give m i 6 granted) granted (i % 32 + 1) else m
  else if !ok then fail m blame
  else if work = 1 then advance m i moved granted
  else if work = 2 then heard m i moved
  else give m i 5 (later (word m 0) 1000)

/-- Notes who does the acts of this call. -/
@[inline] def signed (m : M) (i typed : UInt64) : M :=
  let id := of m i 0
  put (put m 33 id) 34 typed

/-- A keyboard or a mouse has sent a report. -/
def report (m : M) (i lane moved : UInt64) : M :=
  let f := if lane = 1 then of m i 16 else of m i 17
  let at_ : UInt64 := if lane = 1 then 18 else 19
  have small : at_.toNat < 24 := by show (if lane = 1 then (18 : UInt64) else 19).toNat < 24; split <;> decide
  let old := of m i at_ small
  let w := word m 896
  let m :=
    if f / 256 % 2 = 1 then
      let new := if moved < 8 ∨ unsure w then old else pressed w
      give (keyActs (signed m i 1) old new) i at_ new small
    else
      let new := if moved < 3 then old else w % 8
      let m := buttonActs (signed m i 0) old new
      give (if moved < 3 then m else moveAct m w) i at_ new small
  restart (put (give (give m i 10 0) i (if lane = 1 then 20 else 21) 1 (by split <;> decide)) 2 (i % 32))

/-- A disk works, so a later failure is a first one. -/
def praised (m : M) (i : UInt64) : M := if dying m i then m else give m i 10 0

/-- An endpoint has news. Those of a disk are only looked at to see whether it failed. -/
def reported (m : M) (i lane : UInt64) (ok : Bool) (moved : UInt64) : M :=
  if dying m i then m
  else if !ok then fail m i
  else if of m i 12 ≠ 0 then
    let news := if moved = 0 then 0 else if moved = 1 then word m 896 % 256 else word m 896 % 65536
    let all := (2 <<< (of m i 13 % 16)) - 2
    restart (give (give (give m i 22 (of m i 22 ||| (news &&& all))) i 20 1) i 10 0)
  else if store (of m i 16) then m
  else report m i lane moved

/-- The xHCI driver has news, as that driver's own words say it. 2: the work was not taken. 3 and 5: it failed. 6: it is
done. 16 and 17: a disk works, or failed. -/
def news (m : M) (kind ticket moved granted : UInt64) : M :=
  let key := if kind = 2 then word m 40 else ticket % 256
  if kind = 2 ∨ kind = 3 ∨ kind = 5 ∨ kind = 6 ∨ kind = 16 ∨ kind = 17 then
    if key % 4 = 0 then if kind = 16 ∨ kind = 17 then m else answered m (kind = 6) moved granted
    else if holder m (key / 4) = 0 then m
    else if kind = 16 then praised m (holder m (key / 4) - 1)
    else reported m (holder m (key / 4) - 1) (key % 4) (kind = 6) moved
  else m

/-! ## Ports of the controller -/

/-- A port of the controller has this status. In it, bit 0 is a device, bit 1 that it can be used, and bit 17 that
another one was plugged in. -/
def port (m : M) (p status : UInt64) : M :=
  if word m 11 ≤ p then m
  else
    let m := restart (giveStatus m p status)
    let m := find m p 0 0
    let i := word m 41
    let stage := of m i 4
    let new := status % 2 = 0 ∨ status / 131072 % 2 = 1
    let unusable := 3 ≤ stage ∧ stage ≤ 15 ∧ status / 2 % 2 = 0
    let wanted := if status % 2 = 1 then drop (word m 15) p ||| one p else drop (word m 15) p
    if i < 32 then if new ∨ unusable then put (lose m i) 15 wanted else m
    else put m 15 wanted

/-- The xHCI driver runs, or not. When the controller stands still, all devices are gone. -/
def controller (m : M) (phase work : UInt64) : M :=
  let up := if phase ≠ 5 then 0 else if work = 0 then 2 else 1
  let old := word m 9
  let m := put m 9 up
  if up = 0 ∧ old ≠ 0 then restart (put (put (put m 1 0xffffffff) 10 0) 15 0)
  else if up = 2 ∧ old ≠ 2 then restart m
  else m

/-! ## Rounds -/

/-- On to the next place. After the last one there is more to do if a device was marked. -/
@[inline] def next (m : M) : M :=
  let left := word m 3 - 1
  let again := if left = 0 ∧ word m 1 = 0 then 0 else 1
  put (put (put m 2 ((word m 2 + 1) % 32)) 3 left) 30 again

/-- There is more to do at this place. -/
@[inline] def stay (m : M) : M := put m 30 1

/-- Says of a disk that it can be used (1), or that it is gone (2), and notes that. -/
def announce (m : M) (i what : UInt64) : M :=
  let id := of m i 0
  let slot := of m i 6
  stay (give (put (put (put m 42 what) 33 id) 43 slot) i 18 (if what = 1 then 1 else 0))

/-- Takes out a device that is gone, step by step. -/
def bury (m : M) (i : UInt64) : M :=
  if of m i 18 ≠ 0 ∧ store (of m i 16) = true then announce m i 2
  else if of m i 18 ≠ 0 ∨ of m i 19 ≠ 0 then
    let second := of m i 18 = 0
    let f := if second then of m i 17 else of m i 16
    let at_ : UInt64 := if second then 19 else 18
    have small : at_.toNat < 24 := by show (if second then (19 : UInt64) else 18).toNat < 24; split <;> decide
    let old := of m i at_ small
    let m := signed m i (if f / 256 % 2 = 1 then 1 else 0)
    stay (give (if f / 256 % 2 = 1 then keyActs m old 0 else buttonActs m old 0) i at_ 0 small)
  -- The open work may be to get a slot for it.
  else if word m 4 ≠ 0 ∧ word m 5 = i then put m 30 0
  else if of m i 6 ≠ 0 then
    -- The controller gets the slot back as soon as it can take work.
    if word m 4 = 0 ∧ word m 9 = 2 then stay (busied (command m 10 i false) 4 i) else put m 30 0
  else
    let again := of m i 0 ≠ 0 && has (word m 10) i || has (word m 16) i
    let back := if again && of m i 1 &&& word m 1 = one i then drop (word m 16) i ||| one i
      else drop (word m 16) i
    let m := if word m 6 = i % 32 + 1 then put m 6 0 else m
    next (give (put m 16 back) i 0 0)

/-- Looks at a hub. -/
def nurse (m : M) (i : UInt64) : M :=
  let look := of m i 23
  let port := look % 16
  let slot := of m i 6
  if word m 0 < of m i 5 then next (soon m (of m i 5))
  else if look / 256 ≠ 0 then stay (busied (control (give m i 23 port) slot (setup 0x23 1 (look / 256) port 0)) 3 i)
  else if has (of m i 22) port then stay (busied (fetch m slot (setup 0xa3 0 0 port 4) 4) 2 i)
  else stay (give m i 23 (if 15 ≤ port then 1 else port + 1))

/-- Looks at a place whose device is not marked. -/
def visit (m : M) (i : UInt64) : M :=
  let gone := word m 1
  if of m i 0 = 0 then
    if gone = 0 ∧ has (word m 16) i ∧ word m 8 < most then
      stay (create m i (of m i 2) (of m i 3) (of m i 10 + 1))
    else next m
  else
    let stage := of m i 4
    let busy := word m 4
    let up := word m 9
    let free := busy = 0 ∧ up = 2
    if stage = 0 then
      if gone = 0 ∧ word m 6 = 0 then
        let now := word m 0
        stay (goes (put (put m 6 (i % 32 + 1)) 7 now) i 1 100000)
      else next m
    else if stage < 15 then
      if word m 6 ≠ i % 32 + 1 then next m
      else
        let m := soon m (later (word m 7) (word m 14))
        if word m 0 < of m i 5 then next (soon m (of m i 5))
        else if free then stay (perform m i)
        else next m
    else if stage = 15 ∧ word m 9 ≠ 0 then
      if store (of m i 16) = true ∧ of m i 18 = 0 then announce m i 1
      else if of m i 20 = 1 ∧ (of m i 12 = 0 ∨ of m i 22 = 0) then stay (listen m i 1)
      else if of m i 21 = 1 then stay (listen m i 2)
      else if (of m i 12 ≠ 0 ∧ of m i 22 ≠ 0) ∧ gone = 0 ∧ free then nurse m i
      else next m
    else next m

/-- Looks at a port of the controller at which a device waits, and at the place with the same number. -/
def welcome (m : M) (p : UInt64) : M :=
  let m := find m p 0 0
  let known := word m 41
  if known < 32 ∨ most ≤ word m 8 then stay (put m 15 (drop (word m 15) p))
  else
    let m := unused m p
    let i := word m 41
    if i < 32 then stay (create (put m 15 (drop (word m 15) p)) i 0 0 0)
    else visit m p

/-- Looks at one place. -/
def tend (m : M) (i : UInt64) : M :=
  if dying m i then bury m i
  else if (word m 1 = 0 ∧ i < word m 11) ∧ has (word m 15) i then welcome m i
  else visit m i

/-- It is now this late. -/
def time (m : M) (now : UInt64) : M :=
  let now := if now < word m 0 then word m 0 else now
  let m := put m 0 now
  let cur := word m 6
  if cur ≠ 0 ∧ dying m (cur - 1) = false ∧ later (word m 7) (word m 14) ≤ now then stay (fail m (cur - 1))
  else
    let m := if word m 31 ≤ now then restart (put m 31 never) else m
    if word m 3 ≠ 0 then tend m (word m 2)
    -- The round is over, so nothing that is marked is left.
    else if word m 1 ≠ 0 then stay (restart (put (put m 1 0) 10 0))
    else put m 30 0

/-! ## One call -/

/-- A call, in the words from 48 on. 0: the time. 1: a port and its status. 2: news of the xHCI driver, with the slot
that the controller gave last. 3: that driver's phase and open work. -/
@[export odo_drive_usb_step]
def step (m : M) : M :=
  let a := word m 49
  let b := word m 50
  let m := put (put (put (put m 30 0) 32 0) 35 0) 42 0
  if word m 48 = 0 then time m a
  else if word m 48 = 1 then stay (port m a b)
  else if word m 48 = 2 then stay (news m a b (word m 51) (word m 52))
  else if word m 48 = 3 then stay (controller m a b)
  else m

end OdoDrive.Core.Usb
