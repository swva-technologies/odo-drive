-- SPDX-License-Identifier: MIT
import OdoDrive.Ethernet.Frame.Impl
import OdoDrive.Memory.Impl
import OdoDrive.Words.Impl

/-!
# The GEM driver: the core

The code that runs. The end of `OdoDrive.Gem.Driver.Spec` says what each word of its memory means, and
`Refinement` proves that a call answers what the specification says. It has no loop.

**The list of actions** begins at word 96. The writers know its places in advance, so `put` needs no look at how
long the list is, and `finish` says at the end where it is.
-/

namespace OdoDrive.Core.Gem

/-- The memory of this core. -/
abbrev M := Mem 3232

/-! ## Numbers -/

/-- A time so late that it never comes. -/
abbrev never : UInt64 := 0xffffffffffffffff

/-- So long after a time, but not after `never`. -/
@[inline] def later (time wait : UInt64) : UInt64 := if never - wait < time then never else time + wait

/-- Whether bit `n` of a value is set, where `power` is 2 to the `n`. -/
@[inline] def set (value power : UInt64) : Bool := value / power % 2 = 1

/-- The low half of a number. -/
@[inline] def low (a : UInt64) : UInt64 := a % 4294967296

/-- The high half. -/
@[inline] def high (a : UInt64) : UInt64 := a / 4294967296

/-- A number less than twice `size`, counted round. -/
@[inline] def round (n size : UInt64) : UInt64 := if n < size then n else n - size

/-! ## The list -/

/-- Writes three words of the list. -/
@[inline] def put (m : M) (place w a b : UInt64) (h : place.toNat + 3 ≤ 3232) : M :=
  have h1 : (place + 1).toNat = place.toNat + 1 := toNat_add_of_le (z := 3232) (by simp; omega)
  have h2 : (place + 2).toNat = place.toNat + 2 := toNat_add_of_le (z := 3232) (by simp; omega)
  ((m.set place w (by simp; omega)).set (place + 1) a (by simp; omega)).set (place + 2) b (by simp; omega)

/-- Asks for a value to be written to a register of the controller. -/
@[inline] def write (m : M) (place register value : UInt64) (h : place.toNat + 3 ≤ 3232) : M :=
  put m place (1 + 4294967296 * register) value 0 h

/-- Asks for a register to be read. -/
@[inline] def read (m : M) (place register : UInt64) (h : place.toNat + 3 ≤ 3232) : M :=
  put m place (2 + 4294967296 * register) 0 0 h

/-- Asks for the first two words of a descriptor, this one first. -/
@[inline] def load (m : M) (place address first : UInt64) (h : place.toNat + 3 ≤ 3232) : M :=
  put m place (0x200000004 + 256 * first) address 0 h

/-- Asks for a buffer to be made visible to the device (6) or to the processor (7). -/
@[inline] def care (m : M) (place kind start length : UInt64) (h : place.toNat + 3 ≤ 3232) : M :=
  put m place kind start length h

/-- Asks for a descriptor to be stored, the word `last` last. A short one ends after the word `b`. -/
@[inline] def store (m : M) (place address a b d last : UInt64) (h : place.toNat + 7 ≤ 3232) : M :=
  have h3 : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 3232) (by simp; omega)
  have h4 : (place + 4).toNat = place.toNat + 4 := toNat_add_of_le (z := 3232) (by simp; omega)
  have h5 : (place + 5).toNat = place.toNat + 5 := toNat_add_of_le (z := 3232) (by simp; omega)
  have h6 : (place + 6).toNat = place.toNat + 6 := toNat_add_of_le (z := 3232) (by simp; omega)
  let kind : UInt64 := if m.get 13 (by decide) = 1 then 0x400000003 else 0x200000003
  (((((put m place (kind + 256 * last) address 0 (by omega)).set (place + 3) a (by simp; omega)).set (place + 4) b
    (by simp; omega)).set (place + 5) d (by simp; omega)).set (place + 6) 0 (by simp; omega))

/-- The list ends here. -/
@[inline] def finish (m : M) (place : UInt64) : M := (m.set 0 96 (by decide)).set 1 place (by decide)

/-- There are no actions. -/
@[inline] def quiet (m : M) : M := finish m 96

/-- Asks for a register, and does nothing else. -/
@[inline] def ask (m : M) (register : UInt64) : M := finish (read m 96 register (by decide)) 99

/-! ## Words of the state -/

/-- Another phase. -/
@[inline] def phase (m : M) (p : UInt64) : M := m.set 30 p (by decide)
/-- How far the phase is. -/
@[inline] def far (m : M) (n : UInt64) : M := m.set 31 n (by decide)
/-- When there is something to do again. -/
@[inline] def rest (m : M) (t : UInt64) : M := m.set 33 t (by decide)
/-- When the link is looked at again. -/
@[inline] def look (m : M) (t : UInt64) : M := m.set 34 t (by decide)
/-- Whether the link chip was asked. -/
@[inline] def asks (m : M) (n : UInt64) : M := m.set 35 n (by decide)
/-- How far the talk is. -/
@[inline] def talk (m : M) (n : UInt64) : M := m.set 36 n (by decide)
/-- What both sides can do. -/
@[inline] def mode (m : M) (n : UInt64) : M := m.set 40 n (by decide)

/-- The time. -/
@[inline] def now (m : M) : UInt64 := m.get 32 (by decide)

/-- One of the news. -/
@[inline] def tell (m : M) (kind a b : UInt64) : M := put m 57 kind a b (by decide)

/-! ## Places -/

/-- Where a descriptor is. -/
@[inline] def place (m : M) (i : UInt64) : UInt64 :=
  m.get 8 (by decide) + (if m.get 13 (by decide) = 1 then 16 else 8) * i

/-- Where the words of a request begin. A number that no request has leads to the first one. -/
@[inline] def slot (key : UInt64) : UInt64 := if key < 512 then 160 + 4 * key else 160

theorem slot_small (key : UInt64) : 160 ≤ (slot key).toNat ∧ (slot key).toNat + 4 ≤ 2208 := by
  unfold slot
  split
  · next h =>
    rw [UInt64.lt_iff_toNat_lt] at h
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] at *; omega
  · decide

theorem slot_word (key : UInt64) {n : UInt64} (h : n.toNat < 4) : (slot key + n).toNat = (slot key).toNat + n.toNat := by
  have := slot_small key
  exact toNat_add_of_le (z := 3232) (by simp; omega)

/-- A word of a request: 0 its ticket, 1 its share, 2 its length, 3 when it is due. -/
@[inline] def of (m : M) (key n : UInt64) (h : n.toNat < 4) : UInt64 :=
  m.get (slot key + n) (by have := slot_small key; rw [slot_word key h]; simp; omega)

/-- Another word there. -/
@[inline] def give (m : M) (key n v : UInt64) (h : n.toNat < 4) : M :=
  m.set (slot key + n) v (by have := slot_small key; rw [slot_word key h]; simp; omega)

/-- Where the mark of a share is. -/
@[inline] def markAt (share : UInt64) : UInt64 := if share < 1024 then 2208 + share else 2208

theorem mark_small (share : UInt64) : 2208 ≤ (markAt share).toNat ∧ (markAt share).toNat < 3232 := by
  unfold markAt
  split
  · next h =>
    rw [UInt64.lt_iff_toNat_lt] at h
    simp only [UInt64.toNat_add, UInt64.reduceToNat] at *; omega
  · decide

/-- Another mark. -/
@[inline] def mark (m : M) (share v : UInt64) : M := m.set (markAt share) v (mark_small share).2

/-- Whether a share is lent. -/
@[inline] def lent (m : M) (share : UInt64) : Bool := m.get 42 (by decide) < m.get (markAt share) (mark_small share).2

/-! ## Small steps -/

/-- What was read says that it is too early. -/
@[inline] def again (m : M) : M := quiet (rest m (later (now m) 1000))

/-- The controller has to stop. -/
def fail (m : M) : M :=
  let receiving := m.get 44 (by decide)
  let sending := m.get 46 (by decide)
  let soon := later (now m) 1000
  let m := tell m 3 receiving sending
  let m := rest (asks (far (phase m 0) 0) 0) soon
  let m := write m 96 0 0x10 (by decide)
  let m := write m 99 0x2c 0xffffffff (by decide)
  finish (read m 102 0 (by decide)) 105

/-- When there is something to do again while the controller runs. -/
@[inline] def settled (m : M) : M :=
  let t := m.get 34 (by decide)
  let soon := later (now m) 1000
  rest m (if m.get 46 (by decide) = 0 then t else if t ≤ soon then t else soon)

/-! ## The link chip -/

/-- The word that reads a register of the link chip. -/
@[inline] def reads (m : M) (register : UInt64) : UInt64 :=
  0x60020000 + 8388608 * m.get 20 (by decide) + 262144 * register

/-- The word that writes one. -/
@[inline] def writes (m : M) (register value : UInt64) : UInt64 :=
  0x50020000 + 8388608 * m.get 20 (by decide) + 262144 * register + value % 65536

/-- A word of a fix. -/
@[inline] def fix (m : M) (i n : UInt64) (hi : i.toNat < 4) (hn : n.toNat < 4) : UInt64 :=
  if i < m.get 22 (by decide) then
    m.get (72 + 4 * i + n) (by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]; omega)
  else 0

/-- What is said at one place of the talk. -/
def says (m : M) (n : UInt64) : UInt64 :=
  if h : n < 16 then
    have h : (n / 4).toNat < 4 := by
      have h : n.toNat < 16 := h
      rw [UInt64.toNat_div]; simp only [UInt64.reduceToNat]; omega
    let register := fix m (n / 4) 0 h (by decide) % 32
    if n % 4 = 0 then writes m register (fix m (n / 4) 1 h (by decide))
    else if n % 4 = 1 then reads m register
    else writes m register ((m.get 37 (by decide) &&& fix m (n / 4) 2 h (by decide)) ||| fix m (n / 4) 3 h (by decide))
  else reads m (if n < 18 then 1 else if n = 18 then 4 else if n = 19 then 5 else if n = 20 then 9 else 10)

/-- Says what is to be said at this place, or at the first place after the fixes. -/
def say (m : M) (n : UInt64) : M :=
  let n := if n < 16 ∧ 4 * m.get 22 (by decide) ≤ n then 16 else n
  let word := says m n
  let soon := later (now m) 1000
  let m := rest (asks (talk m n) 1) soon
  finish (write m 96 0x34 word (by decide)) 99

/-- There is no link. -/
@[inline] def down (m : M) : M :=
  let soon := later (now m) 100000
  quiet (rest (talk m 16) soon)

/-- Network Configuration. -/
@[inline] def setup (m : M) (mode : UInt64) : UInt64 :=
  0x20110 + 262144 * m.get 21 (by decide) + 2097152 * m.get 17 (by decide) +
    (if mode = 5 then 0x402 else if mode = 4 then 3 else if mode = 3 then 1 else if mode = 2 then 2 else 0)

/-- The talk is over. -/
def decided (m : M) : M :=
  let both := m.get 40 (by decide)
  if both = 0 then down m
  else
    let word := setup m both
    let m := ((talk (far (phase m 2) 0) 16).set 43 0 (by decide)).set 45 0 (by decide)
    finish (read (write m 96 0x4 word (by decide)) 99 0x8 (by decide)) 102

/-- What both sides can do below 1000 Mbit/s. -/
@[inline] def common (a b : UInt64) : UInt64 :=
  if set a 256 ∧ set b 256 then 4 else if set a 128 ∧ set b 128 then 3 else if set a 64 ∧ set b 64 then 2
  else if set a 32 ∧ set b 32 then 1 else 0

/-- Whether a status is one without a link. -/
@[inline] def isDown (v : UInt64) : Bool := v = 65535 || !set v 4

/-- The link chip has answered. -/
def told (m : M) (v : UInt64) : M :=
  let v := v % 65536
  let p := m.get 30 (by decide)
  if m.get 35 (by decide) ≠ 1 then quiet m
  else if p = 4 then
    let m := asks m 0
    if isDown v then fail m
    else
      let t := later (now m) 1000000
      quiet (settled (look m t))
  else if p = 1 then
    let m := (asks m 0).set 37 v (by decide)
    let n := m.get 36 (by decide)
    if n < 16 then say m (if n % 4 < 2 then n + 1 else 4 * (n / 4 + 1))
    else if n = 16 then say m 17
    else if n = 17 then
      if isDown v ∨ ¬ set v 32 then down m else say (m.set 38 v (by decide)) 18
    else if n = 18 then say (m.set 39 v (by decide)) 19
    else if n = 19 then
      let both := common (m.get 39 (by decide)) v
      let more := set (m.get 38 (by decide)) 256
      let m := mode m both
      if more then say m 20 else decided m
    else if n = 20 then say (m.set 39 v (by decide)) 21
    else
      let both := if set (m.get 39 (by decide)) 512 ∧ set v 2048 then 5 else m.get 40 (by decide)
      decided (mode m both)
  else quiet m

/-! ## The start -/

/-- DMA Configuration. -/
@[inline] def transfers (m : M) : UInt64 :=
  0x710 + 65536 * (m.get 25 (by decide) / 64) + if m.get 13 (by decide) = 1 then 1073741824 else 0

/-- The descriptor with which the ring of a queue begins. `both` is how many the first queue has in both rings. -/
@[inline] def ring (m : M) (queue first other : UInt64) : UInt64 :=
  place m (if queue = 0 then first else m.get 23 (by decide) + m.get 24 (by decide) + other)

/-- One descriptor is filled. -/
def fill (m : M) (n : UInt64) : M :=
  let receives := m.get 23 (by decide)
  let all := receives + m.get 24 (by decide)
  let a : UInt64 := if n < receives then (if n + 1 = receives then 3 else 1) else if n < all then 0 else if n = all then 3 else 0
  let b : UInt64 := if n < receives then 0 else if n < all then (if n + 1 = all then 0xc0000000 else 0x80000000)
    else if n = all then 0 else 0xc0000000
  let last : UInt64 := if n < receives ∨ n = all then 0 else 1
  let address := place m n
  let m := store (far m (n + 1)) 96 address a b 0 last (by decide)
  if m.get 13 (by decide) = 1 then finish (read m 103 0x8 (by decide)) 106
  else finish (read m 101 0x8 (by decide)) 104

/-- The registers of one queue. -/
def points (m : M) (n : UInt64) : M :=
  let one := low (ring m n 0 0)
  let two := low (ring m n (m.get 23 (by decide)) 1)
  let m := far m (n + 1)
  let m := write m 96 (if n = 0 then 0x18 else 0x480 + 4 * (n - 1)) one (by decide)
  let m := write m 99 (if n = 0 then 0x1c else 0x440 + 4 * (n - 1)) two (by decide)
  let m := write m 102 (if n = 0 then 0x2c else 0x620 + 4 * (n - 1)) 0xffffffff (by decide)
  finish (read m 105 0x8 (by decide)) 108

/-- The last registers, from this place on. -/
@[inline] def lasts (m : M) (p : UInt64) (h : p.toNat ≤ 102) : M :=
  have e : ∀ n : UInt64, n.toNat ≤ 15 → (p + n).toNat = p.toNat + n.toNat := fun n hn => toNat_add_of_le (z := 3232) (by simp; omega)
  let word := transfers m
  let m := write m p 0x10 word (by omega)
  let m := write m (p + 3) 0x14 0xffffffff (by rw [e _ (by decide)]; simp; omega)
  let m := write m (p + 6) 0x20 0xffffffff (by rw [e _ (by decide)]; simp; omega)
  let m := write m (p + 9) 0x24 0xffffffff (by rw [e _ (by decide)]; simp; omega)
  finish (read m (p + 12) 0x24 (by rw [e _ (by decide)]; simp; omega)) (p + 15)

/-- The driver hears that the controller still answers, and whether the link chip is ready. -/
def ready (m : M) (v : UInt64) : M :=
  let p := m.get 30 (by decide)
  if p = 1 then
    if ¬ set v 4 then again m else if m.get 35 (by decide) = 1 then ask m 0x34 else say m (m.get 36 (by decide))
  else if p = 2 then
    let n := m.get 31 (by decide)
    if n < m.get 23 (by decide) + m.get 24 (by decide) + 2 then fill m n
    else ask (far (phase m 3) 0) 0x8
  else if p = 3 then
    let n := m.get 31 (by decide)
    let queues := m.get 14 (by decide)
    if n < queues then points m n
    else
      let m := far m (queues + 1)
      if m.get 13 (by decide) = 1 then
        let top := high (m.get 8 (by decide))
        let m := write m 96 0x4d4 top (by decide)
        lasts (write m 99 0x4c8 top (by decide)) 102 (by decide)
      else lasts m 96 (by decide)
  else if p = 4 then
    let soon := later (now m) 1000
    let m := settled (look m soon)
    if ¬ set v 4 then quiet m
    else if m.get 35 (by decide) = 1 then ask m 0x34
    else
      let word := reads m 1
      finish (write (asks m 1) 96 0x34 word (by decide)) 99
  else quiet m

/-- The controller has said what it still does. -/
def halted (m : M) (v : UInt64) : M :=
  if m.get 30 (by decide) = 0 ∧ m.get 31 (by decide) = 1 then
    if set v 8 then again m
    else
      let receiving := m.get 44 (by decide)
      let sending := m.get 46 (by decide)
      let soon := later (now m) 1000
      let serial := m.get 41 (by decide)
      let word := setup m 0
      let m := tell m 4 receiving sending
      let m := rest (asks (far (phase m 1) 0) 0) soon
      let m := ((m.set 42 serial (by decide)).set 44 0 (by decide)).set 46 0 (by decide)
      let m := write m 96 0x4 word (by decide)
      if m.get 18 (by decide) = 1 then
        let pins := m.get 19 (by decide)
        finish (read (write m 99 0xc pins (by decide)) 102 0x8 (by decide)) 105
      else finish (read m 99 0x8 (by decide)) 102
  else quiet m

/-! ## Requests -/

/-- The unit in which buffers are made visible to the device. -/
@[inline] def unit (m : M) : UInt64 :=
  let line := m.get 11 (by decide)
  if line = 128 then 128 else if line = 256 then 256 else 64

/-- The request is refused. -/
@[inline] def refuse (m : M) : M := quiet (tell m 2 0 0)

/-- The request has this share now. -/
@[inline] def lend (m : M) (key share length due : UInt64) : M :=
  let serial := m.get 41 (by decide)
  let m := give m key 0 serial (by decide)
  let m := give m key 1 share (by decide)
  let m := give m key 2 length (by decide)
  let m := give m key 3 due (by decide)
  let m := mark m share (serial + 1)
  tell (m.set 41 (serial + 1) (by decide)) 1 serial 0

/-- After a descriptor was stored, tells the controller. -/
@[inline] def kick (m : M) (word : UInt64) : M :=
  if m.get 13 (by decide) = 1 then finish (write m 106 0 word (by decide)) 109
  else finish (write m 104 0 word (by decide)) 107

/-- The caller wants to receive a frame. -/
def receives (m : M) (start length : UInt64) : M :=
  let data := m.get 28 (by decide)
  let buffer := m.get 25 (by decide)
  let k := (start - data) / buffer
  let count := m.get 44 (by decide)
  let size := m.get 23 (by decide)
  if data ≤ start && (k < m.get 26 (by decide) && (start = data + buffer * k && (length = buffer && (!lent m k && count < size)))) then
    let i := round (m.get 43 (by decide) + count) size
    let address := place m i
    let m := (lend m i k 0 0).set 44 (count + 1) (by decide)
    let m := care m 96 6 start length (by decide)
    let m := store m 99 address (low start + if i + 1 = size then 2 else 0) 0 (high start) 0 (by decide)
    kick m 0x1c
  else refuse m

/-- The caller wants to send one. -/
def sends (m : M) (start length : UInt64) : M :=
  let data := m.get 28 (by decide)
  let buffer := m.get 25 (by decide)
  let k := (start - data) / buffer
  let count := m.get 46 (by decide)
  let size := m.get 24 (by decide)
  if 14 ≤ length && (length ≤ 1514 && (data ≤ start && (k < m.get 26 (by decide) &&
      (start + length ≤ data + buffer * k + buffer && (!lent m k && count < size))))) then
    let i := round (m.get 45 (by decide) + count) size
    let address := place m (m.get 23 (by decide) + i)
    let due := later (now m) (m.get 27 (by decide))
    let soon := later (now m) 1000
    let old := m.get 33 (by decide)
    let unit := unit m
    let m := (lend m (256 + i) k length due).set 46 (count + 1) (by decide)
    let m := rest m (if old ≤ soon then old else soon)
    let m := care m 96 6 (start / unit * unit) ((start % unit + length + (unit - 1)) / unit * unit) (by decide)
    let m := store m 99 address (low start) (32768 + length + if i + 1 = size then 1073741824 else 0) (high start) 1 (by decide)
    kick m 0x21c
  else refuse m

/-- The caller wants something. -/
def submit (m : M) (what start length : UInt64) : M :=
  if m.get 30 (by decide) ≠ 4 ∨ 36028797018963968 ≤ m.get 41 (by decide) then refuse m
  else if what = 3 then receives m start length
  else sends m start length

/-! ## Frames -/

/-- Nothing more to look at in the rings. -/
def rests (m : M) (p : UInt64) (h : p.toNat ≤ 99) : M :=
  have h3 : (p + 3).toNat = p.toNat + 3 := toNat_add_of_le (z := 3232) (by simp; omega)
  let m := settled m
  let late : Bool := m.get 34 (by decide) ≤ now m
  if m.get 46 (by decide) = 0 then
    if late then finish (read m p 0x8 (by omega)) (p + 3) else finish m p
  else
    let m := write m p 0 0x21c (by omega)
    if late then finish (read m (p + 3) 0x8 (by omega)) (p + 6) else finish m (p + 3)

/-- Looks at the oldest request to receive. The list goes on at this place. -/
def nextReceive (m : M) (p : UInt64) (h : p.toNat ≤ 99) : M :=
  if m.get 44 (by decide) = 0 then rests m p h
  else finish (load m p (place m (m.get 43 (by decide))) 0 (by omega)) (p + 3)

/-- Looks at the oldest request to send, or to receive. -/
def nextSend (m : M) (p : UInt64) (h : p.toNat ≤ 99) : M :=
  if m.get 46 (by decide) = 0 then nextReceive m p h
  else finish (load m p (place m (m.get 23 (by decide) + m.get 45 (by decide))) 1 (by omega)) (p + 3)

/-- The descriptor of the oldest request was read. -/
def loaded (m : M) (address first a b : UInt64) : M :=
  let send := m.get 45 (by decide)
  let sending := m.get 46 (by decide)
  let receive := m.get 43 (by decide)
  let receiving := m.get 44 (by decide)
  let size := m.get 23 (by decide)
  if m.get 30 (by decide) ≠ 4 then quiet m
  else if first = 1 ∧ sending ≠ 0 ∧ address = place m (size + send) then
    if ¬ set b 2147483648 then nextReceive m 96 (by decide)
    else if b / 67108864 % 16 ≠ 0 then fail m
    else
      let ticket := of m (256 + send) 0 (by decide)
      let share := of m (256 + send) 1 (by decide) % 1024
      let length := of m (256 + send) 2 (by decide)
      let next := round (send + 1) (m.get 24 (by decide))
      let m := ((mark m share 0).set 45 next (by decide)).set 46 (sending - 1) (by decide)
      nextSend (tell m 6 ticket length) 96 (by decide)
  else if first = 0 ∧ receiving ≠ 0 ∧ address = place m receive then
    if ¬ set a 1 then rests m 96 (by decide)
    else
      let ticket := of m receive 0 (by decide)
      let share := of m receive 1 (by decide) % 1024
      let buffer := m.get 25 (by decide)
      let start := m.get 28 (by decide) + buffer * share
      let next := round (receive + 1) size
      let length := b % 8192
      let m := ((mark m share 0).set 43 next (by decide)).set 44 (receiving - 1) (by decide)
      let m := if Ethernet.fits (set b 16384 && set b 32768) length buffer then tell m 6 ticket length else tell m 5 ticket 0
      nextReceive (care m 96 7 start buffer (by decide)) 99 (by decide)
  else quiet m

/-- The interrupts were read. -/
def interrupted (m : M) (v : UInt64) : M :=
  let p := m.get 30 (by decide)
  if p = 3 ∧ m.get 31 (by decide) = m.get 14 (by decide) + 1 then
    let t := later (now m) 1000000
    let m := rest (look (asks (phase m 4) 0) t) t
    finish (write (write m 96 0x28 0x8f2 (by decide)) 99 0 0x1c (by decide)) 102
  else if p = 4 then
    if v / 16 % 8 ≠ 0 ∨ set v 2048 then fail m
    else if m.get 16 (by decide) = 1 then nextSend m 96 (by decide)
    else nextSend (write m 96 0x24 (low v) (by decide)) 99 (by decide)
  else quiet m

/-- A register was read. -/
def heard (m : M) (register v : UInt64) : M :=
  if register = 0x8 then ready m v
  else if register = 0x24 then interrupted m v
  else if register = 0x34 then told m v
  else if register = 0 then
    if m.get 30 (by decide) = 0 then if v = 0x10 then ask (far m 1) 0x14 else again m
    else quiet m
  else if register = 0x14 then halted m v
  else quiet m

/-- It is now this late. -/
def tick (m : M) (late : UInt64) : M :=
  let time := now m
  let time := if time < late then late else time
  let m := m.set 32 time (by decide)
  let p := m.get 30 (by decide)
  if p = 5 then fail m
  else if p = 4 then
    if m.get 46 (by decide) ≠ 0 ∧ of m (256 + m.get 45 (by decide)) 3 (by decide) ≤ time then fail m
    else ask (rest m (later time 1000)) 0x24
  else ask (rest m (later time 1000)) (if p = 0 then 0 else 0x8)

/-! ## A call -/

/-- Whether the words are a driver's. -/
@[inline] def shapes (m : M) : Bool :=
  let size := m.get 23 (by decide)
  let sizeS := m.get 24 (by decide)
  let buffer := m.get 25 (by decide)
  let data := m.get 28 (by decide)
  m.get 8 (by decide) ≤ 18446744073709289472 && (data ≤ 18446744073675997184 && (m.get 14 (by decide) ≤ 8 &&
    (m.get 17 (by decide) ≤ 2 && (m.get 19 (by decide) < 4294967296 && (m.get 20 (by decide) < 32 && (m.get 21 (by decide) < 8 &&
      (m.get 22 (by decide) ≤ 4 && (size ≤ 256 && (sizeS ≤ 256 && (64 ≤ buffer && (buffer ≤ 16320 && (m.get 26 (by decide) ≤ 1024 &&
        (buffer % 64 = 0 && (data % 64 = 0 &&
        (m.get 36 (by decide) < 32 && (m.get 41 (by decide) ≤ 36028797018963968 && (m.get 43 (by decide) < size &&
          (m.get 44 (by decide) ≤ size && (m.get 45 (by decide) < sizeS && m.get 46 (by decide) ≤ sizeS)))))))))))))))))))

/-- One call, as the words 64 to 68 say. Word 56 gets 1, or 0 if the words are not a driver's or the call is none. -/
@[export odo_drive_gem_step]
def step (m : M) : M :=
  let what := m.get 64 (by decide)
  if what ≤ 4 ∧ shapes m then
    let a := m.get 65 (by decide)
    let b := m.get 66 (by decide)
    let m := (m.set 56 1 (by decide)).set 57 0 (by decide)
    if what = 0 then tick m a
    else if what = 1 then heard m a b
    else if what = 2 then loaded m a b (m.get 67 (by decide)) (m.get 68 (by decide))
    else submit m what a b
  else m.set 56 0 (by decide)

end OdoDrive.Core.Gem
