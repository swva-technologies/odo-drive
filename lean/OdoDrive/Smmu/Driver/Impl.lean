-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl
import OdoDrive.Words.Impl

/-!
# The driver of an SMMU: the core

The code that runs. The end of `OdoDrive.Smmu.Driver.Spec` says what each word of its memory means, and
`Refinement` proves that a call answers what the specification says. A call makes at most one round of its loop for each
device.

**The list of actions** begins at word 96, as in the NVMe driver's core. The writers know its places in advance.
-/

namespace OdoDrive.Core.Smmu

/-- The memory of this core. -/
abbrev M := Mem 264

/-! ## Numbers -/

/-- A time so late that it never comes. -/
abbrev never : UInt64 := 0xffffffffffffffff

/-- So long after a time, but not after `never`. -/
@[inline] def later (time wait : UInt64) : UInt64 := if never - wait < time then never else time + wait

/-- The low half of a number. -/
@[inline] def low (a : UInt64) : UInt64 := a % 4294967296

/-- The high half. -/
@[inline] def high (a : UInt64) : UInt64 := a / 4294967296

/-! ## The list -/

/-- Writes three words of the list. -/
@[inline] def put (m : M) (place w a b : UInt64) (h : place.toNat + 3 ≤ 264) : M :=
  have h1 : (place + 1).toNat = place.toNat + 1 := toNat_add_of_le (z := 264) (by simp; omega)
  have h2 : (place + 2).toNat = place.toNat + 2 := toNat_add_of_le (z := 264) (by simp; omega)
  ((m.set place w (by simp; omega)).set (place + 1) a (by simp; omega)).set (place + 2) b (by simp; omega)

/-- Asks for a value to be written to a register of the SMMU. -/
@[inline] def write (m : M) (place register value : UInt64) (h : place.toNat + 3 ≤ 264) : M :=
  put m place (1 + 4294967296 * register) value 0 h

/-- Asks for a register. -/
@[inline] def read (m : M) (place register : UInt64) (h : place.toNat + 3 ≤ 264) : M := put m place (2 + 4294967296 * register) 0 0 h

/-- Asks for one word to be stored. -/
@[inline] def single (m : M) (address value : UInt64) : M := (put m 96 0x100000003 address 0 (by decide)).set 99 value (by decide)

/-- Eight words in a row. -/
def eight (m : M) (p a b c d e f g i : UInt64) (h : p.toNat + 8 ≤ 264) : M :=
  have k : ∀ n : UInt64, n.toNat < 8 → (p + n).toNat < (264 : UInt64).toNat := fun n hn => by
    rw [toNat_add_of_le (z := 264) (by simp; omega)]; simp; omega
  let m := (((m.set p a (by simp; omega)).set (p + 1) b (k 1 (by decide))).set (p + 2) c (k 2 (by decide))).set (p + 3) d (k 3 (by decide))
  (((m.set (p + 4) e (k 4 (by decide))).set (p + 5) f (k 5 (by decide))).set (p + 6) g (k 6 (by decide))).set (p + 7) i (k 7 (by decide))

/-- Asks for sixteen words to be stored, the first one last: eight, and eight more. The list goes on at word 115. -/
@[inline] def store (m : M) (address a b c d e f g i a' b' c' d' e' f' g' i' : UInt64) : M :=
  eight (eight (put m 96 0x1000000003 address 0 (by decide)) 99 a b c d e f g i (by decide)) 107 a' b' c' d' e' f' g' i' (by decide)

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
/-- When something has to be over. -/
@[inline] def due (m : M) (t : UInt64) : M := m.set 34 t (by decide)

/-- The time. -/
@[inline] def now (m : M) : UInt64 := m.get 32 (by decide)

/-- One of the news. -/
@[inline] def tell (m : M) (kind a b : UInt64) : M := put m 57 kind a b (by decide)

/-! ## Places -/

/-- Where the words of a device's place begin. A number that no place has leads to the first one. -/
@[inline] def slot (key : UInt64) : UInt64 := if key < 17 then 128 + 8 * key else 128

theorem slot_small (key : UInt64) : 128 ≤ (slot key).toNat ∧ (slot key).toNat + 8 ≤ 264 := by
  unfold slot
  split
  · next h =>
    rw [UInt64.lt_iff_toNat_lt] at h
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] at *; omega
  · decide

theorem slot_word (key : UInt64) {n : UInt64} (h : n.toNat < 8) : (slot key + n).toNat = (slot key).toNat + n.toNat := by
  have := slot_small key
  exact toNat_add_of_le (z := 264) (by simp; omega)

/-- A word of a place: 0 its mark, 1 its stream, 2 its link, 3 and 4 its rings, 5 and 6 its buffers. -/
@[inline] def of (m : M) (key n : UInt64) (h : n.toNat < 8) : UInt64 :=
  m.get (slot key + n) (by have := slot_small key; rw [slot_word key h]; simp; omega)

/-- Another word there. -/
@[inline] def give (m : M) (key n v : UInt64) (h : n.toNat < 8) : M :=
  m.set (slot key + n) v (by have := slot_small key; rw [slot_word key h]; simp; omega)

/-- Fills a place. -/
def fill (m : M) (key mark stream link start length data size : UInt64) : M :=
  let m := give m key 0 mark (by decide)
  let m := give m key 1 stream (by decide)
  let m := give m key 2 link (by decide)
  let m := give m key 3 start (by decide)
  let m := give m key 4 length (by decide)
  let m := give m key 5 data (by decide)
  give m key 6 size (by decide)

/-- Whether a request has a place. -/
@[inline] def taken (m : M) (key : UInt64) : Bool := m.get 38 (by decide) < of m key 0 (by decide)

/-- What the loops over the places know. -/
abbrev Places : Known := fun left _ _ _ => left.toNat ≤ 16

/-- One round less. -/
theorem fewer {left : UInt64} (h0 : left ≠ 0) (h : left.toNat ≤ 16) : (left - 1).toNat ≤ 16 := by
  have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  have : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  omega

/-! ## Where the tables are -/

/-- How many pages the first table of a device has. -/
@[inline] def roots (m : M) : UInt64 :=
  let bits := m.get 12 (by decide)
  if bits ≤ 39 then 1 else (1 : UInt64) <<< (bits - 39)

/-- The entry of a stream. -/
@[inline] def entry (m : M) (stream : UInt64) : UInt64 := m.get 8 (by decide) + 64 * stream

/-- What comes after the table of streams. -/
@[inline] def tables (m : M) : UInt64 := m.get 8 (by decide) + ((64 : UInt64) <<< m.get 15 (by decide))

/-- The first table of a device. -/
@[inline] def root (m : M) (key : UInt64) : UInt64 := tables m + 4096 * (roots m * key)

/-- Its other tables. -/
@[inline] def below (m : M) (key : UInt64) : UInt64 := tables m + 4096 * (roots m * m.get 16 (by decide)) + 4096 * (8 * key)

/-- What the register that says what runs gets, before anything is translated. -/
@[inline] def queue (m : M) : UInt64 := if m.get 14 (by decide) = 1 then 24 else 8

/-! ## Descriptors -/

/-- A descriptor for the `2 ^ by_` bytes from `p` on. The rings are from `a` to `b` and the buffers from `c` to `d`, `next` are the four tables of the next level,
and `bits` is what a block or a page has beside its address. -/
def descriptor (a b c d next bits by_ p : UInt64) : UInt64 :=
  let last := p + (((1 : UInt64) <<< by_) - 1)
  let place := p >>> by_
  if (a ≤ p && last ≤ b) || (c ≤ p && last ≤ d) then p + bits
  else if by_ = 12 then 0
  else if a >>> by_ = place then next + 3
  else if b >>> by_ = place then next + 4099
  else if c >>> by_ = place then next + 8195
  else if d >>> by_ = place then next + 12291
  else 0

/-- Asks for eight descriptors to be stored. -/
def eightOf (m : M) (address a b c d next bits by_ p : UInt64) : M :=
  let size := (1 : UInt64) <<< by_
  let x0 := descriptor a b c d next bits by_ p
  let x1 := descriptor a b c d next bits by_ (p + size)
  let x2 := descriptor a b c d next bits by_ (p + 2 * size)
  let x3 := descriptor a b c d next bits by_ (p + 3 * size)
  let x4 := descriptor a b c d next bits by_ (p + 4 * size)
  let x5 := descriptor a b c d next bits by_ (p + 5 * size)
  let x6 := descriptor a b c d next bits by_ (p + 6 * size)
  let x7 := descriptor a b c d next bits by_ (p + 7 * size)
  finish (store m address (low x0) (high x0) (low x1) (high x1) (low x2) (high x2) (low x3) (high x3) (low x4) (high x4) (low x5) (high x5) (low x6) (high x6)
    (low x7) (high x7)) 115

/-- The end of a range with this number. -/
@[inline] def pick (n a b c d : UInt64) : UInt64 := if n = 0 then a else if n = 1 then b else if n = 2 then c else d

/-- One piece of a device's tables. -/
def piece (m : M) (key n : UInt64) : M :=
  let a := of m key 3 (by decide)
  let b := a + of m key 4 (by decide) - 1
  let c := of m key 5 (by decide)
  let d := c + of m key 6 (by decide) - 1
  let first := 64 * roots m
  let others := below m key
  if n < first then
    let address := root m key + 64 * n
    eightOf m address a b c d others 0x7fd 30 (8589934592 * n)
  else
    let n := n - first
    let table := n / 64
    let address := others + 64 * n
    if table < 4 then eightOf m address a b c d (others + 16384) 0x7fd 21 (pick table a b c d / 1073741824 * 1073741824 + 16777216 * (n % 64))
    else eightOf m address a b c d 0 0x7ff 12 (pick (table - 4) a b c d / 2097152 * 2097152 + 32768 * (n % 64))

/-! ## Small steps -/

/-- The SMMU has to stop. -/
def stop (m : M) (p : UInt64) : M :=
  let soon := later (now m) 1000
  let m := due (rest (phase m p) soon) never
  finish (read (write m 96 0x20 0 (by decide)) 99 0x24 (by decide)) 102

/-- And every request ends. -/
@[inline] def fail (m : M) : M :=
  let since := m.get 38 (by decide)
  stop (tell m 3 since 0) 9

/-- After the stores that are in the list up to `p`, the SMMU has to forget what it read. -/
def flushed (m : M) (p phase_ : UInt64) (h : p.toNat ≤ 124) : M :=
  let place := 4 - m.get 35 (by decide)
  let soon := later (now m) 10
  let end_ := later (now m) (m.get 18 (by decide))
  let m := due (rest ((phase m phase_).set 35 place (by decide)) soon) end_
  finish (write m p 0x98 place (by omega)) (p + 3)

/-- The registers before the SMMU takes orders, and the word that lets it. -/
def begin_ (m : M) : M :=
  let start := m.get 8 (by decide)
  let orders := below m (m.get 16 (by decide))
  let runs := queue m
  let how := if m.get 17 (by decide) = 1 then 0xd75 else 0
  let depth := m.get 15 (by decide)
  let soon := later (now m) 10
  let end_ := later (now m) (m.get 18 (by decide))
  let m := due (rest ((phase m 1).set 35 0 (by decide)) soon) end_
  let m := write m 96 0x28 how (by decide)
  let m := write m 99 0x2c 4 (by decide)
  let m := write m 102 0x80 (low start) (by decide)
  let m := write m 105 0x84 (high start) (by decide)
  let m := write m 108 0x88 depth (by decide)
  let m := write m 111 0x90 (low orders + 2) (by decide)
  let m := write m 114 0x94 (high orders) (by decide)
  let m := write m 117 0x98 0 (by decide)
  let m := write m 120 0x9c 0 (by decide)
  finish (write m 123 0x20 runs (by decide)) 126

/-- The SMMU has stopped, and takes orders again. -/
def resume (m : M) : M :=
  let runs := queue m
  let soon := later (now m) 10
  let end_ := later (now m) (m.get 18 (by decide))
  let m := due (rest ((phase m 10).set 35 0 (by decide)) soon) end_
  let m := write m 96 0x98 0 (by decide)
  let m := write m 99 0x9c 0 (by decide)
  finish (write m 102 0x20 runs (by decide)) 105

/-- The driver waits for requests. -/
@[inline] def idle (m : M) : M := due (rest (phase m 4) never) never

/-! ## Requests -/

/-- The request is refused. -/
@[inline] def refuse (m : M) : M := quiet (tell m 2 0 0)

/-- Whether two ranges share something. -/
@[inline] def meets (a la b lb : UInt64) : Bool := if a ≤ b then b - a < la else a - b < lb

/-- Whether a range can be lent. -/
def lendable (m : M) (start length : UInt64) : Bool :=
  let data := m.get 20 (by decide)
  let size := m.get 21 (by decide)
  start % 4096 = 0 && (length % 4096 = 0 && (1 ≤ length && (data ≤ start && (length ≤ size && start - data ≤ size - length))))

/-- Whether a device has a part of one of these ranges, or this stream. -/
def clashes (m : M) (key stream start length data size : UInt64) : Bool :=
  let a := of m key 3 (by decide)
  let la := of m key 4 (by decide)
  let b := of m key 5 (by decide)
  let lb := of m key 6 (by decide)
  of m key 1 (by decide) = stream || (meets a la start length || (meets b lb start length || (meets a la data size || meets b lb data size)))

/-- The device gets a place. -/
def accept (m : M) (key stream start length data size : UInt64) : M :=
  let serial := m.get 37 (by decide)
  let time := now m
  let m := fill m key (serial + 1) stream 0 start length data size
  let m := m.set 36 key (by decide)
  let m := due (rest (phase (far m 0) 5) time) never
  quiet (tell (m.set 37 (serial + 1) (by decide)) 1 serial 0)

/-- The caller wants to lend memory to a device. The loop looks for a free place, and whether another device has a part of the memory. -/
def lend (m : M) (stream start length data size : UInt64) (h : (m.get 16 (by decide)).toNat ≤ 16) : M :=
  if m.get 30 (by decide) = 4 && (m.get 37 (by decide) < 36028797018963968 && (stream < (1 : UInt64) <<< m.get 15 (by decide) &&
      (lendable m start length && (lendable m data size && !meets start length data size)))) then
    loop Places (m.get 16 (by decide)) (m.get 16 (by decide)) 0 0 m h
      (fun left found _ _ m h0 known =>
        if taken m (left - 1) then
          if clashes m (left - 1) stream start length data size then .stop (refuse m) else .again found 0 0 m (fewer h0 known)
        else .again (left - 1) 0 0 m (fewer h0 known))
      (fun found _ _ m _ => if found < m.get 16 (by decide) then accept m found stream start length data size else refuse m)
  else refuse m

/-- The device at this place is cut off. -/
def sever (m : M) (key stream : UInt64) : M :=
  let serial := m.get 37 (by decide)
  let m := fill m (m.get 16 (by decide)) (serial + 1) stream 0 0 0 0 0
  let m := give m key 2 1 (by decide)
  let m := (m.set 36 key (by decide)).set 37 (serial + 1) (by decide)
  let m := tell m 1 serial 0
  let address := entry m stream
  flushed (single m address 12) 100 8 (by decide)

/-- Finds the place of the device with this stream, or the number of places. -/
@[inline] def find (m : M) (stream : UInt64) (h : (m.get 16 (by decide)).toNat ≤ 16) (go : UInt64 → M → M) : M :=
  loop Places (m.get 16 (by decide)) (m.get 16 (by decide)) 0 0 m h
    (fun left found _ _ m h0 known =>
      .again (if taken m (left - 1) && of m (left - 1) 1 (by decide) = stream then left - 1 else found) 0 0 m (fewer h0 known))
    (fun found _ _ m _ => go found m)

/-- The caller wants a device cut off. -/
def cut (m : M) (stream : UInt64) (h : (m.get 16 (by decide)).toNat ≤ 16) : M :=
  if m.get 30 (by decide) = 4 && (m.get 37 (by decide) < 36028797018963968 && stream < (1 : UInt64) <<< m.get 15 (by decide)) then
    find m stream h fun found m =>
      if found < m.get 16 (by decide) && of m found 2 (by decide) = 2 then sever m found stream else refuse m
  else refuse m

/-! ## What the SMMU says -/

/-- The SMMU has carried out a flush. -/
def forgot (m : M) : M :=
  let p := m.get 30 (by decide)
  let key := m.get 36 (by decide)
  if p = 2 then
    let soon := later (now m) 10
    let end_ := later (now m) (m.get 18 (by decide))
    let runs := queue m
    finish (write (due (rest (phase m 3) soon) end_) 96 0x20 (runs + 1) (by decide)) 99
  else if p = 6 then
    let address := entry m (of m key 1 (by decide))
    flushed (single (give m key 2 1 (by decide)) address 13) 100 7 (by decide)
  else if p = 7 then quiet (idle (give m key 2 2 (by decide)))
  else if p = 8 then
    let other := m.get 16 (by decide)
    let a := of m key 0 (by decide)
    let b := of m other 0 (by decide)
    quiet (idle (tell (give (give m key 0 0 (by decide)) other 0 0 (by decide)) 5 a b))
  else if p = 11 then
    let since := m.get 38 (by decide)
    let serial := m.get 37 (by decide)
    let soon := later (now m) 10
    finish (write (due (rest (phase ((tell m 4 since 0).set 38 serial (by decide)) 12) soon) never) 96 0x20 0 (by decide)) 99
  else quiet m

/-- A register was read. -/
def heard (m : M) (register v : UInt64) : M :=
  let p := m.get 30 (by decide)
  if register = 0x9c then if v = m.get 35 (by decide) then forgot m else quiet m
  else if register = 0x24 then
    if p = 1 then if v % 32 = queue m then flushed m 96 2 (by decide) else quiet m
    else if p = 3 then if v % 32 = queue m + 1 then quiet (idle m) else quiet m
    else if p = 9 then if v % 32 = 0 then resume m else quiet m
    else if p = 10 then if v % 32 = queue m then flushed m 96 11 (by decide) else quiet m
    else if p = 12 then
      if v % 32 = 0 then
        let time := now m
        quiet (rest (phase (far m 0) 0) time)
      else quiet m
    else quiet m
  else quiet m

/-! ## Time -/

/-- The next piece of the phase is done. -/
@[inline] def further (m : M) (n : UInt64) : M :=
  let time := now m
  due (rest (far m (n + 1)) time) never

/-- The driver fills the table of streams and the queue of orders. -/
def prepare (m : M) (n : UInt64) : M :=
  let count := (1 : UInt64) <<< m.get 15 (by decide)
  if n < count then
    let address := entry m n
    finish (store (further m n) address 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) 115
  else if n = count then
    let address := below m (m.get 16 (by decide))
    finish (store (further m n) address 4 0 31 0 0x46 0 0 0 0x30 0 0 0 0x46 0 0 0) 115
  else begin_ m

/-- Word 5 of an entry. -/
def kind (m : M) : UInt64 :=
  let reach := m.get 13 (by decide)
  let code := if reach = 32 then 0 else if reach = 36 then 1 else if reach = 40 then 2 else if reach = 42 then 3 else if reach = 44 then 4 else 5
  let how := if m.get 17 (by decide) = 1 then 0x3500 else 0
  64 - m.get 12 (by decide) + 0x40 + how + 65536 * code + 524288

/-- The tables of a device are written, and its entry follows. -/
def enter (m : M) (key : UInt64) : M :=
  let address := entry m (of m key 1 (by decide))
  let first := root m key
  let how := kind m
  flushed (store m address 12 0 0 0 (key + 1) how (low first) (high first) 0 0 0 0 0 0 0 0) 115 6 (by decide)

/-- What there is to do at this time. -/
def passed (m : M) : M :=
  let p := m.get 30 (by decide)
  let n := m.get 31 (by decide)
  if p = 4 then quiet m
  else if p = 0 then prepare m n
  else if p = 5 then
    let key := m.get 36 (by decide)
    if n < 64 * roots m + 512 then piece (further m n) key n else enter m key
  else
    let end_ := m.get 34 (by decide)
    if p = 1 || (p = 3 || (p = 9 || (p = 10 || p = 12))) then
      if end_ ≤ now m || end_ = never then
        let soon := later (now m) 1000
        ask (due (rest m soon) never) 0x24
      else
        let soon := later (now m) 10
        ask (rest m soon) 0x24
    else if end_ ≤ now m then if p < 9 then fail m else stop m 9
    else
      let soon := later (now m) 10
      ask (rest m soon) 0x9c

/-- It is now this late. -/
def tick (m : M) (late : UInt64) : M :=
  let time := now m
  let time := if time < late then late else time
  passed (m.set 32 time (by decide))

/-! ## A call -/

/-- Whether the words of the configuration are a driver's. -/
def fits (m : M) : Bool :=
  let table := m.get 8 (by decide)
  let bits := m.get 12 (by decide)
  let depth := m.get 15 (by decide)
  let devices := m.get 16 (by decide)
  table ≤ 8796093022208 && (table % 4096 = 0 && (32 ≤ bits && (bits ≤ 43 && (6 ≤ depth && (depth ≤ 20 && (1 ≤ devices && (devices ≤ 16 &&
    (m.get 20 (by decide) ≤ 8796093022208 && m.get 21 (by decide) ≤ 8796093022208))))))))

/-- Whether the words of the state are. -/
def stands (m : M) : Bool :=
  let key := m.get 36 (by decide)
  m.get 31 (by decide) ≤ 1048577 && (m.get 35 (by decide) ≤ 4 && (key ≤ 16 && (m.get 37 (by decide) ≤ 36028797018963968 &&
    (of m key 1 (by decide) < 1048576 && (m.get 30 (by decide) ≠ 5 || (of m key 3 (by decide) ≤ 17592186044416 && (1 ≤ of m key 4 (by decide) &&
      (of m key 4 (by decide) ≤ 17592186044416 && (of m key 5 (by decide) ≤ 17592186044416 && (1 ≤ of m key 6 (by decide) &&
        of m key 6 (by decide) ≤ 17592186044416))))))))))

/-- One call, as the words 64 to 69 say. Word 56 gets 1, or 0 if the words are not a driver's or the call is none. -/
@[export odo_drive_smmu_step]
def step (m : M) : M :=
  let what := m.get 64 (by decide)
  if h : what ≤ 3 ∧ m.get 16 (by decide) ≤ 16 ∧ fits m ∧ stands m then
    let a := m.get 65 (by decide)
    let b := m.get 66 (by decide)
    have h : (m.get 16 (by decide)).toNat ≤ 16 := UInt64.le_iff_toNat_le.mp h.2.1
    let m := (m.set 56 1 (by decide)).set 57 0 (by decide)
    if what = 0 then tick m a
    else if what = 1 then heard m a b
    else if what = 2 then lend m a b (m.get 67 (by decide)) (m.get 68 (by decide)) (m.get 69 (by decide)) h
    else cut m a h
  else m.set 56 0 (by decide)

/-- Whether the device with the stream in word 65 has its memory. Word 60 gets 1 or 0. -/
@[export odo_drive_smmu_opened]
def opened (m : M) : M :=
  let stream := m.get 65 (by decide)
  if h : m.get 16 (by decide) ≤ 16 then
    find (m.set 56 1 (by decide)) stream (UInt64.le_iff_toNat_le.mp h) fun found m =>
      let yes := m.get 30 (by decide) < 9 && (found < m.get 16 (by decide) && of m found 2 (by decide) = 2)
      m.set 60 (if yes then 1 else 0) (by decide)
  else m.set 60 0 (by decide)

end OdoDrive.Core.Smmu
