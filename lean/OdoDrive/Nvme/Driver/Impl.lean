-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl
import OdoDrive.Words.Impl

/-!
# The NVMe driver: the core

The code that runs. The end of `OdoDrive.Nvme.Driver.Spec` says what each word of its memory means, and
`Refinement` proves that a call answers what the specification says. A call makes at most one round of its loops for each
place in the queue.

**The list of actions** begins at word 96, as in the GEM driver's core. The writers know its places in advance.
-/

namespace OdoDrive.Core.Nvme

/-- The memory of this core. -/
abbrev M := Mem 640

/-! ## Numbers -/

/-- A time so late that it never comes. -/
abbrev never : UInt64 := 0xffffffffffffffff

/-- So long after a time, but not after `never`. -/
@[inline] def later (time wait : UInt64) : UInt64 := if never - wait < time then never else time + wait

/-- The smaller one. -/
@[inline] def least (a b : UInt64) : UInt64 := if a ≤ b then a else b

/-- Whether bit `n` of a value is set, where `power` is 2 to the `n`. -/
@[inline] def set (value power : UInt64) : Bool := value / power % 2 = 1

/-- The low half of a number. -/
@[inline] def low (a : UInt64) : UInt64 := a % 4294967296

/-- The high half. -/
@[inline] def high (a : UInt64) : UInt64 := a / 4294967296

/-! ## The list -/

/-- Writes three words of the list. -/
@[inline] def put (m : M) (place w a b : UInt64) (h : place.toNat + 3 ≤ 640) : M :=
  have h1 : (place + 1).toNat = place.toNat + 1 := toNat_add_of_le (z := 640) (by simp; omega)
  have h2 : (place + 2).toNat = place.toNat + 2 := toNat_add_of_le (z := 640) (by simp; omega)
  ((m.set place w (by simp; omega)).set (place + 1) a (by simp; omega)).set (place + 2) b (by simp; omega)

/-- Asks for a value to be written to a register of the controller. -/
@[inline] def write (m : M) (place register value : UInt64) (h : place.toNat + 3 ≤ 640) : M :=
  put m place (1 + 4294967296 * register) value 0 h

/-- Asks for Controller Status. -/
@[inline] def read (m : M) (place : UInt64) (h : place.toNat + 3 ≤ 640) : M := put m place 0x1c00000002 0 0 h

/-- Asks for so many words of memory, this one first. -/
@[inline] def load (m : M) (place address count first : UInt64) (h : place.toNat + 3 ≤ 640) : M :=
  put m place (4 + 256 * first + 4294967296 * count) address 0 h

/-- Asks for a buffer to be made visible to the device (6) or to the processor (7). -/
@[inline] def care (m : M) (place kind start length : UInt64) (h : place.toNat + 3 ≤ 640) : M :=
  put m place kind start length h

/-- Eight words in a row. -/
def eight (m : M) (p a b c d e f g i : UInt64) (h : p.toNat + 8 ≤ 640) : M :=
  have k : ∀ n : UInt64, n.toNat < 8 → (p + n).toNat < (640 : UInt64).toNat := fun n hn => by
    rw [toNat_add_of_le (z := 640) (by simp; omega)]; simp; omega
  let m := (((m.set p a (by simp; omega)).set (p + 1) b (k 1 (by decide))).set (p + 2) c (k 2 (by decide))).set (p + 3) d (k 3 (by decide))
  (((m.set (p + 4) e (k 4 (by decide))).set (p + 5) f (k 5 (by decide))).set (p + 6) g (k 6 (by decide))).set (p + 7) i (k 7 (by decide))

/-- Asks for sixteen words to be stored, the first one last: eight, and eight more. -/
@[inline] def store (m : M) (p address a b c d e f g i a' b' c' d' e' f' g' i' : UInt64) (h : p.toNat + 19 ≤ 640) : M :=
  have h3 : (p + 3).toNat = p.toNat + 3 := toNat_add_of_le (z := 640) (by simp; omega)
  have h11 : (p + 11).toNat = p.toNat + 11 := toNat_add_of_le (z := 640) (by simp; omega)
  eight (eight (put m p 0x1000000003 address 0 (by omega)) (p + 3) a b c d e f g i (by omega)) (p + 11) a' b' c' d' e' f' g' i' (by omega)

/-- The list ends here. -/
@[inline] def finish (m : M) (place : UInt64) : M := (m.set 0 96 (by decide)).set 1 place (by decide)

/-- There are no actions. -/
@[inline] def quiet (m : M) : M := finish m 96

/-- Asks for Controller Status, and does nothing else. -/
@[inline] def ask (m : M) : M := finish (read m 96 (by decide)) 99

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

/-- Where the words of a place in the queue begin. A number that no place has leads to the first one. -/
@[inline] def slot (key : UInt64) : UInt64 := if key < 64 then 128 + 8 * key else 128

theorem slot_small (key : UInt64) : 128 ≤ (slot key).toNat ∧ (slot key).toNat + 8 ≤ 640 := by
  unfold slot
  split
  · next h =>
    rw [UInt64.lt_iff_toNat_lt] at h
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] at *; omega
  · decide

theorem slot_word (key : UInt64) {n : UInt64} (h : n.toNat < 8) : (slot key + n).toNat = (slot key).toNat + n.toNat := by
  have := slot_small key
  exact toNat_add_of_le (z := 640) (by simp; omega)

/-- A word of a place: 0 its mark, 1 where its buffer is, 2 how long that is, 3 when it is due, 4 whether it reads. -/
@[inline] def of (m : M) (key n : UInt64) (h : n.toNat < 8) : UInt64 :=
  m.get (slot key + n) (by have := slot_small key; rw [slot_word key h]; simp; omega)

/-- Another word there. -/
@[inline] def give (m : M) (key n v : UInt64) (h : n.toNat < 8) : M :=
  m.set (slot key + n) v (by have := slot_small key; rw [slot_word key h]; simp; omega)

/-- Whether a request has a place. -/
@[inline] def taken (m : M) (key : UInt64) : Bool := m.get 43 (by decide) < of m key 0 (by decide)

/-- The place after this one. -/
@[inline] def after (m : M) (i : UInt64) : UInt64 := if i + 1 = m.get 16 (by decide) then 0 else i + 1

/-- The doorbell with this number. -/
@[inline] def bell (m : M) (n : UInt64) : UInt64 := 4096 + n * ((4 : UInt64) <<< m.get 14 (by decide))

/-- What the loops over the places know. -/
abbrev Places : Known := fun left _ _ _ => left.toNat ≤ 64

/-! ## Small steps -/

/-- The controller has to stop. Every request ends. -/
def halt (m : M) (step : UInt64) : M :=
  let since := m.get 43 (by decide)
  let soon := later (now m) 10000
  let m := rest (phase (far (tell m 3 since 0) step) 1) soon
  finish (read (write m 96 0x14 0x460000 (by decide)) 99 (by decide)) 102

/-- It has to stop because something went wrong. -/
@[inline] def fail (m : M) : M := halt m 1

/-- The next admin command. -/
def send (m : M) (n step : UInt64) : M :=
  let start := m.get 8 (by decide)
  let kind : UInt64 := if n < 2 then 6 else if n = 2 then 9 else if n = 3 then 5 else 1
  let number := if n < 4 then n else 4
  let address := if n = 0 then start + 16384 else if n = 1 then start + 20480 else if n = 2 then 0 else if n = 3 then start + 12288
    else start + 8192
  let a := if n = 0 then 1 else if n = 1 then 0 else if n = 2 then 7 else 1 + 65536 * (m.get 16 (by decide) - 1)
  let b := if n < 3 then 0 else if n = 3 then 3 else 0x10001
  let soon := later (now m) 1000
  let end_ := later (now m) (m.get 19 (by decide))
  let head := bell m 1
  let tail := bell m 0
  let m := due (rest (phase (far m step) 5) soon) end_
  if n = 0 then
    let m := store m 96 (start + 64 * n) (kind + 65536 * number) (if n = 1 then 1 else 0) 0 0 0 0 (low address) (high address) 0 0 a b 0 0 0 0 (by decide)
    finish (write m 115 tail (n + 1) (by decide)) 118
  else
  let m := write m 96 head n (by decide)
  let m := store m 99 (start + 64 * n) (kind + 65536 * number) (if n = 1 then 1 else 0) 0 0 0 0 (low address) (high address) 0 0 a b 0 0 0 0 (by decide)
  finish (write m 118 tail (n + 1) (by decide)) 121

/-- The registers before the controller runs, and the word that lets it. -/
def enable (m : M) : M :=
  let start := m.get 8 (by decide)
  let soon := later (now m) 1000
  let end_ := later (now m) (m.get 18 (by decide))
  let m := due (rest (phase (far m 0) 4) soon) end_
  let m := write m 96 0x24 0xf000f (by decide)
  let m := write m 99 0x28 (low start) (by decide)
  let m := write m 102 0x2c (high start) (by decide)
  let m := write m 105 0x30 (low (start + 4096)) (by decide)
  let m := write m 108 0x34 (high (start + 4096)) (by decide)
  finish (write m 111 0x14 0x460001 (by decide)) 114

/-- The disk cannot be used as the caller said. -/
def unfit (m : M) (found : UInt64) : M :=
  let m := (rest (phase (far m 0) 7) never).set 41 found (by decide)
  finish (write m 96 0x14 0x460000 (by decide)) 99

/-! ## The talk -/

/-- Which admin command the driver waits for. -/
@[inline] def number (step : UInt64) : UInt64 := if step < 2 then 0 else if step < 5 then 1 else step - 3

/-- Where the driver looks in a step of the talk. -/
def place (m : M) (step : UInt64) : UInt64 :=
  let start := m.get 8 (by decide)
  if step = 1 then start + 16460
  else if step = 3 then start + 20480
  else if step = 4 then start + 20608 + 4 * (m.get 41 (by decide) % 16)
  else start + 4096 + 16 * number step

/-- Which word it reads first. -/
@[inline] def first (step : UInt64) : UInt64 := if step = 1 then 0 else if step = 3 then 0 else if step = 4 then 0 else 3

/-- The look itself, and nothing else. -/
def looks (m : M) (step : UInt64) : M :=
  let address := place m step
  finish (load m 96 address (if step = 1 then 1 else if step = 3 then 8 else if step = 4 then 1 else 4) (first step) (by decide)) 99

/-- The controller has answered an admin command. -/
def answered (m : M) (a b : UInt64) : M :=
  let step := m.get 31 (by decide)
  let n := number step
  if set b 65536 = false then quiet m
  else if b % 65536 ≠ n ∨ a / 65536 % 65536 ≠ 0 ∨ b / 131072 % 2048 ≠ 0 then fail m
  else if step = 0 ∨ step = 2 then looks (far m (step + 1)) (step + 1)
  else if step = 7 then
    let soon := later (now m) 1000000
    let head := bell m 1
    let m := due (rest (phase (far m 0) 6) soon) never
    let m := (((m.set 35 0 (by decide)).set 36 1 (by decide)).set 37 0 (by decide)).set 38 0 (by decide)
    finish (write m 96 head 5 (by decide)) 99
  else send m (n + 1) (step + 1)

/-- The most bytes that a request may move. -/
@[inline] def mostOf (w : UInt64) : UInt64 :=
  let e := w / 256 % 256
  if e = 0 ∨ 8 ≤ e then 1048576 else (4096 : UInt64) <<< e

/-- What the driver looked at in the talk: so many words, which stand from word 68 on. -/
def talked (m : M) (count : UInt64) : M :=
  let step := m.get 31 (by decide)
  if step = 1 then
    if count = 1 then
      let most := mostOf (m.get 68 (by decide))
      send (m.set 39 most (by decide)) 1 2
    else fail m
  else if step = 3 then
    if count = 8 then
      let g := m.get 74 (by decide)
      if g / 2097152 % 4 ≠ 0 then unfit m 0
      else
        let blocks := low (m.get 68 (by decide)) + 4294967296 * low (m.get 69 (by decide))
        looks (((far m 4).set 40 blocks (by decide)).set 41 (g / 65536 % 16) (by decide)) 4
    else fail m
  else if step = 4 then
    if count = 1 then
      let found := m.get 68 (by decide) % 16777216
      if found % 65536 = 0 ∧ found / 65536 = m.get 15 (by decide) then send (m.set 41 found (by decide)) 2 5 else unfit m found
    else fail m
  else if count = 4 then answered m (m.get 70 (by decide)) (m.get 71 (by decide))
  else fail m

/-! ## Requests -/

/-- The request is refused. -/
@[inline] def refuse (m : M) : M := quiet (tell m 2 0 0)

/-- The request gets the next place in the queue. The list goes on at `p`. -/
def take (m : M) (p kind start length second first last reads : UInt64) (h : p.toNat ≤ 99) : M :=
  have h19 : (p + 19).toNat = p.toNat + 19 := toNat_add_of_le (z := 640) (by simp; omega)
  let tail := m.get 38 (by decide)
  let next := after m tail
  let serial := m.get 42 (by decide)
  let end_ := later (now m) (m.get 19 (by decide))
  let old := least (m.get 34 (by decide)) end_
  let address := m.get 8 (by decide) + 8192 + 64 * tail
  let ring := bell m 2
  let m := give m tail 0 (serial + 1) (by decide)
  let m := give m tail 1 start (by decide)
  let m := give m tail 2 length (by decide)
  let m := give m tail 3 end_ (by decide)
  let m := give m tail 4 reads (by decide)
  let m := due ((m.set 38 next (by decide)).set 42 (serial + 1) (by decide)) old
  let m := tell m 1 serial 0
  let m := store m p address (kind + 65536 * tail) 1 0 0 0 0 (low start) (high start) (low second) (high second) (low first) (high first) last 0 0 0 (by omega)
  finish (write m (p + 19) ring next (by omega)) (p + 22)

/-- The second address in a command that moves this buffer. -/
@[inline] def second (m : M) (start length : UInt64) : UInt64 :=
  let next := (start - m.get 20 (by decide)) / 4096 + 1
  let here := 4096 - start % 4096
  if length ≤ here then 0
  else if length ≤ here + 4096 then start + here
  else m.get 8 (by decide) + 24576 + 4096 * (next / 256) + 8 * (next % 256)

/-- Whether two ranges share something. -/
@[inline] def meets (a la b lb : UInt64) : Bool := if a ≤ b then b - a < la else a - b < lb

/-- Whether a request may be made, but for the other requests. -/
def fits (m : M) (first count start length : UInt64) : Bool :=
  let blocks := m.get 40 (by decide)
  let data := m.get 20 (by decide)
  let size := 4096 * m.get 17 (by decide)
  1 ≤ count && (count ≤ 2048 && (length = count <<< m.get 15 (by decide) && (length ≤ m.get 39 (by decide) &&
    (count ≤ blocks && (first ≤ blocks - count &&
      (data ≤ start && (start % 512 = 0 && (length ≤ size && start - data ≤ size - length))))))))

/-- The caller wants to read (2) or to write (1). The loop looks whether another request has a part of the buffer. -/
def move (m : M) (kind first count start length : UInt64) (h : (m.get 16 (by decide)).toNat ≤ 64) : M :=
  if fits m first count start length then
    loop Places (m.get 16 (by decide)) 0 0 0 m h
      (fun left _ _ _ m h0 known =>
        if taken m (left - 1) && meets (of m (left - 1) 1 (by decide)) (of m (left - 1) 2 (by decide)) start length then .stop (refuse m)
        else .again 0 0 0 m (by
          have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
          have e2 : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
          show (left - 1).toNat ≤ 64
          omega))
      (fun _ _ _ m _ =>
        let other := second m start length
        take (care m 96 6 start length (by decide)) 99 kind start length other first (count - 1) (kind - 1) (by decide))
  else refuse m

/-- The caller wants something. -/
def submit (m : M) (what a b c d : UInt64) (h : (m.get 16 (by decide)).toNat ≤ 64) : M :=
  let tail := m.get 38 (by decide)
  if m.get 30 (by decide) ≠ 6 || (36028797018963968 ≤ m.get 42 (by decide) || (taken m tail || taken m (after m tail))) then refuse m
  else if what = 5 then take m 96 0 0 0 0 0 0 0 (by decide)
  else move m (if what = 3 then 2 else 1) a b c d h

/-- Looks at the next answer. The list goes on at `p`. -/
@[inline] def next (m : M) (p : UInt64) (h : p.toNat ≤ 99) : M :=
  let address := m.get 8 (by decide) + 12288 + 16 * m.get 35 (by decide)
  finish (load m p address 4 3 (by omega)) (p + 3)

/-- The next answer was read. -/
def completed (m : M) (a b : UInt64) : M :=
  let key := b % 65536
  let turn := m.get 36 (by decide)
  let head := m.get 35 (by decide)
  if b / 65536 % 2 ≠ turn then
    if m.get 37 (by decide) = 1 then
      let ring := bell m 3
      finish (write (m.set 37 0 (by decide)) 96 ring head (by decide)) 99
    else quiet m
  else if a / 65536 % 65536 = 1 && (key < m.get 16 (by decide) && taken m key) then
    let mark := of m key 0 (by decide)
    let start := of m key 1 (by decide)
    let length := of m key 2 (by decide)
    let reads := of m key 4 (by decide)
    let turn := if head + 1 = m.get 16 (by decide) then 1 - turn else turn
    let head := after m head
    let m := give m key 0 0 (by decide)
    let m := ((m.set 35 head (by decide)).set 36 turn (by decide)).set 37 1 (by decide)
    let m := if b / 131072 % 2048 = 0 then tell m 6 (mark - 1) length else tell m 5 (mark - 1) 0
    if reads = 1 then next (care m 96 7 start length (by decide)) 99 (by decide) else next m 96 (by decide)
  else fail m

/-- So many words of memory were read, this one first. They stand from word 68 on. -/
def loaded (m : M) (address first_ count : UInt64) : M :=
  let p := m.get 30 (by decide)
  if p = 6 then
    if address = m.get 8 (by decide) + 12288 + 16 * m.get 35 (by decide) ∧ first_ = 3 then
      if count = 4 then completed m (m.get 70 (by decide)) (m.get 71 (by decide)) else fail m
    else fail m
  else if p = 5 then
    let step := m.get 31 (by decide)
    if address = place m step ∧ first_ = first step then talked m count else fail m
  else if p = 3 ∨ p = 4 then fail m
  else quiet m

/-- A register was read. -/
def heard (m : M) (register v : UInt64) : M :=
  let p := m.get 30 (by decide)
  if register ≠ 0x1c then quiet m
  else if p = 1 then
    if set v 1 then quiet m
    else
      let since := m.get 43 (by decide)
      let serial := m.get 42 (by decide)
      let soon := if m.get 31 (by decide) = 0 then now m else later (now m) 100000
      quiet ((rest (phase (far (tell m 4 since 0) 0) 2) soon).set 43 serial (by decide))
  else if p = 4 then
    if set v 2 then fail m else if set v 1 then send m 0 0 else quiet m
  else if p = 6 then
    if set v 2 || !set v 1 then fail m else next m 96 (by decide)
  else quiet m

/-! ## Time -/

/-- Looks at the controller's state each second, and otherwise at its answers. -/
def watch (m : M) : M :=
  let time := now m
  if m.get 33 (by decide) ≤ time then
    let soon := later time 1000000
    ask (rest m soon)
  else next m 96 (by decide)

/-- One piece of the lists of pages. -/
def fill (m : M) (n : UInt64) : M :=
  let address := m.get 8 (by decide) + 24576 + 64 * n
  let a := m.get 20 (by decide) + 4096 * (256 * (n / 64) + 8 * (n % 64))
  let time := now m
  let m := rest (far m (n + 1)) time
  finish (store m 96 address (low a) (high a) (low (a + 4096)) (high (a + 4096)) (low (a + 8192)) (high (a + 8192)) (low (a + 12288)) (high (a + 12288))
    (low (a + 16384)) (high (a + 16384)) (low (a + 20480)) (high (a + 20480)) (low (a + 24576)) (high (a + 24576)) (low (a + 28672)) (high (a + 28672))
    (by decide)) 115

/-- Four answers are cleared. -/
def clear (m : M) (n : UInt64) : M :=
  let start := m.get 8 (by decide)
  let address := if n < 4 then start + 4096 + 64 * n else start + 12288 + 64 * (n - 4)
  let time := now m
  let m := rest (far m (n + 1)) time
  finish (store m 96 address 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (by decide)) 115

/-- What there is to do while requests can be made. The loop finds out when the first of them has to be over. -/
def serve (m : M) (h : (m.get 16 (by decide)).toNat ≤ 64) : M :=
  if m.get 34 (by decide) ≤ now m then
    loop Places (m.get 16 (by decide)) never 0 0 m h
      (fun left a _ _ m h0 known =>
        .again (if taken m (left - 1) then least a (of m (left - 1) 3 (by decide)) else a) 0 0 m (by
          have hl : left.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
          have e2 : (left - 1).toNat = left.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
          show (left - 1).toNat ≤ 64
          omega))
      (fun a _ _ m _ => if a ≤ now m then fail m else watch (due m a))
  else watch m

/-- What there is to do at this time. -/
def passed (m : M) (h : (m.get 16 (by decide)).toNat ≤ 64) : M :=
  let p := m.get 30 (by decide)
  let time := now m
  let step := m.get 31 (by decide)
  if p = 6 then serve m h
  else if p = 5 then
    if m.get 34 (by decide) ≤ time then fail m
    else
      let soon := later time 1000
      looks (rest m soon) step
  else if p = 4 then
    if m.get 34 (by decide) ≤ time then fail m
    else
      let soon := later time 1000
      ask (rest m soon)
  else if p = 1 then
    let soon := later time 10000
    ask (rest m soon)
  else if p = 0 then
    if step < 64 * ((m.get 17 (by decide) + 255) / 256) then fill m step else halt m 0
  else if p = 2 then
    if m.get 33 (by decide) ≤ time then quiet (rest (phase (far m 0) 3) time) else quiet m
  else if p = 3 then
    if step < 4 + m.get 16 (by decide) / 4 then clear m step else enable m
  else quiet m

/-- It is now this late. -/
def tick (m : M) (late : UInt64) (h : (m.get 16 (by decide)).toNat ≤ 64) : M :=
  let time := now m
  let time := if time < late then late else time
  passed (m.set 32 time (by decide)) h

/-! ## A call -/

/-- Whether the words are a driver's. -/
@[inline] def shapes (m : M) : Bool :=
  let depth := m.get 16 (by decide)
  let step := m.get 31 (by decide)
  m.get 8 (by decide) ≤ 18446744073172680704 && (m.get 20 (by decide) ≤ 18446744073172680704 && (m.get 14 (by decide) < 16 &&
    (m.get 15 (by decide) ≤ 12 && (1 ≤ depth && (depth ≤ 64 && (m.get 17 (by decide) ≤ 65536 &&
      (step ≤ 1048576 && ((m.get 30 (by decide) ≠ 5 || step ≤ 7) && (m.get 35 (by decide) < depth && (m.get 36 (by decide) ≤ 1 &&
        (m.get 38 (by decide) < depth && (m.get 39 (by decide) ≤ 1048576 && m.get 42 (by decide) ≤ 36028797018963968))))))))))))

/-- One call, as the words 64 to 75 say. Word 56 gets 1, or 0 if the words are not a driver's or the call is none. -/
@[export odo_drive_nvme_step]
def step (m : M) : M :=
  let what := m.get 64 (by decide)
  if h : what ≤ 5 ∧ (what = 2 → m.get 67 (by decide) ≤ 8) ∧ m.get 16 (by decide) ≤ 64 ∧ shapes m then
    let a := m.get 65 (by decide)
    let b := m.get 66 (by decide)
    let c := m.get 67 (by decide)
    have h : (m.get 16 (by decide)).toNat ≤ 64 := UInt64.le_iff_toNat_le.mp h.2.2.1
    let m := (m.set 56 1 (by decide)).set 57 0 (by decide)
    if what = 0 then tick m a h
    else if what = 1 then heard m a b
    else if what = 2 then loaded m a b c
    else submit m what a b c (m.get 68 (by decide)) h
  else m.set 56 0 (by decide)

end OdoDrive.Core.Nvme
