-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl
import OdoDrive.Words.Impl

/-!
# The xHCI driver: the core

The code that runs. The end of `OdoDrive.Xhci.Driver.Spec` says what each word of its memory means, and
`Refinement` proves that a call answers what the specification says. It has no loop.

**The list of actions** begins at word 800. The writers know its places in advance, so `put` needs no look at how
long the list is, and `finish` says at the end where it is. Only what follows an event reads that end again.
-/

namespace OdoDrive.Core.Xhci

/-- The memory of this core. -/
abbrev M := Mem 880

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

/-- One less, but not less than 0. -/
@[inline] def less (a : UInt64) : UInt64 := if a = 0 then 0 else a - 1

/-- The other bit. -/
@[inline] def other (a : UInt64) : UInt64 := if a = 0 then 1 else 0

/-! ## The list -/

/-- Writes three words of the list. -/
@[inline] def put (m : M) (place w a b : UInt64) (h : place.toNat + 3 ≤ 880) : M :=
  have h1 : (place + 1).toNat = place.toNat + 1 := toNat_add_of_le (z := 880) (by simp; omega)
  have h2 : (place + 2).toNat = place.toNat + 2 := toNat_add_of_le (z := 880) (by simp; omega)
  ((m.set place w (by simp; omega)).set (place + 1) a (by simp; omega)).set (place + 2) b (by simp; omega)

/-- Asks for a value to be written to a register of the controller. -/
@[inline] def write (m : M) (place register value : UInt64) (h : place.toNat + 3 ≤ 880) : M :=
  put m place (1 + 4294967296 * register) value 0 h

/-- Asks for a register to be read. -/
@[inline] def read (m : M) (place register : UInt64) (h : place.toNat + 3 ≤ 880) : M :=
  put m place (2 + 4294967296 * register) 0 0 h

/-- Asks for the four words of an event, the last one first. -/
@[inline] def load (m : M) (place address : UInt64) (h : place.toNat + 3 ≤ 880) : M :=
  put m place 0x400000304 address 0 h

/-- Asks for a buffer to be made visible to the device (6) or to the processor (7). -/
@[inline] def care (m : M) (place kind start length : UInt64) (h : place.toNat + 3 ≤ 880) : M :=
  put m place kind start length h

/-- Asks for four words to be stored, the last one last. -/
@[inline] def store (m : M) (place address a b d e : UInt64) (h : place.toNat + 7 ≤ 880) : M :=
  have h3 : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 880) (by simp; omega)
  have h4 : (place + 4).toNat = place.toNat + 4 := toNat_add_of_le (z := 880) (by simp; omega)
  have h5 : (place + 5).toNat = place.toNat + 5 := toNat_add_of_le (z := 880) (by simp; omega)
  have h6 : (place + 6).toNat = place.toNat + 6 := toNat_add_of_le (z := 880) (by simp; omega)
  (((((put m place 0x400000303 address 0 (by omega)).set (place + 3) a (by simp; omega)).set (place + 4) b
    (by simp; omega)).set (place + 5) d (by simp; omega)).set (place + 6) e (by simp; omega))

/-- The list ends here. -/
@[inline] def finish (m : M) (place : UInt64) : M := (m.set 0 800 (by decide)).set 1 place (by decide)

/-- There are no actions. -/
@[inline] def quiet (m : M) : M := finish m 800

/-- Asks for a register, and does nothing else. -/
@[inline] def ask (m : M) (register : UInt64) : M := finish (read m 800 register (by decide)) 803

/-! ## Words of the state -/

/-- Another phase. -/
@[inline] def phase (m : M) (p : UInt64) : M := m.set 24 p (by decide)
/-- How far the phase is. -/
@[inline] def far (m : M) (n : UInt64) : M := m.set 25 n (by decide)
/-- When there is something to do again. -/
@[inline] def rest (m : M) (t : UInt64) : M := m.set 27 t (by decide)
/-- The open work. -/
@[inline] def work (m : M) (w : UInt64) : M := m.set 28 w (by decide)
/-- When it has to be over. -/
@[inline] def due (m : M) (t : UInt64) : M := m.set 29 t (by decide)
/-- The slot that it is for. -/
@[inline] def slot (m : M) (n : UInt64) : M := m.set 31 n (by decide)
/-- The next event. -/
@[inline] def turn (m : M) (n lap : UInt64) : M := (m.set 45 n (by decide)).set 46 lap (by decide)
/-- How many ports are left to look at. -/
@[inline] def look (m : M) (n : UInt64) : M := m.set 48 n (by decide)

/-- The time. -/
@[inline] def now (m : M) : UInt64 := m.get 26 (by decide)
/-- Where the driver's own part of the memory begins. -/
@[inline] def base (m : M) : UInt64 := m.get 23 (by decide)

/-! ## Lanes -/

/-- Where the words of a lane begin. A number that no lane has leads to the first one. -/
@[inline] def lane (key : UInt64) : UInt64 := if key < 132 then 128 + 5 * key else 128

theorem lane_small (key : UInt64) : 128 ≤ (lane key).toNat ∧ (lane key).toNat + 5 ≤ 788 := by
  unfold lane
  split
  · next h =>
    rw [UInt64.lt_iff_toNat_lt] at h
    simp only [UInt64.reduceToNat] at h
    have e : (5 * key).toNat = 5 * key.toNat := by
      rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega)
    have : (128 + 5 * key).toNat = 128 + (5 * key).toNat := toNat_add_of_le (z := 880) (by rw [e]; simp; omega)
    omega
  · decide

theorem lane_word (key : UInt64) {n : UInt64} (h : n.toNat < 5) : (lane key + n).toNat = (lane key).toNat + n.toNat := by
  have := lane_small key
  exact toNat_add_of_le (z := 880) (by simp; omega)

/-- A word of a lane: 0 its mode, 1 its cycle bit, 2 its ticket, 3 its length, 4 its door. -/
@[inline] def of (m : M) (key n : UInt64) (h : n.toNat < 5) : UInt64 :=
  m.get (lane key + n) (by have := lane_small key; rw [lane_word key h]; simp; omega)

/-- Another word there. -/
@[inline] def give (m : M) (key n v : UInt64) (h : n.toNat < 5) : M :=
  m.set (lane key + n) v (by have := lane_small key; rw [lane_word key h]; simp; omega)

/-- Another mode. -/
@[inline] def mode (m : M) (key v : UInt64) : M := give m key 0 v (by decide)

/-! ## News -/

/-- One of the news. Its place is one of 57, 60, 63 and 66. -/
@[inline] def tell (m : M) (place kind ticket moved : UInt64) (h : place.toNat ≤ 66) : M :=
  put m place kind ticket moved (by omega)

/-- The news when a lane is closed and its buffer is free. -/
@[inline] def freed (m : M) (place key : UInt64) (h : place.toNat ≤ 66) : M :=
  let mode := of m key 0 (by decide)
  let ticket := of m key 2 (by decide)
  if mode = 2 then tell m place 5 ticket 0 h
  else if mode = 5 then tell m place 4 ticket 0 h
  else m

/-! ## Small steps -/

/-- What was read says that it is too early. -/
@[inline] def again (m : M) : M := quiet (rest m (later (now m) 1000))

/-- What becomes of the open work when the driver gives it up. -/
def giveUp (m : M) : M :=
  let w := m.get 28 (by decide)
  let key := 4 * m.get 31 (by decide)
  if w = 1 ∨ w = 2 ∨ w = 4 then
    let ticket := m.get 32 (by decide)
    tell (work m 0) 57 5 ticket 0 (by decide)
  else if w = 5 then
    let ticket := of m key 2 (by decide)
    tell (mode (work m 0) key 5) 57 3 ticket 0 (by decide)
  else if w = 6 then mode (work m 0) key 4
  else work m 0

/-- The controller has failed. -/
def fail (m : M) : M :=
  let m := giveUp m
  let soon := later (now m) 1000
  let m := look (rest (far (phase m 0) 0) soon) 0
  finish (read (write m 800 0x10000 0 (by decide)) 803 0x10004 (by decide)) 806

/-- Port Status and Control of the port at a place. -/
@[inline] def portStatus (m : M) (place : UInt64) : UInt64 :=
  if h : place < 32 then
    have h : place.toNat < 32 := h
    have e : (96 + place).toNat = 96 + place.toNat := toNat_add_of_le (z := 880) (by simp; omega)
    if place < m.get 15 (by decide) then
      0x10400 + 16 * less (m.get (96 + place) (by rw [e]; simp; omega) % 256)
    else 0x10400
  else 0x10400

/-- After the events: looks at the next port, if any is left to look at. -/
@[inline] def onward (m : M) (place : UInt64) (h : place.toNat + 3 ≤ 880) : M :=
  let left := m.get 48 (by decide)
  if left = 0 then finish m place
  else
    let register := portStatus m (left - 1)
    finish (read m place register h) (place + 3)

/-- The address of an event. -/
@[inline] def eventAt (m : M) (n : UInt64) : UInt64 := base m + 2560 + 16 * n

/-! ## The start -/

/-- Told to the controller when the memory is filled. -/
def begin (m : M) : M :=
  let b := base m
  let slots := m.get 14 (by decide)
  let ports := m.get 15 (by decide)
  let m := look (turn ((phase m 4).set 44 1 (by decide)) 0 1) ports
  let m := write m 800 0x10038 slots (by decide)
  let m := write m 803 0x10030 (low b) (by decide)
  let m := write m 806 0x10034 (high b) (by decide)
  let m := write m 809 0x10018 (low (b + 2048) + 1) (by decide)
  let m := write m 812 0x1001c (high (b + 2048)) (by decide)
  let m := write m 815 0x20038 (low (b + 2560)) (by decide)
  let m := write m 818 0x2003c (high (b + 2560)) (by decide)
  let m := write m 821 0x20034 (high (b + 2112)) (by decide)
  let m := write m 824 0x20030 (low (b + 2112)) (by decide)
  let m := write m 827 0x20028 1 (by decide)
  let m := write m 830 0x20030 (low (b + 2112)) (by decide)
  let m := write m 833 0x20034 (high (b + 2112)) (by decide)
  let m := write m 836 0x20020 3 (by decide)
  let m := write m 839 0x10000 5 (by decide)
  finish (read m 842 0x10004 (by decide)) 845

/-- The device context of a slot. -/
@[inline] def device (m : M) (n : UInt64) : UInt64 := base m + (m.get 14 (by decide) + 1) * 4096 + 2048 * n

/-- The first two words of a cell at the start, as one number. -/
@[inline] def firstOf (m : M) (cell : UInt64) : UInt64 :=
  let inside := cell % 256
  if cell / 256 = 0 then
    if inside < 128 then
      if inside = 0 then if m.get 19 (by decide) = 0 then 0 else base m + 3072
      else if 2 * inside ≤ m.get 14 (by decide) then device m (2 * inside) else 0
    else if inside = 132 then base m + 2560
    else if 192 ≤ inside then
      let n := 2 * (inside - 192)
      let pads := m.get 19 (by decide)
      if n < pads then base m - m.get 18 (by decide) * (pads - n) else 0
    else 0
  else 0

/-- The other two, likewise. -/
@[inline] def secondOf (m : M) (cell : UInt64) : UInt64 :=
  let page := cell / 256
  let inside := cell % 256
  if page = 0 then
    if inside < 128 then if 2 * inside + 1 ≤ m.get 14 (by decide) then device m (2 * inside + 1) else 0
    else if inside = 132 then 32
    else if 192 ≤ inside then
      let n := 2 * (inside - 192) + 1
      let pads := m.get 19 (by decide)
      if n < pads then base m - m.get 18 (by decide) * (pads - n) else 0
    else 0
  else if page ≤ m.get 14 (by decide) ∧ inside < 132 ∧ inside % (m.get 17 (by decide) / 16) = 0 then
    base m + 4096 * page + 3073
  else 0

/-- Fills one cell. -/
def fillCell (m : M) (place cell : UInt64) (h : place.toNat + 7 ≤ 880) : M :=
  let x := firstOf m cell
  let y := secondOf m cell
  store m place (base m + 16 * cell) (low x) (high x) (low y) (high y) h

/-- Fills four. -/
def fill (m : M) (n : UInt64) : M :=
  let m := far m (n + 1)
  let m := fillCell m 800 (4 * n) (by decide)
  let m := fillCell m 807 (4 * n + 1) (by decide)
  let m := fillCell m 814 (4 * n + 2) (by decide)
  let m := fillCell m 821 (4 * n + 3) (by decide)
  finish (read m 828 0x10004 (by decide)) 831

/-- A lane as it is at the start. -/
@[inline] def fresh (m : M) (key : UInt64) : M :=
  if key < 132 then
    let m := give m key 0 0 (by decide)
    let m := give m key 1 1 (by decide)
    let m := give m key 2 0 (by decide)
    let m := give m key 3 0 (by decide)
    give m key 4 0 (by decide)
  else m

/-- One lane is closed after the controller stood still. -/
def release (m : M) : M :=
  let n := m.get 25 (by decide)
  let slots := m.get 14 (by decide)
  let m := if n < 132 then freed m 57 n (by decide) else m
  let m := fresh m n
  if n < 4 * slots + 3 then finish (read (far m (n + 1)) 800 0x10004 (by decide)) 803
  else finish (read (write (phase m 1) 800 0x10000 2 (by decide)) 803 0x10000 (by decide)) 806

/-- The driver hears whether the controller stands still, is ready, or is in order. -/
def status (m : M) (v : UInt64) : M :=
  let p := m.get 24 (by decide)
  if p = 0 then if set v 1 then release m else again m
  else if p = 2 then
    if set v 2048 then again m else ask (far (phase m 3) 0) 0x10004
  else if p = 3 then
    let n := m.get 25 (by decide)
    if n < (m.get 14 (by decide) + 1) * 96 then fill m n else begin m
  else if p = 4 ∧ set v 1 then again m
  else if p = 4 ∨ p = 5 then
    if set v 1 ∨ set v 4 ∨ set v 4096 then fail m
    else
      let m := rest ((phase m 5).set 47 32 (by decide)) never
      let m := write m 800 0x10004 0x18 (by decide)
      let m := write m 803 0x20020 3 (by decide)
      finish (load m 806 (eventAt m (m.get 45 (by decide) % 32)) (by decide)) 809
  else quiet m

/-! ## Commands -/

/-- Writes the command that the state names, after the actions before `place`, and rings the bell. -/
def command (m : M) (place : UInt64) (h : place.toNat ≤ 860) : M :=
  have h7 : (place + 7).toNat = place.toNat + 7 := toNat_add_of_le (z := 880) (by simp; omega)
  have h14 : (place + 14).toNat = place.toNat + 14 := toNat_add_of_le (z := 880) (by simp; omega)
  let kind := m.get 30 (by decide)
  let n := m.get 31 (by decide)
  let b := base m
  let cycle := m.get 44 (by decide) % 2
  let p := if kind = 9 ∨ kind = 10 ∨ kind = 15 then 0 else b + 4096 * n
  let target := if kind = 15 then of m (4 * n + m.get 33 (by decide) % 4) 4 (by decide) % 32 else 0
  let m := (work m 1).set 44 (other cycle) (by decide)
  let m := store m place (b + 2064) (low (b + 2048)) (high (b + 2048)) 0 (6146 + other cycle) (by omega)
  let m := store m (place + 7) (b + 2048) (low p) (high p) 0 (1024 * kind + cycle + 65536 * target + 16777216 * n) (by omega)
  finish (write m (place + 14) 0x30000 0 (by omega)) (place + 17)

/-- The next lane of the command's slot to stop, from `first` on, or 3 if none is left. -/
@[inline] def unstopped (m : M) (first : UInt64) : UInt64 :=
  let key := 4 * m.get 31 (by decide)
  if first = 0 ∧ of m key 0 (by decide) ≠ 0 then 0
  else if first ≤ 1 ∧ of m (key + 1) 0 (by decide) ≠ 0 then 1
  else if first ≤ 2 ∧ of m (key + 2) 0 (by decide) ≠ 0 then 2
  else 3

/-- On the way to give a slot back: stops the next endpoint, or asks for the end of the slot. -/
def closing (m : M) (first : UInt64) : M :=
  let e := unstopped m first
  command ((m.set 33 e (by decide)).set 30 (if e = 3 then 10 else 15) (by decide)) 800 (by decide)

/-- The context of an endpoint. -/
def endpoint (m : M) (place address key interval packet type burst : UInt64) (h : place.toNat + 14 ≤ 880) : M :=
  have h7 : (place + 7).toNat = place.toNat + 7 := toNat_add_of_le (z := 880) (by simp; omega)
  let ring := base m + 4096 * (key / 4) + 3072 + 64 * (key % 4)
  let cycle := of m key 1 (by decide) % 2
  let packet := 65536 * (packet % 65536)
  let average := if type = 2 ∨ type = 6 then 3072 else packet + 8
  let m := store m place address (65536 * (interval % 256)) (packet + 256 * (burst % 256) + 8 * (type % 8) + 6) (low ring + cycle) (high ring) (by omega)
  store m (place + 7) (address + 16) average 0 0 0 (by omega)

/-- The slot's own context. -/
@[inline] def about (m : M) (address : UInt64) : M :=
  store m 800 address (low (m.get 34 (by decide))) (low (m.get 35 (by decide))) (low (m.get 36 (by decide))) 0 (by decide)

/-- Which contexts count. -/
@[inline] def flags (m : M) (place address n : UInt64) (h : place.toNat + 7 ≤ 880) : M := store m place address 0 n 0 0 h

/-- Gives the controller the command that the state names, with what it needs in the input context. -/
def send (m : M) : M :=
  let kind := m.get 30 (by decide)
  let n := m.get 31 (by decide)
  let at_ := base m + 4096 * n
  let size := m.get 17 (by decide)
  if kind = 11 then
    let m := about m (at_ + size)
    let m := endpoint m 807 (at_ + 2 * size) (4 * n) 0 (m.get 37 (by decide)) 4 0 (by decide)
    command (flags m 821 at_ 3 (by decide)) 828 (by decide)
  else if kind = 13 then
    let m := endpoint m 800 (at_ + 2 * size) (4 * n) 0 (m.get 37 (by decide)) 4 0 (by decide)
    command (flags m 814 at_ 2 (by decide)) 821 (by decide)
  else if kind = 12 then
    let one := m.get 38 (by decide)
    let two := m.get 41 (by decide)
    let more := m.get 40 (by decide)
    let m := about m (at_ + size)
    let m := endpoint m 807 (at_ + (one + 1) * size) (4 * n + 1) (m.get 39 (by decide)) (more % 65536) (more / 65536 % 256)
      (more / 16777216 % 256) (by decide)
    if two = 0 then command (flags m 821 at_ (low (1 + ((1 : UInt64) <<< one))) (by decide)) 828 (by decide)
    else
      let more := m.get 43 (by decide)
      let m := endpoint m 821 (at_ + (two + 1) * size) (4 * n + 2) (m.get 42 (by decide)) (more % 65536) (more / 65536 % 256)
        (more / 16777216 % 256) (by decide)
      command (flags m 835 at_ (low (1 + ((1 : UInt64) <<< one) + ((1 : UInt64) <<< two))) (by decide)) 842 (by decide)
  else command m 800 (by decide)

/-! ## Requests -/

/-- The request is refused. -/
@[inline] def refuse (m : M) : M := quiet (tell m 57 2 0 0 (by decide))

/-- The request is taken. -/
@[inline] def take (m : M) (key : UInt64) : M :=
  let serial := m.get 49 (by decide)
  tell (m.set 49 (serial + 1) (by decide)) 57 1 (256 * serial + key) 0 (by decide)

/-- Work with a limit is open that is no transfer. -/
@[inline] def opened (m : M) (w kind n : UInt64) : M :=
  let ticket := 256 * m.get 49 (by decide)
  let m := take m 0
  let m := ((slot (work m w) n).set 30 kind (by decide)).set 32 ticket (by decide)
  let m := m.set 33 0 (by decide)
  let end_ := later (now m) (m.get 20 (by decide))
  due m end_

/-- Notes what the command says about the device. -/
def shaped (m : M) : M :=
  let m := m.set 34 (m.get 75 (by decide)) (by decide)
  let m := m.set 35 (m.get 76 (by decide)) (by decide)
  let m := m.set 36 (m.get 77 (by decide)) (by decide)
  let m := m.set 37 (m.get 78 (by decide)) (by decide)
  let m := m.set 38 (m.get 79 (by decide)) (by decide)
  let m := m.set 39 (m.get 80 (by decide)) (by decide)
  let m := m.set 40 (m.get 81 (by decide)) (by decide)
  let m := m.set 41 (m.get 82 (by decide)) (by decide)
  let m := m.set 42 (m.get 83 (by decide)) (by decide)
  m.set 43 (m.get 84 (by decide)) (by decide)

/-- Notes that it says nothing. -/
def shapeless (m : M) : M :=
  let m := (((m.set 34 0 (by decide)).set 35 0 (by decide)).set 36 0 (by decide)).set 37 0 (by decide)
  let m := (((m.set 38 0 (by decide)).set 39 0 (by decide)).set 40 0 (by decide)).set 41 0 (by decide)
  (m.set 42 0 (by decide)).set 43 0 (by decide)

/-- Whether an endpoint can be one that a command describes. -/
@[inline] def good (number more : UInt64) : Bool :=
  let type := more / 65536 % 256
  (2 ≤ number && number < 32) && (type = 2 || (type = 6 || type = 7))

/-- Whether the driver can carry out this command now. -/
@[inline] def allowed (m : M) (kind n : UInt64) : Bool :=
  let one := m.get 79 (by decide)
  let two := m.get 82 (by decide)
  let key := 4 * n
  one < 32 && (two < 32 &&
    (if kind = 9 then n = 0
    else 1 ≤ n && (n ≤ m.get 14 (by decide) &&
      (kind = 10 || (of m (key + 3) 0 (by decide) = 1 &&
        (if kind = 11 then of m key 0 (by decide) = 0
        else if kind = 13 then of m key 0 (by decide) = 1
        else kind = 12 && (of m key 0 (by decide) = 1 && (of m (key + 1) 0 (by decide) = 0 &&
          (of m (key + 2) 0 (by decide) = 0 && (good one (m.get 81 (by decide)) && (two = 0 || good two (m.get 84 (by decide)) && two ≠ one)))))))))))

/-- The caller wants a command to be carried out. -/
def commands (m : M) (kind n : UInt64) : M :=
  if m.get 28 (by decide) = 0 ∧ allowed m kind n then
    if kind = 10 ∧ of m (4 * n + 3) 0 (by decide) ≠ 1 then
      let ticket := 256 * m.get 49 (by decide)
      quiet (tell (take m 0) 60 6 ticket 0 (by decide))
    else if kind = 11 then ask (shaped (opened m 2 kind n)) 0x10004
    else if kind = 10 then closing (shaped (opened m 1 kind n)) 0
    else send (shaped (opened m 1 kind n))
  else refuse m

/-- The caller wants a port to be reset. -/
def resets (m : M) (place : UInt64) : M :=
  if m.get 28 (by decide) = 0 ∧ place < m.get 15 (by decide) then
    let register := portStatus m place
    finish (write (shapeless (opened m 4 0 place)) 800 register 0x210 (by decide)) 803
  else refuse m

/-- The lane has a request now. -/
@[inline] def lend (m : M) (key length : UInt64) : M :=
  let ticket := 256 * m.get 49 (by decide) + key
  let cycle := of m key 1 (by decide) % 2
  let m := take m key
  give (give (give (mode m key 2) key 1 (other cycle) (by decide)) key 2 ticket (by decide)) key 3 length (by decide)

/-- Whether a request can be a lane's now. -/
@[inline] def idle (m : M) (n e : UInt64) : Bool :=
  1 ≤ n && (n ≤ m.get 14 (by decide) && (e < 3 && (of m (4 * n + e) 0 (by decide) = 1 &&
    !(m.get 28 (by decide) = 1 && m.get 31 (by decide) = n))))

/-- Whether a buffer of this length has to be the large one, for a lane that may have it. -/
@[inline] def big (m : M) (length : UInt64) : Bool := m.get 55 (by decide) ≠ 0 && 256 < length

/-- Whether a lane has a buffer. -/
@[inline] def shut (m : M) (key : UInt64) : Bool :=
  let mode := of m key 0 (by decide)
  mode = 2 || mode = 5

/-- The caller wants a control transfer with data. -/
def controls (m : M) (n e setup start length : UInt64) : M :=
  let share := m.get 21 (by decide) + 1024 * n
  if idle m n e ∧ e = 0 ∧ start = share ∧ 1 ≤ length ∧ length ≤ 512 ∧ m.get 28 (by decide) = 0 then
    let key := 4 * n
    let cycle := of m key 1 (by decide) % 2
    let ring := base m + 4096 * n + 3072
    let end_ := later (now m) (m.get 20 (by decide))
    let m := due (slot (work (lend m key length) 5) n) end_
    let m := care m 800 6 share length (by decide)
    let m := store m 803 (ring + 48) (low ring) (high ring) 0 (6146 + other cycle) (by decide)
    let m := store m 810 (ring + 32) 0 0 0 (4128 + cycle) (by decide)
    let m := store m 817 (ring + 16) (low start) (high start) length (68644 + cycle) (by decide)
    let m := store m 824 ring (low setup) (high setup) 8 (198720 + cycle) (by decide)
    finish (write m 831 (0x30000 + 4 * n) 1 (by decide)) 834
  else refuse m

/-- And without. -/
def commands0 (m : M) (n e setup : UInt64) : M :=
  if idle m n e ∧ e = 0 ∧ m.get 28 (by decide) = 0 then
    let key := 4 * n
    let share := m.get 21 (by decide) + 1024 * n
    let cycle := of m key 1 (by decide) % 2
    let ring := base m + 4096 * n + 3072
    let end_ := later (now m) (m.get 20 (by decide))
    let m := due (slot (work (lend m key 0) 5) n) end_
    let m := care m 800 6 share 0 (by decide)
    let m := store m 803 (ring + 48) (low ring) (high ring) 0 (6146 + other cycle) (by decide)
    let m := store m 810 (ring + 32) 0 0 0 (69664 + cycle) (by decide)
    let m := store m 817 (ring + 16) (low setup) (high setup) 8 (2112 + cycle) (by decide)
    let m := store m 824 ring (low (ring + 16)) (high (ring + 16)) 0 (6144 + cycle) (by decide)
    finish (write m 831 (0x30000 + 4 * n) 1 (by decide)) 834
  else refuse m

/-- The caller wants to wait for a report, or to move data in bulk. -/
def reports (m : M) (n e start length : UInt64) : M :=
  let large := big m length
  let share := if large then m.get 21 (by decide) + 65536 * n else m.get 21 (by decide) + 1024 * n + (256 + 256 * e)
  if idle m n e ∧ e ≠ 0 ∧ start = share ∧ 1 ≤ length ∧ length ≤ (if large then 65536 else 256) ∧
      ¬ (large = true ∧ shut m (4 * n + (3 - e)) = true) then
    let key := 4 * n + e
    let cycle := of m key 1 (by decide) % 2
    let door := of m key 4 (by decide) % 256
    let ring := base m + 4096 * n + 3072 + 64 * e
    let m := lend m key length
    let m := care m 800 6 start length (by decide)
    let m := store m 803 (ring + 16) (low ring) (high ring) 0 (6146 + other cycle) (by decide)
    let m := store m 810 ring (low start) (high start) length (1060 + cycle) (by decide)
    finish (write m 817 (0x30000 + 4 * n) door (by decide)) 820
  else refuse m

/-- The caller wants something. -/
def submit (m : M) (what a b : UInt64) : M :=
  if m.get 24 (by decide) ≠ 5 ∨ 36028797018963968 ≤ m.get 49 (by decide) then refuse m
  else if what = 3 then resets m a
  else if what = 4 then commands m a b
  else
    let setup := m.get 75 (by decide)
    if what = 5 then commands0 m a b setup
    else
      let start := m.get 76 (by decide)
      let length := m.get 77 (by decide)
      if what = 6 then controls m a b setup start length else reports m a b start length

/-! ## Events -/

/-- A lane's request is over. -/
@[inline] def over (m : M) (kind ticket moved : UInt64) : M := tell m 57 kind ticket moved (by decide)

/-- An endpoint has news. -/
def transferred (m : M) (n e entry code left : UInt64) : M :=
  let key := 4 * n + e
  let was := of m key 0 (by decide)
  if was = 2 then
    let length := of m key 3 (by decide)
    let ticket := of m key 2 (by decide)
    if length ≠ 0 ∧ entry = (if e = 0 then 1 else 0) then
      let good := code = 1 ∨ code = 13
      let m := if good ∧ left ≤ length then over m 6 ticket (length - left) else over m 5 ticket 0
      let start := if e ≠ 0 ∧ big m length then m.get 21 (by decide) + 65536 * n
        else m.get 21 (by decide) + 1024 * n + (if e = 0 then 0 else 256 + 256 * e)
      let m := care m 800 7 start length (by decide)
      if good ∧ e = 0 then finish (mode (work m 6) key 3) 803
      else finish (mode (if e = 0 then work m 0 else m) key (if good then 1 else 4)) 803
    else
      let m := if e = 0 then work m 0 else m
      if length = 0 ∧ entry = 2 then
        if code = 1 then quiet (mode (over m 6 ticket 0) key 1) else quiet (mode (over m 5 ticket 0) key 4)
      else quiet (mode (over m 3 ticket 0) key 5)
  else if was = 3 ∧ entry = 2 then
    quiet (mode (if e = 0 then work m 0 else m) key (if code = 1 then 1 else 4))
  else quiet m

/-- Opens a lane if the device has its endpoint. -/
@[inline] def opens (m : M) (key door : UInt64) : M :=
  if door = 0 then m else give (mode m key 1) key 4 door (by decide)

/-- The command is over. -/
def completed (m : M) (code n : UInt64) : M :=
  let kind := m.get 30 (by decide)
  let ticket := m.get 32 (by decide)
  let mine := 4 * m.get 31 (by decide)
  if kind = 9 then
    if code ≠ 1 then quiet (over (work m 0) 5 ticket 0)
    else if 1 ≤ n ∧ n ≤ m.get 14 (by decide) ∧ of m (4 * n) 0 (by decide) = 0 ∧ of m (4 * n + 1) 0 (by decide) = 0 ∧
        of m (4 * n + 2) 0 (by decide) = 0 ∧ of m (4 * n + 3) 0 (by decide) = 0 then
      quiet (over (mode ((work m 0).set 50 n (by decide)) (4 * n + 3) 1) 6 ticket 0)
    else fail m
  else if kind = 10 then
    if code ≠ 1 then fail m
    else
      let m := freed m 57 mine (by decide)
      let m := freed m 60 (mine + 1) (by decide)
      let m := freed m 63 (mine + 2) (by decide)
      let m := tell m 66 6 ticket 0 (by decide)
      quiet (mode (mode (mode (mode (work m 0) mine 0) (mine + 1) 0) (mine + 2) 0) (mine + 3) 0)
  else if kind = 15 then
    if code = 1 ∨ code = 12 ∨ code = 19 then
      let done := m.get 33 (by decide)
      closing m (if done < 3 then done + 1 else 3)
    else fail m
  else if code ≠ 1 then
    let m := over (work m 0) 5 ticket 0
    quiet (if kind = 11 then mode m mine 4 else m)
  else
    let m := over (work m 0) 6 ticket 0
    if kind = 11 then quiet (opens m mine 1)
    else if kind = 12 then
      let one := m.get 38 (by decide)
      let two := m.get 41 (by decide)
      quiet (opens (opens m (mine + 1) one) (mine + 2) two)
    else quiet m

/-- The command ring stands still. -/
def restarts (m : M) : M :=
  let b := base m
  let m := (work m 0).set 44 1 (by decide)
  let m := mode m (4 * m.get 31 (by decide)) 4
  let m := store m 800 (b + 2048) 0 0 0 0 (by decide)
  let m := write m 807 0x10018 (low (b + 2048) + 1) (by decide)
  finish (write m 810 0x1001c (high (b + 2048)) (by decide)) 813

/-- A new event: its four words, the first two as one. -/
def event (m : M) (entry d e : UInt64) : M :=
  let type := e / 1024 % 64
  let code := d / 16777216 % 256
  if type = 32 then
    let from_ := base m + 4096
    let place := entry - from_
    let n := place / 4096 + 1
    let inside := place % 4096 - 3072
    if set e 4 ∨ code = 14 ∨ code = 15 ∨ code = 26 ∨ code = 27 ∨ code = 28 ∨ entry < from_ ∨ m.get 14 (by decide) < n ∨
        place % 4096 < 3072 ∨ 192 ≤ inside ∨ inside % 16 ≠ 0 then quiet m
    else transferred m n (inside / 64) (inside % 64 / 16) code (d % 16777216)
  else if type = 33 then
    let w := m.get 28 (by decide)
    if w = 1 then
      if entry = base m + 2048 then if code = 24 then fail m else completed m code (e / 16777216 % 256) else quiet m
    else if w = 3 ∧ code = 24 then restarts m
    else quiet m
  else if type = 34 then quiet (look m (m.get 15 (by decide)))
  else if type = 37 then fail m
  else quiet m

/-- Counts the event, and goes on to the next. -/
def counted (m : M) : M :=
  let n := (m.get 45 (by decide) % 32 + 1) % 32
  let lap := m.get 46 (by decide) % 2
  let batch := m.get 47 (by decide)
  let place := m.get 1 (by decide)
  if h : place ≤ 860 then
    have h : place.toNat ≤ 860 := h
    have h3 : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 880) (by simp; omega)
    have h6 : (place + 6).toNat = place.toNat + 6 := toNat_add_of_le (z := 880) (by simp; omega)
    let m := (turn m n (if n = 0 then other lap else lap)).set 47 (less batch) (by decide)
    let next := eventAt m n
    let m := write m place 0x20038 (low next + 8) (by omega)
    let m := write m (place + 3) 0x2003c (high next) (by omega)
    if less batch = 0 then onward (rest m (now m)) (place + 6) (by omega)
    else finish (load m (place + 6) next (by omega)) (place + 9)
  else m

/-- An event was read. -/
def loaded (m : M) (address first a b d e : UInt64) : M :=
  let p := m.get 24 (by decide)
  if p < 3 then quiet m
  else if p ≠ 5 then fail m
  else if address ≠ eventAt m (m.get 45 (by decide) % 32) ∨ first ≠ 3 ∨ 4294967296 ≤ a ∨ 4294967296 ≤ b ∨ 4294967296 ≤ d ∨
      4294967296 ≤ e then fail m
  else if e % 2 ≠ m.get 46 (by decide) % 2 then onward m 800 (by decide)
  else
    let m := event m (a + 4294967296 * b) d e
    if m.get 24 (by decide) ≠ 5 then m else counted m

/-! ## Ports, registers and time -/

/-- A port's status was read. -/
def looked (m : M) (register v : UInt64) : M :=
  let place := m.get 48 (by decide) - 1
  let m := ((look m place).set 51 (place + 1) (by decide)).set 52 (low v) (by decide)
  let m := write m 800 register (512 + 131072 * (v / 131072 % 128)) (by decide)
  if m.get 28 (by decide) = 4 ∧ m.get 31 (by decide) = place ∧ set v 2097152 then
    let ticket := m.get 32 (by decide)
    if set v 2 then onward (over (work m 0) 6 ticket 0) 803 (by decide) else onward (over (work m 0) 5 ticket 0) 803 (by decide)
  else onward m 803 (by decide)

/-- More of a device's context is cleared. -/
def clears (m : M) (n : UInt64) : M :=
  let at_ := device m (m.get 31 (by decide)) + 64 * n
  let m := m.set 33 (n + 1) (by decide)
  let m := store m 800 at_ 0 0 0 0 (by decide)
  let m := store m 807 (at_ + 16) 0 0 0 0 (by decide)
  let m := store m 814 (at_ + 32) 0 0 0 0 (by decide)
  let m := store m 821 (at_ + 48) 0 0 0 0 (by decide)
  finish (read m 828 0x10004 (by decide)) 831

/-- A register was read. -/
def heard (m : M) (register v : UInt64) : M :=
  let p := m.get 24 (by decide)
  if register = 0x10004 then
    if p = 5 ∧ m.get 28 (by decide) = 2 then
      if set v 4 ∨ set v 4096 then fail m
      else
        let n := m.get 33 (by decide)
        if n < 32 then clears m n else send m
    else status m v
  else if register = 0x10000 then
    if p = 1 then if set v 2 then again m else ask (phase m 2) 0x10004
    else quiet m
  else
    let left := m.get 48 (by decide)
    if p = 5 ∧ left ≠ 0 ∧ register = portStatus m (left - 1) then looked m register v else quiet m

/-- The driver looks at what it waits for. -/
def poll (m : M) : M :=
  let p := m.get 24 (by decide)
  if p = 6 then
    let soon := later (now m) 1000
    let m := rest (far (phase m 0) 0) soon
    finish (read (write m 800 0x10000 0 (by decide)) 803 0x10004 (by decide)) 806
  else if p = 1 then ask (rest m (later (now m) 1000)) 0x10000
  else ask (rest m (if p = 5 then never else later (now m) 1000)) 0x10004

/-- It is now this late. -/
def tick (m : M) (late : UInt64) : M :=
  let time := now m
  let time := if time < late then late else time
  let m := m.set 26 time (by decide)
  let w := m.get 28 (by decide)
  if w = 0 ∨ time < m.get 29 (by decide) then poll m
  else if w = 1 ∧ m.get 30 (by decide) = 11 then
    let b := base m
    let ticket := m.get 32 (by decide)
    let end_ := later time (m.get 20 (by decide))
    let m := over (due (work m 3) end_) 5 ticket 0
    let m := write m 800 0x10018 (low (b + 2048) + 4 + other (m.get 44 (by decide) % 2)) (by decide)
    finish (write m 803 0x1001c (high (b + 2048)) (by decide)) 806
  else if w = 1 ∨ w = 3 then fail m
  else poll (giveUp m)

/-! ## A call -/

/-- Whether the words are a driver's. -/
@[inline] def shapes (m : M) : Bool :=
  let page := m.get 18 (by decide)
  let pads := m.get 19 (by decide)
  let size := m.get 17 (by decide)
  let b := m.get 23 (by decide)
  m.get 14 (by decide) ≤ 32 && (m.get 15 (by decide) ≤ 32 && ((size = 32 || size = 64) && (page ≤ 134217728 && (pads ≤ 128 &&
    (page * pads ≤ b && (b % 64 = 0 && (b ≤ 18446744073709289472 && (m.get 21 (by decide) ≤ 18446744073709289472 &&
      ((m.get 55 (by decide) = 0 || m.get 21 (by decide) ≤ 18446744073709289472 - 65536 * m.get 14 (by decide)) &&
      (m.get 30 (by decide) ≤ 15 && (m.get 31 (by decide) ≤ 32 && (m.get 38 (by decide) < 32 && (m.get 41 (by decide) < 32 &&
        m.get 49 (by decide) ≤ 36028797018963968)))))))))))))

/-- One call, as the words 72 to 84 say. Word 56 gets 1, or 0 if the words are not a driver's or the call is none. -/
@[export odo_drive_xhci_step]
def step (m : M) : M :=
  let what := m.get 72 (by decide)
  if what ≤ 7 ∧ shapes m then
    let a := m.get 73 (by decide)
    let b := m.get 74 (by decide)
    let m := (m.set 56 1 (by decide)).set 57 0 (by decide)
    let m := ((m.set 60 0 (by decide)).set 63 0 (by decide)).set 66 0 (by decide)
    let m := m.set 51 0 (by decide)
    if what = 0 then tick m a
    else if what = 1 then heard m a b
    else if what = 2 then
      loaded m a b (m.get 75 (by decide)) (m.get 76 (by decide)) (m.get 77 (by decide)) (m.get 78 (by decide))
    else submit m what a b
  else m.set 56 0 (by decide)

end OdoDrive.Core.Xhci
