-- SPDX-License-Identifier: MIT
import OdoDrive.Memory.Impl
import OdoDrive.Words.Impl

/-!
# The SD card driver: the core

The code that runs. `OdoDrive.Sdhci.Driver.Spec` says what each word of its memory means, and
`OdoDrive.Sdhci.Driver.Refinement.Calls` proves that a call answers what the specification says.

There are three calls: `step` is everything that happens after the start, `blocks` says how large the card is, and
`supply` what the slot has to give it.
The judge, which comes before, is in `OdoDrive.Sdhci.Judge.Impl`.

**The list of actions** begins at word 640. The writers know its places in advance, so `put` needs no
look at how long the list is, and `finish` says at the end where it is.
-/

namespace OdoDrive.Core.Sdhci

/-- The memory of this core. -/
abbrev M := Mem 1432

/-! ## Numbers -/

/-- A time so late that it never comes. -/
abbrev never : UInt64 := 0xffffffffffffffff

/-- So long after a time, but not after `never`. -/
@[inline] def later (time wait : UInt64) : UInt64 := if never - wait < time then never else time + wait

/-- Whether bit `n` of a value is set, where `power` is 2 to the `n`. -/
@[inline] def set (value power : UInt64) : Bool := value / power % 2 = 1

theorem toNat_mul_of_lt {x y : UInt64} (h : x.toNat * y.toNat < 2 ^ 64) :
    (x * y).toNat = x.toNat * y.toNat := by
  rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h

/-- The ticket before the next one. -/
@[inline] def last (next : UInt64) : UInt64 := if next = 0 then 0 else next - 1

/-! ## The list -/

/-- Writes three words of the list. -/
@[inline] def put (m : M) (place w a b : UInt64) (h : place.toNat + 3 ≤ 1432) : M :=
  have h1 : (place + 1).toNat = place.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
  have h2 : (place + 2).toNat = place.toNat + 2 := toNat_add_of_le (z := 1432) (by simp; omega)
  ((m.set place w (by simp; omega)).set (place + 1) a (by simp; omega)).set (place + 2) b (by simp; omega)

/-- Asks for a value to be written to a register of the controller. -/
@[inline] def write (m : M) (place register value : UInt64) (h : place.toNat + 3 ≤ 1432) : M :=
  put m place (1 + 4294967296 * register) value 0 h

/-- The same, and for a pause of 10 microseconds after it. -/
@[inline] def paced (m : M) (place register value : UInt64) (h : place.toNat + 3 ≤ 1432) : M :=
  put m place (8 + 4294967296 * register) value 10 h

/-- One of the two. -/
@[inline] def send (slow : Bool) (m : M) (place register value : UInt64) (h : place.toNat + 3 ≤ 1432) : M :=
  put m place ((if slow then 8 else 1) + 4294967296 * register) value (if slow then 10 else 0) h

/-- Asks for a register to be read. -/
@[inline] def read (m : M) (place register : UInt64) (h : place.toNat + 3 ≤ 1432) : M :=
  put m place (2 + 4294967296 * register) 0 0 h

/-- The list ends here. -/
@[inline] def finish (m : M) (place : UInt64) : M := (m.set 0 640 (by decide)).set 1 place (by decide)

/-- There are no actions. -/
@[inline] def quiet (m : M) : M := finish m 640

/-! ## Words of the state -/

/-- Another phase. -/
@[inline] def phase (m : M) (p : UInt64) : M := m.set 18 p (by decide)

/-- When to call again. -/
@[inline] def wake (m : M) (t : UInt64) : M := m.set 21 t (by decide)

/-- So long from now. -/
@[inline] def soon (m : M) (wait : UInt64) : M := wake m (later (m.get 19 (by decide)) wait)

/-- So long from now, but not after the time at which the driver gives up. -/
@[inline] def soonest (m : M) (wait : UInt64) : M :=
  let t := later (m.get 19 (by decide)) wait
  let due := m.get 20 (by decide)
  wake m (if due < t then due else t)

/-- News, and the ticket that it is about. -/
@[inline] def news (m : M) (kind ticket : UInt64) : M := (m.set 41 kind (by decide)).set 42 ticket (by decide)

/-! ## Steps -/

/-- What was read says that it is too early. -/
@[inline] def again (m : M) : M := quiet (soon m 100)

/-- Asks for a register. -/
@[inline] def ask (m : M) (register : UInt64) : M := finish (read m 640 register (by decide)) 643

/-- Resets the controller. -/
def begin (m : M) : M :=
  let m := soon (phase m 1) 100
  let m := paced m 640 0x2c 0x1000000 (by decide)
  finish (read m 643 0x2c (by decide)) 646

/-- The strikes after something went wrong in phase `p`. -/
@[inline] def struck (m : M) (p : UInt64) : UInt64 :=
  if 2 ≤ m.get 38 (by decide) ∨ p = 44 ∨ p = 23 then (m.get 39 (by decide) + 1) % 4
  else if p = 33 then 0 else m.get 39 (by decide)

/-- Gives up. -/
def fail (m : M) : M :=
  let p := m.get 18 (by decide)
  let strikes := struck m p
  let m := m.set 39 strikes (by decide)
  let ticket := last (m.get 23 (by decide))
  let m := if m.get 30 (by decide) = 0 ∧ m.get 33 (by decide) ≠ 2 then m else m.set 30 2 (by decide)
  if p - 16 < 5 ∨ p = 43 then
    begin (news (m.set 22 10000 (by decide)) 3 ticket)
  else begin (m.set 22 1000000 (by decide))

/-- Sends a command of the start, after the actions before `place`. `signal` says for which events there are interrupts, and
`slow` whether the card's clock is slow. -/
def issue (slow : Bool) (m : M) (place stage signal argument command : UInt64) (h : place.toNat + 9 ≤ 1432) : M :=
  have h3 : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 1432) (by simp; omega)
  have h6 : (place + 6).toNat = place.toNat + 6 := toNat_add_of_le (z := 1432) (by simp; omega)
  let due := m.get 20 (by decide)
  let m := wake (phase m stage) due
  let m := send slow m place 0x38 signal (by omega)
  let m := send slow m (place + 3) 0x08 argument (by omega)
  finish (send slow m (place + 6) 0x0c command (by omega)) (place + 9)

/-- Sends a command of the start with 64 bytes of data, after the actions before `place`. -/
@[inline] def fetch (slow : Bool) (m : M) (place stage argument command : UInt64) (h : place.toNat ≤ 1000) : M :=
  have k : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 1432) (by simp; omega)
  let m := send slow m place 0x04 0x10040 (by omega)
  issue slow m (place + 3) stage 0x3ff0020 argument command (by omega)

/-- Clears what the status register shows. -/
@[inline] def clear (slow : Bool) (m : M) : M := send slow m 640 0x30 0x33 (by decide)

/-- The card's address where a command has it. -/
@[inline] def address (m : M) : UInt64 := m.get 27 (by decide) / 65536 % 65536 * 65536

/-- What Host Control 1 and Power Control hold. -/
@[inline] def control (m : M) : UInt64 := if m.get 12 (by decide) = 1 then 0xf18 else 0xf10

/-- What Clock Control holds to divide the clock by twice this number. -/
@[inline] def divided (n : UInt64) : UInt64 := 256 * (n % 256) + 64 * (n / 256 % 4)

/-- What the word with Clock Control holds. -/
@[inline] def ticking (n on : UInt64) : UInt64 := 0xe0000 + divided n + on

/-- For at most 400 kHz. -/
@[inline] def slow (m : M) : UInt64 := (5 * m.get 15 (by decide) + 3) / 4

/-- The speed that the card was asked for or is at. -/
@[inline] def speed (m : M) : UInt64 := m.get 37 (by decide) % 4

/-- For the full speed. -/
@[inline] def full (m : M) : UInt64 :=
  let n := speed m
  let clock := m.get 15 (by decide)
  if n = 0 then (clock + 49) / 50
  else if n = 1 then (clock + 99) / 100
  else if n = 2 then if clock ≤ 100 then 0 else (clock + 199) / 200
  else if clock ≤ 208 then 0 else (clock + 415) / 416

/-- What Host Control 2 holds. -/
@[inline] def control2 (m : M) : UInt64 := if 2 ≤ m.get 38 (by decide) then 65536 * (8 + speed m) else 0

/-- What a loop over the writes to the board knows. -/
abbrev Boards (n : UInt64) : Known := fun _ i place _ => i.toNat < n.toNat ∧ n.toNat ≤ 8 ∧
  place.toNat = 640 + 3 * i.toNat

/-- Lists what the board part wants written, and leaves the end of the list in word 44. -/
@[inline] def boards (m : M) (n : UInt64) (h : n.toNat ≤ 8) : M :=
  if h0 : n = 0 then m.set 44 640 (by decide) else
  have : n.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  loop (Boards n) n 0 640 0 m ⟨by simp; omega, h, by decide⟩
    (fun _ i place _ m _ k =>
      have h1 : (96 + i).toNat = 96 + i.toNat := toNat_add_of_le (z := 1432) (by simp; omega)
      let w := m.get (96 + i) (by simp; omega)
      let m := put m place (5 + 4294967296 * (w / 4294967296)) (w % 4294967296) 0 (by omega)
      have h2 : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
      have h3 : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 1432) (by simp; omega)
      if h : i + 1 < n then .again (i + 1) (place + 3) 0 m ⟨h, k.2.1, by omega⟩
      else .stop (m.set 44 (place + 3) (by decide)))
    (fun _ _ _ m _ => m)

/-- What the controller gets after a reset, after the actions before `e`. -/
@[inline] def settings (m : M) (e : UInt64) : M :=
  let wires := control m
  let wires := if m.get 47 (by decide) = 1 then wires % 256 else wires
  let clock := ticking (slow m) 1
  if h : e ≤ 700 then
    have h : e.toNat ≤ 700 := h
    have k : ∀ n : UInt64, n.toNat ≤ 12 → (e + n).toNat = e.toNat + n.toNat := fun n hn =>
      toNat_add_of_le (z := 1432) (by simp; omega)
    let m := paced m e 0x28 wires (by omega)
    let m := paced m (e + 3) 0x34 0x3ff0023 (by rw [k 3 (by decide)]; simp; omega)
    let m := paced m (e + 6) 0x2c clock (by rw [k 6 (by decide)]; simp; omega)
    finish (read m (e + 9) 0x2c (by rw [k 9 (by decide)]; simp; omega)) (e + 12)
  else m

/-- The controller has reset itself, so it is done with every buffer that was lent. -/
@[inline] def freed (m : M) : M :=
  let ticket := last (m.get 23 (by decide))
  let now := m.get 19 (by decide)
  let level := if m.get 47 (by decide) = 1 ∧ m.get 39 (by decide) % 4 < 3 then 1 else 0
  let m := if m.get 33 (by decide) = 0 then m else news (m.set 33 0 (by decide)) 6 ticket
  let m := (m.set 37 0 (by decide)).set 38 level (by decide)
  ((wake (phase m 2) (later now 100)).set 20 (later now 5000000) (by decide)).set 32 0 (by decide)

/-- The controller has reset itself. Sets it up. -/
def setUp (m : M) (h : (m.get 17 (by decide)).toNat ≤ 8) : M :=
  let n := m.get 17 (by decide)
  let m := boards (freed m) n h
  let e := m.get 44 (by decide)
  settings m e

/-- Reads the answer to a command. -/
@[inline] def hearing (slow : Bool) (m : M) (p register : UInt64) : M :=
  finish (read (clear slow (phase m p)) 643 register (by decide)) 646

/-- Gives the card its full clock and the controller its wires. -/
def speedUp (m : M) : M :=
  let wires := control m + 2 + if speed m = 0 then 0 else 4
  let mode := control2 m
  let clock := ticking (full m) 1
  let m := clear true (soon (phase m 14) 100)
  let m := paced m 643 0x2c 0xe0000 (by decide)
  let m := paced m 646 0x28 wires (by decide)
  let m := paced m 649 0x3c mode (by decide)
  let m := paced m 652 0x2c clock (by decide)
  finish (read m 655 0x2c (by decide)) 658

/-- The card can be used, after the actions before `place`. -/
@[inline] def opened (m : M) (place : UInt64) (h : place.toNat ≤ 1000) : M :=
  let m := wake (phase m 15) never
  finish (write m place 0x38 0x3ff0002 (by omega)) (place + 3)

/-- The card's clock begins. -/
def settled (m : M) : M :=
  let rest := m.get 22 (by decide)
  let clock := ticking (slow m) 5
  let m := soon (phase m 3) rest
  finish (paced m 640 0x2c clock (by decide)) 643

/-- Which speed the card is asked for first. -/
@[inline] def wish (m : M) : UInt64 :=
  if 2 ≤ m.get 38 (by decide) then (if m.get 55 (by decide) = 1 then 3 else 2) else if m.get 16 (by decide) = 1 then 1 else 0

/-- A command of the start is through. -/
def arrived (m : M) (p : UInt64) : M :=
  if p = 43 then hearing false m 19 0x10
  else if p = 32 then issue true (clear true m) 643 33 0x3ff0001 0x1aa 0x081a0000 (by decide)
  else if p = 33 then hearing true m 4 0x10
  else if p = 34 then
    let argument := if m.get 38 (by decide) = 1 then 0x41300000 else 0x40300000
    issue true (clear true m) 643 35 0x3ff0001 argument 0x29020000 (by decide)
  else if p = 35 then hearing true m 5 0x10
  else if p = 36 then hearing true m 7 0x10
  else if p = 37 then hearing true m 9 0x10
  else if p = 38 then hearing true m 10 0x14
  else if p = 39 then
    let argument := address m
    issue true (clear true m) 643 40 0x3ff0001 argument 0x371a0000 (by decide)
  else if p = 40 then issue true (clear true m) 643 41 0x3ff0001 2 0x061a0000 (by decide)
  else if p = 41 then
    let n := wish m
    if n = 0 then speedUp (m.set 37 0 (by decide))
    else
      let wires := control m + 2
      fetch true (paced (clear true (m.set 37 n (by decide))) 643 0x28 wires (by decide)) 646 42 (0x80fffff0 + n)
        0x063a0010 (by decide)
  else if p = 44 then
    let clock := ticking (slow m) 1
    finish (paced (clear true (soon (phase m 23) 1000)) 643 0x2c clock (by decide)) 646
  else if p = 45 then hearing false m 26 0x3c
  else finish (read (clear true (phase (m.set 31 0 (by decide)) 12)) 643 0x20 (by decide)) 646

/-- What a card says that did not do what it was asked. -/
@[inline] def complains (v : UInt64) : Bool :=
  set v 0x40000000 || set v 0x20000000 || set v 0x04000000 || set v 0x00800000 || set v 0x00400000 ||
    set v 0x00200000 || set v 0x00100000 || set v 0x00080000

/-- How many blocks the card has, by the two words of its CSD register. -/
@[inline] def capacity (m : M) : UInt64 :=
  if m.get 29 (by decide) / 4194304 % 4 = 1 then (m.get 28 (by decide) / 256 % 4194304 + 1) * 1024 else 0

/-- Whether the request that is open goes up to the last block of the card. -/
@[inline] def toEnd (m : M) : Bool :=
  let kind := m.get 33 (by decide)
  let count := m.get 35 (by decide)
  let blocks := capacity m
  (kind = 1 ∨ kind = 2) ∧ count ≤ blocks ∧ m.get 34 (by decide) = blocks - count

/-- Whether a card says at the end of a request that it was led outside. -/
@[inline] def strays (m : M) (v : UInt64) : Bool := set v 0x80000000 && !toEnd m

/-- What a loop over the lent buffers knows. The first is listed at `from_`. -/
abbrev Lent (n from_ : UInt64) : Known := fun _ i place _ => i.toNat < n.toNat ∧ n.toNat ≤ 128 ∧
  from_.toNat ≤ 1040 ∧ place.toNat = from_.toNat + 3 * i.toNat

/-- Lists an action of this kind for each lent buffer, from this place on. -/
@[inline] def care (m : M) (kind n place : UInt64) (h : n.toNat ≤ 128 ∧ place.toNat ≤ 1040) : M :=
  if h0 : n = 0 then m else
  have : n.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  loop (Lent n place) n 0 place 0 m ⟨by simp; omega, h.1, h.2, by simp⟩
    (fun _ i at_ _ m _ k =>
      have h1 : (128 + (i + i)).toNat = 128 + 2 * i.toNat := by
        have : (i + i).toNat = i.toNat + i.toNat := toNat_add_of_le (z := 1432) (by simp; omega)
        rw [toNat_add_of_le (z := 1432) (by simp; omega)]; simp; omega
      have h2 : (128 + (i + i) + 1).toNat = 129 + 2 * i.toNat := by
        rw [toNat_add_of_le (z := 1432) (by simp; omega)]; simp; omega
      let m := put m at_ kind (m.get (128 + (i + i)) (by simp; omega))
        (m.get (128 + (i + i) + 1) (by simp; omega)) (by omega)
      have h3 : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
      have h4 : (at_ + 3).toNat = at_.toNat + 3 := toNat_add_of_le (z := 1432) (by simp; omega)
      if h : i + 1 < n then .again (i + 1) (at_ + 3) 0 m ⟨h, k.2.1, k.2.2.1, by omega⟩ else .stop m)
    (fun _ _ _ m _ => m)

/-- A request that moved blocks is over, and all went well. -/
@[inline] def closed (m : M) : M :=
  let ticket := last (m.get 23 (by decide))
  clear false (news (wake (phase ((m.set 43 (512 * m.get 35 (by decide)) (by decide)).set 33 0 (by decide)) 15) never) 4 ticket)

/-- The card says that all went well. -/
@[inline] def succeed (m : M) (h : (m.get 36 (by decide)).toNat ≤ 128) : M :=
  let kind := m.get 33 (by decide)
  let n := m.get 36 (by decide)
  if kind = 1 then
    if m.get 10 (by decide) = 0 then finish (closed m) 643
    else finish (care (closed m) 7 n 643 ⟨h, by decide⟩) (643 + 3 * n)
  else if kind = 2 then
    let m := closed m
    finish (m.set 30 (if 2 ≤ m.get 30 (by decide) then 2 else 1) (by decide)) 643
  else fail m

/-- The card has everything that was written, or something went wrong since the last flush. -/
@[inline] def flushed (m : M) : M :=
  let ticket := last (m.get 23 (by decide))
  let m := if 2 ≤ m.get 30 (by decide) then news m 5 ticket else news (m.set 43 0 (by decide)) 4 ticket
  let m := (wake (phase m 15) never).set 33 0 (by decide)
  finish (write (m.set 30 0 (by decide)) 640 0x38 0x3ff0002 (by decide)) 643

/-- What the driver hears of the data lines. -/
def hearLines (m : M) (p v : UInt64) : M :=
  if p = 17 then
    if set v 0x100000 then
      let due := m.get 20 (by decide)
      ask (wake (phase m 18) due) 0x1c
    else quiet (soonest m 100)
  else if p = 23 then
    if v / 0x100000 % 16 = 0 then
      finish (paced (soon (((phase m 24).set 38 2 (by decide)).set 37 0 (by decide)) 10000) 640 0x3c 0x80000 (by decide)) 643
    else fail m
  else if p = 25 then
    if v / 0x100000 % 16 = 15 then issue true m 640 36 0x3ff0001 0 0x02090000 (by decide) else fail m
  else quiet m

/-- What it hears of Host Control 2. -/
def hearLevel (m : M) (p v : UInt64) : M :=
  if p = 24 then
    if set v 0x80000 then
      let clock := ticking (slow m) 5
      finish (paced (soon (phase m 25) 1000) 640 0x2c clock (by decide)) 643
    else fail m
  else if p = 26 then
    if set v 0x400000 then
      let n := m.get 31 (by decide)
      if n < 39 then fetch false (m.set 31 (n + 1) (by decide)) 640 45 0 0x133a0010 (by decide) else fail m
    else if set v 0x800000 then opened m 640 (by decide) else fail m
  else quiet m

/-- What the driver hears. `p` is the phase. -/
def hear (m : M) (p register v : UInt64) (h17 : (m.get 17 (by decide)).toNat ≤ 8)
    (h36 : (m.get 36 (by decide)).toNat ≤ 128) : M :=
  if register = 0x30 then
    if 32 ≤ p then
      if set v 0x8000 then fail m
      else if set v (if p = 39 then 2 else if p = 42 ∨ p = 45 then 32 else 1) then arrived m p
      else quiet m
    else if p = 16 then
      if set v 0x8000 then fail m
      else if set v 2 then
        if m.get 33 (by decide) = 2 then ask (phase m 17) 0x24 else ask (phase m 18) 0x1c
      else quiet m
    else if p = 13 then
      if set v 0x8000 then fail m
      else if set v 2 then
        if m.get 32 (by decide) = 1 then speedUp m
        else
          let n := speed m
          if n ≤ 1 then speedUp (m.set 37 0 (by decide))
          else fetch true (clear true (m.set 37 (n - 1) (by decide))) 643 42 (0x80fffff0 + (n - 1)) 0x063a0010 (by decide)
      else quiet m
    else quiet m
  else if register = 0x10 then
    if p = 4 then if v % 4096 = 0x1aa then issue true m 640 34 0x3ff0001 0 0x371a0000 (by decide) else fail m
    else if p = 5 then
      if set v 0x80000000 then
        if set v 0x40000000 then
          if m.get 38 (by decide) = 1 ∧ set v 0x1000000 then issue true m 640 44 0x3ff0001 0 0x0b1a0000 (by decide)
          else issue true m 640 36 0x3ff0001 0 0x02090000 (by decide)
        else fail m
      else quiet (soon (phase m 6) 5000)
    else if p = 7 then ask (phase (m.set 24 (v % 4294967296) (by decide)) 8) 0x14
    else if p = 9 then
      let m := m.set 27 (v % 4294967296) (by decide)
      issue true m 640 38 0x3ff0001 (address m) 0x09090000 (by decide)
    else if p = 19 then
      if complains v then fail m
      else if v / 512 % 16 = 4 ∧ set v 256 then flushed m
      else quiet (soonest (phase m 20) 1000)
    else quiet m
  else if register = 0x1c then
    if p = 18 then if complains v || strays m v then fail m else succeed m h36
    else if p = 11 then
      let m := m.set 29 (v % 16777216) (by decide)
      if m.get 29 (by decide) / 4194304 % 4 = 1 then issue true m 640 39 0x3ff0002 (address m) 0x071b0000 (by decide) else fail m
    else quiet m
  else if register = 0x24 then hearLines m p v
  else if register = 0x14 then
    if p = 8 then
      let who := m.get 24 (by decide) % 4294967296 + 4294967296 * (v % 4294967296)
      let m := if who = m.get 25 (by decide) then m
        else (m.set 26 (m.get 26 (by decide) + 1) (by decide)).set 25 who (by decide)
      issue true m 640 37 0x3ff0001 0 0x031a0000 (by decide)
    else if p = 10 then ask (phase (m.set 28 (v % 4294967296) (by decide)) 11) 0x1c
    else quiet m
  else if register = 0x20 then
    if p = 12 then
      let n := m.get 31 (by decide)
      let m := if n = 4 then m.set 32 (if v % 16 = speed m then 1 else 0) (by decide) else m
      let due := m.get 20 (by decide)
      if 15 ≤ n then ask (wake (phase m 13) due) 0x30
      else ask (m.set 31 (n + 1) (by decide)) 0x20
    else quiet m
  else if register = 0x2c then
    if p = 1 then if set v 0x1000000 then again m else setUp m h17
    else if p = 2 then
      if set v 2 then if m.get 47 (by decide) = 1 then quiet (soon (phase m 21) 50000) else settled m
      else again m
    else if p = 14 then
      if set v 2 then
        let clock := ticking (full m) 5
        if 2 ≤ m.get 38 (by decide) ∧ 2 ≤ speed m then
          let mode := 0x400000 + control2 m
          let m := paced (m.set 31 0 (by decide)) 640 0x2c clock (by decide)
          fetch false (write m 643 0x3c mode (by decide)) 646 45 0 0x133a0010 (by decide)
        else opened (paced m 640 0x2c clock (by decide)) 643 (by decide)
      else again m
    else if p = 22 then if set v 2 then settled m else again m
    else quiet m
  else if register = 0x3c then hearLevel m p v
  else quiet m

/-- The register that a phase waits for. -/
@[inline] def asks (p : UInt64) : UInt64 :=
  if 32 ≤ p ∨ p = 16 ∨ p = 13 then 0x30
  else if p = 17 ∨ p = 23 ∨ p = 25 then 0x24
  else if p = 18 ∨ p = 11 then 0x1c
  else if p = 2 ∨ p = 14 ∨ p = 22 then 0x2c
  else if p = 8 ∨ p = 10 then 0x14
  else if p = 12 then 0x20
  else if p = 24 ∨ p = 26 then 0x3c
  else 0x10

/-- What the driver does at this time, which is noted. -/
@[inline] def timed (m : M) (p time : UInt64) : M :=
  if p = 15 then quiet m
  else if p = 0 then begin m
  else if p = 1 then ask m 0x2c
  else if m.get 20 (by decide) ≤ time then fail m
  else if p = 3 ∨ p = 6 ∨ p = 20 then
    if m.get 21 (by decide) ≤ time then
      if p = 3 then issue true m 640 32 0x3ff0001 0 0 (by decide)
      else if p = 6 then issue true m 640 34 0x3ff0001 0 0x371a0000 (by decide)
      else issue false m 640 43 0x3ff0001 (address m) 0x0d1a0000 (by decide)
    else quiet m
  else if 21 ≤ p ∧ p < 26 then
    if m.get 21 (by decide) ≤ time then
      if p = 21 then
        let wires := control m
        finish (paced (soon (phase m 22) 10000) 640 0x28 wires (by decide)) 643
      else ask m (asks p)
    else quiet m
  else ask m (asks p)

/-- What the driver does when it hears the time. -/
def tick (m : M) (p now : UInt64) : M :=
  let time := m.get 19 (by decide)
  let time := if time < now then now else time
  timed (m.set 19 time (by decide)) p time

/-! ## Requests -/

/-- Whether a buffer has a length and a place that can be used. `line` is the size of a cache line that needs
care, or 0. No buffer lies across a multiple of 128 MiB. -/
@[inline] def plain (start length line : UInt64) : Bool :=
  1 ≤ length && length ≤ 65536 && start % 8 = 0 && length % 8 = 0 &&
    (line = 0 || start % line = 0 && length % line = 0) && start % 134217728 + length ≤ 134217728

/-- What the loop over the new buffers and the ranges for buffers knows. -/
abbrev Looking (n ranges : UInt64) : Known := fun _ i k _ =>
  i.toNat < n.toNat ∧ n.toNat ≤ 128 ∧ k.toNat < ranges.toNat ∧ ranges.toNat ≤ 15

theorem place_two {base i : UInt64} (h : base.toNat ≤ 384) (hi : i.toNat < 128) :
    (base + (i + i)).toNat = base.toNat + 2 * i.toNat ∧
      (base + (i + i) + 1).toNat = base.toNat + 2 * i.toNat + 1 := by
  have h1 : (i + i).toNat = i.toNat + i.toNat := toNat_add_of_le (z := 1432) (by simp; omega)
  have h2 : (base + (i + i)).toNat = base.toNat + 2 * i.toNat := by
    rw [toNat_add_of_le (z := 1432) (by simp; omega), h1]; omega
  exact ⟨h2, by rw [toNat_add_of_le (z := 1432) (by simp; omega), h2]; rfl⟩

/-- Looks at each new buffer by itself: word 44 gets 1 if all can be used and have so many bytes together. -/
@[inline] def look (m : M) (n ranges bytes : UInt64) (h : n.toNat ≤ 128 ∧ ranges.toNat ≤ 15) : M :=
  let m := m.set 44 0 (by decide)
  if h0 : n = 0 ∨ ranges = 0 then m else
  have h1 : n.toNat ≠ 0 := fun e => h0 (.inl (UInt64.toNat_inj.mp e))
  have h2 : ranges.toNat ≠ 0 := fun e => h0 (.inr (UInt64.toNat_inj.mp e))
  loop (Looking n ranges) (n * ranges) 0 0 0 m ⟨by simp; omega, h.1, by simp; omega, h.2⟩
    (fun _ i k sum m _ known =>
      have p := place_two (base := 384) (i := i) (by decide) (by omega)
      have q := place_two (base := 66) (i := k) (by decide) (by omega)
      let start := m.get (384 + (i + i)) (by simp; simp at p; omega)
      let length := m.get (384 + (i + i) + 1) (by simp; simp at p; omega)
      let from_ := m.get (66 + (k + k)) (by simp; simp at q; omega)
      let long := m.get (66 + (k + k) + 1) (by simp; simp at q; omega)
      if plain start length (m.get 10 (by decide)) then
        if inside start length from_ long then
          if hi : i + 1 < n then .again (i + 1) 0 (sum + length) m ⟨hi, known.2.1, by simp; omega, known.2.2.2⟩
          else .stop (m.set 44 (if sum + length = bytes then 1 else 0) (by decide))
        else if hk : k + 1 < ranges then .again i (k + 1) sum m ⟨known.1, known.2.1, hk, known.2.2.2⟩
        else .stop m
      else .stop m)
    (fun _ _ _ m _ => m)

/-- What the loop over pairs of new buffers knows. -/
abbrev Comparing (n : UInt64) : Known := fun _ i j _ => j.toNat < i.toNat ∧ i.toNat < n.toNat ∧ n.toNat ≤ 128

/-- Compares each new buffer with those before it: word 44 becomes 0 if two share something. -/
@[inline] def compare (m : M) (n : UInt64) (h : n.toNat ≤ 128) : M :=
  if h1 : 1 < n then
    loop (Comparing n) (n * n) 1 0 0 m ⟨by decide, h1, h⟩
      (fun _ i j _ m _ known =>
        have p := place_two (base := 384) (i := i) (by decide) (by omega)
        have q := place_two (base := 384) (i := j) (by decide) (by omega)
        let one := m.get (384 + (i + i)) (by simp; simp at p; omega)
        let other := m.get (384 + (j + j)) (by simp; simp at q; omega)
        let apart : Bool :=
          if one ≤ other then m.get (384 + (i + i) + 1) (by simp; simp at p; omega) ≤ other - one
          else m.get (384 + (j + j) + 1) (by simp; simp at q; omega) ≤ one - other
        have hi : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
        if apart then
          if hj : j + 1 < i then .again i (j + 1) 0 m ⟨hj, known.2.1, known.2.2⟩
          else if hn : i + 1 < n then .again (i + 1) 0 0 m ⟨by simp; omega, hn, known.2.2⟩
          else .stop m
        else .stop (m.set 44 0 (by decide)))
      (fun _ _ _ m _ => m)
  else m

/-- What the loop that writes the table knows. `place` is where the next descriptor goes. -/
abbrev Laying (n : UInt64) : Known := fun _ i place _ =>
  i.toNat < n.toNat ∧ n.toNat ≤ 128 ∧ place.toNat ≤ 643 + 3 * i.toNat ∧ 640 ≤ place.toNat

/-- Writes the table into the list, and keeps the buffers as those that are lent. -/
@[inline] def lay (m : M) (n long : UInt64) (h : n.toNat ≤ 128) : M :=
  if h0 : n = 0 then m else
  have : n.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  loop (Laying n) n 0 643 0 m ⟨by simp; omega, h, by simp, by decide⟩
    (fun _ i place _ m _ known =>
      have p := place_two (base := 384) (i := i) (by decide) (by omega)
      have q := place_two (base := 128) (i := i) (by decide) (by omega)
      have e1 : (place + 1).toNat = place.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
      have e2 : (place + 2).toNat = place.toNat + 2 := toNat_add_of_le (z := 1432) (by simp; omega)
      have e3 : (place + 3).toNat = place.toNat + 3 := toNat_add_of_le (z := 1432) (by simp; omega)
      have hi : (i + 1).toNat = i.toNat + 1 := toNat_add_of_le (z := 1432) (by simp; omega)
      let start := m.get (384 + (i + i)) (by simp; simp at p; omega)
      let length := m.get (384 + (i + i) + 1) (by simp; simp at p; omega)
      let m := m.set (128 + (i + i)) start (by simp; simp at q; omega)
      let m := m.set (128 + (i + i) + 1) length (by simp; simp at q; omega)
      let m := m.set place ((if i + 1 < n then 0x21 else 0x23) + 65536 * (length % 65536)) (by simp; omega)
      let m := m.set (place + 1) (start % 4294967296) (by simp; omega)
      if long = 1 then
        let m := m.set (place + 2) (start / 4294967296) (by simp; omega)
        if h : i + 1 < n then .again (i + 1) (place + 3) 0 m ⟨h, known.2.1, by omega, by omega⟩ else .stop m
      else if h : i + 1 < n then .again (i + 1) (place + 2) 0 m ⟨h, known.2.1, by omega, by omega⟩
      else .stop m)
    (fun _ _ _ m _ => m)

/-- The request is refused. -/
@[inline] def refuse (m : M) : M := quiet (m.set 41 2 (by decide))

/-- The request is taken. -/
@[inline] def take (m : M) (kind : UInt64) : M :=
  let next := m.get 23 (by decide)
  let due := later (m.get 19 (by decide)) (m.get 14 (by decide))
  let m := (news m 1 next).set 23 (next + 1) (by decide)
  ((m.set 20 due (by decide)).set 21 due (by decide)).set 33 kind (by decide)

/-- Keeps what the request is. -/
@[inline] def noted (m : M) (kind first count n : UInt64) : M :=
  (((phase (take m kind) 16).set 34 first (by decide)).set 35 count (by decide)).set 36 n (by decide)

/-- Sends the command that moves blocks, after the actions before `e`. -/
def orders (m : M) (e kind first count table : UInt64) (h : e.toNat ≤ 1417) : M :=
  have k : ∀ n : UInt64, n.toNat ≤ 15 → (e + n).toNat = e.toNat + n.toNat := fun n hn =>
    toNat_add_of_le (z := 1432) (by simp; omega)
  let m := write m e 0x58 (table % 4294967296) (by omega)
  let m := write m (e + 3) 0x5c (table / 4294967296) (by rw [k 3 (by decide)]; simp; omega)
  let m := write m (e + 6) 0x04 (512 + 65536 * count) (by rw [k 6 (by decide)]; simp; omega)
  let m := write m (e + 9) 0x08 first (by rw [k 9 (by decide)]; simp; omega)
  let m := write m (e + 12) 0x0c (if kind = 1 then 0x123a0037 else 0x193a0027) (by rw [k 12 (by decide)]; simp; omega)
  finish m (e + 15)

/-- How many words a table for so many buffers has. -/
@[inline] def tableWords (long n : UInt64) : UInt64 := if long = 1 then 3 * n else 2 * n

theorem tableWords_toNat {long n : UInt64} (h : n.toNat ≤ 128) :
    (tableWords long n).toNat = (if long = 1 then 3 else 2) * n.toNat ∧ (3 * n).toNat = 3 * n.toNat ∧
      (643 + tableWords long n).toNat = 643 + (tableWords long n).toNat ∧ (tableWords long n).toNat ≤ 384 ∧
      (643 + tableWords long n + 3 * n).toNat = 643 + (tableWords long n).toNat + 3 * n.toNat := by
  have h3 : (3 * n).toNat = 3 * n.toNat := toNat_mul_of_lt (by simp; omega)
  have h2 : (2 * n).toNat = 2 * n.toNat := toNat_mul_of_lt (by simp; omega)
  have hw : (tableWords long n).toNat = (if long = 1 then 3 else 2) * n.toNat := by
    unfold tableWords; split <;> assumption
  have hl : (tableWords long n).toNat ≤ 384 := by rw [hw]; split <;> omega
  have hc : (643 + tableWords long n).toNat = 643 + (tableWords long n).toNat :=
    toNat_add_of_le (z := 1432) (by simp; omega)
  refine ⟨hw, h3, hc, hl, ?_⟩
  rw [toNat_add_of_le (z := 1432) (by rw [hc, h3]; show _ ≤ 1432; omega), hc, h3]

/-- Takes a request that moves blocks: `kind` is 1 to read and 2 to write. -/
def move (m : M) (kind first count n : UInt64) (h : n.toNat ≤ 128) : M :=
  let long := m.get 12 (by decide)
  let table := m.get 64 (by decide)
  let cached := m.get 10 (by decide)
  let m := lay (noted m kind first count n) n long h
  let m := put m 640 (3 + 4294967296 * tableWords long n) table 0 (by decide)
  have t := tableWords_toNat (long := long) h
  if cached = 0 then orders m (643 + tableWords long n) kind first count table (by omega)
  else orders (care m 6 n (643 + tableWords long n) ⟨h, by omega⟩) (643 + tableWords long n + 3 * n) kind first
    count table (by omega)

/-- What `submit` does when the card is ready and the time is noted. Up to `ranges` ranges and `entries` buffers
are looked at. -/
def wanted (m : M) (kind first count n ranges entries : UInt64) (h : ranges.toNat ≤ 15 ∧ entries.toNat ≤ 128) : M :=
  if m.get 23 (by decide) = never then refuse m
  else if kind = 3 then
    let argument := address m
    issue false (take m 3) 640 43 0x3ff0001 argument 0x0d1a0000 (by decide)
  else
    let blocks := capacity m
    if hn : 1 ≤ count ∧ count ≤ 65535 ∧ count ≤ blocks ∧ first ≤ blocks - count ∧ n ≤ entries then
      have hn : n.toNat ≤ 128 := Nat.le_trans hn.2.2.2.2 h.2
      let m := look m n ranges (512 * count) ⟨hn, h.1⟩
      if m.get 44 (by decide) = 1 then
        let m := compare m n hn
        if m.get 44 (by decide) = 1 then move m kind first count n hn else refuse m
      else refuse m
    else refuse m

/-- The caller wants something: `kind` is 1 to read, 2 to write and 3 to flush. -/
@[inline] def submit (m : M) (p kind first count n now : UInt64) (h8 : (m.get 8 (by decide)).toNat ≤ 15)
    (h13 : (m.get 13 (by decide)).toNat ≤ 128) : M :=
  let ranges := m.get 8 (by decide)
  let entries := m.get 13 (by decide)
  if p = 15 then
    let time := m.get 19 (by decide)
    wanted (if time < now then m.set 19 now (by decide) else m) kind first count n ranges entries ⟨h8, h13⟩
  else refuse m

/-! ## The calls -/

/-- Everything that happens after the start. `what` says what: 0 is the time, 1 that register `a` held `b`, 2 and
3 that the caller wants to read or write `b` blocks from `a` on, with `count` buffers, and 4 that it wants
a flush. The answer is in the memory. If that does not hold a driver's, word 40 says so. -/
@[export odo_drive_sd_step]
def step (m : M) (what a b count now : UInt64) : M :=
  let p := m.get 18 (by decide)
  if h : (p < 27 ∨ 32 ≤ p ∧ p < 46) ∧ what ≤ 4 ∧ m.get 8 (by decide) ≤ 15 ∧ m.get 13 (by decide) ≤ 128 ∧
      m.get 15 (by decide) ≤ 800 ∧ m.get 17 (by decide) ≤ 8 ∧
      m.get 35 (by decide) ≤ 65535 ∧ m.get 36 (by decide) ≤ 128 then
    let m := (m.set 40 1 (by decide)).set 41 0 (by decide)
    if what = 1 then hear m p a b h.2.2.2.2.2.1 h.2.2.2.2.2.2.2
    else if what = 0 then tick m p now
    else submit m p (what - 1) a b count now h.2.2.1 h.2.2.2.1
  else m.set 40 0 (by decide)

/-- Leaves in word 45 how many blocks the card has that is ready, or 0. -/
@[export odo_drive_sd_blocks]
def blocks (m : M) : M :=
  let p := m.get 18 (by decide)
  let n := if p - 15 < 6 ∨ p = 43 then capacity m else 0
  m.set 45 n (by decide)

/-- Leaves in word 46 what the slot has to give the card: 0 no power, 1 power and signals at 3.3 volts, 2 power
and signals at 1.8 volts. -/
@[export odo_drive_sd_supply]
def supply (m : M) : M :=
  let p := m.get 18 (by decide)
  let n := if m.get 47 (by decide) = 1 ∧ (p < 27 ∨ 32 ≤ p ∧ p < 46) then
      if p ≤ 2 ∨ p = 21 then 0 else if 2 ≤ m.get 38 (by decide) then 2 else 1
    else 1
  m.set 46 n (by decide)

end OdoDrive.Core.Sdhci
