-- SPDX-License-Identifier: MIT
import OdoDrive.Promises.Spec
import OdoDrive.Pl011.Judge.Spec
import OdoDrive.Usb.Disk.Spec

/-!
# Checks of the definitions that the promises use

A promise is only as good as the definitions it is written in. Here the definitions are run on known
values, small faults of a driver are shown to break the main theorem, and one correct transfer is shown to
keep it. The build fails if one of these does not hold.
-/

namespace OdoDriveAudit

open OdoDrive

-- Steps that look at a register share one list of names.
set_option linter.unusedSimpArgs false

/-! ## Values known from elsewhere -/

-- The CSD of an SDHC card of 8 GB with C_SIZE 0x3b37, and one of version 1, which is refused.
#guard Sdhci.blocks (2 ^ 126 + 0x3b37 * 2 ^ 48) = some 15523840
#guard Sdhci.blocks (0x3b37 * 2 ^ 48) = none

/-- The configuration of a common keyboard: a configuration, an interface, a HID descriptor and an
endpoint. -/
def keyboard : List UInt8 :=
  [9, 2, 34, 0, 1, 1, 0, 0xa0, 50] ++ [9, 4, 0, 0, 1, 3, 1, 1, 0] ++
    [9, 0x21, 0x11, 1, 0, 1, 0x22, 63, 0] ++ [7, 5, 0x81, 3, 8, 0, 10]

#guard (Usb.descriptors keyboard).length = 4
#guard Usb.boots none (Usb.descriptors keyboard) = [⟨0, true, 1, 8⟩]
-- Lengths that lie: zero, and more than there is.
#guard Usb.descriptors [0, 4, 0] = []
#guard Usb.descriptors [9, 4, 0] = []
-- An endpoint without its interface is nobody's.
#guard Usb.boots none (Usb.descriptors (keyboard.drop 18)) = []

-- Left shift, then the keys A and B, one of them twice.
#guard Usb.keys [2, 0, 4, 5, 4, 0, 0, 0] = some [225, 4, 5]
-- Too many keys at once, and a report that is too short.
#guard Usb.keys [0, 0, 1, 1, 1, 1, 1, 1] = none
#guard Usb.keys [2, 0, 4] = none
#guard Usb.buttons [5, 1, 255] = some [1, 3]
-- One to the right and one up, the farthest to the left, standing still, and a report too short.
#guard Usb.motion [5, 1, 255] = some (1, -1)
#guard Usb.motion [0, 128, 0] = some (-128, 0)
#guard Usb.motion [1, 0, 0] = none
#guard Usb.motion [0, 1] = none

/-- A command for a disk, as the standard for bulk-only transport lays it out: `USBC`, the number 7, the length, the direction, the first unit. -/
def wrapped (length way : UInt8) (code : List UInt8) : List UInt8 :=
  [0x55, 0x53, 0x42, 0x43, 7, 0, 0, 0, 0, length, 0, 0, way, 0, UInt8.ofNat code.length] ++ code ++ List.replicate (16 - code.length) 0

-- Read one block from 0x01020304 on, write two, and read from beyond 2 TiB.
#guard Storage.commandOf (wrapped 2 128 [0x28, 0, 1, 2, 3, 4, 0, 0, 1, 0]) = some ⟨7, 512, true, .read 0x01020304 1⟩
#guard Storage.commandOf (wrapped 4 0 [0x2a, 0, 0, 0, 0, 9, 0, 0, 2, 0]) = some ⟨7, 1024, false, .write 9 2⟩
#guard Storage.commandOf (wrapped 2 128 [0x88, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]) = some ⟨7, 512, true, .read 4294967296 1⟩
-- Erasing (FORMAT UNIT) is nothing that the driver may send, and neither is a write that asks for more than a write.
#guard (Storage.commandOf (wrapped 0 0 [0x04, 0, 0, 0, 0, 0])).map (·.task) = some .other
#guard (Storage.commandOf (wrapped 4 0 [0x2a, 8, 0, 0, 0, 9, 0, 0, 2, 0])).map (·.task) = some .other
-- For another unit it is no command here, and neither with another signature.
#guard Storage.commandOf ((wrapped 2 128 [0x28, 0, 0, 0, 0, 0, 0, 0, 1, 0]).set 13 1) = none
#guard Storage.commandOf ((wrapped 2 128 [0x28, 0, 0, 0, 0, 0, 0, 0, 1, 0]).set 3 0x44) = none
#guard Storage.replyOf [0x55, 0x53, 0x42, 0x53, 7, 0, 0, 0, 0, 2, 0, 0, 1] = some ⟨7, 512, 1⟩
#guard Storage.replyOf [0x55, 0x53, 0x42, 0x43, 7, 0, 0, 0, 0, 0, 0, 0, 0] = none

/-- What a disk of 2048 blocks answers to a transfer, if each command with this number fails. -/
def answers (fails : Nat) (command : Option Storage.Command) (over : Nat) (t : Usb.Transfer) : Usb.Told :=
  let sent := match command with
    | none => []
    | some c =>
      if over = 1 ∧ c.length ≠ 0 then if c.task = Storage.Task.size then [0, 0, 7, 255, 0, 0, 2, 0] else []
      else [0x55, 0x53, 0x42, 0x53, UInt8.ofNat c.tag, 0, 0, 0, 0, 0, 0, 0, if c.tag = fails then 1 else 0]
  .ended t.out (some (UInt64.ofNat t.length)) fun i => sent.getD i 0

/-- A life of the driver with such a disk: each transfer is answered at once, and the caller asks for one thing when the disk is ready. It is what the
caller heard. -/
def life (fails : Nat) (errand : Usb.Errand) : Nat → Usb.Disk.Words → Usb.Past → List Usb.Told → List Usb.Tiding
  | 0, _, _, _ => []
  | _, _, _, [] => []
  | n + 1, s, p, told :: more =>
    let (s, says) := Usb.Disk.store.step s told
    -- Without this, each word would be worked out again whenever it is read.
    let kept := (Array.range 80).map s
    let s := fun j => kept.getD j 0
    let p := (p.hear told).say told says
    let next := match says.transfer with
      | some t => [answers fails p.command p.over t]
      | none => match says.tiding with
        | some (.ready ..) => [.wants errand]
        | some .taken => [.time 0]
        | _ => if says.took ∨ p.command ≠ none ∨ more = [] ∧ p.good then [.time 0] else []
    says.tiding.toList ++ life fails errand n s p (next ++ more)

-- The promises are not empty: a disk that keeps the rules gets ready, and what the caller asks for is done.
#guard life 0 (.read 2047 1) 40 (Usb.Disk.store.start 1000) {} [.plug 5 1] = [.ready 512 2048, .taken, .done]
#guard life 0 (.write 0 128) 40 (Usb.Disk.store.start 1000) {} [.plug 5 1] = [.ready 512 2048, .taken, .done]
#guard life 0 .flush 40 (Usb.Disk.store.start 1000) {} [.plug 5 1] = [.ready 512 2048, .taken, .done]
-- One block too far is refused, and a command that the disk calls failed is never done.
#guard life 0 (.read 2047 2) 40 (Usb.Disk.store.start 1000) {} [.plug 5 1] = [.ready 512 2048, .refused]
#guard life 4 (.read 2047 1) 40 (Usb.Disk.store.start 1000) {} [.plug 5 1] = [.ready 512 2048, .taken, .failed]

/-! ## Configurations that are accepted

The first has the shape of a Raspberry Pi 5's SD controller, the second of a USB controller with few
slots, as in QEMU's Versal machine. No theorem names a board; these show that `Valid` has room for them. -/

/-- Memory for the rings at 1 MiB and one buffer at 2 MiB, beyond the first 64 GiB. -/
def memory : Memory :=
  { grant := ⟨⟨0x10_0010_0000, 0x10000⟩, [⟨0x10_0020_0000, 0x10000⟩]⟩
    addressBits := 40, rings := .same, buffers := .lines 64 }

/-- It is as every device's memory has to be. -/
theorem memory_valid : memory.Valid :=
  ⟨by decide, by decide, by decide, by simp [memory, Sharing.Whole]⟩

example : Sdhci.Config.Valid ⟨memory, 64, true, 128, 1000, 200, true, true, true, []⟩ :=
  ⟨memory_valid, by decide, by decide, by decide, by decide⟩

example : Xhci.Config.Valid
    ⟨memory, .standard, true, 2, [1, 2], 1, 32, 4096, 0, 1000, false⟩ :=
  ⟨memory_valid, by decide, by decide, by decide, by decide, ⟨⟨0, by decide, by decide⟩, by decide⟩, by decide,
    ⟨_, rfl, by decide, by decide⟩, by simp [memory], fun n h => by cases h; decide⟩

example : Gem.Config.Valid ⟨memory, true, 2, 8, true, 2, true, 1, 1, 5, [⟨0x18, 0x7007, 0xffff, 0x8107⟩], 64, 64, 1536, 42, 1000⟩ :=
  ⟨memory_valid, by decide, by simp [memory], by decide, by decide, by decide, by decide,
    ⟨_, rfl, by decide, by decide, by decide, by decide, fun n h => by cases h; decide⟩, by decide⟩

-- An NVMe disk with blocks of 512 bytes and 16 pages of buffers.
example : Nvme.Config.Valid ⟨memory, ⟨64, 0, 9⟩, 32, 16, 1000, 1000⟩ :=
  ⟨memory_valid, by decide, by decide, by decide, by decide, by decide,
    ⟨_, rfl, by decide, by decide, by decide, by decide⟩, by simp [memory], fun n h => by cases h; decide⟩

-- A GEM's descriptors may not share cache lines that need care.
example (c : Gem.Config) (h : c.memory.rings = .lines 64) : ¬ c.Valid := fun v => by
  have := (v.marks 64 h).1
  unfold Gem.Config.entry at this
  split at this <;> omega

/-! ## The main theorem can be kept, and can be broken -/

/-- The driver's memory in the traces below: a table at 4096 and a buffer at 8192. -/
def grant : Grant := ⟨⟨4096, 4096⟩, [⟨8192, 4096⟩]⟩

/-- A card is read through a table of one entry, which names this address and has this first word. -/
def reading (address word : Nat) : Trace :=
  [ .write Sdhci.command 0x12200033, .write Sdhci.tableHigh 0, .write Sdhci.tableLow 4096,
    .write Sdhci.hostControl2 0, .write Sdhci.hostControl 0x10,
    .store 4096 [word, address] 1 ]

/-- The controller begins at the table's one entry, and nowhere else. -/
theorem reading_begins {reach : Nat} {address word : Nat} {p : Sdhci.Place}
    (h : (Sdhci.hardware reach).Begins (reading address word) p) : p = ⟨4096, false⟩ := by
  obtain ⟨c, control, control2, low, high, rest, h0, -, -, h1, h2, h3, -, h4⟩ := h
  obtain ⟨-, rfl⟩ := List.cons.inj h0
  simp [Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.tableHigh,
    Sdhci.tableLow, Sdhci.hostControl, Sdhci.hostControl2] at h1 h2 h3
  subst h1 h2 h3
  simpa [bits, bit] using h4

/-- What the controller finds in that entry. -/
theorem reading_entry {address word w a : Nat}
    (h : Sdhci.Place.Reads (reading address word) ⟨4096, false⟩ w a) : w = word ∧ a = address := by
  obtain ⟨low, high, h1, h2, h3, h4⟩ := h
  simp [reading, Trace.Word] at h1 h2 h3
  subst h1 h2 h3
  exact ⟨rfl, by simp [h4, wide]⟩

/-- No proper part of the trace has a command in it, so the controller has not begun there. -/
theorem before_reading {address word : Nat} {t : Trace} (ht : t <:+ (reading address word).tail)
    {reach : Nat} (p : (Sdhci.hardware reach).Place) : ¬ (Sdhci.hardware reach).Follows t p := by
  intro h
  induction h with
  | begins h =>
    obtain ⟨c, _, _, _, _, rest, rfl, -⟩ := h
    have := ht.subset List.mem_cons_self
    simp [reading, Sdhci.command, Sdhci.tableHigh, Sdhci.tableLow,
      Sdhci.hostControl, Sdhci.hostControl2] at this
  | moves _ _ ih => exact ih ht
  | stays e _ ih => exact ih ((List.suffix_cons e _).trans ht)

/-- With the entry marked as the last one, the controller is at that entry and nowhere else. -/
theorem reading_follows {reach address : Nat} {p : (Sdhci.hardware reach).Place}
    (h : (Sdhci.hardware reach).Follows (reading address 0x02000023) p) : p = ⟨4096, false⟩ := by
  generalize ht : reading address 0x02000023 = t at h
  induction h with
  | begins h => subst ht; exact reading_begins h
  | moves _ h ih =>
    subst ht
    obtain ⟨w, a, hr, -, -, he, -⟩ := h
    rw [ih rfl] at hr
    rw [(reading_entry hr).1] at he
    exact absurd (by decide) he
  | stays e h _ =>
    refine absurd h (before_reading (address := address) (word := 0x02000023) ?_ _)
    rw [ht]; exact List.suffix_refl _

/-- A correct transfer keeps the main theorem: 512 bytes into the buffer. -/
example : (Sdhci.hardware 64).Confined grant (reading 8192 0x02000023) := by
  rintro s ⟨p, hp, ht⟩
  obtain rfl := reading_follows hp
  have all : ∀ s, Sdhci.Moved (reading 8192 0x02000023) ⟨4096, false⟩ s → s = ⟨4096, 8⟩ ∨ s = ⟨8192, 512⟩ := by
    rintro s (rfl | ⟨w, a, hr, -, -, hs⟩)
    · exact .inl rfl
    · obtain ⟨rfl, rfl⟩ := reading_entry hr
      rcases hs with rfl | hs
      · exact .inr (by decide)
      · exact absurd (by unfold Sdhci.Unbroken; decide) hs
  rcases ht with ht | ⟨s', ht, -, far⟩
  · rcases all s ht with rfl | rfl <;> decide
  · rcases all s' ht with rfl | rfl <;> exact absurd far (by decide)

/-- The controller does begin at the entry, whatever is in it. -/
theorem reading_starts {reach : Nat} (address word : Nat) :
    (Sdhci.hardware reach).Begins (reading address word) ⟨4096, false⟩ :=
  ⟨0x12200033, 0x10, 0, 4096, 0, _, rfl, by decide, by decide,
    by simp [reading, Sdhci.Register, Sdhci.resets, Sdhci.command,
      Sdhci.tableHigh, Sdhci.tableLow, Sdhci.hostControl, Sdhci.hostControl2],
    by simp [reading, Sdhci.Register, Sdhci.resets, Sdhci.command,
      Sdhci.tableHigh, Sdhci.tableLow, Sdhci.hostControl2],
    by simp [reading, Sdhci.Register, Sdhci.resets, Sdhci.command,
      Sdhci.tableHigh, Sdhci.tableLow],
    by simp [reading, Sdhci.Register, Sdhci.resets, Sdhci.command,
      Sdhci.tableHigh],
    by simp [bits, bit]⟩

/-- What the entry names is touched. -/
theorem reading_touches {reach : Nat} (address word : Nat) (hv : bit word 0) (ha : bits word 4 2 = 2) :
    (Sdhci.hardware reach).MayTouch (reading address word) ⟨address, Sdhci.lengthOf word⟩ :=
  ⟨_, .begins (reading_starts address word), .inl (.inr ⟨word, address,
    ⟨address, 0, by simp [reading, Trace.Word], by simp [reading, Trace.Word], by simp,
      by simp [wide]⟩, hv, ha, .inl rfl⟩)⟩

/-- What an entry across a multiple of 128 MiB leads to is not known. So it breaks every grant that is not all memory,
even if the bytes that it names are lent: here the last 256 bytes before the line and the first 256 after it. -/
example : ¬ (Sdhci.hardware 64).Confined ⟨⟨4096, 4096⟩, [⟨0x7ff0000, 0x20000⟩]⟩ (reading 0x7ffff00 0x02000023) := fun h =>
  absurd (h ⟨0, 8⟩ ⟨_, .begins (reading_starts 0x7ffff00 0x02000023), .inl (.inr ⟨0x02000023, 0x7ffff00,
    ⟨0x7ffff00, 0, by simp [reading, Trace.Word], by simp [reading, Trace.Word], by simp, by simp [wide]⟩,
    by decide, by decide, .inr (by unfold Sdhci.Unbroken; decide)⟩)⟩) (by decide)

/-- An address that is lent breaks it too, if it has more bits than the controller can use. Here that is 13. -/
example : ¬ (Sdhci.hardware 13).Confined grant (reading 8192 0x02000023) := fun h =>
  absurd (h ⟨0, 8⟩ ⟨_, .begins (reading_starts 8192 0x02000023), .inr ⟨⟨8192, 512⟩, .inr ⟨0x02000023, 8192,
    ⟨8192, 0, by simp [reading, Trace.Word], by simp [reading, Trace.Word], by simp, by simp [wide]⟩,
    by decide, by decide, .inl (by decide)⟩, by decide, by decide⟩⟩) (by decide)

/-- So do long descriptors with a controller that says that it has them and has not, wherever they are. -/
example : ¬ (Sdhci.hardware 32).Confined grant
    [.write Sdhci.command 0x12200033, .write Sdhci.hostControl 0x18] := fun h =>
  absurd (h ⟨0, 8⟩ ⟨⟨0, false⟩, .begins ⟨0x12200033, 0x18, 0, 0, 0, _, rfl, by decide, by decide,
    by simp [Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.hostControl],
    by simp [Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.hostControl, Sdhci.hostControl2],
    by simp [Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.hostControl, Sdhci.tableLow],
    by simp [Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.hostControl, Sdhci.tableHigh],
    .inr (.inl ⟨by decide, by decide⟩)⟩, .inl (.inl rfl)⟩) (by decide)

/-- An address outside breaks it. -/
example : ¬ (Sdhci.hardware 64).Confined grant (reading 0 0x02000023) := fun h =>
  absurd (h _ (reading_touches 0 0x02000023 (by decide) (by decide))) (by decide)

/-- So does a length of zero, which the controller takes for 65,536. -/
example : ¬ (Sdhci.hardware 64).Confined grant (reading 8192 0x23) := fun h =>
  absurd (h _ (reading_touches 8192 0x23 (by decide) (by decide))) (by decide)

/-- A command for data, before anything was set up, may touch anything. -/
example : ¬ (Sdhci.hardware 64).Confined grant [.write Sdhci.command 0x12200033] := fun h =>
  absurd (h ⟨0, 8⟩ ⟨⟨0, false⟩, .begins ⟨0x12200033, 0, 0, 0, 0, [], rfl, by decide, by decide,
    by simp [Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.hostControl],
    by simp [Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.hostControl2],
    by simp [Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.tableLow],
    by simp [Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.tableHigh],
    .inl (by decide)⟩, .inl (.inl rfl)⟩) (by decide)

/-- So does a second command for data without a new address of the table: the controller moved that register
on, and what lies where it stopped is not known. -/
example : ¬ (Sdhci.hardware 64).Confined grant
    (.write Sdhci.command 0x12200033 :: reading 8192 0x02000023) := fun h =>
  absurd (h ⟨0, 8⟩ ⟨⟨0, false⟩, .begins ⟨0x12200033, 0x10, 0, 0, 0, _, rfl, by decide, by decide,
    by simp [reading, Sdhci.Register, Sdhci.resets, Sdhci.command,
      Sdhci.tableHigh, Sdhci.tableLow, Sdhci.hostControl, Sdhci.hostControl2, Sdhci.moving, Sdhci.block],
    by simp [reading, Sdhci.Register, Sdhci.resets, Sdhci.command,
      Sdhci.tableHigh, Sdhci.tableLow, Sdhci.hostControl2, Sdhci.moving, Sdhci.block],
    by simp [reading, Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.tableLow, Sdhci.moving,
      show bit 0x12200033 21 = true by decide],
    by simp [reading, Sdhci.Register, Sdhci.resets, Sdhci.command, Sdhci.tableHigh, Sdhci.moving,
      show bit 0x12200033 21 = true by decide],
    by simp [bits, bit]⟩, .inl (.inl rfl)⟩) (by decide)

/-- A GEM whose second queue was forgotten: both rings of the first are set, and receiving is turned on.
The controller looks for the second queue's ring wherever its register points. -/
example : ¬ Gem.hardware.Confined grant
    [.write Gem.control 4, .write Gem.receiveHigh 0, .write (Gem.receiveRing 0) 4096,
      .write Gem.dma 0x180000, .read Gem.design 2] := fun h =>
  absurd (h ⟨0, 8⟩ ⟨⟨true, 1, 0, 0⟩, .begins ⟨4, 0, 0x180000, 0,
    by simp [Trace.Register], by decide, .inr ⟨by decide, by simp; decide⟩,
    by simp [Trace.Register, Gem.receiveRing, Gem.control, Gem.receiveHigh, Gem.dma],
    by simp [Trace.Register, Gem.dma, Gem.receiveRing, Gem.control, Gem.receiveHigh],
    by simp [Trace.Register, Gem.receiveHigh, Gem.control], by decide, rfl⟩,
    .inl ⟨8, 0, ⟨0x180000,
      by simp [Trace.Register, Gem.dma, Gem.receiveRing, Gem.control, Gem.receiveHigh],
      by decide⟩, fun _ _ => Nat.zero_le _, .inl rfl⟩⟩) (by decide)

/-- A GEM that receives into one buffer. Its second queue has a ring too, of one descriptor that is
marked as the driver's. It says that it does not read ahead. -/
def receiving : Trace :=
  [ .write Gem.control 4, .write Gem.receiveHigh 0, .write (Gem.receiveRing 1) 4112,
    .write (Gem.receiveRing 0) 4096, .write Gem.dma 0x180000, .store 4112 [3, 0] 0,
    .store 4096 [8194, 0] 0, .read Gem.design 2, .read Gem.design10 0 ]

/-- The controller begins at one of the two rings. -/
theorem receiving_begins {p : Gem.hardware.Place} (h : Gem.hardware.Begins receiving p) :
    p = ⟨true, 0, 4096, 4096⟩ ∨ p = ⟨true, 1, 4112, 4112⟩ := by
  obtain ⟨receives, queue, ring, entry⟩ := p
  obtain ⟨c, low, d, high, h1, h2, h3, h4, h5, -, h7, h8⟩ := h
  simp [receiving, Trace.Register, Gem.control] at h1
  simp [receiving, Trace.Register, Gem.control, Gem.receiveHigh, Gem.receiveRing, Gem.dma] at h5
  subst h1 h5
  cases receives with
  | false => exact absurd h2 (show ¬ bit 4 3 = true by decide)
  | true =>
    have hq : queue = 0 ∨ queue = 1 := by
      rcases h3 with h3 | ⟨h3, h3'⟩
      · exact .inl h3
      · have := h3' 2 (by simp [receiving])
        simp only at h3 this
        revert this
        exact (show ∀ q < 16, bit 2 q = true → q = 0 ∨ q = 1 by decide) queue h3
    have hd : bit 0x180000 30 = false := by decide
    rcases hq with rfl | rfl <;>
      simp [receiving, Trace.Register, Gem.control, Gem.receiveHigh, Gem.receiveRing] at h4 <;>
      subst h4 <;> simp [hd, wide] at h7 h8 <;> subst h7 h8
    · exact .inl rfl
    · exact .inr rfl

/-- Before receiving is turned on, the controller is nowhere. -/
theorem before_receiving {t : Trace} (ht : t <:+ receiving.tail) (p : Gem.hardware.Place) :
    ¬ Gem.hardware.Follows t p := by
  intro h
  induction h with
  | @begins t p h =>
    obtain ⟨c, low, d, high, h1, h2, -⟩ := h
    have : c = 0 := by
      simp only [receiving, List.tail_cons, List.suffix_cons_iff, List.suffix_nil] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [Trace.Register, Gem.control, Gem.receiveHigh, Gem.receiveRing, Gem.dma] using h1
    subst this
    simp [bit] at h2
  | moves _ _ ih => exact ih ht
  | stays e _ ih => exact ih ((List.suffix_cons e _).trans ht)

/-- Descriptors have 8 bytes here. -/
theorem receiving_size {n : Nat} (h : Gem.Size receiving n) : n = 8 := by
  obtain ⟨d, h1, h2⟩ := h
  simp [receiving, Trace.Register, Gem.control, Gem.receiveHigh, Gem.receiveRing, Gem.dma] at h1
  subst h1
  simpa [show bit 0x180000 28 = false by decide, show bit 0x180000 29 = false by decide,
    show bit 0x180000 30 = false by decide] using h2

/-- The controller stays at the two rings, because each leads back to itself. -/
theorem receiving_follows {p : Gem.hardware.Place} (h : Gem.hardware.Follows receiving p) :
    p = ⟨true, 0, 4096, 4096⟩ ∨ p = ⟨true, 1, 4112, 4112⟩ := by
  generalize ht : receiving = t at h
  induction h with
  | begins h => subst ht; exact receiving_begins h
  | @moves t p q _ h ih =>
    subst ht
    obtain ⟨receives, queue, ring, entry⟩ := q
    obtain ⟨h1, h2, h3, word, size, -, hw, he⟩ := h
    rcases ih rfl with rfl | rfl <;> simp only at h1 h2 h3 <;> subst h1 h2 h3 <;>
      simp [receiving, Trace.Word] at hw <;> subst hw <;>
      simp [show bit 8194 1 = true by decide, show bit 3 1 = true by decide] at he <;>
      subst he
    · exact .inl rfl
    · exact .inr rfl
  | stays e h _ =>
    refine absurd h (before_receiving ?_ _)
    rw [ht]; exact List.suffix_refl _

/-- So it keeps the main theorem. -/
example : Gem.hardware.Confined grant receiving := by
  rintro s ⟨p, hp, ⟨size, n, hs, ha, hr⟩ | ⟨first, second, high, h1, -, h3, h4⟩⟩
  · obtain rfl := receiving_size hs
    have hn : n ≤ Gem.ahead 0 p.receives := ha 0 (by simp [receiving])
    rcases receiving_follows hp with rfl | rfl <;> obtain rfl : n = 0 := Nat.le_zero.mp hn <;>
      rcases hr with rfl | rfl <;> decide
  · obtain ⟨d, hd, h3⟩ := h3
    simp [receiving, Trace.Register, Gem.control, Gem.receiveHigh, Gem.receiveRing, Gem.dma] at hd
    subst hd
    simp [show bit 0x180000 30 = false by decide] at h3
    subst h3
    rcases receiving_follows hp with rfl | rfl <;> simp [receiving, Trace.Word] at h1 <;> subst h1
    · obtain ⟨-, size, ⟨units, h5, h6⟩, h7⟩ := h4
      simp [receiving, Trace.Register, Gem.control, Gem.receiveHigh, Gem.receiveRing,
        Gem.dma] at h5
      subst h5
      rcases h6 with h6 | rfl
      · exact absurd h6 (by decide)
      · rcases h7 with rfl | rfl <;> decide
    · exact absurd (by decide) h4.1

/-- Unless nobody asked how far it reads ahead: then it may go past the end of the rings. -/
example : ¬ Gem.hardware.Confined grant (receiving.dropLast) := fun h =>
  absurd (h ⟨4096, 8008⟩ ⟨⟨true, 0, 4096, 4096⟩, .begins ⟨4, 4096, 0x180000, 0,
    by simp [receiving, Trace.Register], by decide, .inl rfl,
    fun _ => by simp [receiving, Trace.Register, Gem.receiveRing, Gem.control, Gem.receiveHigh, Gem.dma],
    by simp [receiving, Trace.Register, Gem.dma, Gem.receiveRing, Gem.control, Gem.receiveHigh],
    by simp [receiving, Trace.Register, Gem.receiveHigh, Gem.control], by decide, rfl⟩,
    .inl ⟨8, 1000, ⟨0x180000,
      by simp [receiving, Trace.Register, Gem.dma, Gem.receiveRing, Gem.control, Gem.receiveHigh],
      by decide⟩, fun v hv => by simp [receiving, Gem.design, Gem.design10] at hv, .inl rfl⟩⟩) (by decide)

/-- An xHCI controller that is started before it is told where its array of contexts is. -/
example : ¬ (Xhci.hardware .standard).Confined grant [.write Xhci.usbCommand 1] := fun h =>
  absurd (h ⟨0, 8⟩ ⟨.array 0, .begins ⟨⟨1, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, bit]; decide, by decide⟩,
    0, 0, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.arrayLow],
    .inl (by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.arrayHigh]), by decide⟩,
    .inl ⟨0, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.configure], by decide⟩⟩)
    (by decide)

/-- One that is told of a segment before the address of its table is whole. It does not run yet, but a DWC3 reads the table. -/
example : ¬ (Xhci.hardware .standard).Confined grant [.write (Xhci.tableLow 0) 64, .write (Xhci.segments 0) 1] := fun h =>
  absurd (h ⟨64, 16⟩ ⟨.table 0 64, .begins ⟨.inr ⟨_, _, _, rfl, .inr (.inl rfl)⟩, by decide,
    ⟨1, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.tableLow, Xhci.segments], by decide⟩,
    64, 0, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.tableLow, Xhci.segments],
    .inl (by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.tableLow, Xhci.tableHigh, Xhci.segments]), by decide⟩,
    .inl ⟨1, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.tableLow, Xhci.segments], by decide⟩⟩)
    (by decide)

/-- Its memory in the next traces, from 4 GiB and one page on. -/
def above : Grant := ⟨⟨0x1_0000_1000, 0x10000⟩, []⟩

/-- A chip that keeps upper halves is given an address above 4 GiB. It may put the zero from before in front of the lower half. -/
example : ¬ (Xhci.hardware ⟨64, true⟩).Confined above
    [.write Xhci.usbCommand 1, .write Xhci.arrayHigh 1, .write Xhci.arrayLow 4096] := fun h =>
  absurd (h ⟨4096, 8⟩ ⟨.array 4096, .begins ⟨⟨1, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, bit]; decide, by decide⟩,
    4096, 0, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.arrayHigh, Xhci.arrayLow]; decide,
    .inr ⟨rfl, .inl rfl⟩, by decide⟩,
    .inl ⟨0, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.arrayHigh, Xhci.arrayLow, Xhci.configure], by decide⟩⟩)
    (by decide)

/-- A chip that can use 32 bits, whatever it says, is given such an address. -/
example : ¬ (Xhci.hardware ⟨32, false⟩).Confined above
    [.write Xhci.usbCommand 1, .write Xhci.arrayHigh 1, .write Xhci.arrayLow 4096] := fun h =>
  absurd (h ⟨0, 8⟩ ⟨.array 0x1_0000_1000, .begins ⟨⟨1, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, bit]; decide, by decide⟩,
    4096, 1, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.arrayHigh, Xhci.arrayLow]; decide,
    .inl (by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.arrayHigh]; decide), by decide⟩,
    .inr ⟨⟨0x1_0000_1000, 8⟩, ⟨0, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.arrayHigh, Xhci.arrayLow, Xhci.configure],
      by decide⟩, by decide, by decide⟩⟩)
    (by decide)

/-- A ring at the very end of the memory. Some chips read on behind it. -/
example : ¬ (Xhci.hardware .standard).Confined grant
    [.write Xhci.usbCommand 1, .write Xhci.commandHigh 0, .write Xhci.commandLow 8128] := fun h =>
  absurd (h ⟨8128, 16 * (Xhci.ahead + 1)⟩ ⟨.command 8128 false, .begins
    ⟨⟨1, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, bit]; decide, by decide⟩,
    ⟨8128, 0, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.commandHigh, Xhci.commandLow]; decide,
      .inl (by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.commandHigh]), by decide⟩,
    ⟨8128, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.commandHigh, Xhci.commandLow]; decide, by decide⟩,
    _, _, _, rfl, .inl rfl⟩, .inl (.inl rfl)⟩)
    (by decide)

/-- One whose array of contexts has a zero for a device. It takes that for an address like any other. -/
example : ¬ (Xhci.hardware .standard).Confined grant
    [.write Xhci.usbCommand 1, .write Xhci.configure 1, .write Xhci.arrayHigh 0, .write Xhci.arrayLow 4096,
      .store 4096 [0, 0, 0, 0] 3] := fun h => by
  generalize ht : ([.write Xhci.usbCommand 1, .write Xhci.configure 1, .write Xhci.arrayHigh 0, .write Xhci.arrayLow 4096,
    .store 4096 [0, 0, 0, 0] 3] : Trace) = t at h
  have begins : (Xhci.hardware .standard).Begins t (.array 4096) := by
    subst ht
    exact ⟨⟨1, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, bit]; decide, by decide⟩, 4096, 0,
      by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.configure, Xhci.arrayHigh, Xhci.arrayLow]; decide,
      .inl (by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.configure, Xhci.arrayHigh]), by decide⟩
  have moves : (Xhci.hardware .standard).Moves t (.array 4096) (.device 0) := by
    subst ht
    exact ⟨1, 1, by simp [Trace.Register, Xhci.resets, Xhci.usbCommand, Xhci.configure]; decide, by decide, by decide,
      0, 0, by simp [Trace.Word], by simp [Trace.Word], by decide⟩
  have touches : (Xhci.hardware .standard).Touches t (.device 0) ⟨0, 1024⟩ := by
    subst ht
    exact .inl ⟨32, ⟨.inl rfl, by simp⟩, rfl⟩
  exact absurd (h _ ⟨_, .moves (.begins begins) moves, touches⟩) (by decide)

/-- An NVMe controller that is started before it is told where its queues are. -/
example : ¬ (Nvme.hardware ⟨64, 0, 9⟩).Confined grant [.write Nvme.control 0x460001] := fun h =>
  absurd (h ⟨0, 64⟩ ⟨.queue 0 0 1, .begins ⟨0x460001, 0, 0, 0, 0, 0, by simp [Trace.Register], by decide, by simp [Trace.Register, Nvme.adminSizes, Nvme.control],
    by simp [Trace.Register, Nvme.adminQueueLow, Nvme.control], by simp [Trace.Register, Nvme.adminQueueHigh, Nvme.control],
    by simp [Trace.Register, Nvme.adminDoneLow, Nvme.control], by simp [Trace.Register, Nvme.adminDoneHigh, Nvme.control], .inr (.inl rfl)⟩,
    .inl rfl⟩) (by decide)

/-- An NVMe controller that is told to write what it is to page 0, which is not the driver's. -/
def asking : Trace :=
  [ .write 0x1000 1, .write Nvme.control 0x460001, .store 4096 [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] 0, .write Nvme.adminDoneHigh 0,
    .write Nvme.adminDoneLow 8192, .write Nvme.adminQueueHigh 0, .write Nvme.adminQueueLow 4096, .write Nvme.adminSizes 0xf000f ]

example : ¬ (Nvme.hardware ⟨64, 0, 9⟩).Confined grant asking := fun h => by
  generalize ht : asking = t at h
  have begins : (Nvme.hardware ⟨64, 0, 9⟩).Begins t (.queue 0 4096 16) := by
    subst ht
    exact ⟨0x460001, 0xf000f, 4096, 0, 8192, 0, by simp [asking, Trace.Register, Nvme.control], by decide,
      by simp [asking, Trace.Register, Nvme.adminSizes, Nvme.adminQueueLow, Nvme.adminQueueHigh, Nvme.adminDoneLow, Nvme.adminDoneHigh, Nvme.control],
      by simp [asking, Trace.Register, Nvme.adminQueueLow, Nvme.adminQueueHigh, Nvme.adminDoneLow, Nvme.adminDoneHigh, Nvme.control],
      by simp [asking, Trace.Register, Nvme.adminQueueHigh, Nvme.adminDoneLow, Nvme.adminDoneHigh, Nvme.control],
      by simp [asking, Trace.Register, Nvme.adminDoneLow, Nvme.adminDoneHigh, Nvme.control],
      by simp [asking, Trace.Register, Nvme.adminDoneHigh, Nvme.control], .inr (.inl rfl)⟩
  have handed : (Nvme.hardware ⟨64, 0, 9⟩).Moves t (.queue 0 4096 16) (.command 0 4096) := by
    subst ht
    exact ⟨rfl, 1, _, 0, 0, rfl, by simp [asking, Trace.Register, Nvme.stops, Nvme.Chip.tail, Nvme.control, Nvme.adminSizes, Nvme.adminQueueLow,
      Nvme.adminQueueHigh, Nvme.adminDoneLow, Nvme.adminDoneHigh], by unfold Nvme.Handed; decide, rfl⟩
  have command : (Nvme.hardware ⟨64, 0, 9⟩).Moves t (.command 0 4096) (.page 0) := by
    subst ht
    refine ⟨fun k => ([6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List Nat).getD k 0, fun k hk => ?_, by decide, by decide⟩
    have : 4096 + 4 * k - 4096 = 4 * k := by omega
    simp only [asking, Trace.Word, this]
    rw [ite_eq_left (by simp; omega), show 4 * k / 4 = k by omega]
    simp [List.getElem?_eq_getElem, hk]
  exact absurd (h _ ⟨_, .moves (.moves (.begins begins) handed) command, .inl rfl⟩) (by decide)

/-- A ring of commands stands still after code 24, and not after code 25: that one only says that a command was stopped. -/
example : Xhci.Stopped [.load 0 [0, 0, 24 * 2 ^ 24, 33 * 1024 + 1] 3, .store 0 [0, 0, 0, 0] 3] :=
  ⟨[], _, _, _, rfl, ⟨0, rfl, _, [], [0, 0, 0, 0], [], rfl, by simp, ⟨3, .inr rfl⟩, by decide⟩, by decide, by decide, by simp⟩

example : ¬ Xhci.Stopped [.load 0 [0, 0, 25 * 2 ^ 24, 33 * 1024 + 1] 3, .store 0 [0, 0, 0, 0] 3] := by
  rintro ⟨later, e, before, words, h, ⟨a, rfl, -⟩, -, code, -⟩
  match later, h with
  | [], h =>
    simp only [List.nil_append, List.cons.injEq, Event.load.injEq] at h
    obtain ⟨⟨-, rfl, -⟩, -⟩ := h
    exact absurd code (by decide)
  | [_], h => simp at h
  | _ :: _ :: _, h => simp at h

/-! ## Ways to break a promise while reporting that all is well -/

/-- A frame longer than its buffer. -/
example (accept : Nat → Ethernet.Claim → Option Nat) (h : Ethernet.Frame.Promise accept) :
    accept 1536 ⟨true, 8191⟩ = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun n hn => by
    have := (h.right 1536 ⟨true, 8191⟩ n).mp hn
    simp only at this; omega

/-- A key that stays down when its keyboard is gone. -/
example (keyboard mouse : List UInt8 → List UInt8 → List Usb.Act) :
    ¬ Usb.Report.Promise keyboard mouse fun _ => [] := fun h =>
  absurd (h.unplugged_right [4] (by decide)).1 (by decide)

/-- A mouse that never moves. -/
example (keyboard : List UInt8 → List UInt8 → List Usb.Act) (unplugged : List UInt8 → List Usb.Act) :
    ¬ Usb.Report.Promise keyboard (fun _ _ => []) unplugged := fun h =>
  absurd (h.mouse_moves [] [0, 1, 0]) (by decide)

/-- A key that goes down and up again though the report says nothing of it. -/
example (mouse : List UInt8 → List UInt8 → List Usb.Act) (unplugged : List UInt8 → List Usb.Act) :
    ¬ Usb.Report.Promise (fun _ _ => [.down 4, .up 4]) mouse unplugged := fun h =>
  absurd (((h.keyboard_only [] [] (by decide)).1 4).1 (by decide)).2 (by decide)

/-- A request that the driver takes though nobody made it. -/
example (d : Driver) (hd : d.Promise) (c : d.Config) (h : History d) (hv : d.Valid c)
    (hh : d.Happens c h) (now k : Nat) (q : d.Request) :
    .accepted k q ∉ (d.step c h.state (.time now)).2.2 := fun hq => by
  have : q ∈ (d.step c h.state (.time now)).2.2.filterMap News.answer :=
    List.mem_filterMap.mpr ⟨_, hq, rfl⟩
  rw [hd.answers c h _ hv hh] at this
  cases this

/-- A register that is read before a command starts, in a list that puts the command after it. The trace would
say that it was read later, and a transfer would seem to be over that has only begun. -/
example (d : Driver) (hd : d.Promise) (c : d.Config) (h : History d) (hv : d.Valid c)
    (hh : d.Happens c h) (i : Input d.Request) (status command v : Nat) :
    (d.step c h.state i).2.1 ≠ [.read status, .write command v] := fun e => by
  have := hd.asks_last c h i hv hh (.read status) (by rw [e]; exact .head _)
  cases this

/-- An entry of an xHCI ring that is handed over by its last word alone, before the others are there. -/
example (host : Xhci.Host) (hd : host.driver.Promise) (c : Xhci.Config) (h : History host.driver)
    (hv : c.Valid) (hh : host.driver.Happens c h) (a slot ready last : Nat) (cycle : Bool)
    (hf : (Xhci.hardware c.chip).Follows h.trace (.transfer slot a cycle)) :
    .store (a + 12) [ready] last ∉ h.trace := fun hs => by
  have := (hd.handed_last c h hv hh _ _ _ hs _ ⟨a, 16⟩ 3 hf ⟨rfl, rfl⟩
    (by simp [Span.Apart]; omega)).1
  simp only at this; omega

/-- A table that is written again while the controller may still walk it. -/
example (card : Sdhci.Card) (hd : card.driver.Promise) (c : Sdhci.Config) (h : History card.driver)
    (hv : c.Valid) (hh : card.driver.Happens c h) (address word a w last : Nat) :
    h.trace ≠ .store 4096 [w, a] last :: reading address word := fun ht => by
  have := hd.stores_free c h hv hh 4096 [w, a] last (reading address word) (by rw [ht]; exact List.suffix_refl _)
    (⟨4096, false⟩ : Sdhci.Place) _ (.begins (reading_starts address word)) rfl
  revert this
  simp [Span.Apart, Sdhci.Place.size]

/-- The register for SDMA, which could lead the controller anywhere, and which `Hardware` does not describe. -/
example (card : Sdhci.Card) (hd : card.driver.Promise) (c : Sdhci.Config) (h : History card.driver)
    (hv : c.Valid) (hh : card.driver.Happens c h) (v : Nat) : .write 0 v ∉ h.trace := fun hw =>
  absurd (hd.writes_known c h hv hh 0 v hw) (show ¬ 0 ∈ Sdhci.registers by decide)

/-- A hub that takes the room of another port. -/
example (m : Usb.Machine) (limit port : Nat) (hm : m.Promise 1 limit) (s : m.State)
    (hs : m.Reaches s) (a b : Usb.Device) (h : (m.serves s).filter (·.port = port) = [a, b]) :
    False := by
  have := hm.few s port hs
  simp [h] at this

/-- An answer for a ticket that was never given out. -/
example (d : Driver) (hd : d.Promise) (c : d.Config) (h : History d) (hv : d.Valid c)
    (hh : d.Happens c h) (k : Nat) (hk : k ∉ h.accepted) : k ∉ h.finished ∧ k ∉ h.returned :=
  ⟨fun hf => hk ((hd.finishes_once c h hv hh).2 k hf),
    fun hr => hk ((hd.returns_once c h hv hh).2 k hr)⟩

/-! ## The windows of a bridge -/

-- The sizes that Linux writes: 4 KiB, 32 KiB, 64 KiB and 64 GiB.
#guard [28, 31, 1, 21].map Bridge.sizeOf = [4096, 32768, 65536, 2 ^ 36].map some
-- The registers of the first, the third, the fourth and the last window, as Linux has them.
#guard [0, 2, 3, 9].map Bridge.target = [0x402c, 0x403c, 0x40d4, 0x4104]
#guard [0, 2, 3, 9].map Bridge.place = [0x40ac, 0x40bc, 0x410c, 0x413c]

/-- What the firmware and Linux set up for all of the main memory: a device reaches the kernel's memory, wherever that is. -/
example (main : Nat) (h : main < 2 ^ 36) :
    Bridge.Reaches (Bridge.after (fun _ => 0) [.write 0x4030 16, .write 0x40ac 1, .write 0x402c 21]) (main + 2 ^ 36) main := by
  refine ⟨0, by decide, ?_⟩
  simp [Bridge.Leads, Bridge.after, Bridge.target, Bridge.place, Bridge.sizeOf, bits, wide]
  omega

/-- Windows for a device that has no memory, and that still lead somewhere. -/
example (plan : Nat → Span → Span → Bool × List Action) (hp : Bridge.Promise plan) (above bus main : Nat) (registers : Nat → Nat) :
    ¬ Bridge.Reaches (Bridge.after registers (plan above ⟨above, 0⟩ ⟨above, 0⟩).2) bus main :=
  hp.cut_off _ _ _ _ _ _ (.inr ⟨rfl, rfl⟩)

/-! ## What an SMMU follows, and what it keeps -/

/-- An SMMU that is told to translate, and not where its table of streams is. Then it may be at any address. -/
example : ¬ (Smmu.hardware ⟨44, false, 8, 8, false⟩).Confined grant [.write Smmu.control 1] := fun h =>
  absurd (h ⟨0, 64⟩ ⟨.streams 0 1, .begins (.begins (.streams (low := 0) (high := 0) (size := 0) (.inl ⟨1, by simp [Trace.Register, Smmu.control],
    by decide, by simp [Trace.Register, Smmu.control, Smmu.streamsLow], by simp [Trace.Register, Smmu.control, Smmu.streamsHigh],
    by simp [Trace.Register, Smmu.control, Smmu.streamsSize]⟩))), .inl rfl⟩) (by decide)

/-- **An SMMU that says that it is off can still be at a walk that it began before,** and devices at what they reached through it. -/
example : (Smmu.hardware ⟨44, false, 8, 8, false⟩).At [.read Smmu.controlDone 0, .write Smmu.control 0, .read Smmu.controlDone 1, .write Smmu.control 1]
    (.streams 0 1) := by
  have not : ∀ (r v : Nat) (t : Trace), r ≠ Smmu.ordersDone → ¬ Smmu.ForgetsTable (.read r v) t :=
    fun r v t h ⟨_, _, ⟨_, _, _, e, _⟩, _⟩ => by cases e; exact h rfl
  have nor : ∀ (r v : Nat) (t : Trace), ¬ Smmu.ForgetsTable (.write r v) t := fun _ _ _ ⟨_, _, ⟨_, _, _, e, _⟩, _⟩ => by cases e
  exact .begins (.begins (.streams (low := 0) (high := 0) (size := 0) (.inr ⟨not _ _ _ (by decide), .inr ⟨nor _ _ _, .inl ⟨1,
    by simp [Trace.Register, Smmu.control], by decide, by simp [Trace.Register, Smmu.control, Smmu.streamsLow],
    by simp [Trace.Register, Smmu.control, Smmu.streamsHigh], by simp [Trace.Register, Smmu.control, Smmu.streamsSize]⟩⟩⟩)))

/-- One that is told to stop before it said that it began can still begin, whatever it says in between. -/
example : ¬ (Smmu.hardware ⟨44, false, 8, 8, false⟩).Confined grant [.read Smmu.controlDone 0, .write Smmu.control 0, .write Smmu.control 8] := fun h =>
  absurd (h ⟨0, 64⟩ ⟨.orders 0, .begins (.begins (.strange (.inr (.inl (.inl ⟨rfl, fun x => x.1 rfl⟩))))), .inl rfl⟩) (by decide)

/-- If devices may say that they have translated an address already, and the SMMU was not told to check that, they are free. -/
example (t : Trace) (h : Smmu.Register t Smmu.control 9) (g : Grant) (s : Span) (hs : ¬ g.Covers s) :
    ¬ (Smmu.hardware ⟨44, true, 8, 8, false⟩).Confined g t := fun c =>
  hs (c s ⟨.page 0 0 s.start s.length false, .begins (.begins (.strange (.inl ⟨[], t, rfl,
    .inr (.inr (.inl ⟨9, h, by decide, .inr (.inr ⟨by decide, rfl, by decide⟩)⟩))⟩))), .inl rfl⟩)

/-- A word that was changed counts with both of its values, until the SMMU has shown that it forgot the old one. -/
example : Smmu.Held [.store 4096 [12] 0, .store 4096 [13] 0] 4096 12 ∧ Smmu.Held [.store 4096 [12] 0, .store 4096 [13] 0] 4096 13 :=
  ⟨.inl (by simp [Trace.Word]), .inr ⟨nofun, .inl (by simp [Trace.Word])⟩⟩

/-- What the SMMU says of its orders is no such sign if none were given. -/
example (v : Nat) : ¬ Smmu.Flushes (.read Smmu.ordersDone v) [.store 4096 [12] 0, .store 4096 [13] 0] := by
  rintro ⟨new, -, -, -, old, -, l, t, base, h, -⟩
  have : Event.write Smmu.ordersEnd new ∈ ([.store 4096 [12] 0, .store 4096 [13] 0] : Trace) := h ▸ by simp
  simp at this

-- How many bytes one descriptor is for, at each level.
#guard [1, 2, 3].map Smmu.span = [2 ^ 30, 2 ^ 21, 4096]
-- A flush has the entries forgotten first, then the addresses, and each time says when that is done, as Linux does it.
#guard [0, 4, 8, 12].map (Smmu.flush.getD · 0) = [4, 0x46, 0x30, 0x46]

/-- An SMMU that is off and lets every request pass is not taken. -/
example (c : Smmu.Config) (registers : Nat → Nat) (h : registers Smmu.bypass = 0) : ¬ c.Agrees registers := fun a =>
  absurd a.2.2.2.2.2.1 (by rw [h]; decide)

/-! ## What serial ports and the chip for random numbers say -/

-- Every byte that is written takes a place, and only the port says that there is room again.
#guard Pl011.space 32 [] = 0
#guard Pl011.space 32 [.read Pl011.flags 0x90] = 32
#guard Pl011.space 32 [.write Pl011.data 65, .write Pl011.data 65, .read Pl011.flags 0x90] = 30
#guard Pl011.space 32 [.read Pl011.flags 0x10, .write Pl011.data 65, .read Pl011.flags 0x90] = 31
-- That the queue is down to an eighth counts only if that is the level at which the port says so.
#guard Pl011.space 32 [.read Pl011.happened 0x20, .write Pl011.levels 0x10] = 28
#guard Pl011.space 32 [.read Pl011.happened 0x20, .write Pl011.levels 0x12] = 0
#guard Pl011.space 32 [.write Pl011.shape 0x70, .read Pl011.flags 0x90] = 0
-- A character as it was sent, one whose end was wrong, a break, and one after which others were lost.
#guard [0x41, 0x141, 0x500, 0x841].map Pl011.heard =
  [⟨0x41, .good, false⟩, ⟨0x41, .damaged, false⟩, ⟨0, .break_, false⟩, ⟨0x41, .good, true⟩]
-- The four registers of a port by its revision, r1p5 and r1p4, and one of another maker.
#guard (Pl011.identityOf 0x11 0x10 0x34 0, Pl011.depthOf 0x341011, Pl011.depthOf 0x241011) = (0x341011, 32, 16)
#guard decide (Pl011.IsPl011 0x341011) && !decide (Pl011.IsPl011 0x180011) && !decide (Pl011.IsPl011 0xffffffff)
-- The debug port of a Raspberry Pi 5 at 115200 bits a second divides its clock by exactly 5.
#guard ((Pl011.judge ⟨9216000, 115200, some 0x341011⟩ fun _ => 5).toOption.map fun c => (c.depth, c.whole, c.fraction)) = some (32, 5, 0)

-- Words count as tested only since the chip was last switched on, only once its source is past its begin, and never after it failed.
#guard (Rng200.health [.read Rng200.data 7, .read Rng200.made 17, .write Rng200.control 1]).words = [7]
#guard (Rng200.health [.read Rng200.data 7, .read Rng200.made 16, .write Rng200.control 1]).words = []
#guard (Rng200.health [.read Rng200.data 7, .read Rng200.made 17]).words = []
#guard (Rng200.health [.read Rng200.status 0x20, .read Rng200.data 7, .read Rng200.made 17, .write Rng200.control 1]).on = false
#guard (Rng200.health [.write Rng200.control 1, .read Rng200.data 7, .read Rng200.made 17, .write Rng200.control 1]).words = []

end OdoDriveAudit
