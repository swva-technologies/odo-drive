-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Disk.Theorems.Link

/-!
# Each thing that the driver does, and what came to pass
-/

namespace OdoDrive.Usb.Disk

open Storage

variable {limit : UInt64} {s t : Words} {p q : Past} {what : Told}

/-- The numbers of the words that are written. -/
theorem ats : At.now.toNat = 0 ∧ At.id.toNat = 1 ∧ At.slot.toNat = 2 ∧ At.stage.toNat = 3 ∧ At.command.toNat = 4 ∧ At.part.toNat = 5 ∧ At.rest.toNat = 6 ∧
    At.due.toNat = 7 ∧ At.tag.toNat = 8 ∧ At.cause.toNat = 9 ∧ At.want.toNat = 10 ∧ At.moved.toNat = 11 ∧ At.size.toNat = 12 ∧ At.blocks.toNat = 13 ∧
    At.ready.toNat = 14 ∧ At.job.toNat = 15 ∧ At.first.toNat = 16 ∧ At.count.toNat = 17 ∧ At.held.toNat = 20 ∧ At.limit.toNat = 22 ∧ At.news.toNat = 24 ∧
    At.detail.toNat = 25 ∧ At.again.toNat = 26 ∧ At.verdict.toNat = 27 ∧ At.taken.toNat = 28 ∧ At.wake.toNat = 29 ∧ At.some.toNat = 30 ∧
    At.wrapped.toNat = 31 := by decide

/-- What a driver says that gives a disk up. -/
theorem Goes.gives (h : Link limit s p) (one : s 3 = 1) (c : Clear t) (e : ∀ j, j < 24 → j ≠ 5 → j ≠ 20 → j ≠ 11 → j ≠ 18 → j ≠ 19 → t j = s j)
    (hq : q.now = p.now ∧ q.disk = p.disk ∧ q.errand = p.errand ∧ q.size = p.size)
    (ho : q.opened = if t 5 = 0 ∨ t 20 ≠ 0 then none else some (decide (Outward t))) : Goes limit q what (give t) := by
  obtain ⟨c1, c2, c3, c4⟩ := c
  have w : says (give t) = ⟨none, none, false, true⟩ := by
    rw [says_eq]; unfold tidingOf give
    simp only [gets]
    simp [put, ats, c1, c3, c4]
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun hx => ?_⟩
  · rw [w]
    have a : ∀ j, j < 24 → j ≠ 3 → give t j = t j := by
      intro j h1 h2; unfold give; simp [put, ats, h2, show j ≠ 27 by omega]
    have a3 : give t 3 = 2 := rfl
    have g := fun j h1 h2 h3 h4 h5 h6 h7 => (a j h1 h2).trans (e j h1 h3 h4 h5 h6 h7)
    have g0 := g 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have g1 := g 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have g12 := g 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have g13 := g 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have g14 := g 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have g15 := g 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have g16 := g 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have g17 := g 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have g22 := g 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have sayq : q.say what ⟨none, none, false, true⟩ = { q with good := false } := by simp [Past.say]
    rw [sayq]
    have hdisk := h.disk
    refine ⟨g22.trans h.bound, ?_, by simp [a3], by simp [a3], ?_, by simp [a3], ho, ?_, ?_, ?_, ?_, ?_, by simp [a3], by simp [a3], by simp [a3], by simp [a3], by simp [a3]⟩
    · rw [g0]; exact hq.1.trans h.now
    · rw [a3, g1]; simpa [one] using hq.2.1.trans hdisk
    · unfold errandAt; rw [g15, g16, g17]; exact hq.2.2.1.trans h.errand
    · rw [g15, g17, g12]; exact h.few
    · rw [g14, g12, g13]; exact hq.2.2.2.trans h.size
    · rw [g14, g12]; exact h.sizes
    · rw [g15, g14, a3]; intro j; exact ⟨(h.job j).1, by decide, by decide, fun x => absurd x (by decide), (h.job j).2.2.2.2⟩
  all_goals rw [w] at hx; cases hx

/-- The driver has no command at work, and nothing was said yet. -/
structure Rest (limit : UInt64) (s : Words) (q : Past) : Prop where
  /-- All agrees. -/
  link : Link limit s q
  /-- Nothing was said. -/
  clear : Clear s
  /-- The disk works. -/
  one : s 3 = 1
  /-- No transfer is open. -/
  part : s 5 = 0

theorem Rest.give (h : Rest limit s q) : Goes limit q what (give s) :=
  .gives h.link h.one h.clear (fun _ _ _ _ _ _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩ h.link.opened

theorem Rest.opened (h : Rest limit s q) : q.opened = none := by simp [h.link.opened, h.part]

/-- The next command, if the caller waits for nothing. -/
theorem Rest.next (h : Rest limit s q) (free : s 15 = 0) {c : UInt64} (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 5)
    (same : ∀ j, j < 24 ∨ 64 ≤ j → j ≠ 4 → j ≠ 6 → j ≠ 9 → t j = s j) (t4 : t 4 = c) (cl : Clear t) : Rest limit t q := by
  have g := fun j h => same j (.inl h)
  have g0 := g 0 (by decide) (by decide) (by decide) (by decide)
  have g1 := g 1 (by decide) (by decide) (by decide) (by decide)
  have g2 := g 2 (by decide) (by decide) (by decide) (by decide)
  have g3 := g 3 (by decide) (by decide) (by decide) (by decide)
  have g5 := g 5 (by decide) (by decide) (by decide) (by decide)
  have g12 := g 12 (by decide) (by decide) (by decide) (by decide)
  have g13 := g 13 (by decide) (by decide) (by decide) (by decide)
  have g14 := g 14 (by decide) (by decide) (by decide) (by decide)
  have g15 := g 15 (by decide) (by decide) (by decide) (by decide)
  have g16 := g 16 (by decide) (by decide) (by decide) (by decide)
  have g17 := g 17 (by decide) (by decide) (by decide) (by decide)
  have g22 := g 22 (by decide) (by decide) (by decide) (by decide)
  have k := h.link
  have p5 := g5.trans h.part
  have p3 := g3.trans h.one
  have p15 := g15.trans free
  refine ⟨⟨g22.trans k.bound, by rw [g0]; exact k.now, by simp [p3], by simp [p3, k.good, h.one], by rw [g3, g1]; exact k.disk, by rw [g3, g2]; exact k.slot,
    by simp [p5, h.opened], by unfold errandAt; rw [g15, g16, g17]; exact k.errand, by simp [p15], by rw [g14, g12, g13]; exact k.size, by rw [g14, g12]; exact k.sizes,
    fun j => absurd p15 j, fun _ => ⟨by rw [t4]; rcases hc with h | h | h | h | h <;> simp [h], fun x => ?_, fun _ => p5, fun x => ?_⟩, by simp [p3], by simp [p3],
    fun _ _ => k.idle h.one h.part, fun _ x => absurd p5 x⟩, cl, p3, p5⟩
  all_goals rw [t4] at x; subst x; simp at hc

/-- It is asked why the last command failed. -/
theorem Rest.why (h : Rest limit s q) {c : UInt64} (hc : s 15 = 0 ∨ c = 6) (hj : c = 6 → s 15 ≠ 0) : Rest limit (why s c) q := by
  have cl : Clear (Disk.why s c) := h.clear
  have k := h.link
  refine ⟨⟨k.bound, k.now, k.stage, k.good, k.disk, k.slot, ?_, k.errand, k.few, k.size, k.sizes, fun j => ?_, fun _ => ⟨?_, ?_, ?_, fun _ => hj⟩, k.empty, k.left, k.idle,
    fun _ x => absurd h.part x⟩, cl, h.one, h.part⟩
  · exact h.opened.trans (by simp [show Disk.why s c 5 = 0 from h.part])
  · have := k.job j
    exact ⟨this.1, this.2.1, this.2.2.1, fun _ => .inr ⟨rfl, hc.resolve_left j⟩, this.2.2.2.2⟩
  · simp [show Disk.why s c 4 = 3 from rfl]
  · simp [show Disk.why s c 4 = 3 from rfl]
  · simp [show Disk.why s c 4 = 3 from rfl]

/-- The driver leaves a disk alone. -/
theorem Rest.leave (h : Rest limit s q) (free : s 15 = 0) : Goes limit q what (leave s) := by
  have k := h.link
  refine .silent ⟨k.bound, k.now, ?_, ?_, ?_, ?_, ?_, k.errand, k.few, k.size, k.sizes, fun j => absurd free j, ?_, ?_, fun _ => ⟨h.part, k.idle h.one h.part⟩, ?_, ?_⟩ h.clear
  · simp [show Disk.leave s 3 = 4 from rfl]
  · simp [show Disk.leave s 3 = 4 from rfl, k.good, h.one]
  · simp [show Disk.leave s 3 = 4 from rfl, k.disk, h.one, show Disk.leave s 1 = s 1 from rfl]
  · simp [show Disk.leave s 3 = 4 from rfl]
  · exact h.opened.trans (by simp [show Disk.leave s 5 = 0 from h.part])
  all_goals simp [show Disk.leave s 3 = 4 from rfl]

/-- What the caller asked for is over. The next command, if there is one, is the question whether the disk is ready. -/
theorem Rest.answer (h : Rest limit s q) (busy : s 15 ≠ 0) {n d : UInt64} (hn : n = 2 ∨ n = 3)
    (r : n = 2 → ∃ e a, q.errand = some e ∧ q.answered = some a ∧ a.command.task = e.task ∧ a.well = true ∧ a.whole = true)
    (same : ∀ j, j ≠ 4 → j ≠ 6 → t j = s j) (t4 : t 4 = 0 ∨ t 4 = 2) : Goes limit q what (answer t n d) := by
  have k := h.link
  have g := fun j h1 h2 => same j h1 h2
  have c := h.clear
  unfold Clear at c
  rw [← g 24 (by decide) (by decide), ← g 27 (by decide) (by decide), ← g 28 (by decide) (by decide), ← g 30 (by decide) (by decide)] at c
  have p3 := (g 3 (by decide) (by decide)).trans h.one
  have p5 := (g 5 (by decide) (by decide)).trans h.part
  have a : ∀ j, j < 24 → j ≠ 15 → Disk.answer t n d j = t j := by
    intro j h1 h2; unfold Disk.answer; simp [put, ats, h2, show j ≠ 24 by omega, show j ≠ 25 by omega, show j ≠ 26 by omega]
  have a15 : Disk.answer t n d 15 = 0 := rfl
  have e : q.errand ≠ none := by
    rw [k.errand]; unfold errandAt; rw [ite_eq_right busy]; split
    · simp
    · split <;> simp
  have link : Link limit (Disk.answer t n d) { q with errand := none } := by
    refine ⟨(g 22 (by decide) (by decide)).trans k.bound, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show q.now = (t 0).toNat; rw [g 0 (by decide) (by decide)]; exact k.now
    · show t 3 = 0 ∨ t 3 = 1 ∨ _; simp [p3]
    · show q.good = true ↔ t 3 = 1 ∨ t 3 = 4; simp [p3, k.good, h.one]
    · show q.disk = if t 3 = 0 ∨ t 3 = 3 then none else some (t 1); rw [g 3 (by decide) (by decide), g 1 (by decide) (by decide)]; exact k.disk
    · show t 3 = 1 → q.slot % 64 = (t 2).toNat; rw [g 3 (by decide) (by decide), g 2 (by decide) (by decide)]; exact k.slot
    · exact h.opened.trans (by simp [show Disk.answer t n d 5 = 0 from p5])
    · unfold errandAt; rw [a15]; rfl
    · rw [a15]; simp
    · show q.size = if t 14 = 0 then none else some ((t 12).toNat, (t 13).toNat)
      rw [g 14 (by decide) (by decide), g 12 (by decide) (by decide), g 13 (by decide) (by decide)]; exact k.size
    · show t 14 ≠ 0 → t 12 = 512 ∨ t 12 = 1024 ∨ t 12 = 2048 ∨ t 12 = 4096; rw [g 14 (by decide) (by decide), g 12 (by decide) (by decide)]; exact k.sizes
    · exact fun j => absurd a15 j
    · intro _
      rw [show Disk.answer t n d 4 = t 4 from rfl, show Disk.answer t n d 5 = t 5 from rfl]
      rcases t4 with x | x <;> simp [x, p5]
    · show t 3 = 0 → _; simp [p3]
    · show t 3 = 4 → _; simp [p3]
    · exact fun _ _ => k.idle h.one h.part
    · exact fun _ x => absurd p5 x
  have c' : Disk.answer t n d 27 ≠ 2 ∧ Disk.answer t n d 28 = 0 ∧ Disk.answer t n d 30 = 0 :=
    ⟨by show t 27 ≠ 2; rw [c.2.1]; decide, c.2.2.1, c.2.2.2⟩
  rcases hn with rfl | rfl
  · exact .tells (x := .done) rfl c' link ⟨r rfl, h.opened⟩
  · exact .tells (x := .failed) rfl c' link ⟨e, h.opened⟩

/-- The disk said how large it is. -/
theorem Rest.sized (h : Rest limit s q) (free : s 15 = 0) {last size : UInt64}
    (r : last < 281474976710656 → size = 512 ∨ size = 1024 ∨ size = 2048 ∨ size = 4096 → Right q what (.ready size.toNat (last + 1).toNat)) :
    Goes limit q what (sized s last size) := by
  unfold Disk.sized
  split
  · next ok =>
    have k := h.link
    have c := h.clear
    refine .tells (x := .ready size.toNat (last + 1).toNat) rfl ⟨show (1 : UInt64) ≠ 2 by decide, c.2.2.1, c.2.2.2⟩ ?_ (r ok.2 ok.1)
    refine ⟨k.bound, k.now, k.stage, k.good, k.disk, k.slot, ?_, k.errand, ?_, ?_, ?_, fun j => absurd free j, ?_, ?_, ?_, fun _ _ => k.idle h.one h.part, fun _ x => absurd h.part x⟩
    · exact h.opened.trans (by simp [show put (put (put (put (put (put s At.size size) At.blocks (last + 1)) At.ready 1) At.news 1) At.verdict 1) At.command 0 5 = 0 from h.part])
    · intro j
      have : s 15 = 1 ∨ s 15 = 2 := j
      simp [free] at this
    · rfl
    · exact fun _ => ok.1
    · intro _
      simp [put, ats, h.part]
    · intro x
      have : s 3 = 0 := x
      simp [h.one] at this
    · intro x
      have : s 3 = 4 := x
      simp [h.one] at this
  · exact h.leave free

/-- The disk said why a command failed. -/
theorem Rest.explained (h : Rest limit s q) (at_ : s 4 = 3) : Goes limit q what (explained s) := by
  have free : s 9 ≠ 6 → s 15 = 0 := fun n => Decidable.byContradiction fun j => by
    rcases (h.link.job j).2.2.2.1 h.one with x | x
    · simp [at_] at x
    · exact n x.2
  have again : ∀ w, s 15 = 0 → Goes limit q what (retry s w) := fun w f =>
    have r : Rest limit (retry s w) q := h.next f (c := 2) (by simp) (by intro j _ h1 h2 _; unfold retry; simp [put, ats, h1, h2]) rfl h.clear
    .silent r.link r.clear
  unfold Disk.explained
  simp only [gets]
  split
  · next c6 =>
    have j := (h.link.command h.one).2.2.2 at_ c6
    split
    · exact h.answer j (.inr rfl) (by simp) (by intro j h1 h2; unfold retry; simp [put, ats, h1, h2]) (.inr rfl)
    · exact h.answer j (.inr rfl) (by simp) (by intro j h1 h2; simp [put, ats, h1]) (.inl rfl)
  · next n => exact again _ (free n)

/-- No command failed or went well that the caller did not wait for. -/
theorem Rest.free (h : Rest limit s q) (n : s 4 ≠ 6) (m : s 4 ≠ 3) : s 15 = 0 := Decidable.byContradiction fun j => by
  rcases (h.link.job j).2.2.2.1 h.one with x | x
  · exact n x
  · exact m x.1

/-- A command was answered. -/
theorem Rest.concluded (h : Rest limit s q) {failed whole : Bool} {f : Nat → UInt8} (c0 : s 4 ≠ 0)
    (ha : q.answered = some ⟨atWork s, !failed, whole, (s 11).toNat, f⟩) (hd : s 10 ≠ 0 → s 18 = packed f 0 ∧ s 19 = packed f 1) (hw : s 10 = wanted s (s 4)) :
    Goes limit q what (concluded s failed whole) := by
  have k := h.link
  have next : ∀ c, s 15 = 0 → (c = 1 ∨ c = 2 ∨ c = 4 ∨ c = 5) → Goes limit q what (put s At.command c) := fun c free hc =>
    have r : Rest limit (put s At.command c) q := h.next free (c := c) (.inr hc) (by intro j _ h1 _ _; simp [put, ats, h1]) rfl h.clear
    .silent r.link r.clear
  have ask : ∀ c, (s 15 = 0 ∨ c = 6) → (c = 6 → s 15 ≠ 0) → Goes limit q what (Disk.why s c) := fun c a b =>
    have r := h.why a b
    .silent r.link r.clear
  unfold Disk.concluded
  rw [show get s 18 = s 18 from rfl, show get s 19 = s 19 from rfl]
  simp only [gets]
  by_cases c1 : s 4 = 1
  · have free := h.free (by simp [c1]) (by simp [c1])
    rw [ite_eq_left c1]
    split
    · exact h.leave free
    · exact next 2 free (by simp)
  by_cases c2 : s 4 = 2
  · have free := h.free (by simp [c2]) (by simp [c2])
    rw [ite_eq_right c1, ite_eq_left c2]
    split
    · exact ask 2 (.inl free) (by simp)
    · exact next 4 free (by simp)
  by_cases c3 : s 4 = 3
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
    split
    · exact h.give
    · exact h.explained c3
  by_cases c4 : s 4 = 4
  · have free := h.free (by simp [c4]) (by simp [c4])
    have d := hd (by rw [hw, c4]; simp [wanted])
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]
    split
    · exact ask 4 (.inl free) (by simp)
    · next ok =>
      split
      · exact h.give
      · next long =>
        split
        · exact next 5 free (by simp)
        · refine h.sized free fun _ hs => ⟨?_, _, ha, by simpa using ok, .inl ⟨by simp [atWork, taskAt, c4], ?_, ?_, ?_⟩⟩
          · rcases hs with h | h | h | h <;> simp [h]
          · exact Nat.le_of_not_lt fun x => long (UInt64.lt_iff_toNat_lt.mpr x)
          · have t := (turned f 0).1
            have b := back_lt (packed f 0 % 4294967296).toNat
            rw [← turn_nat] at b
            rw [d.1, UInt64.toNat_add, t, Nat.mod_eq_of_lt (by rw [← t]; simp only [UInt64.reduceToNat]; omega)]; rfl
          · rw [d.1]; exact (turned f 0).2
  by_cases c5 : s 4 = 5
  · have free := h.free (by simp [c5]) (by simp [c5])
    have d := hd (by rw [hw, c5]; simp [wanted])
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_left c5]
    split
    · exact ask 5 (.inl free) (by simp)
    · next ok =>
      split
      · exact h.give
      · next long =>
        refine h.sized free fun hl hs => ⟨?_, _, ha, by simpa using ok, .inr ⟨⟨32, by simp [atWork, taskAt, c5]⟩, ?_, ?_, ?_⟩⟩
        · rcases hs with h | h | h | h <;> simp [h]
        · exact Nat.le_of_not_lt fun x => long (UInt64.lt_iff_toNat_lt.mpr x)
        · have t := turned f 0
          have b1 := back_lt (packed f 0 % 4294967296).toNat
          have b2 := back_lt (packed f 0 / 4294967296).toNat
          rw [← turn_nat] at b1 b2
          have e : (4294967296 * turn (s 18 % 4294967296) + turn (s 18 / 4294967296)).toNat = big ((List.range' 0 8).map f) := by
            rw [d.1, UInt64.toNat_add, UInt64.toNat_mul, Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega), Nat.mod_eq_of_lt (by simp only [UInt64.reduceToNat]; omega),
              t.1, t.2, show List.range' 0 8 = List.range' 0 4 ++ List.range' 4 4 from rfl, List.map_append, big_append _ _ (by simp)]
            rfl
          have lt := UInt64.lt_iff_toNat_lt.mp hl
          rw [UInt64.toNat_add, e, Nat.mod_eq_of_lt (by rw [← e]; simp only [UInt64.reduceToNat] at *; omega)]; rfl
        · rw [d.2]; exact (turned f 1).1
  have c6 : s 4 = 6 := by
    rcases (k.command h.one).1 with x | x | x | x | x | x | x
    · exact absurd x c0
    · exact absurd x c1
    · exact absurd x c2
    · exact absurd x c3
    · exact absurd x c4
    · exact absurd x c5
    · exact x
  have busy := (k.command h.one).2.1 c6
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
  split
  · exact ask 6 (.inr rfl) fun _ => busy
  · next ok =>
    split
    · next wh =>
      refine h.answer busy (.inl rfl) (fun _ => ?_) (by intro j h1 h2; simp [put, ats, h1]) (.inl rfl)
      have : ∃ e, q.errand = some e ∧ taskAt s = e.task := by
        rw [k.errand]
        rcases (k.job busy).2.2.2.2 with j | j | j <;> simp [errandAt, taskAt, j, c6, Errand.task]
      obtain ⟨e, e1, e2⟩ := this
      exact ⟨e, _, e1, ha, e2, by simpa using ok, wh⟩
    · exact h.answer busy (.inr rfl) (by simp) (by intro j h1 h2; simp [put, ats, h1]) (.inl rfl)

end OdoDrive.Usb.Disk
