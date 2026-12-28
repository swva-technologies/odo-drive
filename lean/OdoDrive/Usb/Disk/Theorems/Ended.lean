-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Disk.Theorems.Goes

/-!
# The end of a transfer
-/

namespace OdoDrive.Usb.Disk

open Storage

variable {limit : UInt64} {s t : Words} {p q : Past} {what : Told}

/-- No transfer is open any more, and the disk does not work. -/
theorem Link.closed (k : Link limit s p) (n : s 3 ≠ 1) (same : ∀ j, j < 24 ∨ 64 ≤ j → j ≠ 5 → j ≠ 20 → t j = s j) (t5 : t 5 = 0) :
    Link limit t { p with opened := none } := by
  have g := fun j h => same j (.inl h)
  have g0 := g 0 (by decide) (by decide) (by decide)
  have g1 := g 1 (by decide) (by decide) (by decide)
  have g3 := g 3 (by decide) (by decide) (by decide)
  have g12 := g 12 (by decide) (by decide) (by decide)
  have g13 := g 13 (by decide) (by decide) (by decide)
  have g14 := g 14 (by decide) (by decide) (by decide)
  have g15 := g 15 (by decide) (by decide) (by decide)
  have g16 := g 16 (by decide) (by decide) (by decide)
  have g17 := g 17 (by decide) (by decide) (by decide)
  have g22 := g 22 (by decide) (by decide) (by decide)
  have n' : t 3 ≠ 1 := by rwa [g3]
  exact ⟨g22.trans k.bound, by rw [g0]; exact k.now, by rw [g3]; exact k.stage, by rw [g3]; exact k.good, by rw [g3, g1]; exact k.disk, fun x => absurd x n',
    by simp [t5], by unfold errandAt; rw [g15, g16, g17]; exact k.errand, by rw [g15, g17, g12]; exact k.few, by rw [g14, g12, g13]; exact k.size,
    by rw [g14, g12]; exact k.sizes, fun j => ⟨by rw [g14]; exact (k.job (g15 ▸ j)).1, by rw [g3]; exact (k.job (g15 ▸ j)).2.1, by rw [g3]; exact (k.job (g15 ▸ j)).2.2.1,
      fun x => absurd x n', by rw [g15]; exact (k.job (g15 ▸ j)).2.2.2.2⟩,
    fun x => absurd x n', by rw [g3, g15, g14]; exact fun x => ⟨t5, (k.empty x).2⟩, by rw [g3]; exact fun x => ⟨t5, (k.left x).2⟩, fun x => absurd x n', fun x => absurd x n'⟩

/-- The work goes on with the next transfer. -/
theorem Link.goesOn (k : Link limit s p) (one : s 3 = 1) (same : ∀ j, j < 24 → j ≠ 5 → j ≠ 20 → j ≠ 11 → j ≠ 18 → j ≠ 19 → t j = s j) (t5 : t 5 ≠ 0)
    (s5 : s 5 ≠ 0) (t20 : t 20 = 1) (hq : q.now = p.now ∧ q.disk = p.disk ∧ q.errand = p.errand ∧ q.size = p.size ∧ q.good = p.good ∧ q.slot = p.slot ∧ q.opened = none)
    (w : Working limit t q) : Link limit t q := by
  have g0 := same 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g1 := same 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2 := same 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g3 := same 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g4 := same 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g9 := same 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g12 := same 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g13 := same 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g14 := same 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g15 := same 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g16 := same 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g17 := same 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g22 := same 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hq
  have p3 := g3.trans one
  refine ⟨g22.trans k.bound, by rw [g0, q1]; exact k.now, by rw [g3]; exact k.stage, by rw [g3, q5]; exact k.good, by rw [g3, g1, q2]; exact k.disk, by rw [g3, g2, q6]; exact k.slot,
    by simp [t20, q7], by unfold errandAt; rw [g15, g16, g17, q3]; exact k.errand, by rw [g15, g17, g12]; exact k.few, by rw [g14, g12, g13, q4]; exact k.size,
    by rw [g14, g12]; exact k.sizes, by rw [g15, g14, g3, g4, g9]; exact k.job, ?_, by simp [p3], by simp [p3], fun _ x => absurd x t5, fun _ _ => w⟩
  rw [g3, g4, g15, g9]
  intro x
  have c := k.command x
  exact ⟨c.1, c.2.1, fun y => absurd (c.2.2.1 y) s5, c.2.2.2⟩

/-- A command was answered, and no transfer is open. -/
theorem Link.rests (k : Link limit s p) (one : s 3 = 1) (same : ∀ j, j < 24 → j ≠ 5 → t j = s j) (t5 : t 5 = 0) (c : Clear t) (a : Option Answered) :
    Rest limit t { p with answered := a, opened := none, command := none } := by
  have g0 := same 0 (by decide) (by decide)
  have g1 := same 1 (by decide) (by decide)
  have g2 := same 2 (by decide) (by decide)
  have g3 := same 3 (by decide) (by decide)
  have g4 := same 4 (by decide) (by decide)
  have g9 := same 9 (by decide) (by decide)
  have g12 := same 12 (by decide) (by decide)
  have g13 := same 13 (by decide) (by decide)
  have g14 := same 14 (by decide) (by decide)
  have g15 := same 15 (by decide) (by decide)
  have g16 := same 16 (by decide) (by decide)
  have g17 := same 17 (by decide) (by decide)
  have g22 := same 22 (by decide) (by decide)
  have p3 := g3.trans one
  refine ⟨⟨g22.trans k.bound, by rw [g0]; exact k.now, by rw [g3]; exact k.stage, by rw [g3]; exact k.good, by rw [g3, g1]; exact k.disk, by rw [g3, g2]; exact k.slot,
    by simp [t5], by unfold errandAt; rw [g15, g16, g17]; exact k.errand, by rw [g15, g17, g12]; exact k.few, by rw [g14, g12, g13]; exact k.size,
    by rw [g14, g12]; exact k.sizes, by rw [g15, g14, g3, g4, g9]; exact k.job, ?_, by simp [p3], by simp [p3], fun _ _ => rfl, fun _ x => absurd t5 x⟩, c, p3, t5⟩
  rw [g3, g4, g15, g9]
  intro x
  have c := k.command x
  exact ⟨c.1, c.2.1, fun _ => t5, c.2.2.2⟩

theorem order_low {lane length : UInt64} {j : Nat} (h : j < 24) (n : j ≠ 20) : order s lane length j = s j := by
  unfold order
  simp [put, ats, n, show j ≠ 64 by omega, show j ≠ 65 by omega, show j ≠ 66 by omega, show j ≠ 68 by omega, show j ≠ 69 by omega]

/-- A transfer that is over takes the driver on. -/
theorem ended_goes {m : UInt64} {bytes : Nat → UInt8} (k : Link limit s p) (c : Clear s) (w0 : s 48 = packed bytes 0) (w1 : s 49 = packed bytes 1)
    (one : s 3 = 1) (h5 : s 5 ≠ 0) : Goes limit ({ p with answered := none, opened := none }.follows m.toNat bytes) what (ended s true m) := by
  have w := k.work one h5
  have gv : ∀ q : Past, (q.now = p.now ∧ q.disk = p.disk ∧ q.errand = p.errand ∧ q.size = p.size) → q.opened = none →
      Goes limit q what (Disk.give (put (put s At.part 0) At.again 1)) := fun q h o =>
    .gives k one c (by intro j h1 h2 _ _ _ _; simp [put, ats, h2, show j ≠ 26 by omega]) h (o.trans (by simp [put, ats]))
  have sends : (atWork s).sends = !decide (Out s (s 4)) := rfl
  unfold Disk.ended Past.follows
  simp only [w.command]
  rw [show get (put (put s At.part 0) At.again 1) At.stage = 1 from one]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true, gets]
  rcases w.part with ⟨x, o⟩ | ⟨x, w', o⟩ | ⟨x, y⟩
  · -- The command was taken.
    rw [ite_eq_left x, ite_eq_left o]
    by_cases h31 : m = 31
    · subst h31
      rw [ite_eq_right (show ¬ ¬ (31 : UInt64) = 31 by decide), ite_eq_left (show (31 : UInt64).toNat = 31 from rfl)]
      split
      · next z =>
        have z : s 10 = 0 := z
        refine .silent (k.goesOn one (by intro j h1 h2 h3 _ _ _; rw [put, ite_eq_right (show j ≠ At.part.toNat from h2), order_low h1 h3]; simp [put, ats, h2, show j ≠ 26 by omega])
          (show (3 : UInt64) ≠ 0 by decide) h5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_) c
        exact ⟨rfl, w.due, w.since, w.want, w.moved, .inr (.inr ⟨rfl, .inl ⟨z, rfl⟩⟩), fun _ => ⟨show (3 : UInt64) ≠ 1 by decide, rfl, rfl, rfl⟩⟩
      · next z =>
        have z : s 10 ≠ 0 := z
        refine .silent (k.goesOn one (by intro j h1 h2 h3 _ _ _; rw [put, ite_eq_right (show j ≠ At.part.toNat from h2), order_low h1 h3]; simp [put, ats, h2, show j ≠ 26 by omega])
          (show (2 : UInt64) ≠ 0 by decide) h5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_) c
        refine ⟨rfl, w.due, w.since, w.want, w.moved, .inr (.inl ⟨rfl, z, rfl⟩), fun _ => ⟨show (2 : UInt64) ≠ 1 by decide, rfl, ?_, rfl⟩⟩
        show (if Out s (s 4) then (1 : UInt64) else 2) = if (2 : UInt64) = 1 ∨ (2 : UInt64) = 2 ∧ s 4 = 6 ∧ s 15 = 2 then 1 else 2
        simp [Out, gets]
    · rw [ite_eq_left h31, ite_eq_right (show ¬ m.toNat = 31 from fun h => h31 (UInt64.toNat_inj.mp h))]
      exact gv _ ⟨rfl, rfl, rfl, rfl⟩ rfl
  · -- Its data moved.
    have z : (atWork s).length ≠ 0 := fun h => w' (UInt64.toNat_inj.mp h)
    rw [ite_eq_right (show ¬ s 5 = 1 by rw [x]; decide), ite_eq_left x, ite_eq_right (show ¬ p.over = 0 by rw [o]; decide),
      ite_eq_left (show p.over = 1 ∧ (atWork s).length ≠ 0 from ⟨o, z⟩)]
    refine .silent (k.goesOn one (by intro j h1 h2 h3 h4 h5 h6; rw [put, ite_eq_right (show j ≠ At.part.toNat from h2), order_low h1 h3]; simp [put, ats, h2, h4, h5, h6, show j ≠ 26 by omega])
      (show (3 : UInt64) ≠ 0 by decide) h5 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_) c
    exact ⟨rfl, w.due, w.since, w.want, rfl, .inr (.inr ⟨rfl, .inr ⟨w', rfl, w0, w1⟩⟩), fun _ => ⟨show (3 : UInt64) ≠ 1 by decide, rfl, rfl, rfl⟩⟩
  · -- The disk answered.
    have n0 : p.over ≠ 0 := by rcases y with y | y <;> simp [y]
    have n1 : ¬ (p.over = 1 ∧ (atWork s).length ≠ 0) := by
      rintro ⟨a, b⟩
      rcases y with y | y
      · exact b (show (s 10).toNat = 0 by rw [y.1]; rfl)
      · simp [y] at a
    rw [ite_eq_right (show ¬ s 5 = 1 by rw [x]; decide), ite_eq_right (show ¬ s 5 = 2 by rw [x]; decide), ite_eq_right n0, ite_eq_right n1]
    unfold Disk.replied
    rw [show put (put s At.part 0) At.again 1 48 = packed bytes 0 from w0, show put (put s At.part 0) At.again 1 49 = packed bytes 1 from w1]
    rw [show get (put (put s At.part 0) At.again 1) At.tag = s 8 from rfl]
    dsimp only
    by_cases a1 : m = 13
    · subst a1
      rw [ite_eq_left (show (13 : UInt64).toNat = 13 from rfl), reply_read]
      by_cases a2 : packed bytes 0 % 4294967296 = 0x53425355
      · rw [ite_eq_left a2]
        dsimp only
        by_cases a3 : packed bytes 0 / 4294967296 = s 8
        · by_cases a4 : 2 ≤ packed bytes 1 / 4294967296 % 256
          · rw [ite_eq_left (show (13 : UInt64) ≠ 13 ∨ packed bytes 0 % 4294967296 ≠ 0x53425355 ∨ packed bytes 0 / 4294967296 ≠ s 8 ∨ 2 ≤ packed bytes 1 / 4294967296 % 256 from .inr (.inr (.inr a4))),
              ite_eq_right (show ¬ ((packed bytes 0 / 4294967296).toNat = (atWork s).tag ∧ (packed bytes 1 / 4294967296 % 256).toNat < 2) from fun h => by
              have := UInt64.le_iff_toNat_le.mp a4
              have := h.2
              simp only [UInt64.reduceToNat] at *
              omega)]
            exact gv _ ⟨rfl, rfl, rfl, rfl⟩ rfl
          · have l : (packed bytes 1 / 4294967296 % 256).toNat < 2 := Nat.lt_of_not_le fun h => a4 (UInt64.le_iff_toNat_le.mpr h)
            rw [ite_eq_right (show ¬ ((13 : UInt64) ≠ 13 ∨ packed bytes 0 % 4294967296 ≠ 0x53425355 ∨ packed bytes 0 / 4294967296 ≠ s 8 ∨ 2 ≤ packed bytes 1 / 4294967296 % 256) from fun h => h.elim (absurd rfl) fun h => h.elim (absurd a2) fun h => h.elim (absurd a3) a4),
              ite_eq_left (show (packed bytes 0 / 4294967296).toNat = (atWork s).tag ∧ (packed bytes 1 / 4294967296 % 256).toNat < 2 from ⟨congrArg UInt64.toNat a3, l⟩)]
            have rest := k.rests one (t := put (put s At.part 0) At.again 1) (by intro j h1 h2; simp [put, ats, h2, show j ≠ 26 by omega]) rfl c
              (some ⟨atWork s, (packed bytes 1 / 4294967296 % 256).toNat = 0, p.moved = (atWork s).length ∧ (packed bytes 1 % 4294967296).toNat = 0, p.moved, p.bytes⟩)
            refine rest.concluded (f := p.bytes) (fun h => h5 ((k.command one).2.2.1 h)) ?_ ?_ w.want
            · refine congrArg some ?_
              have e1 : decide ((packed bytes 1 / 4294967296 % 256).toNat = 0) = !decide (packed bytes 1 / 4294967296 % 256 = 1) := by
                generalize packed bytes 1 / 4294967296 % 256 = v at l
                have : v.toNat = 0 ∨ v.toNat = 1 := by omega
                rcases this with h | h
                · rw [show v = 0 from UInt64.toNat_inj.mp h]; rfl
                · rw [show v = 1 from UInt64.toNat_inj.mp h]; rfl
              have e2 : decide (p.moved = (atWork s).length ∧ (packed bytes 1 % 4294967296).toNat = 0) = decide (packed bytes 1 % 4294967296 = 0 ∧ s 11 = s 10) := by
                refine decide_eq_decide.mpr ?_
                rw [w.moved, show (atWork s).length = (s 10).toNat from rfl, UInt64.toNat_inj, show (0 : Nat) = (0 : UInt64).toNat from rfl, UInt64.toNat_inj]
                exact And.comm
              show Answered.mk _ _ _ _ _ = Answered.mk _ _ _ _ _
              rw [e1, e2, w.moved]
              rfl
            · intro h
              rcases y with y | y
              · exact absurd y.1 h
              · exact y.2.2
        · rw [ite_eq_left (show (13 : UInt64) ≠ 13 ∨ packed bytes 0 % 4294967296 ≠ 0x53425355 ∨ packed bytes 0 / 4294967296 ≠ s 8 ∨ 2 ≤ packed bytes 1 / 4294967296 % 256 from .inr (.inr (.inl a3))),
            ite_eq_right (show ¬ ((packed bytes 0 / 4294967296).toNat = (atWork s).tag ∧ (packed bytes 1 / 4294967296 % 256).toNat < 2) from fun h => a3 (UInt64.toNat_inj.mp h.1))]
          exact gv _ ⟨rfl, rfl, rfl, rfl⟩ rfl
      · rw [ite_eq_right a2, ite_eq_left (show (13 : UInt64) ≠ 13 ∨ packed bytes 0 % 4294967296 ≠ 0x53425355 ∨ packed bytes 0 / 4294967296 ≠ s 8 ∨ 2 ≤ packed bytes 1 / 4294967296 % 256 from .inr (.inl a2))]
        exact gv _ ⟨rfl, rfl, rfl, rfl⟩ rfl
    · rw [ite_eq_left (show m ≠ 13 ∨ packed bytes 0 % 4294967296 ≠ 0x53425355 ∨ packed bytes 0 / 4294967296 ≠ s 8 ∨ 2 ≤ packed bytes 1 / 4294967296 % 256 from .inl a1), ite_eq_right (show ¬ m.toNat = 13 from fun h => a1 (UInt64.toNat_inj.mp h))]
      exact gv _ ⟨rfl, rfl, rfl, rfl⟩ rfl

end OdoDrive.Usb.Disk
