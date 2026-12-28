-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Disk.Theorems.Begins

/-!
# The driver of a disk keeps its promises
-/

namespace OdoDrive.Usb.Disk

open Storage

variable {limit : UInt64} {s t : Words} {p q : Past} {what : Told}

/-! ## Each call -/

/-- What a disk that is gone still has to say. -/
theorem bury_goes (k : Link limit s q) (cl : Clear s) (n : s 3 = 2 ∨ s 3 = 3) : Goes limit q what (bury s) := by
  have n1 : s 3 ≠ 1 := by rcases n with n | n <;> simp [n]
  have n4 : s 3 ≠ 4 := by rcases n with n | n <;> simp [n]
  have n0 : s 3 ≠ 0 := by rcases n with n | n <;> simp [n]
  unfold bury
  simp only [gets]
  by_cases h5 : s 5 = 0
  · have o : q.opened = none := by simp [k.opened, h5]
    rw [ite_eq_right (fun x => x h5)]
    by_cases h15 : s 15 = 0
    · have e : q.errand = none := by simp [k.errand, errandAt, h15]
      rw [ite_eq_right (fun x => x h15)]
      split
      · exact .silent k cl
      · next h3 =>
        have h3 : s 3 = 3 := Decidable.of_not_not h3
        by_cases h14 : s 14 = 0
        · rw [ite_eq_right (fun x => x h14)]
          refine .silent ⟨k.bound, k.now, .inl rfl, ?_, ?_, fun x => absurd x (show (0 : UInt64) ≠ 1 by decide), ?_, k.errand, k.few, k.size, k.sizes, fun j => absurd h15 j,
            fun x => absurd x (show (0 : UInt64) ≠ 1 by decide), fun _ => ⟨h5, h15, h14⟩, fun x => absurd x (show (0 : UInt64) ≠ 4 by decide),
            fun x => absurd x (show (0 : UInt64) ≠ 1 by decide), fun x => absurd x (show (0 : UInt64) ≠ 1 by decide)⟩ cl
          · rw [k.good, h3]; simp [put, ats]
          · rw [k.disk, h3]; simp [put, ats]
          · rw [o]; simp [put, ats, h5]
        · rw [ite_eq_left h14]
          refine .tells (x := .unready) rfl ⟨show s 27 ≠ 2 by rw [cl.2.1]; decide, cl.2.2.1, cl.2.2.2⟩ ?_ ⟨by simp [k.size, h14], e, o⟩
          exact ⟨k.bound, k.now, k.stage, k.good, k.disk, k.slot, k.opened, k.errand, k.few, rfl, fun x => absurd rfl x, fun j => absurd h15 j, k.command,
            fun x => absurd x n0, k.left, k.idle, fun x => absurd x n1⟩
    · rw [ite_eq_left h15]
      refine .tells (x := .failed) rfl ⟨show s 27 ≠ 2 by rw [cl.2.1]; decide, cl.2.2.1, cl.2.2.2⟩ ?_ ⟨?_, o⟩
      · exact ⟨k.bound, k.now, k.stage, k.good, k.disk, k.slot, o.trans (by simp [answer, put, ats, h5]), rfl, fun j => absurd j (show ¬ ((0 : UInt64) = 1 ∨ (0 : UInt64) = 2) by decide), k.size, k.sizes,
          fun j => absurd rfl j, fun x => absurd x n1, fun x => absurd x n0, k.left, k.idle, fun x => absurd x n1⟩
      · rw [k.errand]; unfold errandAt; rw [ite_eq_right h15]; split
        · simp
        · split <;> simp
  · rw [ite_eq_left h5]; exact .silent k cl

/-- It is later. -/
theorem Link.later (k : Link limit s p) {now : UInt64} (h : s 0 ≤ now) : Link limit (put s At.now now) { p with now := max p.now now.toNat, answered := none } := by
  have h := UInt64.le_iff_toNat_le.mp h
  refine ⟨k.bound, ?_, k.stage, k.good, k.disk, k.slot, k.opened, k.errand, k.few, k.size, k.sizes, k.job, k.command, k.empty, k.left, k.idle, fun a b => ?_⟩
  · show max p.now now.toNat = now.toNat; rw [k.now]; omega
  · have w := k.work a b
    exact ⟨w.command, w.due, Nat.le_trans w.since (Nat.le_max_left _ _), w.want, w.moved, w.part, w.held⟩

/-- What is held is let go when the disk is given up. -/
def dropped (s : Words) : Words := if get s At.held ≠ 0 then put (put s At.held 0) At.part 0 else s

theorem dropped_link (k : Link limit s q) (cl : Clear s) (n : s 3 = 2 ∨ s 3 = 3) : Link limit (dropped s) q ∧ Clear (dropped s) ∧ dropped s 3 = s 3 := by
  unfold dropped
  split
  · next h =>
    have n1 : s 3 ≠ 1 := by rcases n with n | n <;> simp [n]
    have := k.closed n1 (t := put (put s At.held 0) At.part 0) (by intro j _ h1 h2; simp [put, ats, h1, h2]) rfl
    have o : q.opened = none := by rw [k.opened, ite_eq_left (.inr h)]
    rw [← o] at this
    exact ⟨this, cl, rfl⟩
  · exact ⟨k, cl, rfl⟩

theorem time_goes (k : Link limit s p) (cl : Clear s) (now : UInt64) : Goes limit (p.hear (.time now)) what (time s now) := by
  have e : ∃ n : UInt64, s 0 ≤ n ∧ n = (if now < get s At.now then get s At.now else now) ∧ max p.now now.toNat = max p.now n.toNat := by
    refine ⟨_, ?_, rfl, ?_⟩
    · split
      · exact UInt64.le_refl _
      · next h => exact UInt64.not_lt.mp h
    · split
      · next h => have h := UInt64.lt_iff_toNat_lt.mp h; rw [k.now]; show max (s 0).toNat _ = max (s 0).toNat (s 0).toNat; have : now.toNat < (s 0).toNat := h; omega
      · rfl
  obtain ⟨n, h, en, em⟩ := e
  have l := k.later h
  rw [← em] at l
  unfold Disk.time
  rw [← en]
  dsimp only
  show Goes limit { p with now := max p.now now.toNat, answered := none } what _
  generalize ({ p with now := max p.now now.toNat, answered := none } : Past) = q at l
  have c1 : Clear (put s At.now n) := cl
  generalize put s At.now n = u at l c1 ⊢
  by_cases h23 : u 3 = 2 ∨ u 3 = 3
  · rw [ite_eq_left (show get u At.stage = 2 ∨ get u At.stage = 3 from h23)]
    obtain ⟨a, b, c⟩ := dropped_link l c1 h23
    exact bury_goes a b (by show dropped u 3 = 2 ∨ dropped u 3 = 3; rw [c]; exact h23)
  rw [ite_eq_right (show ¬ (get u At.stage = 2 ∨ get u At.stage = 3) from h23)]
  by_cases h1 : u 3 = 1
  · rw [ite_eq_right (show ¬ get u At.stage ≠ 1 from fun x => x h1)]
    by_cases h5 : u 5 = 0
    · have r : Rest limit u q := ⟨l, c1, h1, h5⟩
      rw [ite_eq_right (show ¬ get u At.part ≠ 0 from fun x => x h5)]
      split
      · exact .silent l c1
      · next c0 =>
        split
        · next h2 =>
          have h2 : u 4 = 2 ∧ u 14 ≠ 0 := h2
          have f := r.free (by simp [h2.1]) (by simp [h2.1])
          refine .tells (x := .unready) rfl ⟨show u 27 ≠ 2 by rw [c1.2.1]; decide, c1.2.2.1, c1.2.2.2⟩ ?_ ⟨by simp [l.size, h2.2], by simp [l.errand, errandAt, f], r.opened⟩
          exact ⟨l.bound, l.now, l.stage, l.good, l.disk, l.slot, l.opened, l.errand, l.few, rfl, fun x => absurd rfl x, fun j => absurd f j, l.command,
            fun x => absurd (h1.symm.trans x) (by decide), l.left, l.idle, fun _ x => absurd h5 x⟩
        · split
          · exact r.begins c0
          · exact .silent l c1
    · rw [ite_eq_left (show get u At.part ≠ 0 from h5)]
      split
      · exact .gives l h1 c1 (fun _ _ _ _ _ _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩ l.opened
      · split
        · next h => exact hand_goes l c1 h1 h5 h
        · exact .silent l c1
  · rw [ite_eq_left (show get u At.stage ≠ 1 from h1)]
    exact .silent l c1

theorem plug_goes (k : Link limit s p) (cl : Clear s) (id slot : UInt64) : Goes limit (p.hear (.plug id slot)) (.plug id slot) (plug s id slot) := by
  have l : Link limit s (p.hear (.plug id slot)) := k.answered none
  generalize p.hear (.plug id slot) = q at l
  unfold plug
  split
  · next h =>
    have h0 : s 3 = 0 := h.1
    obtain ⟨e5, e15, e14⟩ := l.empty h0
    have o : q.opened = none := by simp [l.opened, e5]
    have e : q.errand = none := by simp [l.errand, errandAt, e15]
    have z : q.size = none := by simp [l.size, e14]
    have d : q.disk = none := by simp [l.disk, h0]
    have w : says (put (put (put (put (put (put s At.id id) At.slot (slot % 64)) At.stage 1) At.command 1) At.rest 0) At.taken 1) = ⟨none, none, true, false⟩ := by
      rw [says_eq]; unfold tidingOf; simp only [gets]
      simp [put, ats, cl.1, cl.2.1, cl.2.2.2]
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun _ => ⟨⟨_, _, rfl⟩, d, o, e, z⟩⟩
    · rw [w]
      show Link limit _ { now := q.now, disk := some id, slot := slot.toNat, good := true }
      refine ⟨l.bound, l.now, .inr (.inl rfl), ?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, fun x => absurd e14 x, fun j => absurd e15 j, fun _ => ⟨.inr (.inl rfl), ?_, fun _ => e5, ?_⟩,
        ?_, ?_, fun _ _ => rfl, fun _ x => absurd e5 x⟩
      all_goals simp [put, ats, e5, e14, e15, errandAt, UInt64.toNat_mod]
    · rw [w] at hx; cases hx
    · rw [w] at hx; cases hx
  · exact .silent l cl

theorem gone_goes (k : Link limit s p) (cl : Clear s) (id : UInt64) : Goes limit (p.hear (.gone id)) what (gone s id) := by
  have l := k.answered none
  have hd : (p.hear (.gone id)) = if p.disk = some id then { p with answered := none, disk := none, good := false } else { p with answered := none } := rfl
  rw [hd]
  unfold gone
  simp only [gets]
  by_cases h : s 3 ≠ 0 ∧ s 1 = id
  · rw [ite_eq_left h]
    have sm : Link limit (put s At.stage 3) { p with answered := none, disk := none, good := false } := by
      refine ⟨l.bound, l.now, ?_, ?_, ?_, ?_, l.opened, l.errand, l.few, l.size, l.sizes, fun j => ⟨(l.job j).1, ?_, ?_, ?_, (l.job j).2.2.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp [put, ats]
    by_cases x : p.disk = some id
    · rw [ite_eq_left x]; exact .silent sm cl
    · rw [ite_eq_right x]
      have h3 : s 3 = 3 := Decidable.byContradiction fun n => x (by rw [k.disk, ite_eq_right (by simp [h.1, n]), h.2])
      have : ({ p with answered := none } : Past) = { p with answered := none, disk := none, good := false } := by
        have a : p.disk = none := by simp [k.disk, h3]
        have b : p.good = false := by
          cases g : p.good
          · rfl
          · have := k.good.mp g; simp [h3] at this
        cases p; simp_all
      rw [this]; exact .silent sm cl
  · have n : ¬ p.disk = some id := by
      intro x
      rw [k.disk] at x
      split at x
      · cases x
      · next n => exact h ⟨fun y => n (.inl y), Option.some.inj x⟩
    rw [ite_eq_right h, ite_eq_right n]
    exact .silent l cl

theorem submit_goes (k : Link limit s p) (cl : Clear s) (e : Errand) {job first count : UInt64}
    (he : e = .read first count ∧ job = 1 ∨ e = .write first count ∧ job = 2 ∨ e = .flush ∧ job = 3) :
    Goes limit (p.hear (.wants e)) (.wants e) (submit s job first count) := by
  have l : Link limit s (p.hear (.wants e)) := k.answered none
  generalize p.hear (.wants e) = q at l
  unfold submit
  simp only [gets]
  split
  · next h =>
    obtain ⟨⟨h1, h14, h4, h5, h15⟩, hj⟩ := h
    have j0 : job ≠ 0 := by rcases he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> decide
    have small : job = 1 ∨ job = 2 → 1 ≤ count.toNat ∧ count.toNat * (s 12).toNat ≤ 65536 ∧ first.toNat + count.toNat ≤ (s 13).toNat := by
      intro x
      have hj := hj.resolve_left (by rcases x with x | x <;> rw [x] <;> decide)
      have c1 := UInt64.le_iff_toNat_le.mp hj.2.1
      have c2 := UInt64.le_iff_toNat_le.mp hj.2.2.1
      have c3 := hj.2.2.2.1
      have c4 := UInt64.le_iff_toNat_le.mp hj.2.2.2.2
      rw [UInt64.toNat_sub_of_le _ _ c3] at c4
      have c3 := UInt64.le_iff_toNat_le.mp c3
      rw [UInt64.toNat_div] at c2
      refine ⟨c1, Nat.le_trans (Nat.mul_le_mul_right _ c2) (Nat.div_mul_le_self _ _), by omega⟩
    refine .tells (x := .taken) rfl ⟨show s 27 ≠ 2 by rw [cl.2.1]; decide, cl.2.2.1, cl.2.2.2⟩ ?_ ⟨by simp [l.errand, errandAt, h15], by simp [l.opened, h5], e, rfl, _, _, by simp [l.size, h14]; exact ⟨rfl, rfl⟩, ?_⟩
    · show Link limit _ { q with errand := some e }
      refine ⟨l.bound, l.now, l.stage, l.good, l.disk, l.slot, by simp [put, ats, l.opened, h5], ?_, fun j => ⟨(small j).1, (small j).2.1⟩, l.size, l.sizes, fun _ => ⟨h14, ?_, ?_, fun _ => .inl rfl, ?_⟩,
        fun _ => ⟨by simp [put, ats], fun _ => j0, fun _ => h5, fun _ _ => j0⟩, fun x => absurd (h1.symm.trans x) (by decide), fun x => absurd (h1.symm.trans x) (by decide), l.idle, fun _ x => absurd h5 x⟩
      · rcases he with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> subst a <;> subst b <;> rfl
      · show s 3 ≠ 0; simp [h1]
      · show s 3 ≠ 4; simp [h1]
      · show job = 1 ∨ job = 2 ∨ job = 3
        rcases he with ⟨_, b⟩ | ⟨_, b⟩ | ⟨_, b⟩ <;> simp [b]
    · rcases he with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · subst a; have := small (.inl b); exact ⟨this.1, this.2.2, this.2.1⟩
      · subst a; have := small (.inr b); exact ⟨this.1, this.2.2, this.2.1⟩
      · subst a; trivial
  · refine .tells (x := .refused) rfl ⟨show s 27 ≠ 2 by rw [cl.2.1]; decide, cl.2.2.1, cl.2.2.2⟩ ?_ trivial
    exact l.same (by intro j h; simp [put, ats, show j ≠ 24 by omega])

theorem news_goes (k : Link limit s p) (cl : Clear s) (out : Bool) (moved : Option UInt64) (bytes : Nat → UInt8) (w0 : s 48 = packed bytes 0) (w1 : s 49 = packed bytes 1) :
    Goes limit (p.hear (.ended out moved bytes)) what (news s (if moved = none then 5 else 6) (4 * s 2 + (if out then 1 else 2)) (moved.getD 0)) := by
  have hh : p.hear (.ended out moved bytes) = if p.opened ≠ some out then { p with answered := none } else if p.good = false then { p with answered := none, opened := none }
      else match moved with
        | none => { p with answered := none, opened := none, good := false }
        | some moved => ({ p with answered := none, opened := none } : Past).follows moved.toNat bytes := rfl
  rw [hh]
  unfold news
  simp only [gets]
  have lane : (if s 5 = 1 ∨ s 5 = 2 ∧ Out s (s 4) then (1 : UInt64) else 2) = if Outward s then 1 else 2 := rfl
  rw [lane]
  have key : (4 * s 2 + (if out then 1 else 2) ≠ 4 * s 2 + (if Outward s then (1 : UInt64) else 2)) ↔ out ≠ decide (Outward s) := by
    rw [ne_eq, ne_eq, UInt64.add_right_inj]
    cases out <;> by_cases o : Outward s <;> simp [o]
  have kinds : (if moved = none then (5 : UInt64) else 6) = 2 ∨ (if moved = none then (5 : UInt64) else 6) = 4 ∨ (if moved = none then (5 : UInt64) else 6) = 5 ∨
      (if moved = none then (5 : UInt64) else 6) = 6 := by split <;> simp
  by_cases same : s 5 = 0 ∨ s 20 ≠ 0 ∨ out ≠ decide (Outward s)
  · have a : s 5 = 0 ∨ s 20 ≠ 0 ∨ 4 * s 2 + (if out then 1 else 2) ≠ 4 * s 2 + (if Outward s then (1 : UInt64) else 2) ∨ ¬ ((if moved = none then (5 : UInt64) else 6) = 2 ∨
      (if moved = none then (5 : UInt64) else 6) = 4 ∨ (if moved = none then (5 : UInt64) else 6) = 5 ∨ (if moved = none then (5 : UInt64) else 6) = 6) := by
      rw [key]; rcases same with x | x | x
      · exact .inl x
      · exact .inr (.inl x)
      · exact .inr (.inr (.inl x))
    have b : p.opened ≠ some out := by
      rw [k.opened]
      split
      · simp
      · next n =>
        intro h
        rcases same with x | x | x
        · exact n (.inl x)
        · exact n (.inr x)
        · exact x (Option.some.inj h).symm
    rw [ite_eq_left a, ite_eq_left b]
    exact .silent (k.answered none) cl
  · have h5 : s 5 ≠ 0 := fun x => same (.inl x)
    have h20 : s 20 = 0 := Decidable.of_not_not fun x => same (.inr (.inl x))
    have ho : out = decide (Outward s) := Decidable.of_not_not fun x => same (.inr (.inr x))
    have a : ¬ (s 5 = 0 ∨ s 20 ≠ 0 ∨ 4 * s 2 + (if out then 1 else 2) ≠ 4 * s 2 + (if Outward s then (1 : UInt64) else 2) ∨ ¬ ((if moved = none then (5 : UInt64) else 6) = 2 ∨
      (if moved = none then (5 : UInt64) else 6) = 4 ∨ (if moved = none then (5 : UInt64) else 6) = 5 ∨ (if moved = none then (5 : UInt64) else 6) = 6)) := by
      rw [key]; intro h; rcases h with x | x | x | x
      · exact h5 x
      · exact x h20
      · exact x ho
      · exact x kinds
    have b : ¬ p.opened ≠ some out := by rw [k.opened, ite_eq_right (by simp [h5, h20]), ho]; simp
    rw [ite_eq_right a, ite_eq_right b]
    by_cases h1 : s 3 = 1
    · rw [ite_eq_right (show ¬ p.good = false by rw [k.good.mpr (.inl h1)]; decide)]
      cases moved with
      | some m => exact ended_goes k cl w0 w1 h1 h5
      | none =>
        have : ended s (decide ((if (none : Option UInt64) = none then (5 : UInt64) else 6) = 6)) ((none : Option UInt64).getD 0) = give (put (put s At.part 0) At.again 1) := by
          unfold ended
          dsimp only
          rw [show get (put (put s At.part 0) At.again 1) At.stage = 1 from h1]
          simp
        rw [this]
        exact .gives k h1 cl (by intro j h1 h2 _ _ _ _; simp [put, ats, h2, show j ≠ 26 by omega]) ⟨rfl, rfl, rfl, rfl⟩ (by simp [put, ats])
    · have g : p.good = false := by
        cases g : p.good
        · rfl
        · rcases k.good.mp g with x | x
          · exact absurd x h1
          · exact absurd (k.left x).1 h5
      rw [ite_eq_left g]
      have : ∀ ok m, ended s ok m = put (put s At.part 0) At.again 1 := by
        intro ok m; unfold ended; exact ite_eq_left h1
      rw [this]
      exact .silent ((k.answered none).closed h1 (by intro j h a b; simp [put, ats, a, show j ≠ 26 by omega]) rfl) cl

/-! ## All calls -/

/-- When the driver wants to be called changes nothing else. -/
theorem Goes.wakes (g : Goes limit q what t) (w : UInt64) : Goes limit q what (put t At.wake w) := by
  have e : says (put t At.wake w) = says t := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]; exact g.link.same (by intro j h; simp [put, ats, show j ≠ 29 by omega])
  · rw [e]; exact g.transfer
  · rw [e]; exact g.tiding
  · rw [e]; exact g.took

/-- The words in which nothing is said yet. -/
def quiet (s : Words) : Words := put (put (put (put (put (put s At.news 0) At.again 0) At.verdict 0) At.taken 0) At.some 0) At.wrapped 0

theorem quiet_clear (s : Words) : Clear (quiet s) := ⟨rfl, rfl, rfl, rfl⟩

theorem quiet_told (k : Link limit s p) (w : Told) : Link limit (quiet (told s w)) p := by
  refine k.same fun j h => ?_
  have q : quiet (told s w) j = told s w j := by
    unfold quiet; simp [put, ats, show j ≠ 24 by omega, show j ≠ 26 by omega, show j ≠ 27 by omega, show j ≠ 28 by omega, show j ≠ 30 by omega, show j ≠ 31 by omega]
  have c : ∀ (u : Words) k a b c, called u k a b c j = u j := by
    intro u k a b c; unfold called
    simp [put, show j ≠ 40 by omega, show j ≠ 41 by omega, show j ≠ 42 by omega, show j ≠ 43 by omega]
  rw [q]
  cases w with
  | ended out m f => show called _ _ _ _ _ j = _; rw [c]; unfold filled; rw [ite_eq_right (by omega)]
  | wants e => cases e <;> exact c ..
  | _ => exact c ..

/-- What a call does, after the outputs are cleared. -/
def acts (s : Words) (w : Told) : Words :=
  let u := quiet (told s w)
  match w with
  | .time now => time u now
  | .plug id slot => plug u id slot
  | .gone id => gone u id
  | .ended out m _ => news u (if m = none then 5 else 6) (4 * s 2 + (if out then 1 else 2)) (m.getD 0)
  | .wants (.read first count) => submit u 1 first count
  | .wants (.write first count) => submit u 2 first count
  | .wants .flush => submit u 3 0 0

theorem step_acts (s : Words) (w : Told) : step (told s w) = put (acts s w) At.wake (waits (acts s w)) := by
  cases w with
  | wants e => cases e <;> rfl
  | _ => rfl

theorem acts_goes (k : Link limit s p) (w : Told) : Goes limit (p.hear w) w (acts s w) := by
  have l := quiet_told k w
  have c := quiet_clear (told s w)
  cases w with
  | time now => exact time_goes l c now
  | plug id slot => exact plug_goes l c id slot
  | gone id => exact gone_goes l c id
  | ended out m f => exact news_goes l c out m f rfl rfl
  | wants e =>
    cases e with
    | read first count => exact submit_goes l c _ (.inl ⟨rfl, rfl⟩)
    | write first count => exact submit_goes l c _ (.inr (.inl ⟨rfl, rfl⟩))
    | flush => exact submit_goes l c (first := 0) (count := 0) _ (.inr (.inr ⟨rfl, rfl⟩))

theorem step_goes (k : Link limit s p) (w : Told) : Goes limit (p.hear w) w (step (told s w)) := by
  rw [step_acts]; exact (acts_goes k w).wakes _

/-- What the driver remembers always agrees with what came to pass, and it wants to be called when it has to be. -/
theorem happens {s : store.State} (h : store.Happens limit s p) : Link limit s p ∧ (s 3 = 1 → s 29 = waits s) := by
  induction h with
  | start =>
    refine ⟨⟨rfl, rfl, .inl rfl, ?_, rfl, ?_, rfl, rfl, ?_, rfl, ?_, ?_, ?_, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_⟩, ?_⟩
    all_goals simp [put, ats]
  | step w _ ih =>
    refine ⟨(step_goes ih.1 w).link, fun _ => ?_⟩
    show step (told _ w) 29 = waits (step (told _ w))
    rw [step_acts]; rfl

theorem Link.job_of_errand (k : Link limit s p) (e : p.errand ≠ none) : s 15 ≠ 0 := fun h => e (by simp [k.errand, errandAt, h])

/-- The time that the driver takes is the later one of two. -/
theorem later_time (now : UInt64) (s : Words) : (if now < s 0 then s 0 else now).toNat = max (s 0).toNat now.toNat := by
  split
  · next h => have := UInt64.lt_iff_toNat_lt.mp h; omega
  · next h => have : ¬ now.toNat < (s 0).toNat := fun x => h (UInt64.lt_iff_toNat_lt.mpr x); omega

/-- What the caller waits for ends as soon as no transfer is open. -/
theorem time_fails (now : UInt64) (h3 : s 3 = 2 ∨ s 3 = 3) (h15 : s 15 ≠ 0) (o : s 5 = 0 ∨ s 20 ≠ 0) : time s now 24 = 3 := by
  unfold Disk.time
  generalize (if now < get s At.now then get s At.now else now) = n
  rw [ite_eq_left (show get (put s At.now n) At.stage = 2 ∨ get (put s At.now n) At.stage = 3 from h3)]
  have e : ∀ u : Words, u 5 = 0 → u 15 ≠ 0 → bury u 24 = 3 := by
    intro u a b
    unfold bury
    rw [ite_eq_right (show ¬ get u At.part ≠ 0 from fun x => x a), ite_eq_left (show get u At.job ≠ 0 from b)]
    rfl
  split
  · exact e _ rfl h15
  · next h => exact e _ (o.resolve_right fun x => h x) h15

/-- A disk that takes too long is given up. -/
theorem time_gives (now : UInt64) (h3 : s 3 = 1) (h5 : s 5 ≠ 0) (o : (s 7).toNat ≤ max (s 0).toNat now.toNat) : time s now 27 = 2 := by
  rw [← later_time] at o
  unfold Disk.time
  rw [show get s At.now = s 0 from rfl]
  generalize (if now < s 0 then s 0 else now) = n at o ⊢
  rw [ite_eq_right (show ¬ (get (put s At.now n) At.stage = 2 ∨ get (put s At.now n) At.stage = 3) by
      rw [show get (put s At.now n) At.stage = 1 from h3]; decide),
    ite_eq_right (show ¬ get (put s At.now n) At.stage ≠ 1 from fun x => x h3), ite_eq_left (show get (put s At.now n) At.part ≠ 0 from h5),
    ite_eq_left (show get (put s At.now n) At.due ≤ n from UInt64.le_iff_toNat_le.mpr o)]
  rfl

/-- The driver of a disk keeps all of its promises. -/
theorem store_keeps : store.Promise where
  one_transfer _ _ _ w t h e := ((step_goes (happens h).1 w).transfer t e).one
  commands_allowed _ _ _ w t b h e hb := ((step_goes (happens h).1 w).transfer t e).command b hb
  data_follows _ _ _ w t h e hb := ((step_goes (happens h).1 w).transfer t e).data hb
  taken_inside _ _ _ w h e := (step_goes (happens h).1 w).tiding _ e
  done_true _ _ _ w h e := ((step_goes (happens h).1 w).tiding _ e).1
  ends_once _ _ _ w h e := by
    have g := (step_goes (happens h).1 w).tiding
    rcases e with e | e
    · have r := g _ e
      obtain ⟨⟨x, _, a, _⟩, b⟩ := r
      exact ⟨by rw [a]; simp, b⟩
    · exact g _ e
  size_said _ _ _ w _ _ h e := (step_goes (happens h).1 w).tiding _ e
  unready_quiet _ _ _ w h e := (step_goes (happens h).1 w).tiding _ e
  given_back limit s p now h g o e := by
    have k := (happens h).1
    have g : p.good = false := g
    have o : p.opened = none := o
    have e : p.errand ≠ none := e
    have h15 := k.job_of_errand e
    have j := k.job h15
    have n1 : s 3 ≠ 1 := fun x => by rw [k.good.mpr (.inl x)] at g; cases g
    have h3 : s 3 = 2 ∨ s 3 = 3 := by
      rcases k.stage with x | x | x | x | x
      · exact absurd x j.2.1
      · exact absurd x n1
      · exact .inl x
      · exact .inr x
      · exact absurd x j.2.2.1
    rw [k.opened] at o
    show tidingOf (step (told s (.time now))) = some .failed
    have x : step (told s (.time now)) 24 = 3 := by
      rw [step_acts]
      refine time_fails (s := quiet (told s (.time now))) now h3 h15 ?_
      show s 5 = 0 ∨ s 20 ≠ 0
      exact Decidable.byContradiction fun n => by rw [ite_eq_right n] at o; cases o
    unfold tidingOf; simp only [gets]
    rw [x]; simp
  took_empty _ _ _ w h e := by
    obtain ⟨⟨_, _, rfl⟩, g⟩ := (step_goes (happens h).1 w).took e
    exact g
  wakes_in_time limit s p h g c := by
    obtain ⟨k, wk⟩ := happens h
    have n4 : s 3 ≠ 4 := fun x => c (k.left x).2
    have h1 : s 3 = 1 := (k.good.mp g).resolve_right n4
    have h5 : s 5 ≠ 0 := fun x => c (k.idle h1 x)
    have w := k.work h1 h5
    show (s 29).toNat ≤ _
    rw [wk h1]
    unfold waits
    simp only [gets]
    rw [ite_eq_right (fun x => x h1)]
    split
    · rw [k.now]; exact Nat.le_max_left _ _
    · have x : (s 7).toNat ≤ max p.now (p.since + limit.toNat) := by
        rw [w.due]
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_max_right _ _)
      exact x
  gives_up limit s p now h g o t := by
    have k := (happens h).1
    have g : p.good = true := g
    have t : p.since + limit.toNat ≤ max p.now now.toNat := t
    have h5 : s 5 ≠ 0 := fun x => o (by rw [k.opened, ite_eq_left (.inl x)])
    have h1 : s 3 = 1 := (k.good.mp g).resolve_right fun x => h5 (k.left x).1
    have w := k.work h1 h5
    have x : step (told s (.time now)) 27 = 2 := by
      rw [step_acts]
      refine time_gives (s := quiet (told s (.time now))) now h1 h5 ?_
      show (s 7).toNat ≤ max (s 0).toNat now.toNat
      rw [w.due, ← k.now]
      exact Nat.le_trans (Nat.min_le_left _ _) t
    show decide (step (told s (.time now)) 27 = 2) = true
    rw [x]; rfl

end OdoDrive.Usb.Disk
