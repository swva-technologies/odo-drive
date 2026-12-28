-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Devices.Theorems.Quiet

/-!
# The machine of hubs, keyboards and mice keeps every promise
-/

namespace OdoDrive.Usb.Devices

variable {perPort limit : Nat} {s t : Words} {B V : Nat → Prop}

theorem mem_places {i : UInt64} : i ∈ places ↔ i.toNat < 32 := by
  unfold places
  rw [List.mem_map]
  constructor
  · rintro ⟨k, h, rfl⟩; have := List.mem_range.mp h; rwa [small this]
  · intro h; exact ⟨i.toNat, List.mem_range.mpr h, small_eq⟩

theorem places_nodup : places.Nodup := by decide

theorem serving_iff {i : UInt64} (hi : i.toNat < 32) : serving s i = true ↔ Live s i.toNat := by
  unfold serving Live
  rw [Bool.and_eq_true, Bool.not_eq_true', not_dying, decide_eq_true_eq, of_id, Nat.mod_eq_of_lt hi]

theorem mem_serves {x : Device} : x ∈ (machine perPort limit).serves s ↔ ∃ i : UInt64, i.toNat < 32 ∧ Live s i.toNat ∧ deviceAt s i = x := by
  show x ∈ (places.filter (serving s)).map (deviceAt s) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨i, h, e⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    have h1 := mem_places.mp h1
    exact ⟨i, h1, (serving_iff h1).mp h2, e⟩
  · rintro ⟨i, h1, h2, e⟩
    exact ⟨i, List.mem_filter.mpr ⟨mem_places.mpr h1, (serving_iff h1).mpr h2⟩, e⟩

theorem at_id {i : UInt64} (hi : i.toNat < 32) : (deviceAt s i).id = (Id s i.toNat).toNat := by
  show (of s i Of.id).toNat = _; rw [of_id, Nat.mod_eq_of_lt hi]

theorem at_port (s : Words) (i : UInt64) : (deviceAt s i).port = i.toNat / (s 12).toNat := UInt64.toNat_div ..

/-- What is under a device in the table is behind it. -/
theorem behind (r : Rules perPort limit s) {top : Nat} : ∀ n (i : UInt64), (Ab s i.toNat).toNat = n → i.toNat < 32 → Live s i.toNat →
    Under s top i.toNat → Behind ((machine perPort limit).serves s) (Id s top).toNat (deviceAt s i).id := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hn hi l u
    by_cases e : i.toNat = top
    · rw [at_id hi, e]; exact .self
    rcases r.shape _ hi l.firm with ⟨_, h⟩ | ⟨p, hp, a1, a2, _, a4, a5⟩
    · exact absurd ((h top).mp u).symm e
    · have lp : Live s p := ⟨a2, fun ⟨b, o, g⟩ => l.2 ⟨b, (a5 b).mpr (.inl o), g⟩⟩
      have up : Under s top p := ((a5 top).mp u).resolve_right (Ne.symm e)
      have less : (Ab s p).toNat < (Ab s i.toNat).toNat := by
        have e : Ab s p &&& Ab s i.toNat = Ab s p := on_ext fun b => on_and.trans ⟨(·.1), fun o => ⟨o, (a5 b).mpr (.inl o)⟩⟩
        have le : (Ab s p).toNat ≤ (Ab s i.toNat).toNat := by rw [← e, UInt64.toNat_and]; exact Nat.and_le_right
        refine Nat.lt_of_le_of_ne le fun same => a4 ?_
        rw [UInt64.toNat_inj.mp same]; exact (a5 _).mpr (.inr rfl)
      have b := ih _ (hn ▸ less) p.toUInt64 (by rw [small hp]) (by rw [small hp]; exact hp) (by rw [small hp]; exact lp) (by rw [small hp]; exact up)
      refine .through (hub := (deviceAt s p.toUInt64).id) (mem_serves.mpr ⟨i, hi, l, rfl⟩) ?_ b
      show (if of s i Of.parent = 0 then none else some (of s (of s i Of.parent - 1) Of.id).toNat) = _
      rw [of_parent, Nat.mod_eq_of_lt hi, ite_eq_right (by intro h; rw [h] at a1; simp only [UInt64.reduceToNat] at a1; omega),
        of_id, less_one a1, Nat.mod_eq_of_lt hp, at_id (by rw [small hp]; exact hp), small hp]

/-- A device that a step leaves alone is served as before. -/
theorem Good.serves (r : Rules perPort limit s) (g : Good perPort limit B V s t) {i : UInt64} (hi : i.toNat < 32) (l : Live s i.toNat) (n : ¬ B i.toNat) :
    deviceAt s i ∈ (machine perPort limit).serves t := by
  obtain ⟨a, b, c⟩ := g.kept _ hi l n
  refine mem_serves.mpr ⟨i, hi, a, ?_⟩
  have mi := Nat.mod_eq_of_lt hi
  have e12 : t 12 = s 12 := UInt64.toNat_inj.mp (g.rules.known.2.1.trans r.known.2.1.symm)
  unfold deviceAt
  rw [of_id, of_id (s := s), of_parent, of_parent, mi, c, g.id _ hi l, show get t At.perPort = get s At.perPort from e12]
  refine congrArg (Device.mk _ · _) ?_
  split
  · rfl
  · next h =>
    rcases r.shape _ hi l.firm with ⟨z, _⟩ | ⟨p, hp, a1, a2, _, _, a5⟩
    · exact absurd z h
    · have lp : Live s p := ⟨a2, fun ⟨b, o, g⟩ => l.2 ⟨b, (a5 b).mpr (.inl o), g⟩⟩
      rw [of_id (s := t), of_id, less_one a1, Nat.mod_eq_of_lt hp, g.id p hp lp]

theorem filter_one {α : Type} {p : α → Bool} {a : α} : ∀ {l : List α}, l.Nodup → a ∈ l → (∀ b ∈ l, p b = true ↔ b = a) → l.filter p = [a]
  | b :: l, n, m, h => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp n
    by_cases e : b = a
    · subst e
      rw [List.filter_cons_of_pos ((h b (List.mem_cons_self ..)).mpr rfl), List.filter_eq_nil_iff.mpr]
      intro c hc x
      have := (h c (List.mem_cons_of_mem _ hc)).mp x
      subst this; exact n1 hc
    · rw [List.filter_cons_of_neg (fun x => e ((h b (List.mem_cons_self ..)).mp x))]
      exact filter_one n2 ((List.mem_cons.mp m).resolve_left (Ne.symm e)) fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- What the driver remembers of a device are the words of its place. -/
theorem view_eq (r : Rules perPort limit s) {i : UInt64} (hi : i.toNat < 32) (h0 : Id s i.toNat ≠ 0) :
    (machine perPort limit).view s (Id s i.toNat).toNat = (List.range 24).map fun f => (s (128 + 24 * i.toNat + f)).toNat := by
  show (places.filter fun k => decide ((of s k Of.id).toNat = (Id s i.toNat).toNat)).flatMap _ = _
  rw [filter_one places_nodup (mem_places.mpr hi) fun k hk => ?_]
  · rw [List.flatMap_singleton, place_toNat i (by decide), Nat.mod_eq_of_lt hi]; rfl
  · have hk := mem_places.mp hk
    rw [decide_eq_true_eq, of_id, Nat.mod_eq_of_lt hk]
    constructor
    · intro e
      have e := UInt64.toNat_inj.mp e
      exact UInt64.toNat_inj.mp (r.differ _ hk _ hi (by rw [e]; exact h0) e)
    · rintro rfl; rfl

theorem Good.views (r : Rules perPort limit s) (g : Good perPort limit B V s t) {i : UInt64} (hi : i.toNat < 32) (l : Live s i.toNat) (n : ¬ V i.toNat) :
    (machine perPort limit).view t (deviceAt s i).id = (machine perPort limit).view s (deviceAt s i).id := by
  have e := g.id _ hi l
  rw [at_id hi, view_eq r hi l.1, ← e, view_eq g.rules hi (by rw [e]; exact l.1)]
  refine List.map_congr_left fun f hf => ?_
  rw [g.view _ hi l n f (List.mem_range.mp hf)]

/-! ## One call -/

/-- The words before a call is carried out. -/
def begun (s : Words) (kind : UInt64) (call data : List Nat) : Words :=
  put (put (put (put (calling s kind call data) At.again 0) At.acts 0) At.some 0) At.disk 0

theorem begun_loose (s : Words) (kind : UInt64) (call data : List Nat) (j : Nat) (h : j ∉ [30, 32, 35, 42] ∧ ¬ (48 ≤ j ∧ j < 53) ∧ ¬ (896 ≤ j ∧ j < 960)) :
    begun s kind call data j = s j := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  refine (put_other h.1.2.2.2).trans ((put_other h.1.2.2.1).trans ((put_other h.1.2.1).trans ((put_other h.1.1).trans ?_)))
  unfold calling
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem begun_after (s : Words) (kind : UInt64) (call data : List Nat) (j : Nat) (h : ¬ Loose j) : begun s kind call data j = s j :=
  begun_loose s kind call data j (by unfold Loose at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega)

theorem begun_quiet (s : Words) (kind : UInt64) (call data : List Nat) : begun s kind call data 32 = 0 :=
  (put_other (by decide)).trans ((put_other (by decide)).trans (put_same _ At.acts _))

theorem step_port (s : Words) (call data : List Nat) : step (calling s 1 call data) =
    stay (port (begun s 1 call data) (calling s 1 call data 49) (calling s 1 call data 50)) := rfl

theorem step_time (s : Words) (call data : List Nat) : step (calling s 0 call data) =
    time (begun s 0 call data) (calling s 0 call data 49) := rfl

theorem step_news (s : Words) (call data : List Nat) : step (calling s 2 call data) =
    stay (news (begun s 2 call data) (calling s 2 call data 49) (calling s 2 call data 50) (calling s 2 call data 51) (calling s 2 call data 52)) := rfl

theorem step_controller (s : Words) (call data : List Nat) : step (calling s 3 call data) =
    stay (controller (begun s 3 call data) (calling s 3 call data 49) (calling s 3 call data 50)) := rfl

theorem begun_rules (r : Rules perPort limit s) (kind : UInt64) (call data : List Nat) : Rules perPort limit (begun s kind call data) :=
  ((Good.rfl (B := fun _ => False) (V := fun _ => False) r).loose (begun_after s kind call data)).rules

theorem begun_of (s : Words) (kind : UInt64) (call data : List Nat) (q : UInt64) {f : UInt64} (hf : f.toNat < 24) :
    of (begun s kind call data) q f = of s q f := by
  unfold of; rw [place_toNat q hf]
  exact begun_loose _ _ _ _ _ ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by omega, by omega⟩

theorem begun_speaker (s : Words) (kind : UInt64) (call data : List Nat) (a b : UInt64) :
    speaker (begun s kind call data) a b = speaker s a b := by
  have o := begun_loose s kind call data
  have h : ∀ q, holder (begun s kind call data) q = holder s q := fun q => by
    unfold holder
    refine o _ ⟨?_, ?_, ?_⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, UInt64.toNat_add, UInt64.toNat_mod, UInt64.reduceToNat] <;> omega
  unfold speaker
  rw [show get (begun s kind call data) At.asked = get s At.asked from o 40 (by decide)]
  simp only [h, target_eq, o 4 (by decide), o 5 (by decide), begun_of s kind call data _ (show Of.stage.toNat < 24 by decide),
    begun_of s kind call data _ (show Of.parent.toNat < 24 by decide)]

theorem told_quiet (h : t 32 = 0) : told t = [] := by unfold told; rw [show get t At.acts = 0 from h]; rfl

theorem told_id {a : Nat × Act} (h : a ∈ told t) : a.1 = (t 33).toNat := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl

/-- What a report or an error costs. -/
theorem hear_good (r : Rules perPort limit s) (what : List Nat) (top : UInt64)
    (e : speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50) = top) (hi : top.toNat < 32) :
    Good perPort limit (Under s top.toNat) (Under s top.toNat) s (step (calling s 2 what (what.drop 4))) ∧
      ∀ a ∈ told (step (calling s 2 what (what.drop 4))), a.1 = (Id s top.toNat).toNat := by
  rw [step_news]
  have r' := begun_rules r 2 what (what.drop 4)
  have e' := (begun_speaker s 2 what (what.drop 4) (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).trans e
  have g := news_good r' (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50) (calling s 2 what (what.drop 4) 51)
    (calling s 2 what (what.drop 4) 52) (by rw [e']; exact hi)
  have n := news_told (begun s 2 what (what.drop 4)) (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)
    (calling s 2 what (what.drop 4) 51) (calling s 2 what (what.drop 4) 52)
  rw [e'] at g n
  constructor
  · have g := g.stay.after (begun_after s 2 what (what.drop 4))
    have eq : ∀ k, k < 32 → Ab (begun s 2 what (what.drop 4)) k = Ab s k := fun k hk =>
      begun_loose _ _ _ _ _ ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by omega, by omega⟩
    refine ⟨g.rules, g.id, fun k hk l u => g.kept k hk l ?_, fun k hk l u => g.view k hk l ?_⟩ <;>
      · unfold Under; rw [eq k hk]; exact u
  · intro a ha
    rcases n with n | n
    · rw [told_quiet (n.stay.trans (begun_quiet ..))] at ha; cases ha
    · rw [told_id ha, show stay _ 33 = _ from (put_other (by decide)).trans n, begun_of _ _ _ _ _ (by decide), of_id, Nat.mod_eq_of_lt hi]

theorem port_step (r : Rules perPort limit s) {p : Nat} (hp : p < 32) (what : List Nat) :
    Good perPort limit (fun k => k / (s 12).toNat = p) (fun _ => False) s (step (calling s 1 (p :: what) [])) := by
  rw [step_port]
  have g := (port_good (begun_rules r 1 (p :: what) []) (calling s 1 (p :: what) [] 49) (calling s 1 (p :: what) [] 50)).stay.after (begun_after s 1 (p :: what) [])
  rw [begun_loose _ _ _ _ 12 (by decide), show (calling s 1 (p :: what) [] 49).toNat = p from (Nat.mod_eq_of_lt (Nat.lt_trans hp (by decide)) : p % 2 ^ 64 = p)] at g
  exact g

/-- The time of a call, as a word. -/
abbrev clock (now : Nat) : UInt64 := .ofNat (min now (2 ^ 64 - 1))

theorem step_time' (s : Words) (now : Nat) : step (calling s 0 [min now (2 ^ 64 - 1)] []) = time (begun s 0 [min now (2 ^ 64 - 1)] []) (clock now) := rfl

theorem begun_dying (s : Words) (kind : UInt64) (call data : List Nat) (q : UInt64) : dying (begun s kind call data) q = dying s q := by
  unfold dying
  rw [begun_of _ _ _ _ _ (by decide), show get (begun s kind call data) At.gone = get s At.gone from begun_loose _ _ _ _ 1 (by decide)]

theorem time_step (r : Rules perPort limit s) (now : Nat) :
    Good perPort limit (fun k => s 6 ≠ 0 ∧ dying s (s 6 - 1) = false ∧ Under s (s 6 - 1).toNat k) (fun _ => True) s
      (step (calling s 0 [min now (2 ^ 64 - 1)] [])) := by
  rw [step_time']
  have g := (time_good (begun_rules r 0 [min now (2 ^ 64 - 1)] []) (clock now)).after (begun_after s 0 [min now (2 ^ 64 - 1)] [])
  refine ⟨g.rules, g.id, fun k hk l u => g.kept k hk l ?_, g.view⟩
  rw [begun_loose _ _ _ _ 6 (by decide), begun_dying]
  unfold Under
  rw [show Ab (begun s 0 _ []) k = Ab s k from
    begun_loose _ _ _ _ _ ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by omega, by omega⟩]
  exact u

/-! ## The promises -/

theorem fresh_rules (h : Fresh perPort limit s) : Rules perPort limit s := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have z : ∀ j, j ∉ [11, 12, 13, 14, 36] → ¬ (64 ≤ j ∧ j < 96) → s j = 0 := h6
  have big : ∀ j, 96 ≤ j → s j = 0 := fun j hj => z j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)
  have g0 := z 1 (by decide) (by decide)
  refine ⟨⟨h1, h4, h5, h2, h3⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [g0, z 2 (by decide) (by decide)]; decide
  · intro i _ j _ h; exact absurd (big _ (by omega)) h
  · intro i _; rw [show Id s i = 0 from big _ (by omega), UInt64.le_iff_toNat_le]; exact Nat.zero_le _
  · intro k _ f; rcases f.1 with f | f
    · exact absurd (big _ (by omega)) f
    · rw [z 16 (by decide) (by decide)] at f; exact absurd f (on_zero k)
  · intro n _ _ ⟨b, _, o⟩; rw [g0] at o; exact absurd o (on_zero b)
  · intro h; exact absurd (z 6 (by decide) (by decide)) h
  · intro h; rw [z 4 (by decide) (by decide)] at h; exact absurd h (by decide)
  · intro k _; rw [big _ (by omega)]; decide

theorem hear_in {d : Nat} {what : List Nat} (h : (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat < 32 ∧
      (Id s (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat).toNat = d) :
    (machine perPort limit).hear s d what = (step (calling s 2 what (what.drop 4)), told (step (calling s 2 what (what.drop 4)))) := by
  refine ite_eq_left ⟨UInt64.lt_iff_toNat_lt.mpr h.1, ?_⟩
  rw [of_id, Nat.mod_eq_of_lt h.1]; exact h.2

theorem hear_out {d : Nat} {what : List Nat} (h : ¬ ((speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat < 32 ∧
      (Id s (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat).toNat = d)) :
    (machine perPort limit).hear s d what = (s, []) := by
  refine ite_eq_right fun c => h ?_
  have c1 : _ < 32 := UInt64.lt_iff_toNat_lt.mp c.1
  have c2 := c.2
  rw [of_id, Nat.mod_eq_of_lt c1] at c2; exact ⟨c1, c2⟩

theorem port_in {p : Nat} (h : p < 32) (what : List Nat) :
    (machine perPort limit).port s p what = (step (calling s 1 (p :: what) []), told (step (calling s 1 (p :: what) []))) := ite_eq_left h

theorem port_out {p : Nat} (h : ¬ p < 32) (what : List Nat) : (machine perPort limit).port s p what = (s, []) := ite_eq_right h

theorem reaches_rules {s : (machine perPort limit).State} (h : (machine perPort limit).Reaches s) : Rules perPort limit s := by
  induction h with
  | start h => exact fresh_rules h
  | @hear s d what _ r =>
    by_cases c : (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat < 32 ∧
      (Id s (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat).toNat = d
    · rw [hear_in c]; exact (hear_good r what _ rfl c.1).1.rules
    · rw [hear_out c]; exact r
  | @port s p what _ r =>
    by_cases c : p < 32
    · rw [port_in c]; exact (port_step r c what).rules
    · rw [port_out c]; exact r
  | @time s now _ r => exact (time_step r now).rules
  | @controller s what _ r =>
    show Rules perPort limit (step (calling s 3 what []))
    rw [step_controller]
    exact (Good.rfl (B := fun _ => False) (V := fun _ => False) (controller_rules (begun_rules r 3 what []) _ _)).stay.rules

theorem word_up (k : UInt8) : actOf (Act.up k).word = .up k := by
  have := k.toNat_lt
  have e : (Act.up k).word.toNat = 256 + k.toNat := by
    simp only [Act.word, UInt64.toNat_add, UInt64.reduceToNat, UInt8.toNat_toUInt64]; omega
  have a : ¬ (Act.up k).word / 65536 = 1 := fun h => by
    have := congrArg UInt64.toNat h; rw [UInt64.toNat_div, e] at this; simp only [UInt64.reduceToNat] at this; omega
  have b : ¬ (Act.up k).word / 256 = 2 := fun h => by
    have := congrArg UInt64.toNat h; rw [UInt64.toNat_div, e] at this; simp only [UInt64.reduceToNat] at this; omega
  unfold actOf
  rw [ite_eq_right a, ite_eq_right b]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [byte_nat, e]; omega

theorem counted {f : UInt64 → Bool} {per p : Nat} (h1 : 1 ≤ per) (h : ∀ i, f i = true → i.toNat / per = p) :
    (places.filter f).length ≤ per := by
  have n : ((places.filter f).map UInt64.toNat).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact ((List.nodup_iff_pairwise_ne.mp places_nodup).filter f).imp fun h e => h (UInt64.toNat_inj.mp e)
  have := n.length_le_of_subset (l₂ := List.range' (p * per) per) fun k hk => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
    have e := h i (List.mem_filter.mp hi).2
    have a := Nat.div_add_mod i.toNat per
    have b := Nat.mod_lt i.toNat h1
    rw [e, Nat.mul_comm] at a
    rw [List.mem_range'_1]; omega
  simpa using this

theorem counted_all {f : UInt64 → Bool} {per p : Nat} (hp : (p + 1) * per ≤ 32)
    (h : ∀ i : UInt64, i.toNat < 32 → i.toNat / per = p → f i = true) : per ≤ (places.filter f).length := by
  have n : (List.range' (p * per) per).Nodup := List.nodup_range'
  have := n.length_le_of_subset (l₂ := (places.filter f).map UInt64.toNat) fun k hk => by
    rw [List.mem_range'_1] at hk
    have hk32 : k < 32 := by rw [Nat.succ_mul] at hp; omega
    refine List.mem_map.mpr ⟨k.toUInt64, List.mem_filter.mpr ⟨mem_places.mpr (by rw [small hk32]; exact hk32), h _ (by rw [small hk32]; exact hk32) ?_⟩, small hk32⟩
    rw [small hk32]
    exact Nat.div_eq_of_lt_le hk.1 (by rw [Nat.succ_mul]; exact hk.2)
  simpa using this

theorem serves_port (s : Words) (p : Nat) : (((machine perPort limit).serves s).filter (·.port = p)).length =
    (places.filter fun i => serving s i && decide (i.toNat / (s 12).toNat = p)).length := by
  show (((places.filter (serving s)).map (deviceAt s)).filter _).length = _
  rw [List.filter_map, List.length_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun i _ => ?_
  simp only [Function.comp_apply, at_port, Bool.and_comm]

theorem setting_eq {d since : Nat} (h : (machine perPort limit).setting s = some (d, since)) :
    s 6 ≠ 0 ∧ dying s (s 6 - 1) = false ∧ d = (of s (s 6 - 1) Of.id).toNat ∧ since = (s 7).toNat := by
  change (if s 6 ≠ 0 ∧ dying s (s 6 - 1) = false then some ((of s (s 6 - 1) Of.id).toNat, (s 7).toNat) else none) = some (d, since) at h
  split at h
  · next c => cases h; exact ⟨c.1, c.2, rfl, rfl⟩
  · cases h

/-- The machine keeps every promise. -/
theorem machine_keeps (perPort limit : Nat) : (machine perPort limit).Promise perPort limit where
  others_kept s d what x h hx n := by
    have r := reaches_rules h
    obtain ⟨i, hi, l, rfl⟩ := mem_serves.mp hx
    by_cases c : (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat < 32 ∧
      (Id s (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat).toNat = d
    · rw [hear_in c]
      have g := (hear_good r what _ rfl c.1).1
      have u : ¬ Under s (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat i.toNat := fun u => n (by
        have := behind r _ i rfl hi l u
        rwa [c.2] at this)
      exact ⟨g.serves r hi l u, g.views r hi l u⟩
    · rw [hear_out c]; exact ⟨hx, rfl⟩
  ports_apart s p what x h hx n := by
    have r := reaches_rules h
    obtain ⟨i, hi, l, rfl⟩ := mem_serves.mp hx
    by_cases c : p < 32
    · rw [port_in c]
      have g := port_step r c what
      exact ⟨g.serves r hi l (by rwa [at_port] at n), g.views r hi l not_false⟩
    · rw [port_out c]; exact ⟨hx, rfl⟩
  acts_own s d what a h ha := by
    have r := reaches_rules h
    by_cases c : (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat < 32 ∧
      (Id s (speaker s (calling s 2 what (what.drop 4) 49) (calling s 2 what (what.drop 4) 50)).toNat).toNat = d
    · rw [hear_in c] at ha
      rw [(hear_good r what _ rfl c.1).2 a ha, c.2]; exact .self
    · rw [hear_out c] at ha; cases ha
  numbers_differ s h := by
    have r := reaches_rules h
    show (((places.filter (serving s)).map (deviceAt s)).map (·.id)).Nodup
    rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ ((List.nodup_iff_pairwise_ne.mp places_nodup).filter _)
    intro a b ha hb ne e
    obtain ⟨a1, a2⟩ := List.mem_filter.mp ha
    have a1 := mem_places.mp a1
    have b1 := mem_places.mp (List.mem_filter.mp hb).1
    simp only [Function.comp_apply, at_id a1, at_id b1] at e
    exact ne (UInt64.toNat_inj.mp (r.differ _ a1 _ b1 ((serving_iff a1).mp a2).1 (UInt64.toNat_inj.mp e)))
  few s p h := by
    have r := reaches_rules h
    rw [serves_port, r.known.2.1]
    exact counted r.known.2.2.2.1 fun i h => by simpa using (Bool.and_eq_true_iff.mp h).2
  setting_served s d since h hs := by
    have r := reaches_rules h
    obtain ⟨a, b, rfl, _⟩ := setting_eq hs
    obtain ⟨c, l⟩ := r.setting a b
    exact ⟨_, mem_serves.mpr ⟨_, c, l, rfl⟩, rfl⟩
  full_only s p h hf := by
    have r := reaches_rules h
    have k := r.known
    change (decide (p < (s 11).toNat) && (decide (unused s p.toUInt64 = 32) && (decide (s 1 = 0) && decide (s 16 = 0)))) = true at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨f1, f2, f3, f4⟩ := hf
    have hp : p < 32 := by omega
    rw [serves_port, k.2.1]
    refine counted_all (Nat.le_trans (Nat.mul_le_mul_right _ f1) k.2.2.2.2) fun i hi e => ?_
    rw [Bool.and_eq_true, decide_eq_true_eq, serving_iff hi]
    refine ⟨?_, e⟩
    rcases unused_cases s p.toUInt64 with ⟨x, _⟩ | ⟨_, x⟩
    · rw [f2] at x; exact absurd x (by decide)
    · have u := x i hi (UInt64.toNat_inj.mp (by rw [UInt64.toNat_div, small hp]; exact (congrArg (i.toNat / ·) k.2.1).trans e))
      unfold used at u
      rw [Bool.or_eq_true, decide_eq_true_eq, has_iff, of_id, Nat.mod_eq_of_lt hi, show get s At.back = 0 from f4] at u
      exact ⟨u.resolve_right (on_zero _), fun ⟨b, _, o⟩ => by rw [f3] at o; exact on_zero b o⟩
  setting_ends s d since now h hs late since' e := by
    have r := reaches_rules h
    obtain ⟨a, b, rfl, rfl⟩ := setting_eq hs
    change (machine perPort limit).setting (step (calling s 0 [min now (2 ^ 64 - 1)] [])) = _ at e
    rw [step_time'] at e
    obtain ⟨a', b', _, _⟩ := setting_eq e
    obtain ⟨lt, l⟩ := r.setting a b
    have o := begun_loose s 0 [min now (2 ^ 64 - 1)] []
    generalize begun s 0 [min now (2 ^ 64 - 1)] [] = s1 at a' b' o
    -- The device is given up, so its place is marked.
    have key : ∀ now' : UInt64, (clock now).toNat ≤ now'.toNat → later (get (put s1 At.now now') At.since) (get (put s1 At.now now') At.limit) ≤ now' := by
      intro now' hn
      rw [show get (put s1 At.now now') At.since = s 7 from (put_other (by decide)).trans (o 7 (by decide)),
        show get (put s1 At.now now') At.limit = s 14 from (put_other (by decide)).trans (o 14 (by decide))]
      have hl : (s 14).toNat = limit := r.known.2.2.1
      have c : (clock now).toNat = min now (2 ^ 64 - 1) := by
        rw [UInt64.toNat_ofNat']; omega
      have x1 := (s 7).toNat_lt
      have x2 := (s 14).toNat_lt
      have n : (never - s 14).toNat = 2 ^ 64 - 1 - (s 14).toNat := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp only [never, UInt64.reduceToNat]; omega)]; simp only [never, UInt64.reduceToNat]
      rw [UInt64.le_iff_toNat_le]
      unfold later
      split
      · next h => rw [UInt64.lt_iff_toNat_lt, n] at h; simp only [never, UInt64.reduceToNat]; omega
      · next h => rw [UInt64.lt_iff_toNat_lt, n] at h; rw [UInt64.toNat_add]; omega
    unfold time at a' b'
    dsimp only at a' b'
    have hn : (clock now).toNat ≤ (if clock now < get s1 At.now then get s1 At.now else clock now).toNat := by
      split
      · next h => exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
      · exact Nat.le_refl _
    generalize (if clock now < get s1 At.now then get s1 At.now else clock now) = now' at a' b' hn
    have e6 : get (put s1 At.now now') At.cur = s 6 := (put_other (by decide)).trans (o 6 (by decide))
    have d1 : dying (put s1 At.now now') (s 6 - 1) = false := by
      rw [not_dying] at b ⊢
      unfold Gone at b ⊢
      rwa [show Ab (put s1 At.now now') _ = Ab s _ from (put_other (by show _ ≠ 0; omega)).trans (o _ ⟨by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by omega, by omega⟩),
        show put s1 At.now now' 1 = s 1 from (put_other (by decide)).trans (o 1 (by decide))]
    rw [e6, ite_eq_left ⟨a, d1, key now' hn⟩] at b'
    have s2 : ∀ j, j ∉ [0, 1, 3, 10, 30] → stay (fail (put s1 At.now now') (s 6 - 1)) j = s1 j := fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      exact (put_other hj.2.2.2.2).trans (((fail_words _ _).2.2 j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans (put_other hj.1))
    rw [s2 6 (by decide), o 6 (by decide), not_dying] at b'
    refine b' ⟨(s 6 - 1).toNat, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt lt, show Ab _ _ = Ab s (s 6 - 1).toNat from (s2 _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans
        (o _ ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, by omega, by omega⟩)]
      exact (r.shape _ lt l.firm).own
    · rw [show stay (fail (put s1 At.now now') (s 6 - 1)) 1 = _ from (put_other (by decide)).trans (fail_words _ _).1, on_or, on_one]
      exact .inr (Nat.mod_eq_of_lt lt).symm
  time_keeps s now x h hx n := by
    have r := reaches_rules h
    obtain ⟨i, hi, l, rfl⟩ := mem_serves.mp hx
    refine (time_step r now).serves r hi l fun ⟨a, b, u⟩ => ?_
    have := behind r _ i rfl hi l u
    refine n _ (s 7).toNat (ite_eq_left (And.intro a b)) ?_
    show Behind _ (of s (s 6 - 1) Of.id).toNat _
    rwa [of_id, Nat.mod_eq_of_lt (r.setting a b).1]
  time_acts s now a h ha := by
    have r := reaches_rules h
    change a ∈ told (step (calling s 0 [min now (2 ^ 64 - 1)] [])) at ha
    rw [step_time'] at ha
    rcases time_told (begun s 0 [min now (2 ^ 64 - 1)] []) (clock now) with q | ⟨i, u, o, d, e33, l, hl, e32, w⟩
    · rw [told_quiet (q.trans (begun_quiet ..))] at ha; cases ha
    · have o' : ∀ j, ¬ Loose j → j ≠ 3 → u j = s j := fun j h1 h2 => (o j h1 h2).trans (begun_after _ _ _ _ _ h1)
      have m := Nat.mod_lt i.toNat (show 0 < 32 by decide)
      have big : ∀ j, 128 ≤ j → j < 896 → u j = s j := fun j h1 h2 =>
        o' j (by unfold Loose; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by omega)
      constructor
      · intro x hx e
        obtain ⟨k, hk, lk, rfl⟩ := mem_serves.mp hx
        rw [told_id ha, e33, of_id, show Id u _ = Id s _ from big _ (by omega) (by omega), at_id hk] at e
        have := r.differ _ hk _ m lk.1 (UInt64.toNat_inj.mp e)
        rw [dying_iff] at d
        unfold Gone at d
        rw [show Ab u _ = Ab s _ from big _ (by omega) (by omega), o' 1 (by decide) (by decide), ← this] at d
        exact lk.2 d
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        have hj := List.mem_range.mp hj
        change j < (time (begun s 0 [min now (2 ^ 64 - 1)] []) (clock now) 32).toNat at hj
        rw [e32] at hj
        have hj : j < l.length := by
          have : l.length.toUInt64.toNat = l.length := by simp [Nat.toUInt64]; omega
          rwa [this] at hj
        exact ⟨l[j], by rw [w j hj]; exact word_up _⟩

end OdoDrive.Usb.Devices
