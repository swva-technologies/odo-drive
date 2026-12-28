-- SPDX-License-Identifier: MIT
import OdoDrive.Tickets.Theorems
import OdoDrive.Gem.Driver.Theorems.Rules

/-!
# What the GEM driver's actions leave as it was

`Fine` says what an action may be, and `Keeps` what stays true after a list of such actions: the rules were kept, the
registers and the descriptors hold what they may, and so does every descriptor that the call does not name.
-/

namespace OdoDrive.Gem

variable {c : Config}

/-- The controller may be let run. -/
def Set (c : Config) (t : Trace) : Prop := Told c t ∧ Filled c t ∧ Aimed c t

/-- Descriptor `i` was written with these words, and not since. -/
def Holds (c : Config) (t : Trace) (i a b h : Nat) : Prop :=
  t.Wrote (c.place i) a ∧ t.Wrote (c.place i + 4) b ∧ (c.wide = true → t.Wrote (c.place i + 8) h)

theorem holds_same {t : Trace} {i a b h last : Nat} : Holds c (.store (c.place i) (c.words a b h) last :: t) i a b h := by
  refine ⟨wrote_same (k := 0) (words_first a b h).1, wrote_same (k := 1) (words_first a b h).2, fun w => ?_⟩
  exact wrote_same (k := 2) (by unfold Config.words; rw [ite_eq_left w]; rfl)

theorem holds_other {t : Trace} {i j a b h a' b' h' last : Nat} (ne : i ≠ j) (hh : Holds c t i a b h) :
    Holds c (.store (c.place j) (c.words a' b' h') last :: t) i a b h := by
  have ap := place_apart (c := c) ne
  have l := words_length (c := c) a' b' h'
  have e := entry_ge (c := c)
  have ge : 8 ≤ c.entry := by rw [e]; split <;> decide
  refine ⟨(wrote_other (by omega)).mpr hh.1, (wrote_other (by omega)).mpr hh.2.1, fun w => ?_⟩
  rw [ite_eq_left w] at e
  exact (wrote_other (by omega)).mpr (hh.2.2 w)

/-- What was written is what is there. -/
theorem wrote_word {t : Trace} {x v w : Nat} (h : t.Wrote x v) (h' : t.Word x w) : w = v := by
  induction t with
  | nil => exact h.elim
  | cons e t ih =>
    cases e with
    | store a ws last =>
      unfold Trace.Wrote at h
      unfold Trace.Word at h'
      split at h
      · next p => rw [ite_eq_left p, h] at h'; cases h'; rfl
      · next p => rw [ite_eq_right p] at h'; exact ih h h'
    | write | read | load | board => exact ih h h'

/-- An action that the driver may take, if it writes only these descriptors. It has no use for a pause. -/
def Fine (c : Config) (t : Trace) (P : Nat → Prop) : Action → Prop
  | .write r v => Aim c r v ∧ (r = control → bit v 2 ∨ bit v 3 → Set c t)
  | .store at_ ws last => ∃ i a b h, i < c.entries ∧ at_ = c.place i ∧ ws = c.words a b h ∧ last = c.last i ∧
      Okay c i a b (if c.wide then h else 0) ∧ P i
  | .paced .. => False
  | _ => True

/-- What stays as it was. -/
structure Keeps (c : Config) (P : Nat → Prop) (t t' : Trace) : Prop where
  /-- Something was added. -/
  more : t <:+ t'
  /-- The rules were kept. -/
  kept : t.Kept (Allows c) → t'.Kept (Allows c)
  /-- What the controller said of itself is still known. -/
  told : Told c t → Told c t'
  /-- The descriptors hold what they may. -/
  filled : ∀ n, FilledTo c t n → FilledTo c t' n
  /-- So do the registers. -/
  aims : ∀ r, Aims c t r → Aims c t' r
  /-- The descriptors that are not named. -/
  holds : ∀ i a b h, ¬ P i → Holds c t i a b h → Holds c t' i a b h

variable {P : Nat → Prop} {t t' t'' : Trace}

theorem Keeps.rfl : Keeps c P t t :=
  ⟨List.suffix_refl _, id, id, fun _ => id, fun _ => id, fun _ _ _ _ _ => id⟩

theorem Keeps.trans (h : Keeps c P t t') (h' : Keeps c P t' t'') : Keeps c P t t'' :=
  ⟨h.more.trans h'.more, h'.kept ∘ h.kept, h'.told ∘ h.told, fun n => h'.filled n ∘ h.filled n,
    fun r => h'.aims r ∘ h.aims r, fun i a b d hp => h'.holds i a b d hp ∘ h.holds i a b d hp⟩

theorem Keeps.set (k : Keeps c P t t') (h : Set c t) : Set c t' :=
  ⟨k.told h.1, k.filled _ h.2.1, fun r => k.aims r (h.2.2 r)⟩

theorem Fine.later {a : Action} (k : Keeps c P t t') (h : Fine c t P a) : Fine c t' P a := by
  cases a with
  | write r v => exact ⟨h.1, fun e b => k.set (h.2 e b)⟩
  | store | paced => exact h
  | _ => trivial

/-- An answer to a question changes nothing. -/
theorem keeps_read {r v : Nat} : Keeps c P t (.read r v :: t) :=
  ⟨List.suffix_cons _ _, fun h => ⟨trivial, h⟩, Told.more, fun _ => id, fun _ h v hv => h v (register_read.mp hv), fun _ _ _ _ _ => id⟩

theorem keeps_load {a f : Nat} {ws : List Nat} : Keeps c P t (.load a ws f :: t) :=
  ⟨List.suffix_cons _ _, fun h => ⟨trivial, h⟩, Told.more, fun _ => id, fun _ h v hv => h v (register_load.mp hv), fun _ _ _ _ _ => id⟩

theorem keeps_action {a : Action} (h : Fine c t P a) : Keeps c P t (a.event.toList ++ t) := by
  cases a with
  | write r v =>
    exact ⟨List.suffix_cons _ _, fun k => ⟨h, k⟩, Told.more, fun _ => id, fun _ => aims_stays (e := .write r v) h,
      fun _ _ _ _ _ => id⟩
  | store at_ ws last =>
    obtain ⟨i, a, b, d, hi, rfl, rfl, rfl, ok, hp⟩ := h
    have ha : Allows c (.store (c.place i) (c.words a b d) (c.last i)) t := ⟨i, a, b, d, hi, _root_.rfl, _root_.rfl, _root_.rfl, ok⟩
    exact ⟨List.suffix_cons _ _, fun k => ⟨ha, k⟩, Told.more, fun _ => filled_stays ha, fun _ => aims_stays ha,
      fun j _ _ _ hj => holds_other fun e => hj (e ▸ hp)⟩
  | board r v =>
    exact ⟨List.suffix_cons _ _, fun k => ⟨trivial, k⟩, Told.more, fun _ => id, fun _ h v hv => h v (register_board.mp hv),
      fun _ _ _ _ _ => id⟩
  | paced => exact h.elim
  | read | load | clean | refresh => exact .rfl

theorem keeps_actions {l : List Action} (h : ∀ a ∈ l, Fine c t P a) : Keeps c P t (added l ++ t) := by
  induction l generalizing t with
  | nil => exact .rfl
  | cons a l ih =>
    rw [added_cons, List.append_assoc]
    have k := keeps_action (h a (.head _))
    exact k.trans (ih fun b hb => (h b (.tail _ hb)).later k)

/-- The memory of a descriptor that was written says what was written. -/
theorem Holds.high (z : c.Sizes) (aim : Aimed c t) {i a b h x : Nat} (hh : Holds c t i a b h) (hx : High t (c.place i) x) :
    x = if c.wide then h else 0 := by
  have := aim.high z hx
  split at this
  · next w => rw [ite_eq_left w]; exact wrote_word (hh.2.2 w) this
  · next w => rw [ite_eq_right w]; exact this

end OdoDrive.Gem
