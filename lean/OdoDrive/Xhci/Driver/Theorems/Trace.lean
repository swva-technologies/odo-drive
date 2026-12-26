-- SPDX-License-Identifier: MIT
import OdoDrive.Tickets.Theorems
import OdoDrive.Xhci.Driver.Theorems.Rules

/-!
# What the xHCI driver's actions leave as it was

Most calls change a few cells of the memory and a few registers. `Fine` says what an action may be while the
controller runs, and `Keeps` what stays true after a list of such actions: the rules were kept, the event ring
is as it was, and so is every cell that the call does not name.
-/

namespace OdoDrive.Xhci

/-- What some actions add to the trace. -/
def added (actions : List Action) : Trace := (actions.filterMap Action.event).reverse

@[simp] theorem added_nil : added [] = [] := rfl

theorem added_cons (a : Action) (l : List Action) : added (a :: l) = added l ++ a.event.toList := by
  unfold added; rw [List.filterMap_cons]; cases a.event <;> simp

theorem added_append (l l' : List Action) : added (l ++ l') = added l' ++ added l := by
  unfold added; rw [List.filterMap_append, List.reverse_append]

/-! ## What was last seen in an event -/

/-- What the driver last loaded or stored at this address had this cycle bit. -/
def Seen (t : Trace) (at_ : Nat) (b : Bool) : Prop :=
  ∃ before after old rest, t = after ++ before ∧
    (∀ e ∈ after, ∀ w, ∀ n, e ≠ .load at_ w n ∧ e ≠ .store at_ w n) ∧
    (∃ n, before = .load at_ old n :: rest ∨ before = .store at_ old n :: rest) ∧ bit (old.getD 3 0) 0 = b

theorem Seen.more {t : Trace} {at_ : Nat} {b : Bool} {e : Event} (h : Seen t at_ b)
    (he : ∀ w, ∀ n, e ≠ .load at_ w n ∧ e ≠ .store at_ w n) : Seen (e :: t) at_ b := by
  obtain ⟨before, after, old, rest, rfl, h1, h2⟩ := h
  refine ⟨before, e :: after, old, rest, rfl, fun x hx => ?_, h2⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact he
  · exact h1 x hx

theorem seen_load {t : Trace} {at_ n : Nat} {w : List Nat} : Seen (.load at_ w n :: t) at_ (bit (w.getD 3 0) 0) :=
  ⟨_, [], w, t, rfl, nofun, ⟨n, .inl rfl⟩, rfl⟩

theorem seen_store {t : Trace} {at_ n : Nat} {w : List Nat} : Seen (.store at_ w n :: t) at_ (bit (w.getD 3 0) 0) :=
  ⟨_, [], w, t, rfl, nofun, ⟨n, .inr rfl⟩, rfl⟩

/-- An event whose cycle bit is another one than was last seen is new. -/
theorem Seen.new {t : Trace} {at_ : Nat} {b : Bool} {words : List Nat} (h : Seen t at_ b)
    (hb : bit (words.getD 3 0) 0 ≠ b) : New t at_ words := by
  obtain ⟨before, after, old, rest, h0, h1, h2, h3⟩ := h
  exact ⟨before, after, old, rest, h0, h1, h2, h3 ▸ hb⟩

/-! ## What was written -/

@[simp] theorem wrote_write {t : Trace} {r v x y : Nat} : Trace.Wrote (.write r v :: t) x y ↔ t.Wrote x y := .rfl
@[simp] theorem wrote_read {t : Trace} {r v x y : Nat} : Trace.Wrote (.read r v :: t) x y ↔ t.Wrote x y := .rfl
@[simp] theorem wrote_load {t : Trace} {a f x y : Nat} {ws : List Nat} :
    Trace.Wrote (.load a ws f :: t) x y ↔ t.Wrote x y := .rfl

theorem wrote_same {t : Trace} {a last k v : Nat} {ws : List Nat} (h : ws[k]? = some v) :
    Trace.Wrote (.store a ws last :: t) (a + 4 * k) v := by
  have hk : k < ws.length := (List.getElem?_eq_some_iff.mp h).1
  rw [Trace.Wrote, ite_eq_left (by omega), show (a + 4 * k - a) / 4 = k by omega]; exact h

theorem wrote_other {t : Trace} {a last x v : Nat} {ws : List Nat} (hx : x < a ∨ a + 4 * ws.length ≤ x) :
    Trace.Wrote (.store a ws last :: t) x v ↔ t.Wrote x v := by
  rw [Trace.Wrote, ite_eq_right (by omega)]

/-- Cell `i` was written with these words, and not since. -/
def Holds (c : Config) (t : Trace) (i : Nat) (ws : List Nat) : Prop :=
  ∀ k v, ws[k]? = some v → t.Wrote (c.base + 16 * i + 4 * k) v

/-! ## Actions while the controller runs -/

/-- The cells of the event ring. -/
def Ring (i : Nat) : Prop := 160 ≤ i ∧ i < 192

/-- An action that the driver may take while the controller runs, if it writes only these cells. -/
def Fine (c : Config) (P : Nat → Prop) : Action → Prop
  | .write r v => r ≠ usbCommand ∧ Aim c r v
  | .store at_ ws last => last = 3 ∧ ∃ i a b d e, i < c.cells ∧ at_ = c.base + 16 * i ∧
      ws = [a, b, d, e] ∧ Okay c i a b d e ∧ P i ∧ ¬ Ring i
  | _ => True

/-- What stays as it was. -/
structure Keeps (c : Config) (P : Nat → Prop) (t t' : Trace) : Prop where
  /-- Something was added. -/
  more : t <:+ t'
  /-- The rules were kept. -/
  kept : t.Kept (Allows c) → t'.Kept (Allows c)
  /-- What the controller said of itself is still known. -/
  told : Told c t → Told c t'
  /-- Whether the controller runs. -/
  runs : ∀ v, Register t' usbCommand v → Register t usbCommand v
  /-- The cells hold what they may. -/
  filled : ∀ n, FilledTo c t n → FilledTo c t' n
  /-- What was seen of the events. -/
  seen : ∀ j b, j < 32 → Seen t (c.event j) b → Seen t' (c.event j) b
  /-- The cells that are not named. -/
  holds : ∀ i ws, ws.length ≤ 4 → ¬ P i → Holds c t i ws → Holds c t' i ws

theorem Keeps.rfl {c : Config} {P : Nat → Prop} {t : Trace} : Keeps c P t t :=
  ⟨List.suffix_refl _, id, id, fun _ => id, fun _ => id, fun _ _ _ => id, fun _ _ _ _ => id⟩

theorem Keeps.trans {c : Config} {P : Nat → Prop} {t t' t'' : Trace} (h : Keeps c P t t') (h' : Keeps c P t' t'') :
    Keeps c P t t'' :=
  ⟨h.more.trans h'.more, h'.kept ∘ h.kept, h'.told ∘ h.told, fun v => h.runs v ∘ h'.runs v,
    fun n => h'.filled n ∘ h.filled n, fun j b hj => h'.seen j b hj ∘ h.seen j b hj,
    fun i ws hl hp => h'.holds i ws hl hp ∘ h.holds i ws hl hp⟩

/-- An answer to a question changes nothing, if it is not about an event. -/
theorem keeps_read {c : Config} {P : Nat → Prop} {t : Trace} {r v : Nat} : Keeps c P t (.read r v :: t) :=
  ⟨List.suffix_cons _ _, fun h => ⟨trivial, h⟩, Told.more, fun _ => register_read.mp, fun _ => id,
    fun _ _ _ h => h.more (by simp), fun _ _ _ _ => id⟩

theorem keeps_action {c : Config} {P : Nat → Prop} {t : Trace} {a : Action} (h : Fine c P a) :
    Keeps c P t (a.event.toList ++ t) := by
  cases a with
  | write r v =>
    refine ⟨List.suffix_cons _ _, fun k => ⟨⟨.inl h.2, fun e => absurd e h.1⟩, k⟩, Told.more, fun w hw => ?_,
      fun _ => id, fun _ _ _ h => h.more (by simp), fun _ _ _ _ => id⟩
    rw [show Option.toList (Action.write r v).event ++ t = .write r v :: t from _root_.rfl, register_write (.inl h.1), ite_eq_right h.1] at hw
    exact hw
  | store at_ ws last =>
    obtain ⟨rfl, i, a, b, d, e, hi, rfl, rfl, ok, hp, hr⟩ := h
    have ha : Allows c (.store (c.base + 16 * i) [a, b, d, e] 3) t := ⟨_root_.rfl, i, a, b, d, e, hi, _root_.rfl, _root_.rfl, ok⟩
    refine ⟨List.suffix_cons _ _, fun k => ⟨ha, k⟩, Told.more, fun _ => register_store.mp, fun _ => filled_stays ha,
      fun j b hj h => h.more fun w n => ⟨by simp, fun x => ?_⟩, fun j ws hl hj h k v hk => ?_⟩
    · injection x with x
      unfold Config.event at x; unfold Ring at hr; omega
    · have hij : i ≠ j := fun e => hj (e ▸ hp)
      have : k < ws.length := (List.getElem?_eq_some_iff.mp hk).1
      exact (wrote_other (by simp only [List.length_cons, List.length_nil]; omega)).mpr (h k v hk)
  | board r v =>
    exact ⟨List.suffix_cons _ _, fun k => ⟨trivial, k⟩, Told.more, fun _ => register_board.mp,
      fun _ => id, fun _ _ _ h => h.more (by simp), fun _ _ _ _ => id⟩
  | read | load | clean | refresh => exact .rfl

theorem keeps_actions {c : Config} {P : Nat → Prop} {t : Trace} {l : List Action} (h : ∀ a ∈ l, Fine c P a) :
    Keeps c P t (added l ++ t) := by
  induction l generalizing t with
  | nil => exact .rfl
  | cons a l ih =>
    rw [added_cons, List.append_assoc]
    exact (keeps_action (h a (.head _))).trans (ih fun b hb => h b (.tail _ hb))

/-- A list that ends with the four words for a cell leaves them there, if nothing after them names the cell. -/
theorem holds_store {c : Config} {P : Nat → Prop} {t : Trace} {i last : Nat} {ws : List Nat} {l : List Action}
    (h : ∀ a ∈ l, Fine c P a) (hp : ¬ P i) (hl : ws.length ≤ 4) :
    Holds c (added (.store (c.base + 16 * i) ws last :: l) ++ t) i ws := by
  rw [added_cons, List.append_assoc]
  exact (keeps_actions h).holds i ws hl hp fun k v hk => wrote_same hk

end OdoDrive.Xhci
