-- SPDX-License-Identifier: MIT
import OdoDrive.Xhci.Driver.Theorems.Plan

/-!
# The xHCI driver writes nothing under the controller's eyes

While a plan holds, `careful_cell` says which cells the controller may be using. So each kind of store can be judged by
itself: into a ring that waits, into an input context that no command names, and into a context that the controller does not
have. `Does` puts such steps together to whole lists of actions.
-/

namespace OdoDrive.Xhci

variable {c : Config} {t : Trace} {J J' J'' : Plan}

/-- **What the controller may be using right now.** A store of one cell is careful if the cell is none of it. -/
theorem careful_cell (z : c.Sizes) (k : t.Kept (Allows c)) {i a b d e last : Nat} (hi : i = 128 ∨ i = 129 ∨ 256 ≤ i)
    (cmd : ∀ y last, (hardware c.chip).At t (.command (c.base + 16 * i) y) → Ready t (c.base + 16 * i) y last → Stopped t)
    (tr : ∀ n y last, (hardware c.chip).At t (.transfer n (c.base + 16 * i) y) → ¬ Ready t (c.base + 16 * i) y last)
    (inp : ∀ n, 1 ≤ n → n ≤ c.slots → (hardware c.chip).At t (.input n (c.input n)) → i < 256 * n ∨ 256 * n + 192 ≤ i)
    (con : ∀ n, 1 ≤ n → n ≤ c.slots → (hardware c.chip).At t (.context n (c.device n)) →
      i < (c.slots + 1) * 256 + 128 * n ∨ (c.slots + 1) * 256 + 128 * n + 128 ≤ i) :
    (hardware c.chip).Careful (.store (c.base + 16 * i) [a, b, d, e] last) t := by
  intro p s f u
  obtain ⟨at_, told, fill, held⟩ := at_prepared z k f
  have hb := z.pads.2
  have slots := z.slots
  have ctx : c.context ≤ 64 := by rcases z.context with h | h <;> omega
  unfold Span.Apart
  simp only [List.length_cons, List.length_nil]
  cases p <;> simp only [hardware, Uses, walk] at u
  case array x =>
    obtain ⟨n, hn, rfl⟩ := u
    have : bits n 0 8 ≤ c.slots := Nat.le_trans bits_le (held.slots hn)
    cases at_; simp only; omega
  case scratchpads x =>
    obtain ⟨n, hs, rfl⟩ := u
    have := told.few hs
    have := z.pads.1
    cases at_.1; simp only; omega
  case page x =>
    obtain ⟨n, hs, rfl⟩ := u
    obtain ⟨m, hm, rfl⟩ := at_
    rw [told.paged hs]
    have : c.page * (m + 1) ≤ c.page * c.scratchpads := Nat.mul_le_mul_left _ hm
    rw [Nat.mul_add, Nat.mul_one] at this
    simp only
    generalize c.page * m = x at *
    generalize c.page * c.scratchpads = y at *
    omega
  case context n x =>
    obtain ⟨size, hs, rfl⟩ := u
    obtain ⟨h1, h2, rfl⟩ := at_
    obtain rfl := told.size hs
    have := con n h1 h2 f
    unfold Config.device; simp only; omega
  case input n x =>
    obtain ⟨size, hs, rfl⟩ := u
    obtain ⟨h1, h2, rfl⟩ := at_
    obtain rfl := told.size hs
    have := inp n h1 h2 f
    unfold Config.input; simp only; omega
  case table j x =>
    obtain ⟨n, hn, rfl⟩ := u
    obtain ⟨rfl, rfl⟩ := at_
    have : bits n 0 16 ≤ 1 := Nat.le_trans bits_le (by rcases held.segments (by decide) hn with h | h <;> omega)
    simp only; omega
  case events x n =>
    obtain ⟨rfl, rfl⟩ := at_
    subst u; have : events = 32 := rfl; simp only; omega
  case command x y =>
    obtain ⟨rfl, ⟨last, hr⟩, hs⟩ := u
    obtain ⟨j, hj, rfl⟩ := at_
    have : 128 + j ≠ i := by
      rintro rfl
      rw [show c.base + 2048 + 16 * j = c.base + 16 * (128 + j) by omega] at hr f
      exact hs (cmd y last f hr)
    simp only; omega
  case transfer n x y =>
    obtain ⟨rfl, last, hr⟩ := u
    obtain ⟨hs, lane, j, hl, hj, rfl⟩ := at_
    have : 256 * n + 192 + 4 * lane + j ≠ i := by
      rintro rfl
      rw [show c.ring n lane + 16 * j = c.base + 16 * (256 * n + 192 + 4 * lane + j) by unfold Config.ring; omega] at hr f
      exact tr n y last f hr
    unfold Config.ring; simp only; omega

/-! ## Steps that keep a plan or change it -/

/-- These actions take the controller from one plan to another, and none of them disturbs it. -/
def Does (c : Config) (J J' : Plan) (t : Trace) (l : List Action) : Prop :=
  Live c J t → (added l ++ t).Kept (Allows c) →
    (t.Kept (hardware c.chip).Careful → (added l ++ t).Kept (hardware c.chip).Careful) ∧ Live c J' (added l ++ t)

theorem Does.nil : Does c J J t [] := fun h _ => ⟨id, h⟩

theorem Does.append {l l' : List Action} (h : Does c J J' t l) (h' : Does c J' J'' (added l ++ t) l') : Does c J J'' t (l ++ l') := by
  intro live kept
  rw [added_append, List.append_assoc] at kept ⊢
  obtain ⟨h1, h2⟩ := h live (kept.suffix (List.suffix_append _ _))
  obtain ⟨h3, h4⟩ := h' h2 kept
  exact ⟨h3 ∘ h1, h4⟩

theorem Does.cons {a : Action} {l : List Action} (h : Does c J J' t [a]) (h' : Does c J' J'' (added [a] ++ t) l) : Does c J J'' t (a :: l) :=
  h.append (l := [a]) h'

/-- What the controller does not notice: questions, and registers that say nothing about the command ring. -/
def Light : Event → Prop
  | .store .. => False
  | .write r _ => r ≠ usbCommand ∧ r ≠ commandLow ∧ r ≠ commandHigh ∧ Known r
  | _ => True

theorem Rung.same {t' : Trace} (h : ∀ x v, t'.Word x v ↔ t.Word x v) {r n : Nat} {g : Stage} {y : Bool} (s : Rung t r n g y) :
    Rung t' r n g y := by
  have cell : ∀ {a p}, Cell t a p → Cell t' a p := fun k _ _ _ _ h0 h1 h2 h3 =>
    k _ _ _ _ ((h _ _).mp h0) ((h _ _).mp h1) ((h _ _).mp h2) ((h _ _).mp h3)
  cases g with
  | idle => exact cell s
  | linked => exact ⟨cell s.1, cell s.2⟩
  | full => exact ⟨fun i hi => cell (s.1 i hi), cell s.2⟩

theorem Spot.same {t' : Trace} (h : ∀ x v, t'.Word x v ↔ t.Word x v) {r n a : Nat} {g : Stage} {y y' : Bool} (s : Spot t r n g y a y') :
    Spot t' r n g y a y' := by
  cases g with
  | idle => exact s.imp id fun s => ⟨s.1, fun _ _ _ _ h0 h1 h2 h3 => s.2 _ _ _ _ ((h _ _).mp h0) ((h _ _).mp h1) ((h _ _).mp h2) ((h _ _).mp h3)⟩
  | _ => exact s

/-- What does not write to the memory leaves it as it is. -/
theorem Plan.Shows.same {t' : Trace} (h : ∀ x v, t'.Word x v ↔ t.Word x v) (s : J.Shows c t) : J.Shows c t' := by
  have cell : ∀ {a p}, Cell t a p → Cell t' a p := fun k _ _ _ _ h0 h1 h2 h3 =>
    k _ _ _ _ ((h _ _).mp h0) ((h _ _).mp h1) ((h _ _).mp h2) ((h _ _).mp h3)
  refine ⟨s.command.same h, fun f => cell (s.order f), fun _ _ h1 h2 h3 => (s.lanes _ _ h1 h2 h3).same h, s.free, fun g f e hf h1 h2 h3 => ?_⟩
  obtain ⟨l, h4, h5⟩ := s.input g f e ((h _ _).mp hf) h1 h2 h3
  exact ⟨l, h4, cell h5⟩

theorem Plan.In.same {t' : Trace} (h : ∀ x v, t'.Word x v ↔ t.Word x v) {p : Place} (s : J.In c t p) : J.In c t' p := by
  cases p with
  | command => exact Spot.same h s
  | transfer => obtain ⟨l, h1, h2⟩ := s; exact ⟨l, h1, h2.same h⟩
  | _ => exact s

theorem Live.light {e : Event} (z : c.Sizes) (h : Live c J t) (l : Light e) (k : Trace.Kept (Allows c) (e :: t)) :
    (hardware c.chip).Careful e t ∧ Live c J (e :: t) := by
  have none : ∀ a y, (walk c.chip).Begins (e :: t) (.command a y) → J.In c (e :: t) (.command a y) := by
    rintro a y ⟨-, -, -, r, v, before, e', hr⟩
    cases e'
    obtain ⟨l1, l2, l3, -⟩ := l
    rcases hr with hr | hr | hr
    · exact absurd hr l1
    · exact absurd hr l2
    · exact absurd hr l3
  cases e with
  | store => exact l.elim
  | write r v => exact ⟨l.2.2.2, live_next z k (h.shows.same (t := t) (t' := _ :: t) fun _ _ => .rfl) none fun p f _ => (h.at_ p f).same (t := t) (t' := _ :: t) fun _ _ => .rfl⟩
  | read => exact ⟨trivial, live_next z k (h.shows.same (t := t) (t' := _ :: t) fun _ _ => .rfl) none fun p f _ => (h.at_ p f).same (t := t) (t' := _ :: t) fun _ _ => .rfl⟩
  | load => exact ⟨trivial, live_next z k (h.shows.same (t := t) (t' := _ :: t) fun _ _ => .rfl) none fun p f _ => (h.at_ p f).same (t := t) (t' := _ :: t) fun _ _ => .rfl⟩
  | board => exact ⟨trivial, live_next z k (h.shows.same (t := t) (t' := _ :: t) fun _ _ => .rfl) none fun p f _ => (h.at_ p f).same (t := t) (t' := _ :: t) fun _ _ => .rfl⟩

/-- An action that the controller does not notice. -/
def Slight (a : Action) : Prop := ∀ e, a.event = some e → Light e

theorem Does.slight (z : c.Sizes) {l : List Action} (h : ∀ a ∈ l, Slight a) : Does c J J t l := by
  induction l generalizing t with
  | nil => exact .nil
  | cons a l ih =>
    refine Does.cons ?_ (ih fun b hb => h b (.tail _ hb))
    intro live kept
    have ha := h a (.head _)
    unfold Slight at ha
    unfold added at kept ⊢
    rw [List.filterMap_cons] at kept ⊢
    cases he : a.event with
    | none => exact ⟨id, live⟩
    | some e =>
      rw [he] at kept
      obtain ⟨h1, h2⟩ := live.light z (ha e he) kept
      exact ⟨fun k => ⟨h1, k⟩, h2⟩

/-- One store. -/
theorem Live.stores (z : c.Sizes) (h : Live c J t) {x last : Nat} {ws : List Nat} (k : Trace.Kept (Allows c) (.store x ws last :: t))
    (careful : (hardware c.chip).Careful (.store x ws last) t) (now : J'.Shows c (.store x ws last :: t))
    (in_ : ∀ p, (hardware c.chip).At t p → J.In c t p → J'.In c (.store x ws last :: t) p) :
    (t.Kept (hardware c.chip).Careful → (added [.store x ws last] ++ t).Kept (hardware c.chip).Careful) ∧ Live c J' (added [.store x ws last] ++ t) :=
  ⟨fun k => ⟨careful, k⟩, live_next z k now (fun a y => by rintro ⟨-, -, -, _, _, _, e, _⟩; cases e) fun p f _ => in_ p f (h.at_ p f)⟩

/-- The plan with another state of one lane. -/
def Plan.put (J : Plan) (slot lane : Nat) (g : Stage) (y : Bool) : Plan :=
  { J with turn := fun n l => if n = slot ∧ l = lane then y else J.turn n l
           ring := fun n l => if n = slot ∧ l = lane then g else J.ring n l }

/-- Rings of different lanes are apart. -/
theorem rings_apart {n l n' l' i : Nat} (h : ¬ (n = n' ∧ l = l')) (hl : l < 3) (hl' : l' < 3) (hi : i ≤ links l') :
    c.ring n' l' + 16 * i + 16 ≤ c.ring n l ∨ c.ring n l + 16 * links l + 16 ≤ c.ring n' l' + 16 * i := by
  have := links_pos l
  have := links_pos l'
  unfold Config.ring; omega

theorem ring_cell {n l i : Nat} : c.ring n l + 16 * i = c.base + 16 * (256 * n + 192 + 4 * l + i) := by unfold Config.ring; omega

/-- **A store into the ring of a lane** at which the controller waits. -/
theorem Does.lane (z : c.Sizes) {n l i a b d e last : Nat} (hn : 1 ≤ n ∧ n ≤ c.slots) (hl : l < 3) (hi : i ≤ links l) {g : Stage} {y : Bool}
    (stage : J.ring n l = .idle ∧ i = links l ∨ J.ring n l = .linked ∧ i < links l)
    (now : Live c J t → Rung (.store (c.ring n l + 16 * i) [a, b, d, e] last :: t) (c.ring n l) (links l) g y)
    (spot : ∀ a' y', Spot t (c.ring n l) (links l) (J.ring n l) (J.turn n l) a' y' →
      Spot (.store (c.ring n l + 16 * i) [a, b, d, e] last :: t) (c.ring n l) (links l) g y a' y')
    (free : J.Gives → n = J.slot → ¬ J.Names l) :
    Does c J (J.put n l g y) t [.store (c.ring n l + 16 * i) [a, b, d, e] last] := by
  intro h k
  have slots := z.slots
  have ls := links_pos l
  refine h.stores z k ?_ ?_ ?_
  · rw [ring_cell]
    refine careful_cell z k.2 (by omega) (fun y last f _ => ?_) (fun m y last f => ?_) (fun m h1 h2 _ => by omega) (fun m h1 h2 _ => by omega)
    · obtain ⟨j, hj, e⟩ := (at_prepared z k.2 f).1; omega
    · obtain ⟨⟨m1, m2⟩, lane, j, h3, h4, e⟩ := (at_prepared z k.2 f).1
      obtain ⟨lane', h5, s⟩ := h.at_ _ f
      have := links_pos lane'
      -- The place says which ring it is.
      have place : ∃ j', j' ≤ links lane' ∧ c.base + 16 * (256 * n + 192 + 4 * l + i) = c.ring m lane' + 16 * j' := by
        cases hg : J.ring m lane' <;> simp only [Spot, hg] at s
        · rcases s with s | s
          · exact ⟨0, by omega, by omega⟩
          · exact ⟨_, Nat.le_refl _, s.1.1⟩
        · rcases s with s | s
          · exact ⟨0, by omega, by omega⟩
          · exact ⟨_, Nat.le_refl _, s.1⟩
        · rcases s with ⟨j', s1, s2, -⟩ | s
          · exact ⟨j', s1, s2⟩
          · exact ⟨_, Nat.le_refl _, s.1⟩
      obtain ⟨j', h6, h7⟩ := place
      rw [ring_cell] at h7
      obtain ⟨rfl, rfl⟩ : m = n ∧ lane' = l := by omega
      exact spot_waits (h.shows.lanes _ _ hn.1 hn.2 hl) s ls.1 stage ring_cell.symm
  · have cmd : c.base + 2048 + 32 ≤ c.ring n l + 16 * i := by unfold Config.ring; omega
    refine ⟨h.shows.command.other (by omega), fun full => cell_other (by omega) (h.shows.order full), fun m l' h1 h2 h3 => ?_,
      fun gives l' names => ?_, fun gives flags e' hf h1 h2 h3 => ?_⟩
    · unfold Plan.put; simp only
      split
      · next e' => obtain ⟨rfl, rfl⟩ := e'; exact now h
      · next e' => exact (h.shows.lanes _ _ h1 h2 h3).other (rings_apart e' h3 hl hi)
    · unfold Plan.put; simp only
      rw [ite_eq_right fun e' : J.slot = n ∧ l' = l => free gives e'.1.symm (e'.2 ▸ names)]
      exact h.shows.free gives l' names
    · have ctx : (e' + 1) * c.context ≤ 32 * c.context := Nat.mul_le_mul_right _ (by omega)
      have ctx' : c.context ≤ 64 := by rcases z.context with h | h <;> omega
      have away : c.ring n l + 16 * i + 16 ≤ c.input J.slot ∨ c.input J.slot + 3072 ≤ c.ring n l + 16 * i := by
        unfold Config.ring Config.input; omega
      have hf : Trace.Word (.store (c.ring n l + 16 * i) [a, b, d, e] last :: t) (c.input J.slot + 4) flags := hf
      rw [Trace.word_apart (by simp only [List.length_cons, List.length_nil]; omega)] at hf
      obtain ⟨l', names, cell⟩ := h.shows.input gives flags e' hf h1 h2 h3
      refine ⟨l', names, ?_⟩
      unfold Plan.put; simp only
      rw [ite_eq_right fun e' : J.slot = n ∧ l' = l => free gives e'.1.symm (e'.2 ▸ names)]
      exact cell_other (by omega) cell
  · intro p f s
    cases p with
    | command a' y' => exact Spot.other s (by unfold Config.ring; omega)
    | transfer m a' y' =>
      obtain ⟨l', h1, s⟩ := s
      refine ⟨l', h1, ?_⟩
      unfold Plan.put; simp only
      split
      · next e' => obtain ⟨rfl, rfl⟩ := e'; exact spot _ _ s
      · next e' => exact s.other (rings_apart e' h1 hl hi)
    | _ => exact s

/-- **A store into the command ring** while the controller waits for a command. -/
theorem Does.command (z : c.Sizes) {i a b d e last : Nat} (hi : i ≤ 1) {g : Stage} {y : Bool} {kind slot : Nat}
    (stage : J.stage = .idle ∧ i = 1 ∨ J.stage = .linked ∧ i < 1)
    (now : Live c J t → Rung (.store (c.base + 2048 + 16 * i) [a, b, d, e] last :: t) (c.base + 2048) 1 g y)
    (spot : ∀ a' y', Spot t (c.base + 2048) 1 J.stage J.cycle a' y' →
      Spot (.store (c.base + 2048 + 16 * i) [a, b, d, e] last :: t) (c.base + 2048) 1 g y a' y')
    (new : g = .full → Live c J t → i = 0 ∧ Xhci.kind e = kind ∧ bits e 24 8 = slot ∧ (kind = 11 ∨ kind = 12 ∨ kind = 13 →
      1 ≤ slot ∧ ∀ J' : Plan, J' = { J with stage := .full, cycle := y, kind, slot } →
        (∀ lane, J'.Names lane → J.ring slot lane = .idle) ∧ ∀ flags e, t.Word (c.input slot + 4) flags → 1 ≤ e → e < 32 → bit flags e →
          ∃ lane, J'.Names lane ∧ Cell t (c.input slot + (e + 1) * c.context) fun _ _ d e' =>
            wide (d / 16 * 16) e' = c.ring slot lane ∧ bit d 0 = J.turn slot lane)) :
    Does c J { J with stage := g, cycle := y, kind, slot } t [.store (c.base + 2048 + 16 * i) [a, b, d, e] last] := by
  intro h k
  have slots := z.slots
  have not_full : J.stage ≠ .full := by rcases stage with s | s <;> rw [s.1] <;> decide
  refine h.stores z k ?_ ?_ ?_
  · rw [show c.base + 2048 + 16 * i = c.base + 16 * (128 + i) by omega]
    refine careful_cell z k.2 (by omega) (fun y last f r => ?_) (fun m y last f => ?_) (fun m h1 h2 _ => by omega) (fun m h1 h2 _ => by omega)
    · exact absurd r (spot_waits h.shows.command (h.at_ _ f) (Nat.le_refl _) stage (by omega))
    · obtain ⟨⟨m1, m2⟩, lane, j, h3, h4, e⟩ := (at_prepared z k.2 f).1
      unfold Config.ring at e; omega
  · refine ⟨now h, fun full => ?_, fun m l' h1 h2 h3 => ?_, fun gives => ?_, fun gives => ?_⟩
    · obtain ⟨rfl, h1, h2, -⟩ := new full h
      exact cell_same ⟨h1, h2⟩
    · exact (h.shows.lanes _ _ h1 h2 h3).other (by unfold Config.ring; omega)
    · obtain ⟨full, gives⟩ := gives
      obtain ⟨-, -, -, h1⟩ := new full h
      obtain rfl : g = .full := full
      exact ((h1 gives).2 _ rfl).1
    · obtain ⟨full, gives⟩ := gives
      obtain ⟨-, -, -, h1⟩ := new full h
      obtain rfl : g = .full := full
      intro flags e' hf h2 h3 h4
      have s1 := (h1 gives).1
      have away : c.base + 2048 + 16 * i + 16 ≤ c.input slot := by unfold Config.input; omega
      have hf : Trace.Word (.store (c.base + 2048 + 16 * i) [a, b, d, e] last :: t) (c.input slot + 4) flags := hf
      rw [Trace.word_apart (by simp only [List.length_cons, List.length_nil]; omega)] at hf
      obtain ⟨l', names, cell⟩ := ((h1 gives).2 _ rfl).2 flags e' hf h2 h3 h4
      exact ⟨l', names, cell_other (by simp only; omega) cell⟩
  · intro p f s
    cases p with
    | command a' y' => exact spot _ _ s
    | transfer m a' y' =>
      obtain ⟨l', h1, s⟩ := s
      exact ⟨l', h1, s.other (by unfold Config.ring; omega)⟩
    | input => exact absurd s.1.1 not_full
    | context => exact .inl (s.resolve_right fun s => not_full s.1.1)
    | _ => trivial

/-- **A store into an input context** while no command is at work, or into a device's context that the controller does not have. -/
theorem Does.context (z : c.Sizes) {i a b d e last n : Nat} (hn : 1 ≤ n ∧ n ≤ c.slots)
    (hi : J.stage ≠ .full ∧ 256 * n ≤ i ∧ i < 256 * n + 192 ∨
      ¬ J.held n ∧ ¬ (J.Gives ∧ n = J.slot) ∧ (c.slots + 1) * 256 + 128 * n ≤ i ∧ i < (c.slots + 1) * 256 + 128 * n + 128)
    (hs : J.Gives → 1 ≤ J.slot ∧ J.slot ≤ c.slots) :
    Does c J J t [.store (c.base + 16 * i) [a, b, d, e] last] := by
  intro h k
  have slots := z.slots
  have lanes : ∀ m l, m ≤ c.slots → l < 3 → c.base + 16 * i + 16 ≤ c.ring m l ∨ c.ring m l + 16 * links l + 16 ≤ c.base + 16 * i := by
    intro m l h1 h2
    have := links_pos l
    unfold Config.ring; omega
  refine h.stores z k ?_ ?_ ?_
  · refine careful_cell z k.2 (by omega) (fun y last f _ => ?_) (fun m y last f => ?_) (fun m h1 h2 f => ?_) (fun m h1 h2 f => ?_)
    · obtain ⟨j, hj, e⟩ := (at_prepared z k.2 f).1; omega
    · obtain ⟨⟨m1, m2⟩, lane, j, h3, h4, e⟩ := (at_prepared z k.2 f).1
      unfold Config.ring at e; omega
    · have := (h.at_ _ f).1.1
      rcases hi with hi | hi
      · exact absurd this hi.1
      · omega
    · rcases hi with hi | ⟨h3, h4, h5⟩
      · omega
      · have : m ≠ n := by
          rintro rfl
          exact (h.at_ _ f).elim h3 h4
        omega
  · refine ⟨h.shows.command.other (by omega), fun full => cell_other (by omega) (h.shows.order full), fun m l' h1 h2 h3 =>
      (h.shows.lanes _ _ h1 h2 h3).other (lanes m l' h2 h3), h.shows.free, fun gives flags e' hf h1 h2 h3 => ?_⟩
    have hs := hs gives
    have ctx : (e' + 1) * c.context ≤ 32 * c.context := Nat.mul_le_mul_right _ (by omega)
    have ctx' : c.context ≤ 64 := by rcases z.context with h | h <;> omega
    have away : c.input J.slot + 3072 ≤ c.base + 16 * i := by
      rcases hi with hi | hi
      · exact absurd gives.1 hi.1
      · unfold Config.input; omega
    have hf : Trace.Word (.store (c.base + 16 * i) [a, b, d, e] last :: t) (c.input J.slot + 4) flags := hf
    rw [Trace.word_apart (by simp only [List.length_cons, List.length_nil]; omega)] at hf
    obtain ⟨l', names, cell⟩ := h.shows.input gives flags e' hf h1 h2 h3
    exact ⟨l', names, cell_other (by omega) cell⟩
  · intro p f s
    cases p with
    | command a' y' => exact Spot.other s (by omega)
    | transfer m a' y' =>
      obtain ⟨l', h1, s⟩ := s
      exact ⟨l', h1, s.other (lanes m l' (at_prepared z k.2 f).1.1.2 h1)⟩
    | _ => exact s

end OdoDrive.Xhci
