-- SPDX-License-Identifier: MIT
import OdoDrive.Promises

/-!
# A list of actions as words

A driver's core answers with a list of actions. It leaves them as 64-bit words in its own memory, where
the reader finds them, one after the other. This file says how.

| Word | Holds |
|---|---|
| 0 | the place of the next action to read |
| 1 | the first place after the list |
| 2 to 7 | the action that was read last, in parts |
| from 8 on | the actions |

An action has three words, and a descriptor to store has its own words after them. The first word is the
kind (bits 0 to 7), a small number (8 to 31) and a register or a count (32 to 63):

| Kind | Action | Small | Register or count | Second word | Third word |
|---|---|---|---|---|---|
| 1 | `write` | | register | value | |
| 2 | `read` | | register | | |
| 3 | `store` | `last` | how many words | address | |
| 4 | `load` | `first` | how many words | address | |
| 5 | `board` | | register | value | |
| 6 | `clean` | | | address | length |
| 7 | `refresh` | | | address | length |
-/

namespace OdoDrive.Actions

/-- Where the actions begin. The words before them are the reader's. -/
abbrev head : Nat := 8

/-- The most words that a load may ask for: 64 bytes, the largest thing that one of the controllers
writes at once, which is a context of xHCI. -/
abbrev mostLoaded : Nat := 16

/-- The first word of an action. -/
def first (kind small big : Nat) : Nat := kind + 2 ^ 8 * small + 2 ^ 32 * big

/-- An action as words. -/
def encode : Action → List Nat
  | .write r v => [first 1 0 r, v, 0]
  | .read r => [first 2 0 r, 0, 0]
  | .store a ws last => first 3 last ws.length :: a :: 0 :: ws
  | .load a count f => [first 4 f count, a, 0]
  | .board r v => [first 5 0 r, v, 0]
  | .clean s => [first 6 0 0, s.start, s.length]
  | .refresh s => [first 7 0 0, s.start, s.length]

/-- An action that has room in its words, and that the Rust part can carry out: registers, their values
and the words of a descriptor have 32 bits, addresses have 64, and the word that comes first or
last is one of the descriptor's. -/
def Fits : Action → Prop
  | .write r v | .board r v => r < 2 ^ 32 ∧ v < 2 ^ 32
  | .read r => r < 2 ^ 32
  | .store a ws last => a < 2 ^ 64 ∧ ws.length < 2 ^ 24 ∧ last < ws.length ∧ ∀ w ∈ ws, w < 2 ^ 32
  | .load a count f => a < 2 ^ 64 ∧ count ≤ mostLoaded ∧ f < count
  | .clean s | .refresh s => s.start < 2 ^ 64 ∧ s.length < 2 ^ 64

/-- The first action in some words, and the words after it. `none` if there is none. -/
def decode : List Nat → Option (Action × List Nat)
  | h :: a :: b :: rest =>
    let small := h / 2 ^ 8 % 2 ^ 24
    let big := h / 2 ^ 32
    match h % 2 ^ 8 with
    | 1 => some (.write big a, rest)
    | 2 => some (.read big, rest)
    | 3 => if big ≤ rest.length then some (.store a (rest.take big) small, rest.drop big) else none
    | 4 => some (.load a big small, rest)
    | 5 => some (.board big a, rest)
    | 6 => some (.clean ⟨a, b⟩, rest)
    | 7 => some (.refresh ⟨a, b⟩, rest)
    | _ => none
  | _ => none

/-- What the reader finds. -/
inductive Found where
  /-- An action. -/
  | action (a : Action)
  /-- The list is over. -/
  | over
  /-- What is there is no list. No core leaves such words. -/
  | bad

/-- The words of a memory from one place up to another. -/
def between (words : Nat → UInt64) (from_ to : Nat) : List Nat :=
  (List.range' from_ (to - from_)).map fun i => (words i).toNat

/-- What the reader has to answer, on any memory of this size: what it finds, and where the action after
it is. -/
def read (size : Nat) (words : Nat → UInt64) : Found × Nat :=
  let here := (words 0).toNat
  let past := (words 1).toNat
  if size < head then (.bad, here)
  else if here = past then (.over, here)
  else if head ≤ here ∧ here ≤ past ∧ past ≤ size then
    match decode (between words here past) with
    | some (a, rest) => (.action a, past - rest.length)
    | none => (.bad, here)
  else (.bad, here)

/-- All actions in some words, one after the other. -/
def decodeAll : Nat → List Nat → List Action
  | 0, _ => []
  | n + 1, words => match decode words with
    | some (a, rest) => a :: decodeAll n rest
    | none => []

/-- The list that a memory of this size holds, if what is there is one. -/
def listIn (size : Nat) (words : Nat → UInt64) : Option (List Action) :=
  let here := (words 0).toNat
  let past := (words 1).toNat
  if head ≤ here ∧ here ≤ past ∧ past ≤ size then
    some (decodeAll (past - here) (between words here past))
  else none

/-! ## What was written is what is read -/

theorem first_parts {kind small big : Nat} (h1 : kind < 2 ^ 8) (h2 : small < 2 ^ 24) :
    first kind small big % 2 ^ 8 = kind ∧ first kind small big / 2 ^ 8 % 2 ^ 24 = small ∧
      first kind small big / 2 ^ 32 = big := by
  unfold first; omega

/-- An action that fits is read back as it was written, whatever comes after it. -/
theorem decode_encode (a : Action) (h : Fits a) (rest : List Nat) :
    decode (encode a ++ rest) = some (a, rest) := by
  cases a with
  | store a ws last =>
    obtain ⟨-, h1, h2, -⟩ := h
    obtain ⟨e1, e2, e3⟩ := first_parts (kind := 3) (small := last) (big := ws.length) (by decide) (by omega)
    simp only [encode, List.cons_append, decode, e1, e2, e3]
    simp
  | load a count f =>
    obtain ⟨-, h1, h2⟩ := h
    unfold mostLoaded at h1
    obtain ⟨e1, e2, e3⟩ := first_parts (kind := 4) (small := f) (big := count) (by decide) (by omega)
    simp only [encode, List.cons_append, List.nil_append, decode, e1, e2, e3]
  | write r _ | read r | board r _ =>
    simp [encode, decode, first, Nat.add_mul_div_left,
      show ∀ k n, k < 2 ^ 8 → (k + 2 ^ 32 * n) % 2 ^ 8 = k by omega]
  | clean _ | refresh _ => simp [encode, decode, first]

theorem encode_length_pos (a : Action) : 3 ≤ (encode a).length := by
  cases a <;> simp [encode]

/-- A list is read back as it was written. -/
theorem decodeAll_encode (l : List Action) (h : ∀ a ∈ l, Fits a) (n : Nat) (hn : (l.flatMap encode).length ≤ n) :
    decodeAll n (l.flatMap encode) = l := by
  induction l generalizing n with
  | nil => cases n <;> rfl
  | cons a l ih =>
    rw [List.flatMap_cons] at hn ⊢
    have := encode_length_pos a
    rw [List.length_append] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [decodeAll, decode_encode a (h a (.head _))]
      simp only
      rw [ih (fun b hb => h b (.tail _ hb)) n (by omega)]

end OdoDrive.Actions
