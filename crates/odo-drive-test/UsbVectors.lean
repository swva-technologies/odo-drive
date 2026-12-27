-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Devices.Spec
import OdoDriveTest.Dice.Spec
import Lean

/-!
# Vectors for hubs, keyboards and mice

Prints what the specification says, as numbers. The numbers are the same on every run.

Each line is a call: first a 1 if the memory is empty before it, or a 0 if it is as the call before left it. Then come
words that are written to it, as pairs of a place and a word, with the call among them. The last ones are the words that
the call changes, given in the same way. All others stay.

The driver's words are a function in the specification. So Lean compiles a definition that gives words as one that takes
a place too, and it computes everything again for each place that is read. With several such steps in a row that takes
forever. `once` therefore makes a copy of each of these definitions whose result is a value of its own. The theorem
`play_is_step` says that nothing else has changed, and Lean's kernel checks it.
-/

open OdoDrive OdoDrive.Usb OdoDrive.Usb.Devices OdoDriveTest

/-- Words that are a value. With one field alone, the compiler would take them for a function again. -/
structure Boxed where
  /-- The words. -/
  words : Words
  /-- Nothing. -/
  other : Nat := 0

/-- A choice of words, as a value. -/
@[macro_inline] def choose (c : Prop) [Decidable c] (a b : Words) : Words :=
  (if c then Boxed.mk a 0 else Boxed.mk b 0).words

theorem choose_is_if : @ite Words = @choose := by
  funext c _ a b
  unfold choose
  split <;> rfl

/-- The places that were written since the last look. -/
@[noinline] unsafe def places : IO.Ref (Array Nat) := unsafeBaseIO (IO.mkRef #[])

/-- What `noted` does when it runs. The compiler may not drop the note, because the answer rests on it. -/
@[noinline] unsafe def notes (a : UInt64) (w : Unit → Boxed) : Boxed :=
  if unsafeBaseIO (places.modifyGet fun all => (all.size, all.push a.toNat)) < 10000 then w () else ⟨fun _ => 0, 0⟩

/-- Notes that a place is written, so that not all have to be looked at after a call. The test compares all words, so it
shows if one is missing. -/
@[implemented_by notes] def noted (_ : UInt64) (w : Unit → Boxed) : Boxed := w ()

section
open Lean Meta Elab Command

/-- The name of a copy. -/
def copied (f : Name) : Name := `copy ++ f

/-- Whether a definition of the specification gives words, and how many arguments it takes. -/
def gives (env : Environment) (f : Name) : Option Nat := do
  guard ((`OdoDrive.Usb.Devices).isPrefixOf f)
  let .defnInfo d ← env.find? f | none
  let result := d.type.getForallBody
  guard (result.isConstOf ``Words)
  return d.type.getNumHeadForalls

/-- The name of the theorem that a copy is the same. -/
def same (f : Name) : Name := `same ++ f

/-- Copies a definition, after those that it uses, and proves that the copy is the same. -/
partial def once (f : Name) : MetaM Unit := do
  let env ← getEnv
  if env.contains (copied f) then return
  let some arity := gives env f | return
  let d ← getConstInfoDefn f
  let uses := d.value.getUsedConstants.filter fun g => (gives env g).isSome
  uses.forM once
  -- What a copy gives, as the function that the specification has.
  let through := fun g => do
    forallBoundedTelescope (← getConstInfo g).type (gives env g) fun ys _ =>
      -- Not the function `Boxed.words`: as an argument, that would be computed later, and again and again.
      mkLambdaFVars ys (mkProj ``Boxed 0 (mkAppN (mkConst (copied g)) ys))
  let (value, proof) ← lambdaBoundedTelescope d.value arity fun xs body => do
    let mut body := body
    let mut proof ← mkEqRefl body
    let mut swaps := #[(mkApp (mkConst ``ite [1]) (mkConst ``Words), mkConst ``choose, mkConst ``choose_is_if)]
    for g in uses do swaps := swaps.push (mkConst g, ← through g, mkConst (same g))
    for (old, new, equal) in swaps do
      let some_ ← withLocalDeclD `g (← inferType old) fun x => do
        mkLambdaFVars #[x] (body.replace fun e => if e == old then some x else none)
      proof ← mkEqTrans proof (← mkCongrArg some_ equal)
      body := some_.beta #[new]
    let whole ← xs.foldrM (init := proof) fun x inner => do mkFunExt (← mkLambdaFVars #[x] inner)
    let mut boxed := mkApp2 (mkConst ``Boxed.mk) (← Core.betaReduce body) (mkNatLit 0)
    if f == ``put then
      boxed := mkApp2 (mkConst ``noted) xs[1]! (← withLocalDeclD `u (mkConst ``Unit) fun u => mkLambdaFVars #[u] boxed)
    return (← mkLambdaFVars xs boxed, whole)
  let type ← forallBoundedTelescope d.type arity fun xs _ => mkForallFVars xs (mkConst ``Boxed)
  addAndCompile <| .defnDecl
    { name := copied f, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  addDecl <| .thmDecl
    { name := same f, levelParams := [], type := ← mkEq (mkConst f) (← through f), value := proof }

run_cmd liftTermElabM (once ``step)
end

/-- One call, by the copy. -/
def play (s : Words) : Boxed := copy.OdoDrive.Usb.Devices.step s

/-- That is what the specification says. -/
theorem play_is_step (s : Words) : (play s).words = step s := (congrFun same.OdoDrive.Usb.Devices.step s).symm

/-- How many words there are. -/
abbrev room : Nat := 1056

/-- A device to play: what it says first, and its configuration. -/
def device (which : Nat) : List Nat × List Nat :=
  let head := fun length count => [9, 2, length, 0, count, 1, 0, 160, 50]
  let boot := fun number protocol packet =>
    [9, 4, number, 0, 1, 3, 1, protocol, 0, 9, 33, 17, 1, 0, 1, 34, 63, 0, 7, 5, 129 + number, 3, packet, 0, 10]
  let hub := [9, 4, 0, 0, 1, 9, 0, 0, 0, 7, 5, 129, 3, 1, 0, 12]
  match which with
  | 0 => ([18, 1, 0, 2, 9, 0, 0, 64], head 25 1 ++ hub)
  | 1 => ([18, 1, 16, 1, 0, 0, 0, 8], head 34 1 ++ boot 0 1 8)
  | 2 => ([18, 1, 0, 2, 0, 0, 0, 8], head 34 1 ++ boot 0 2 4)
  | 3 => ([18, 1, 0, 2, 0, 0, 0, 64], head 59 2 ++ boot 0 1 8 ++ boot 1 2 8)
  -- Something else, and then the same with a length that leads out of it.
  | 4 => ([18, 1, 0, 2, 8, 0, 0, 64], head 18 1 ++ [9, 4, 0, 0, 0, 8, 6, 80, 0])
  | _ => ([18, 1, 0, 2, 0, 0, 0, 64], head 255 2 ++ boot 0 1 8 ++ [0, 5, 130, 3] ++ boot 1 2 8 ++ [40, 4])

/-- Bytes as words, from this place on. -/
def bytes (at_ : Nat) (all : List Nat) : Sparse :=
  (List.range ((all.length + 7) / 8)).map fun i =>
    (at_ + i, (List.range 8).foldl (fun w j => w + all.getD (8 * i + j) 0 * 256 ^ j) 0)

/-- A report of a keyboard or a mouse, mostly of one that is used by a person. -/
def played : Dice (List Nat) := do
  let key : Dice Nat := do if ← rarely 2 then pure 0 else oneOf [4, 5, 6, 7, 224, 1, 57, 255]
  if ← rarely 20 then return (← List.range 8 |>.mapM fun _ => below 256)
  else return [← oneOf [0, 0, 2, 3, 7, 34], ← oneOf [0, 0, 1, 255, 5], ← key, ← key, ← key, ← oneOf [0, 0, 8], 0, 0]

/-- How a hub says that a port is. -/
def portWord : Dice Nat := do
  let change ← oneOf [0, 0, 0, 0x10000, 0x100000, 0x110000, 0x20000]
  return change + (← oneOf [0x503, 0x503, 0x103, 0x303, 0x101, 0x100, 0x111])

/-- What the open work brings: news, and the words that a device sent. -/
def reply (all : Array Nat) (flavor odd : Nat) : Dice Sparse := do
  let n := fun i => all.getD i 0
  let what := n 17
  let free := ((List.range 33).find? fun i => i ≠ 0 && n (960 + i) = 0).getD 1
  let setup := n 20
  let slot := n 18
  let (first, configuration) := device ([0, 1, 2, 0, 3, 4, 0, 5].getD ((slot * 5 + flavor) % 8) 0)
  let sent ← if what ≠ 6 then pure [] else match setup % 65536, setup / 65536 % 65536 with
    | 0x680, 0x100 => pure first
    | 0x680, _ => pure configuration
    | 0x6a0, _ => pure [9, 41, ← oneOf [4, 4, 2, 15, 0, 255], ← oneOf [0, 96], 0, 50, 0, 0]
    | _, _ => pure ((bytes 0 []).map (·.2) ++ (let w := ← portWord; [w % 256, w / 256 % 256, w / 65536, 0]))
  let sent ← if ← rarely (3 * odd) then sent.mapM fun b => do if ← rarely 5 then below 256 else pure b else pure sent
  let moved ← if ← rarely (3 * odd) then below (sent.length + 1) else pure sent.length
  let kind ← if ← rarely (2 * odd) then oneOf [2, 3, 5] else pure 6
  return bytes 896 sent ++ [(48, 2), (49, kind), (50, n 40 + 256 * (← below 1000)), (51, moved), (52, if what = 4 ∧ n 18 = 9 then free else slot)]

/-- The memory of a driver at its start. -/
def fresh : Dice Sparse := do
  let ports ← oneOf [1, 1, 2, 4, 8]
  let perPort := min (32 / ports) (← oneOf [1, 4, 4, 8, 32])
  return [(11, ports), (12, perPort), (13, 0x8000000), (14, ← oneOf [5000000, 5000000, 300000])] ++
    (List.range ports).map fun i => (64 + i, i + 1)

/-- Works something out now. -/
@[noinline] def worked {α : Type} (f : Unit → α) : BaseIO α := return f ()

/-- What `writes` does when it runs. Beside the places that were noted, acts are written, by `tell`. -/
@[noinline] unsafe def looks (all : Array Nat) : Sparse := unsafeBaseIO do
  places.set #[]
  let s ← worked fun _ => play (words all)
  let marked := (← places.get) ++ (Array.range 3).map (32 + ·) ++ (Array.range 32).map (1024 + ·)
  worked fun _ => marked.toList.eraseDups.filterMap fun i =>
    let w := (s.words i).toNat
    if w = all.getD i 0 then none else some (i, w)

/-- The words that a call changes. -/
@[implemented_by looks] def writes (all : Array Nat) : Sparse :=
  (List.range room).filterMap fun i =>
    let w := ((play (words all)).words i).toNat
    if w = all.getD i 0 then none else some (i, w)

/-- The line of a call. -/
def line (empty : Bool) (written changed : Sparse) : List Nat :=
  (if empty then 1 else 0) :: written.numbers ++ changed.numbers

/-- A life of a driver with so many calls. -/
def life (calls : Nat) : Dice (List (List Nat)) := do
  let start ← fresh
  let flavor ← below 8
  let odd ← oneOf [10, 40, 1000, 1000]
  let mut all := start.onto (Array.replicate room 0)
  let mut lines := #[]
  let mut written : Sparse := start
  -- The endpoints that wait for a report.
  let mut listening : List Nat := []
  for i in List.range calls do
    let n := fun i => all.getD i 0
    let mut call : Sparse := []
    if n 35 = 1 ∧ n 17 = 7 then listening := n 40 :: listening
    if i = 0 ∨ n 9 = 0 then call := [(48, 3), (49, 5), (50, 0)]
    else if ← rarely (5 * odd) then
      call := (← oneOf [0, 1, 2, 3, 4]) |> fun what => [(48, what)]
      for place in [49, 50, 51, 52, 896] do
        call := call ++ [(place, ← if ← rarely 3 then full else below 40)]
    else if n 35 = 1 ∧ n 17 ≠ 7 then call ← reply all flavor odd
    else if i < 3 ∨ n 30 = 0 ∧ ((← rarely 12) ∨ n 31 ≥ 2 ^ 63 ∧ (← rarely 2)) then
      call := [(48, 1), (49, ← below (n 11)), (50, ← oneOf [0xe03, 0x203, 0x20e03, 0x603, 0xe03, 0x2a0])]
    else if n 30 = 0 ∧ listening ≠ [] ∧ !(← rarely 3) then
      let key := listening.getD (← below listening.length) 0
      listening := listening.erase key
      let report ← played
      let moved ← if ← rarely 20 then below 9 else pure 8
      let kind ← if ← rarely (2 * odd) then oneOf [3, 5] else pure 6
      call := bytes 896 report ++ [(48, 2), (49, kind), (50, key + 256 * i), (51, moved), (52, 0)]
    else
      let wait ← below 50
      call := [(48, 0), (49, if n 30 = 1 ∨ n 31 ≥ 2 ^ 63 then min (n 0 + wait) (2 ^ 64 - 1) else max (n 0) (n 31))]
      -- Mostly on to a place where there can be something to do, and the round is shorter.
      let busy := (List.range 32).filter fun i => i < n 11 ∨ n (128 + 24 * i) ≠ 0
      if n 3 > 1 ∧ !(← rarely 5) then
        call := [(2, busy.getD (← below busy.length) 0), (3, min (n 3) 5)] ++ call
    all := call.onto all
    let changed := writes all
    lines := lines.push (line (i = 0) (written ++ call) changed)
    written := []
    all := changed.onto all
  return lines.toList

/-- Any memory that is not quite nonsense, and a call. -/
def anything : Dice (List Nat) := do
  let mut m : Sparse := (← fresh) ++ [(0, 1000), (2, ← below 32), (3, ← oneOf [0, 1, 32]), (4, ← below 5), (5, ← below 4), (6, ← below 5),
    (7, 500), (8, 9), (9, ← oneOf [0, 1, 2, 2, 2]), (31, ← oneOf [500, 1500]), (40, ← below 20)]
  for i in List.range 4 do
    let stage ← below 17
    let above := if i = 0 then 1 else 2 ^ i + 1
    m := m ++ [i + 1, above, min i 1, i, stage, 0, i + 1, ← oneOf [1, 2, 3], if i = 0 then 0 else i, 0, ← below 4, 8, ← below 2, 4, 1, 1,
      2 ^ 63 + 2 ^ 35 + 65536 + 256 * (← below 2), 0, ← oneOf [0, 0x40002, 3], ← oneOf [0, 0, 1], ← below 3, 0, ← oneOf [0, 2, 30], ← oneOf [1, 2, 4097]].zipIdx.map
        fun (v, f) => (128 + 24 * i + f, v)
    m := m ++ [(961 + i, i + 1)]
  for _ in List.range (← below 5) do
    let at_ ← match ← below 3 with
      | 0 => below 42
      | 1 => pure (128 + (← below 96))
      | _ => below room
    m := m ++ [(at_, ← match ← below 3 with
      | 0 => full
      | 1 => half
      | _ => below 40)]
  if ← rarely 2 then m := m ++ [(1, ← oneOf [1, 2, 4, 15]), (10, ← oneOf [0, 2, 15])]
  let call ← oneOf [0, 0, 1, 2, 2, 2, 3]
  let numbers ← match call with
    | 0 => pure [← oneOf [900, 1000, 1600, 2 ^ 63]]
    | 1 => pure [← below 5, ← oneOf [0xe03, 0x203, 0x20e03, 0x2a0]]
    | 2 => pure [← oneOf [2, 3, 5, 6, 6, 6, 6], ← oneOf [0, 4, 4, 8, 12, 16, 5, 9, 13, 10, 14, 17, 256], ← oneOf [0, 2, 4, 8, 8, 8, 25, 34, 512, 600], ← below 33]
    | _ => pure [← oneOf [5, 5, 0], ← below 2]
  let data ← match ← below 4 with
    | 0 => played
    | 1 => pure (device (← below 6)).2
    | 2 => pure (device (← below 6)).1
    | _ => do let w ← portWord; pure [w % 256, w / 256 % 256, w / 65536, 0]
  m := m ++ bytes 896 data ++ (call :: numbers).zipIdx.map fun (v, i) => (48 + i, v)
  return line true m (writes (m.onto (Array.replicate room 0)))

/-- Prints them. -/
def main : IO Unit := do
  let all : Dice (List (List Nat)) := do
    let lives ← (List.range 60).mapM fun _ => life 250
    return lives.flatten ++ (← (List.range 3000).mapM fun _ => anything)
  for line in (all.run 2028).1 do
    IO.println (" ".intercalate (line.map toString))
