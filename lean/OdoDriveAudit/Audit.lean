-- SPDX-License-Identifier: MIT
import Lean
import OdoDrive

/-!
# Audit

Elaborating this file fails unless all of this holds, read from Lean's own environment and never
from source text:

* **Axioms.** Every declaration in an `OdoDrive` module rests on `propext`, `Classical.choice` and
  `Quot.sound` at most. That rules out `sorry`, a stray `axiom` and `native_decide`.
* **Imports.** Everything an `OdoDrive` module reaches is `Init`, `Std` or `OdoDrive`.
* **Layers.** What a controller follows (`Hardware`) imports nothing of the layers above it, and
  the promises import only that. A module in no known layer is refused.
* **Coverage.** Every file under `lean/OdoDrive/` is a module this audit loaded.

It also names the lists of promises. The first step that proves one adds the check that it is
proved of the code that runs. `cargo xtask lean` elaborates this file every time, since a cached
build would not notice a new file that nothing imports.
-/

namespace OdoDriveAudit

open Lean Elab Command

/-- The axioms a proof may rest on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The layer of an `OdoDrive` module, or `none` in no known layer. -/
def moduleLayer? : Name → Option Nat
  | `OdoDrive => some 2
  | `OdoDrive.Promises => some 1
  | n => match n.components with
    | `OdoDrive :: `Hardware :: _ => some 0
    | _ => none

/-- The module a source path under `root` names. -/
def moduleOfPath (root path : System.FilePath) : Name :=
  ((path.withExtension "").components.drop root.components.length).foldl
    (fun n c => .str n c) .anonymous

/-- Every axiom that a declaration in `todo` reaches, and every name that cannot be looked up, which is
no allowed axiom either. It reads the terms themselves. -/
partial def axiomsReached (env : Environment) (todo : Array Name) : Array Name := Id.run do
  let mut todo := todo
  let mut seen : NameHashSet := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n
      | axioms := axioms.push n
        continue
    if info matches .axiomInfo _ then axioms := axioms.push n
    for c in info.getUsedConstantsAsSet do
      unless seen.contains c do todo := todo.push c
  return axioms

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut violations : Array String := #[]
  -- Modules come after everything they import, so walking backwards meets every importer before
  -- what it imports.
  let mut reached : NameSet := {}
  let mut decls : Array Name := #[]
  let mut promised : Array Name := #[]
  for i in (List.range names.size).reverse do
    let name := names[i]!
    let data := env.header.moduleData[i]!
    let mine := name.getRoot == `OdoDrive
    unless mine || reached.contains name do continue
    for imp in data.imports do
      reached := reached.insert imp.module
    unless [`Init, `Std, `OdoDrive].contains name.getRoot do
      violations := violations.push s!"{name} is reachable from OdoDrive"
    unless mine do continue
    decls := decls ++ data.constNames
    if name == `OdoDrive.Promises then
      promised := data.constNames.filter fun n =>
        (n matches .str _ "Promise") && isStructure env n
    let some layer := moduleLayer? name
      | violations := violations.push s!"{name} is in no known layer"
        continue
    for imp in data.imports do
      if let some l := moduleLayer? imp.module then
        if l > layer then
          violations := violations.push s!"{name} imports {imp.module} from a higher layer"
  for decl in decls do
    if let some (.axiomInfo _) := env.find? decl then
      violations := violations.push s!"{decl} is an axiom declaration"
  for ax in axiomsReached env decls do
    unless allowedAxioms.contains ax do
      violations := violations.push s!"OdoDrive rests on {ax}"
  if promised.isEmpty then
    violations := violations.push "no promises found: the audit read nothing"
  let src : System.FilePath := "lean"
  for file in (← System.FilePath.walkDir (src / "OdoDrive")).filter (·.extension == some "lean") do
    unless names.contains (moduleOfPath src file) do
      violations := violations.push s!"{file} is not imported from OdoDrive.lean"
  unless violations.isEmpty do
    throwError m!"OdoDrive audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"OdoDrive audit: {decls.size} declarations, standard axioms and imports only; \
    {promised.size} lists of promises stated, none proved yet: {promised.toList}"

end OdoDriveAudit
