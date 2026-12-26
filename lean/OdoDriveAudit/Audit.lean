-- SPDX-License-Identifier: MIT
import Lean
import OdoDrive
import OdoDriveAudit.Kept

/-!
# Audit

Elaborating this file fails unless all of this holds, read from Lean's own environment and never
from source text:

* **Axioms.** Every declaration in an `OdoDrive` module rests on `propext`, `Classical.choice` and
  `Quot.sound` at most. That rules out `sorry`, a stray `axiom` and `native_decide`.
* **Imports.** Everything an `OdoDrive` module reaches is `Init`, `Std` or `OdoDrive`.
* **Layers.** What a controller follows (`Hardware`) imports nothing of the layers above it. The
  promises and the specifications import only that and each other, so none can be written in
  terms of the code that runs or of what is proved about it. A module in no known layer is refused.
* **Coverage.** Every file under `lean/OdoDrive/` is a module this audit loaded.

* **Promises.** A theorem in `OdoDriveAudit.Kept` states a whole list of promises and assumes nothing. One
  about a core is about the code that runs: `running` and `rounds` name the exported function, and
  `specification` reaches no core. Every exported function of `OdoDrive` has such a theorem.

It also says which lists of promises are still open. `cargo xtask lean` elaborates this file every time, since a cached
build would not notice a new file that nothing imports.
-/

namespace OdoDriveAudit

open Lean Elab Command

/-- The axioms a proof may rest on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The layer of an `OdoDrive` module, or `none` in no known layer. -/
def moduleLayer? : Name → Option Nat
  | `OdoDrive => some 4
  | `OdoDrive.Promises => some 1
  | n => match n.components with
    | `OdoDrive :: `Hardware :: _ => some 0
    | `OdoDrive :: `Spec :: _ => some 1
    | `OdoDrive :: `Theorems :: _ => some 2
    | `OdoDrive :: `Core :: _ => some 2
    | `OdoDrive :: `Refinement :: _ => some 3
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

/-- Whether a term reaches something that a module of a core defines. -/
partial def reachesCore (env : Environment) (term : Expr) : Bool :=
  let rec visit (decl : Name) : StateM NameSet Bool := do
    if (← get).contains decl then return false
    modify (·.insert decl)
    let some i := env.getModuleIdxFor? decl | return true
    let home := env.header.moduleNames[i]!
    if (`OdoDrive.Core).isPrefixOf home then return true
    unless home.getRoot == `OdoDrive do return false
    let some info := env.find? decl | return true
    let own := info.type.getUsedConstants ++ (info.value?.map (·.getUsedConstants)).getD #[]
    own.anyM visit
  (term.getUsedConstants.anyM visit |>.run {}).1

/-- What is wrong with a theorem of `Kept`, or the exported functions that it is about. -/
def judgeKept (env : Environment) (promised : Array Name) (t : TheoremVal) :
    Except String (Name × Array Name) := do
  let type := t.type.consumeMData
  if type.isForall then throw s!"{t.name} rests on an assumption"
  let some list := type.getAppFn.constName? | throw s!"{t.name} is not about a list of promises"
  unless promised.contains list do throw s!"{t.name} is not about a list of promises"
  if list != ``OdoDrive.Core.Promise then return (list, #[])
  let some core := (type.getAppArgs.back?.bind (·.constName?)).bind env.find?
    | throw s!"{t.name} does not name its core"
  let some value := core.value? | throw s!"{core.name} has no value"
  unless value.isAppOfArity ``OdoDrive.Core.mk 7 do throw s!"{core.name} is not written out"
  let fields := value.getAppArgs
  if reachesCore env fields[3]! then throw s!"the specification of {core.name} reaches a core"
  let exportedIn (e : Expr) := e.getUsedConstants.filter (isExport env)
  let running := exportedIn fields[4]!
  if running.isEmpty then throw s!"{core.name} does not run an exported function"
  unless running.all (exportedIn fields[5]!).contains do
    throw s!"the rounds of {core.name} are not those of the function that runs"
  return (list, running)

run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut violations : Array String := #[]
  -- Modules come after everything they import, so walking backwards meets every importer before
  -- what it imports.
  let mut reached : NameSet := {}
  let mut decls : Array Name := #[]
  let mut promised : Array Name := #[]
  let mut theorems : Array TheoremVal := #[]
  for i in (List.range names.size).reverse do
    let name := names[i]!
    let data := env.header.moduleData[i]!
    if name == `OdoDriveAudit.Kept then
      decls := decls ++ data.constNames
      theorems := data.constNames.filterMap fun decl => match env.find? decl with
        | some (.thmInfo t) => some t
        | _ => none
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
  let mut kept : NameSet := {}
  let mut running : Array Name := #[]
  for t in theorems do
    match judgeKept env promised t with
    | .ok (list, functions) =>
      kept := kept.insert list
      running := running ++ functions
    | .error why => violations := violations.push why
  let exported := decls.filter (isExport env)
  if exported.isEmpty then
    violations := violations.push "no exported core found: the audit read nothing"
  for decl in exported do
    unless running.contains decl do
      violations := violations.push s!"{decl} is exported, and no theorem in Kept is about it"
  if promised.isEmpty then
    violations := violations.push "no promises found: the audit read nothing"
  let src : System.FilePath := "lean"
  for file in (← System.FilePath.walkDir (src / "OdoDrive")).filter (·.extension == some "lean") do
    unless names.contains (moduleOfPath src file) do
      violations := violations.push s!"{file} is not imported from OdoDrive.lean"
  unless violations.isEmpty do
    throwError m!"OdoDrive audit failed:\n{"\n".intercalate violations.toList}"
  logInfo m!"OdoDrive audit: {decls.size} declarations, standard axioms and imports only; \
    Proved cores: {running.toList}. \
    Lists of promises with nothing that keeps them yet: {promised.toList.filter (!kept.contains ·)}"

end OdoDriveAudit
