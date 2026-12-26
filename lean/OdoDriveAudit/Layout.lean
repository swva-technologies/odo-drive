-- SPDX-License-Identifier: MIT
import Lean

/-!
# The layout of the Lean files

What `OdoDriveAudit.Audit` and `OdoDriveAudit.Compiled` hold modules to. Everything here reads Lean's own
environment and never source text.

A unit is a directory for one thing that is specified. It has up to four files: `Spec` says what the
thing does, `Impl` is the code that is linked, `Refinement` proves that the code is the specification, and
`Theorems` has all other proofs. A file that is too long becomes a directory of the same name, and the file
beside that directory then only imports what is in it. The rules are in decision D33.
-/

namespace OdoDriveAudit

open Lean

/-- What a module is for. -/
inductive Role where
  /-- What something does, and what is promised of it. -/
  | spec
  /-- The code that is linked. -/
  | impl
  /-- The proof that the code is the specification. -/
  | refinement
  /-- Everything else that is proved. -/
  | theorems
  deriving BEq, Repr

/-- The role that a part of a module's name stands for. -/
def roleNamed? : Name → Option Role
  | `Spec => some .spec
  | `Impl => some .impl
  | `Refinement => some .refinement
  | `Theorems => some .theorems
  | _ => none

/-- The libraries that are made of units. -/
def unitLibraries : List Name := [`OdoDrive, `OdoDriveTest]

/-- The modules that do not lie in a unit yet, with their roles. A module leaves this list when it moves, and
none may be added. The audit refuses an entry that is no longer there. -/
def notMoved : List (Name × Role) :=
  [(`OdoDrive.Hardware.Bus, .spec), (`OdoDrive.Hardware.Sdhci, .spec), (`OdoDrive.Hardware.Xhci, .spec),
   (`OdoDrive.Hardware.Gem, .spec), (`OdoDrive.Promises, .spec),
   (`OdoDrive.Spec.Sdhci, .spec), (`OdoDrive.Spec.SdhciJudge, .spec), (`OdoDrive.Spec.SdhciWords, .spec),
   (`OdoDrive.Core.Sdhci, .impl),
   (`OdoDrive.Refinement.SdhciWords, .refinement), (`OdoDrive.Refinement.SdhciSteps, .refinement),
   (`OdoDrive.Refinement.SdhciLoops, .refinement), (`OdoDrive.Refinement.SdhciRequests, .refinement),
   (`OdoDrive.Refinement.SdhciHears, .refinement), (`OdoDrive.Refinement.SdhciJudge, .refinement),
   (`OdoDrive.Refinement.Sdhci, .refinement),
   (`OdoDrive.Theorems.SdhciRules, .theorems), (`OdoDrive.Theorems.SdhciTrace, .theorems),
   (`OdoDrive.Theorems.SdhciJobs, .theorems), (`OdoDrive.Theorems.SdhciSubmit, .theorems),
   (`OdoDrive.Theorems.SdhciJudge, .theorems), (`OdoDrive.Theorems.Sdhci, .theorems)]

/-- The role of a module, or `none` if it lies outside of the layout: after the library come the directories of
the unit, then the role, and at most one part of a file that became a directory. -/
def roleOf? (module : Name) : Option Role :=
  if let some role := notMoved.lookup module then some role
  else match module.components with
    | library :: unit :: rest =>
      if !unitLibraries.contains library || (roleNamed? unit).isSome then none
      else match rest.dropWhile fun part => (roleNamed? part).isNone with
        | [role] => roleNamed? role
        | [role, part] => if (roleNamed? part).isSome then none else roleNamed? role
        | _ => none
    | _ => none

/-- Whether a module with the first role may import one with the second. -/
def Role.mayImport : Role → Role → Bool
  | .spec, other => other == .spec
  | .theorems, _ => true
  | _, other => other != .theorems

/-- Whether a module says what a controller follows. It rests on nothing else of this repository. -/
def isHardware (module : Name) : Bool := (`OdoDrive.Hardware).isPrefixOf module

/-- What is wrong with where the modules lie and with what they import. -/
def layoutFaults (env : Environment) : Array String := Id.run do
  let mut faults : Array String := #[]
  let modules := env.header.moduleNames.zip env.header.moduleData
  for (name, _) in notMoved do
    unless env.header.moduleNames.contains name do
      faults := faults.push s!"{name} has moved, so it has to leave the list of those that have not"
  for (name, data) in modules do
    unless unitLibraries.contains name.getRoot do continue
    -- The root of the library imports every module and has nothing of its own.
    if name == `OdoDrive then
      unless data.constNames.isEmpty do faults := faults.push s!"{name} may only import"
      continue
    let some role := roleOf? name
      | faults := faults.push s!"{name} lies outside of the layout"
        continue
    -- The file beside a directory of the same name.
    if modules.any fun (other, _) => other != name && name.isPrefixOf other then
      unless data.constNames.isEmpty && data.imports.all fun i => i.module == `Init || i.module.getPrefix == name do
        faults := faults.push s!"{name} may only import its own parts"
    for imported in data.imports.map (·.module) do
      unless unitLibraries.contains imported.getRoot do continue
      if isHardware name && !isHardware imported then
        faults := faults.push s!"{name} imports {imported}, which is not about hardware"
      match roleOf? imported with
      | some other =>
        unless role.mayImport other do
          faults := faults.push s!"{name} may not import {imported}"
      | none => faults := faults.push s!"{name} imports {imported}, which lies outside of the layout"
  return faults

/-- The role of the module that has a declaration, or a function that the compiler made. -/
def homeRole? (env : Environment) (decl : Name) : Option Role := do
  let i ← env.getModuleIdxFor? decl
  roleOf? (← env.header.moduleNames[i.toNat]?)

/-- Whether a declaration is one of this repository's units. -/
def isOurs (env : Environment) (decl : Name) : Bool :=
  match env.getModuleIdxFor? decl with
  | some i => env.header.moduleNames[i.toNat]?.any fun home => unitLibraries.contains home.getRoot
  | none => false

/-- What is wrong with where linked code lies. `linked` are the compiled functions that the exported ones reach.
The compiler can build a small function into its caller, and then it is not among them. So every definition of an
`Impl` module is read too, and what it uses and has code of its own has to be from an `Impl` module. -/
def homeFaults (env : Environment) (linked : List Name) : List String := Id.run do
  let mut faults : List String := []
  for f in linked do
    unless homeRole? env f == some .impl do
      faults := s!"{f} is linked, and does not lie in an Impl module" :: faults
  for (home, data) in env.header.moduleNames.zip env.header.moduleData do
    unless roleOf? home == some .impl do continue
    for (decl, info) in data.constNames.zip data.constants do
      unless (IR.findEnvDecl env decl).isSome do continue
      let some value := info.value? | continue
      for used in value.getUsedConstants do
        if isOurs env used && (IR.findEnvDecl env used).isSome && homeRole? env used != some .impl then
          faults := s!"{decl} runs {used}, which does not lie in an Impl module" :: faults
  return faults

end OdoDriveAudit
