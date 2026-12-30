<!-- SPDX-License-Identifier: MIT -->
# The layout of the Lean files

Decision D33 of [the decisions](DECISIONS.md) chose this layout. The audit holds every file of `lean/OdoDrive/` and
`lean/OdoDriveTest/` to it.

## Units

A unit is a directory for one thing that is specified, such as `lean/OdoDrive/Sdhci/Judge/`. It holds up to four files:

| File | Holds | May import |
|---|---|---|
| `Spec.lean` | types, definitions that a person reads, and statements | `Spec` |
| `Impl.lean` | the code that is linked, and only the theorems that it needs to compile, such as bounds | `Spec`, `Impl`, `Refinement` |
| `Refinement.lean` | the proof that the code is the specification | `Spec`, `Impl`, `Refinement` |
| `Theorems.lean` | all other proofs | anything |

- A unit leaves out the files that it has nothing for. `Promises` and what is under `Hardware` have only a `Spec`, except
  `Hardware/Smmu`, whose `Theorems` passes on the lemmas of the package `DmaIsolation`.
- A proof about several units is a unit of its own, with a `Spec` for what it states. `Confined` is one.
- `Hardware` imports nothing of this repository but `Hardware`. It alone imports the package `DmaIsolation` (decision D105),
  whose modules end in a role as these do, under the same rules: `Hardware/Smmu/Spec` imports only `DmaIsolation.Arm.SmmuV3.Spec`.
- A file of more than about 2,000 lines becomes a directory of the same name, with one file for each part. The file
  beside it then only imports the parts, as `Sdhci/Driver/Refinement.lean` does.

## Where a declaration goes

- **A definition that a statement or a proof uses, and that is never linked:** `Spec`, invariants too.
- **A function that is linked, or that a linked one calls:** `Impl`. A core cannot call a definition of a `Spec`.
- **A theorem that `Impl` needs to compile:** beside the code. Every other theorem about the code and its specification
  goes to `Refinement`.
- **A theorem that a promise holds of the specification:** `Theorems`.
- **A tactic macro:** in the file of the proofs that use it. In another file its proofs can fail.
- **None of these:** stop and ask the maintainer. Do not add a fifth kind of file.

Names do not depend on the file. `OdoDrive.Core.Actions.next` is in `Actions/Impl.lean`, and moving a declaration does
not rename it. A specification may be run: the test vectors are made that way.

Two things are no units. `lean/OdoDriveAudit/` holds the audits and `Kept.lean`, the promises that are kept. The scripts
that print test vectors are in `crates/odo-drive-test/`.

## What checks it

| Check | In | Refuses |
|---|---|---|
| The layout | `lean/OdoDriveAudit/Layout.lean`, asked by `Audit.lean` | a module outside of the layout, and an import against the rules |
| The compiled code | `Layout.lean`, asked by `Compiled.lean` | anything linked, or run by an `Impl` definition, that does not come from an `Impl` file |

Both read Lean's own environment and no source text. `cargo xtask lean` runs them, and `cargo xtask gates lean` plants
a fault for each.
