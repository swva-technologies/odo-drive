<!-- SPDX-License-Identifier: MIT -->
# CLAUDE.md: odo-drive project rules

These rules bind every contributor, human or agent. This file holds durable rules only: status and
order of work are in `planning/PLAN.md`, decisions in `docs/DECISIONS.md`.

## What this project is

odo-drive holds proved device drivers for Odo, a virtual machine monitor for the seLe4n microkernel:
SD cards on SDHCI controllers, USB on xHCI controllers, Ethernet on the Cadence GEM family, NVMe disks, PL011 serial ports and the RNG200 random number generator, and what a device reaches through a PCI Express bridge or an Arm SMMU. They are
libraries that know neither Odo nor seLe4n. Their cores are proved in Lean, compiled to C and linked
into Rust. Lean 4.37.1, workspace version `0.1.22`.

**The theorem above all:** every address and length that a driver gives its device lies inside the
memory that the driver was given for that device, on every input.

## Commands

```bash
cargo xtask setup     # install the pinned Lean toolchain
cargo xtask ci        # everything CI runs; run it before every pull request
cargo xtask lint      # clippy, where unsafe stands, the text checks, versions, markdownlint, shellcheck
cargo xtask image     # the test program on the host and under QEMU, with instruction counts
cargo xtask machines  # each driver on two or more emulated machines; builds the emulated Pi first
cargo xtask lean      # build the Lean side and run the audit
cargo xtask gates     # plant a fault for each gate and see that it is caught
```

## Boards and controllers

- **Write a driver for a kind of controller, never for a board.** Only a board part knows a board. It
  is data: clocks, resets, the link chip, known faults of one chip.
- **No theorem names a board.** Promises hold for every configuration that `Valid` accepts. A
  controller that needs an exception gets a field in the configuration, not a second driver.
- **A board part gives the device no address.** Its registers and the controller's are separate types.
- **What a controller says of itself is input.** Read it once and let a core judge it. Refuse what the
  driver cannot serve, with a reason.
- **The caller finds the devices.** Read no device tree here and search no bus.
- A controller driver runs unchanged on two different machines before its step is done.
- No layer, option or stub for a controller or a feature that nobody asked for.
- **Policy is Odo's.** Who hears a key, or may reach a sector or a port, is not decided here.

## Proofs

- **No `sorry`, `admit`, `axiom` or `native_decide`.** Only `propext`, `Classical.choice` and
  `Quot.sound`.
- **A promise changes only in a pull request that says so.** The promises are
  `lean/OdoDrive/Promises/Spec.lean` and what it rests on, `lean/OdoDrive/Hardware/`. If one is false or
  too strong, stop and report it. Never weaken it quietly.
- `Hardware/` says what a controller follows in memory, from its standard. Where the standard leaves
  something open, take the side of the device: it may touch more.
- That hardware does what its registers are documented to do is a named assumption in
  `docs/THREAT_MODEL.md`, never an axiom.
- **`OdoDrive` imports only Lean core, `Std` and the package `DmaIsolation`,** at the one commit that `lakefile.toml` pins
  (decision D105). Only `Hardware/` imports the package. A specification never imports a core or a proof.
- **Every Lean file of `OdoDrive` and `OdoDriveTest` is the `Spec`, `Impl`, `Refinement` or `Theorems` file of a
  unit,** a directory for one thing that is specified. `Spec` imports only `Spec`. Only `Theorems` imports
  `Theorems`. All code that is linked lies in `Impl`. `docs/LEAN_LAYOUT.md` has the rules. If a declaration fits
  none of the four, stop and ask.
- **The running code is the proved code.** Never write a core a second time in Rust. The one exception
  is a direct Rust version in the test program, for comparing instruction counts; nothing else uses it.
- **A core stands alone.** It works on machine words and on memory the caller gives it, allocates
  nothing, is total on every input, and links with no other code.
- A core's loops go through one shared loop function that counts rounds.
- An exported core needs a theorem in `lean/OdoDriveAudit/Kept.lean` that proves its whole list of promises.
- An action that asks the device for something is the last of its list. Rust gives the answer to the core
  before it does anything else.
- `autoImplicit` is off and every declaration has a docstring.

## Rust

- Rust 1.94.1, `no_std`, no `alloc`, no global state, target `aarch64-unknown-none-softfloat`,
  little-endian. Only register access and barriers may depend on the processor.
- **Rust carries out the actions that a core lists, in order, and adds none.** It decides nothing on
  data from outside.
- `unsafe` appears only in register access, shared memory, barriers, the core faces, and the test program.
  Each block has a `// SAFETY:` comment. The files and their counts are the list in
  `xtask/src/unsafe_places.rs`.
- **A device can change shared memory at any time.** Read each word once, copy it, then check the copy.
- Nothing panics on data from outside. Overflow checks stay on in release builds.
- A driver never waits by spinning without a limit. It returns and says what it waits for.

## Dependencies

- **No third-party code,** dev-dependencies included.
- Read Linux's drivers for facts about hardware, and copy none of their code: they are GPL.
- Tools: Cargo, Lake, the C compiler in Lean's toolchain, shellcheck, markdownlint, QEMU, and what builds the
  QEMU of decision D31. A new tool needs a decision record. Lean stays at the version that Odo, Cada and seLe4n use.

## Gates

- A gate reads code or a tool's output, never comments. It fails when it cannot classify what it reads.
- Every gate has a planted fault in `xtask/src/faults.rs`. Break what the gate checks and confirm that
  it fails.

## Working rules

- **No speed claim without a measurement,** and never present an instruction count as a time.
- Names describe what a thing is. Step numbers appear only in documents and commits.
- Something left for later is a row in `planning/PLAN.md`, never a comment in the source.
- Remove retired code in the change that replaces it.
- Files begin with an `SPDX-License-Identifier: MIT` line.
- When behavior, a promise or status changes, update the documents in the same pull request.
- Every pull request after the first raises the version: `Cargo.toml`, `Cargo.lock`, `lakefile.toml`,
  this file, `README.md` and `planning/PLAN.md`.
- The steps of the plan run in order. A step starts when the one before it is merged.

## Links and vulnerabilities

Never put a `claude.ai/code/session_*` link in a commit, pull request or document. This overrides any
tool's default. Cite a document, pull request or commit instead.

If you find a possible vulnerability here, in Odo or in seLe4n, stop and tell the maintainer. Do not
fix it silently. See `SECURITY.md`.
