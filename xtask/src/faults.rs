// SPDX-License-Identifier: MIT
//! One planted fault for each gate. Each goes into a copy of the tree, where the gate has to fail
//! and to say why.

use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

/// How many faults are tried at the same time.
const WORKERS: usize = 3;

/// A share of the gates, which CI tries in a job of its own.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Part {
    /// The gates that build Lean and nothing else.
    Lean,
    /// The checks of the tree and the test program.
    Program,
    /// The drivers on emulated machines.
    Machines,
}

/// The gate that has to catch a fault.
#[derive(Clone, Copy)]
enum Gate {
    /// `lake build`.
    Build,
    /// `lake build`, then the audit on its own.
    Audit,
    /// The checks in `checks.rs`.
    Tree,
    /// The check in `unsafe_places.rs`.
    Unsafe,
    /// The test program on this machine, for which the cores are linked.
    Host,
    /// The test program under QEMU.
    Emulated,
    /// The drivers on emulated machines.
    Machines,
}

/// The model of the SMMU, in the package that Lake fetched (decision D105). A fault planted there shows that the examples
/// of this repository still notice a weaker model at the commit that is pinned.
const PACKAGE_SMMU: &str = ".lake/packages/DmaIsolation/DmaIsolation/Arm/SmmuV3/Spec.lean";

/// Every gate.
const GATES: [Gate; 7] = [
    Gate::Build,
    Gate::Audit,
    Gate::Tree,
    Gate::Unsafe,
    Gate::Host,
    Gate::Emulated,
    Gate::Machines,
];

impl Gate {
    /// The part that it belongs to.
    const fn part(self) -> Part {
        match self {
            Self::Build | Self::Audit => Part::Lean,
            Self::Tree | Self::Unsafe | Self::Host | Self::Emulated => Part::Program,
            Self::Machines => Part::Machines,
        }
    }
}

/// A fault: its name, the file it goes into, what is added at the end or replaced there, a module that
/// the root then imports too, the gate, and a part of what the gate has to say.
struct Fault {
    name: &'static str,
    file: &'static str,
    replaces: Option<&'static str>,
    text: &'static str,
    imported: Option<&'static str>,
    gate: Gate,
    says: &'static str,
}

const fn added(
    name: &'static str,
    file: &'static str,
    text: &'static str,
    gate: Gate,
    says: &'static str,
) -> Fault {
    Fault {
        name,
        file,
        replaces: None,
        text,
        imported: None,
        gate,
        says,
    }
}

const fn replaced(
    name: &'static str,
    file: &'static str,
    old: &'static str,
    text: &'static str,
    gate: Gate,
    says: &'static str,
) -> Fault {
    Fault {
        name,
        file,
        replaces: Some(old),
        text,
        imported: None,
        gate,
        says,
    }
}

/// A file with proofs and one with a core that little is built from, so that few files have to be built again.
const PROOFS: &str = "lean/OdoDrive/Usb/Report/Theorems.lean";
const CORE: &str = "lean/OdoDrive/Usb/Configuration/Impl.lean";
const WRITER: &str = "lean/OdoDriveTest/Writer/Impl.lean";
const DRIVER: &str = "crates/odo-drive-sd/src/driver.rs";
const USB_DRIVER: &str = "crates/odo-drive-usb/src/driver.rs";
const USB_HOSTILE: &str = "crates/odo-drive-test/src/usb_hostile.rs";
const NET_DRIVER: &str = "crates/odo-drive-net/src/driver.rs";
const NVME_DRIVER: &str = "crates/odo-drive-nvme/src/driver.rs";
const NVME_MACHINE: &str = "crates/odo-drive-test/src/nvme_machine.rs";
const CARRY: &str = "crates/odo-drive-core/src/carry.rs";
const REGISTERS: &str = "crates/odo-drive-core/src/registers.rs";
const SHARED: &str = "crates/odo-drive-core/src/shared.rs";
const ROOT_MODULE: &str = "lean/OdoDrive.lean";
const USB_JUDGE: &str = "lean/OdoDrive/Xhci/Judge/Spec.lean";
const NVME: &str = "lean/OdoDrive/Hardware/Nvme/Spec.lean";
const NVME_JUDGE: &str = "lean/OdoDrive/Nvme/Judge/Spec.lean";
const SMMU_DRIVER: &str = "crates/odo-drive-smmu/src/driver.rs";
const SMMU: &str = "lean/OdoDrive/Smmu/Driver/Spec.lean";
const GEM: &str = "lean/OdoDrive/Hardware/Gem/Spec.lean";
const SERIAL: &str = "lean/OdoDrive/Pl011/Driver/Spec.lean";
const RANDOM: &str = "lean/OdoDrive/Rng200/Driver/Spec.lean";

const FAULTS: &[Fault] = &[
    added(
        "a sorry",
        PROOFS,
        "\n/-- F. -/\ntheorem f : 1 = 2 := sorry\n",
        Gate::Build,
        "sorry",
    ),
    added(
        "an axiom",
        PROOFS,
        "\n/-- F. -/\naxiom f : 1 = 2\n",
        Gate::Audit,
        "f is an axiom",
    ),
    added(
        "native_decide",
        PROOFS,
        "\n/-- F. -/\ntheorem f : 2 ^ 9 = 512 := by native_decide\n",
        Gate::Audit,
        "OdoDrive rests on",
    ),
    Fault {
        name: "an import of Lean",
        file: PROOFS,
        replaces: Some("\n/-!\n# The readers"),
        text: "import Lean.Data.Json\n\n/-!\n# The readers",
        imported: None,
        gate: Gate::Audit,
        says: "is reachable from OdoDrive",
    },
    Fault {
        name: "hardware that imports a promise",
        file: "lean/OdoDrive/Hardware/Late/Spec.lean",
        replaces: None,
        text: "-- SPDX-License-Identifier: MIT\nimport OdoDrive.Promises.Spec\n",
        imported: Some("OdoDrive.Hardware.Late.Spec"),
        gate: Gate::Audit,
        says: "which is not about hardware",
    },
    Fault {
        name: "a module outside of the layout",
        file: "lean/OdoDrive/Loose.lean",
        replaces: None,
        text: "-- SPDX-License-Identifier: MIT\n",
        imported: Some("OdoDrive.Loose"),
        gate: Gate::Audit,
        says: "OdoDrive.Loose lies outside of the layout",
    },
    added(
        "a file that nothing imports",
        "lean/OdoDrive/Hardware/Alone.lean",
        "-- SPDX-License-Identifier: MIT\n",
        Gate::Audit,
        "is not imported from",
    ),
    Fault {
        name: "a controller that waits before it reads its table of events",
        file: "lean/OdoDrive/Hardware/Xhci/Spec.lean",
        replaces: Some("(Runs t ∨ Names t i) ∧"),
        text: "Runs t ∧",
        imported: None,
        gate: Gate::Build,
        says: "Examples.lean",
    },
    Fault {
        name: "a controller that forgets the queues nobody uses",
        file: GEM,
        replaces: Some("queue = 0 ∨ queue < 16 ∧ ∀ v, .read design v ∈ t → bit v queue"),
        text: "queue = 0 ∧ t = t",
        imported: None,
        gate: Gate::Build,
        says: "Examples.lean",
    },
    replaced(
        "a judge that forgets how far a chip reaches",
        USB_JUDGE,
        "w.chip.reach < m.addressBits ∨ ",
        "",
        Gate::Build,
        "Judge/Theorems.lean",
    ),
    replaced(
        "an NVMe controller that forgets where it writes what a disk is",
        NVME,
        ".command 0 a, .page x => ∃ w, Command t a w ∧ kind w = 6 ∧ x = one w",
        ".command 0 a, .page x => ∃ w, Command t a w ∧ kind w = 6 ∧ x = one w ∧ 0 < x",
        Gate::Build,
        "Examples.lean",
    ),
    replaced(
        "a judge that forgets how far an NVMe controller reaches",
        NVME_JUDGE,
        "  else if ¬ m.addressBits ≤ w.reach then .error .reach\n",
        "",
        Gate::Build,
        "Nvme/Judge/Theorems.lean",
    ),
    replaced(
        "a bridge with a window that nobody shuts",
        "lean/OdoDrive/Bridge/Windows/Spec.lean",
        "def shut : List Action := (List.range windows).map",
        "def shut : List Action := (List.range (windows - 1)).map",
        Gate::Build,
        "Windows/Refinement.lean",
    ),
    replaced(
        "an SMMU that lets no device say what it has translated",
        PACKAGE_SMMU,
        "∨ bit v 0 ∧ chip.ats ∧ ¬ bit v 4)",
        "∨ bit v 0 ∧ chip.ats ∧ ¬ bit v 4 ∧ v = 1)",
        Gate::Build,
        "Examples.lean",
    ),
    replaced(
        "an entry of an SMMU that is valid before the SMMU forgot what was there",
        SMMU,
        "(c.words s.key void)",
        "(c.words s.key valid)",
        Gate::Build,
        "Smmu/Driver/Theorems",
    ),
    replaced(
        "two devices whose addresses an SMMU keeps under one name",
        SMMU,
        "[first, 0, 0, 0, key + 1,",
        "[first, 0, 0, 0, key / 2 + 1,",
        Gate::Build,
        "Smmu/Driver/Theorems",
    ),
    replaced(
        "an SMMU that is done with everything once it says that it is off",
        PACKAGE_SMMU,
        "∨ ¬ ForgetsTable e t ∧ Streams t low high size",
        "∨ e ≠ .read controlDone 0 ∧ ¬ ForgetsTable e t ∧ Streams t low high size",
        Gate::Build,
        "Examples.lean",
    ),
    replaced(
        "an SMMU that can be told anything at any time",
        PACKAGE_SMMU,
        "StrangeNow chip t') ∨ Hasty t ∨ Unruly t",
        "StrangeNow chip t') ∨ Unruly t",
        Gate::Build,
        "Examples.lean",
    ),
    replaced(
        "memory that comes back while requests can still be on their way there",
        SMMU,
        "if s.phase = halting then if bits v 0 5 = 0 then resume c s else quiet s",
        "if s.phase = halting then if bits v 0 5 = 0 then ({ s with phase := resting, rest := later s.now 10, due := never, since := s.serial }, [], \
         (tickets c s s.since).map .returned) else quiet s",
        Gate::Build,
        "Smmu/Driver/",
    ),
    replaced(
        "an SMMU that is stopped before it has begun",
        SMMU,
        "phase = starting ∨ phase = enabling ∨ phase = halting",
        "phase = starting ∨ phase = halting",
        Gate::Build,
        "Smmu/Driver/",
    ),
    replaced(
        "an SMMU that is shut before firmware's last change took effect",
        "lean/OdoDrive/Smmu/Closing/Spec.lean",
        "then .write control 0 else .wait",
        "then .write control 0 else .write control 0",
        Gate::Build,
        "Smmu/Closing/",
    ),
    replaced(
        "a judge that forgets whether an SMMU looks into the caches",
        "lean/OdoDrive/Smmu/Judge/Spec.lean",
        "  else if w.cached = true ∧ ¬ bit can 4 = true then .error .caches\n",
        "",
        Gate::Build,
        "Smmu/Judge/Theorems.lean",
    ),
    replaced(
        "a serial port whose queue never fills up",
        "lean/OdoDrive/Hardware/Pl011/Spec.lean",
        "if r = data then space depth t - 1",
        "if r = data then space depth t",
        Gate::Build,
        "Examples.lean",
    ),
    replaced(
        "a serial port's interrupt for room that is ended too early",
        SERIAL,
        "[.write clear 0x7d0, .read flags]",
        "[.write clear 0x7f0, .read flags]",
        Gate::Build,
        "Pl011/Driver/",
    ),
    replaced(
        "a serial port that is written to when it is half empty",
        SERIAL,
        "if bit v 5 then c.depth - c.depth / 8 else 0",
        "if bit v 5 then c.depth else 0",
        Gate::Build,
        "Pl011/Driver/",
    ),
    replaced(
        "a judge that takes a serial port's identity for granted",
        "lean/OdoDrive/Pl011/Judge/Spec.lean",
        "if ¬ IsPl011 id then .error .identity\n  else if w.clock",
        "if w.clock",
        Gate::Build,
        "Pl011/Judge/",
    ),
    replaced(
        "random words that are believed after a test failed",
        "lean/OdoDrive/Hardware/Rng200/Spec.lean",
        "if r = status then if Bad v then .none else health t",
        "if r = status then health t",
        Gate::Build,
        "Examples.lean",
    ),
    replaced(
        "a random word that is the same as the one before it",
        RANDOM,
        "if s.held = some v then fail s",
        "if s.held = some v ∧ v = 0 then fail s",
        Gate::Build,
        "Rng200/Driver/",
    ),
    replaced(
        "random words that are given out too early",
        RANDOM,
        "if s.skip = 0 then { s with got",
        "if s.skip ≤ 1 then { s with got",
        Gate::Build,
        "Rng200/Driver/",
    ),
    replaced(
        "a register for an address that counts as known",
        "lean/OdoDrive/Hardware/Sdhci/Spec.lean",
        "def registers : List Nat :=\n  [",
        "def registers : List Nat :=\n  [0, ",
        Gate::Build,
        "Examples.lean",
    ),
    added(
        "a definition without a docstring",
        PROOFS,
        "\ndef f := 1\n",
        Gate::Build,
        "missing doc string",
    ),
    added(
        "a file without a license",
        "docs/new.md",
        "New.\n",
        Gate::Tree,
        "license line",
    ),
    added(
        "a file of an unknown kind",
        "docs/new.xyz",
        "New.\n",
        Gate::Tree,
        "not known",
    ),
    added(
        "a link to a session",
        "README.md",
        concat!("https://claude.ai/code/", "session_01\n"),
        Gate::Tree,
        "a link to a session",
    ),
    Fault {
        name: "two versions",
        file: "lakefile.toml",
        replaces: Some("\nversion = \"0."),
        text: "\nversion = \"9.",
        imported: None,
        gate: Gate::Tree,
        says: "has the version",
    },
    added(
        "a crate from elsewhere",
        "Cargo.lock",
        "\n[[package]]\nname = \"libc\"\nsource = \"registry+https://example.org\"\n",
        Gate::Tree,
        "a package from elsewhere",
    ),
    replaced(
        "a Lean package from elsewhere",
        "lake-manifest.json",
        " \"packages\":\n [{",
        " \"packages\":\n [{\"url\": \"https://example.org/x.git\", \"rev\": \"0\", \"inherited\": true},\n  {",
        Gate::Tree,
        "lake-manifest.json: the packages are",
    ),
    replaced(
        "a package at another commit",
        "lake-manifest.json",
        "\"rev\": \"",
        "\"rev\": \"0",
        Gate::Tree,
        "lakefile.toml pins",
    ),
    Fault {
        name: "a promise that imports the package",
        file: "lean/OdoDrive/Promises/Spec.lean",
        replaces: Some("import OdoDrive.Hardware.Rng200.Spec\n"),
        text: "import OdoDrive.Hardware.Rng200.Spec\nimport DmaIsolation.Arm.SmmuV3.Spec\n",
        imported: None,
        gate: Gate::Audit,
        says: "only hardware imports the package",
    },
    replaced(
        "a specification that imports a core",
        "lean/OdoDrive/Actions/Spec.lean",
        "import OdoDrive.Promises.Spec\n",
        "import OdoDrive.Promises.Spec\nimport OdoDrive.Words.Impl\n",
        Gate::Audit,
        "OdoDrive.Actions.Spec may not import",
    ),
    replaced(
        "a refinement that imports other theorems",
        "lean/OdoDrive/Actions/Refinement.lean",
        "import OdoDrive.Words.Impl\n",
        "import OdoDrive.Words.Impl\nimport OdoDrive.Confined.Theorems\n",
        Gate::Audit,
        "OdoDrive.Actions.Refinement may not import",
    ),
    added(
        "a file beside its directory that does more than import",
        "lean/OdoDrive/Sdhci/Driver/Refinement.lean",
        "\n/-- F. -/\ndef OdoDrive.f : Nat := 0\n",
        Gate::Audit,
        "may only import its own parts",
    ),
    replaced(
        "an audit that looks for the promises in another place",
        "lean/OdoDriveAudit/Audit.lean",
        "if name == `OdoDrive.Promises.Spec then",
        "if name == `OdoDrive.Promises then",
        Gate::Audit,
        "no list of promises was found",
    ),
    replaced(
        "a core that runs a specification",
        WRITER,
        "import OdoDrive.Words.Impl\n",
        RUNS_A_SPECIFICATION,
        Gate::Build,
        "DmaIsolation.bits is linked, and does not lie in an Impl module",
    ),
    added(
        "a core that no theorem is about",
        CORE,
        "\n/-- F. -/\n@[export odo_drive_f] def f (a : UInt64) : UInt64 := a\n",
        Gate::Audit,
        "no theorem in Kept is about it",
    ),
    added(
        "a promise kept on an assumption",
        "lean/OdoDriveAudit/Kept.lean",
        "\n/-- F. -/\ntheorem f (h : False) : OdoDrive.Core.Actions.reader.Promise := h.elim\n",
        Gate::Audit,
        "rests on an assumption",
    ),
    replaced(
        "a core that allocates",
        WRITER,
        "  else m\n\nend OdoDrive.Test",
        ALLOCATES,
        Gate::Build,
        "Compiled.lean",
    ),
    replaced(
        "a core that needs Lean's runtime",
        WRITER,
        "  else m\n\nend OdoDrive.Test",
        ALLOCATES,
        Gate::Host,
        "the core does not stand alone",
    ),
    added(
        "unsafe in a new place",
        "crates/odo-drive-core/src/machine.rs",
        "\n/// F.\n#[allow(unsafe_code)]\npub const unsafe fn f() {}\n",
        Gate::Unsafe,
        "unsafe is not allowed here",
    ),
    added(
        "one more unsafe in an old place",
        SHARED,
        "\n/// F.\npub const unsafe fn f() {}\n",
        Gate::Unsafe,
        "and the list says",
    ),
    replaced(
        "an action read wrongly by its Rust face",
        "crates/odo-drive-core/src/actions.rs",
        "        6 => Action::Clean(buffer),\n        7 => Action::Refresh(buffer),",
        "        7 => Action::Clean(buffer),\n        6 => Action::Refresh(buffer),",
        Gate::Host,
        "another action was read",
    ),
    replaced(
        "a descriptor's word read twice",
        CARRY,
        "        *word = machine.get(word_at(address, i)?)?;",
        "        machine.get(word_at(address, i)?)?;\n        *word = machine.get(word_at(address, i)?)?;",
        Gate::Host,
        "an action was done wrongly",
    ),
    replaced(
        "a missing barrier before the word that hands over",
        CARRY,
        "    machine.writes_first();\n    machine.put",
        "    machine.put",
        Gate::Host,
        "an action was done wrongly",
    ),
    replaced(
        "a write without the pause after it",
        CARRY,
        "                machine.pause(pause)?;\n",
        "                let _ = pause;\n",
        Gate::Host,
        "an action was done wrongly",
    ),
    replaced(
        "shared memory read twice",
        SHARED,
        "        Ok(unsafe { place.read_volatile() })",
        "        Ok(unsafe {\n            place.read_volatile();\n            place.read_volatile()\n        })",
        Gate::Emulated,
        "a word of shared memory was not read once",
    ),
    replaced(
        "a register read twice",
        REGISTERS,
        "Width::Byte => address.read_volatile().into(),",
        "Width::Byte => (address.read_volatile(), address.read_volatile()).1.into(),",
        Gate::Emulated,
        "a register was not read once",
    ),
    replaced(
        "a register outside of the window",
        REGISTERS,
        "place.offset.checked_add(bytes)? <= self.length",
        "place.offset <= self.length",
        Gate::Host,
        "registers or shared memory went wrong",
    ),
    replaced(
        "a core over its budget",
        "crates/odo-drive-test/src/bare_metal.rs",
        "const BUDGET: u64 = 3;",
        "const BUDGET: u64 = 1;",
        Gate::Emulated,
        "over budget",
    ),
    replaced(
        "a buffer given back before the controller has stopped",
        DRIVER,
        "3 => (Some(Err(Failed)), false),",
        "3 => (Some(Err(Failed)), true),",
        Gate::Host,
        "buffers came back ",
    ),
    replaced(
        "a card's register in another place",
        "crates/odo-drive-sd/src/registers.rs",
        "0x30 | 0x34 | 0x38",
        "0x34 | 0x38",
        Gate::Host,
        "a register that is not there",
    ),
    replaced(
        "a card's register that is not read as a word",
        "crates/odo-drive-sd/src/registers.rs",
        "width: Width::Word,",
        "width: Width::Half,",
        Gate::Host,
        "not a whole word",
    ),
    replaced(
        "a slot that is not told to change its signals",
        DRIVER,
        "2 => Supply::Low,",
        "2 => Supply::High,",
        Gate::Host,
        "a command at another level than the slot's",
    ),
    replaced(
        "a slot that is asked for what it cannot do",
        DRIVER,
        "(slot == Slot::Switched).into()",
        "1",
        Gate::Host,
        "a slot has to do what it or the controller cannot",
    ),
    replaced(
        "a core that differs from its specification",
        "lean/OdoDrive/Sdhci/Driver/Spec.lean",
        "def moment : Nat := 100",
        "def moment : Nat := 101",
        Gate::Host,
        "Refinement",
    ),
    replaced(
        "what a USB device sent read twice",
        USB_DRIVER,
        "    let low = u64::from(machine.take(*from)?);",
        "    machine.take(*from)?;\n    let low = u64::from(machine.take(*from)?);",
        Gate::Host,
        "a word was read twice",
    ),
    replaced(
        "a chip that is taken for one with a longer reach",
        USB_DRIVER,
        "host[word::REACH] = chip.reach;",
        "host[word::REACH] = 64;",
        Gate::Host,
        "another verdict",
    ),
    replaced(
        "a chip that keeps old addresses and is taken for another",
        USB_DRIVER,
        "host[word::KEEPS] = chip.keeps.into();",
        "host[word::KEEPS] = 0;",
        Gate::Host,
        "another verdict",
    ),
    replaced(
        "an SD controller that is taken for one with a longer reach",
        DRIVER,
        "memory[word::REACH] = board.reach;",
        "memory[word::REACH] = 64;",
        Gate::Host,
        "another verdict",
    ),
    replaced(
        "keys that go down where they go up",
        USB_DRIVER,
        "(true, true) => Act::KeyDown(low),\n        (false, true) => Act::KeyUp(low),",
        "(false, true) => Act::KeyDown(low),\n        (true, true) => Act::KeyUp(low),",
        Gate::Host,
        "something went down twice, or up without being down",
    ),
    replaced(
        "a slot given back while an endpoint of it is at work",
        USB_HOSTILE,
        "core::mem::replace(&mut lane.stopped, true)",
        "core::mem::replace(&mut lane.stopped, false)",
        Gate::Host,
        "a slot was given back while an endpoint was at work",
    ),
    replaced(
        "a USB disk that gets only half of each command",
        USB_DRIVER,
        "self.machine.fill(place + 8 * i + half, word)?;",
        "self.machine.fill(place + 8 * i, half as u32 + word)?;",
        Gate::Host,
        "a good disk cannot be used",
    ),
    replaced(
        "a USB disk that is told to write where it was to read",
        "crates/odo-drive-usb/src/disk.rs",
        "Self::Read { first, blocks } => [4, 1, first, blocks, 0],",
        "Self::Read { first, blocks } => [4, 2, first, blocks, 0],",
        Gate::Host,
        "a disk was read wrong",
    ),
    replaced(
        "a USB disk's core that differs from its specification",
        "lean/OdoDrive/Usb/Disk/Spec.lean",
        "≠ 0x53425355",
        "≠ 0x53425356",
        Gate::Host,
        "Refinement",
    ),
    replaced(
        "a driver that does not say when it has to be called",
        USB_DRIVER,
        "            .min(self.memory.devices[known::WAKE]);",
        "            .min(u64::MAX);",
        Gate::Host,
        "a good device is not heard as it is",
    ),
    replaced(
        "a specification that forgets devices which are gone",
        "lean/OdoDrive/Usb/Devices/Spec.lean",
        "At.again (if left = 0 ∧ get s At.gone = 0 then 0 else 1)",
        "At.again (if left = 0 then 0 else 1)",
        Gate::Host,
        "Refinement",
    ),
    replaced(
        "a frame whose time runs before it is handed over",
        NET_DRIVER,
        "        if now > self.memory[word::NOW] {",
        "        if now == 1 {",
        Gate::Host,
        "a good controller failed",
    ),
    replaced(
        "frames' buffers given back before the controller has stopped",
        "crates/odo-drive-net/src/cores.rs",
        "hear(if kind == 3 {",
        "hear(if kind == 4 {",
        Gate::Host,
        "news of a request that is not open",
    ),
    replaced(
        "a frame given back before its buffer is refreshed",
        NET_DRIVER,
        "let answer = carry_out(self.memory, &mut self.machine);\n                if answer.is_ok() {\n                    note(self.memory);\n                }",
        "note(self.memory);\n                let answer = carry_out(self.memory, &mut self.machine);",
        Gate::Host,
        "a frame came back before its buffer was refreshed",
    ),
    replaced(
        "an NVMe core that differs from its specification",
        "lean/OdoDrive/Nvme/Driver/Spec.lean",
        "rest := later s.now 10000 }, [.write control still",
        "rest := later s.now 10001 }, [.write control still",
        Gate::Host,
        "Refinement",
    ),
    replaced(
        "an NVMe controller that is taken for one with a longer reach",
        NVME_DRIVER,
        "memory[word::REACH] = board.reach;",
        "memory[word::REACH] = 64;",
        Gate::Host,
        "another verdict",
    ),
    replaced(
        "a disk's data given back before the buffer is refreshed",
        NVME_DRIVER,
        "                let answer = carry_out(self.memory, &mut self.machine);\n                if answer.is_ok() {\n                    note(self.memory);\n                }\n                answer",
        "                note(self.memory);\n                carry_out(self.memory, &mut self.machine)",
        Gate::Host,
        "data came back before its buffer was refreshed",
    ),
    replaced(
        "a disk's buffers given back before the controller has stopped",
        "crates/odo-drive-nvme/src/cores.rs",
        "hear(if kind == 3 {",
        "hear(if kind == 4 {",
        Gate::Host,
        "news of a request that is not open",
    ),
    replaced(
        "a request whose time runs before it is handed over",
        NVME_DRIVER,
        "        if now > self.memory[word::NOW] {",
        "        if now == 1 {",
        Gate::Host,
        "a wrong time to be called",
    ),
    replaced(
        "the driver of a USB disk over its budget",
        "crates/odo-drive-test/src/usb_measure.rs",
        "const DISK_BUDGET: u64 = 30_000;",
        "const DISK_BUDGET: u64 = 10_000;",
        Gate::Emulated,
        "over budget",
    ),
    replaced(
        "NVMe cores over their budget",
        "crates/odo-drive-test/src/nvme_measure.rs",
        "const BUDGET: u64 = 3;",
        "const BUDGET: u64 = 1;",
        Gate::Emulated,
        "over budget",
    ),
    replaced(
        "a bridge that hears of one range only",
        "crates/odo-drive-bridge/src/lib.rs",
        "copy_from_slice(&[a, b, c, d, self.above])",
        "copy_from_slice(&[a, b, a, b + 0 * (c + d), self.above])",
        Gate::Host,
        "a device reaches something else",
    ),
    replaced(
        "the core for a bridge over its budget",
        "crates/odo-drive-test/src/bridge.rs",
        "const BUDGET: u64 = 3;",
        "const BUDGET: u64 = 1;",
        Gate::Emulated,
        "over budget",
    ),
    replaced(
        "an SMMU's core that differs from its specification",
        SMMU,
        "rest := later s.now 1000, due := never }, [.write control 0",
        "rest := later s.now 1001, due := never }, [.write control 0",
        Gate::Host,
        "Refinement",
    ),
    replaced(
        "an SMMU that counts as shut before it is",
        "crates/odo-drive-smmu/src/closing.rs",
        "Closing::Wait => return Ok(false)",
        "Closing::Wait => return Ok(true)",
        Gate::Host,
        "it is not shut",
    ),
    replaced(
        "an SMMU that was not asked whether it is off",
        "crates/odo-drive-smmu/src/registers.rs",
        "0x14, 0x20, 0x24, 0x44, 0x50, 0x54]",
        "0x14, 0x20, 0x20, 0x44, 0x50, 0x54]",
        Gate::Host,
        "another verdict",
    ),
    replaced(
        "an SMMU's request whose time runs before it is handed over",
        SMMU_DRIVER,
        "        if now > self.memory[word::NOW] {",
        "        if now == 1 {",
        Gate::Host,
        "a good SMMU failed",
    ),
    replaced(
        "a caller that takes a device's memory back when its request ends",
        "crates/odo-drive-test/src/smmu_hostile.rs",
        "lent.stream == stream && lent.ranges",
        "lent.stream == stream && !lent.finished && lent.ranges",
        Gate::Host,
        "a device reaches memory that is not its own",
    ),
    replaced(
        "the cores for an SMMU over their budget",
        "crates/odo-drive-test/src/smmu_measure.rs",
        "const BUDGET: u64 = 3;",
        "const BUDGET: u64 = 1;",
        Gate::Emulated,
        "over budget",
    ),
    replaced(
        "a core for random numbers that differs from its specification",
        RANDOM,
        "abbrev filling : Nat := 500",
        "abbrev filling : Nat := 501",
        Gate::Host,
        "Refinement",
    ),
    replaced(
        "more to send that the driver does not hear of",
        "crates/odo-drive-serial/src/driver.rs",
        "(count < out.len()).into()",
        "(count > out.len()).into()",
        Gate::Host,
        "a byte waits for ever",
    ),
    replaced(
        "random words that the driver keeps",
        "crates/odo-drive-random/src/driver.rs",
        "from.fill(0);",
        "from[..1].fill(0);",
        Gate::Host,
        "the driver keeps what it gave",
    ),
    replaced(
        "the cores for a serial port and random numbers over their budget",
        "crates/odo-drive-test/src/plain_measure.rs",
        "const BUDGET: u64 = 3;",
        "const BUDGET: u64 = 1;",
        Gate::Emulated,
        "over budget",
    ),
    replaced(
        "a register of a network controller that is missing",
        "crates/odo-drive-net/src/registers.rs",
        "0x440..=0x458 | 0x480..=0x498 |",
        "0x440..=0x458 |",
        Gate::Machines,
        "net-versal: the program failed",
    ),
    replaced(
        "a doorbell in another place",
        "crates/odo-drive-usb/src/registers.rs",
        "3 => inside < 0x400",
        "3 => inside < 4",
        Gate::Machines,
        "usb-virt: ",
    ),
    replaced(
        "a USB disk that is written in another place",
        "crates/odo-drive-test/src/usb_disk_machine.rs",
        "    ((1 << 41) + 0x3000, 0x2000),",
        "    ((1 << 41) + 0x4000, 0x2000),",
        Gate::Machines,
        "its end is not what it has to be",
    ),
    replaced(
        "another value for the board",
        "crates/odo-drive-sd/src/board.rs",
        "(PIN_SELECT, 2)",
        "(PIN_SELECT, 1)",
        Gate::Machines,
        "the board part was not written",
    ),
    replaced(
        "a board whose signals stay at 3.3 volts",
        "crates/odo-drive-test/src/sd_machine.rs",
        "Supply::Low => (1 << 4, 1 << 3)",
        "Supply::Low => (1 << 4, 0)",
        Gate::Machines,
        "raspi5b: the program failed",
    ),
    replaced(
        "a pause that takes no time",
        "crates/odo-drive-test/src/sd_machine.rs",
        "    while now() - since <= microseconds.into() {}",
        "    let _ = since + u64::from(microseconds);",
        Gate::Machines,
        "raspi4b: a pause took no time",
    ),
    replaced(
        "writes too soon after each other",
        "crates/odo-drive-test/src/sd_machine.rs",
        "    let since = now();\n    pause(10_000);",
        // Often, because the emulator is slow the first few times.
        "    for _ in 0..1000 {\n        unsafe { address(place.registers + 0x34).cast::<u32>().write_volatile(0) };\n    }\n    \
         let since = now();\n    pause(10_000);",
        Gate::Machines,
        "raspi4b: a write was lost",
    ),
    replaced(
        "a controller's memory for descriptors at another address",
        "crates/odo-drive-core/src/shared.rs",
        "            address: self.address,\n            length: self.length,",
        "            address: self.address + 8,\n            length: self.length - 8,",
        Gate::Machines,
        "xlnx-versal-virt: the program failed",
    ),
    replaced(
        "a program that expects more of the card than was written",
        "crates/odo-drive-test/src/sd_machine.rs",
        "    move |i| !(first",
        "    move |i| 1 ^ !(first",
        Gate::Machines,
        "raspi5b: block ",
    ),
    replaced(
        "a doorbell of an NVMe controller that is missing",
        "crates/odo-drive-nvme/src/registers.rs",
        "DOORBELLS..END if",
        "DOORBELLS..0x100c if",
        Gate::Machines,
        "nvme-virt: the program failed",
    ),
    replaced(
        "a doorbell of a queue that is not there",
        NVME_MACHINE,
        "        let _ = writeln!(out, \"all is well\");",
        "        unsafe { address(place.registers + 0x1010).cast::<u32>().write_volatile(0) };\n        let _ = writeln!(out, \"all is well\");",
        Gate::Machines,
        "the disk was used wrongly",
    ),
    replaced(
        "a disk that reaches more than its rings",
        NVME_MACHINE,
        "                    length: 0,\n",
        "",
        Gate::Machines,
        "the disk wrote to memory that is not its own",
    ),
    replaced(
        "a disk that keeps its buffers behind an SMMU",
        "crates/odo-drive-test/src/smmu_machine.rs",
        "self.lend(0, rings, self.spare(0))?;",
        "self.lend(0, rings, buffers)?;",
        Gate::Machines,
        "smmu-virt: the program failed",
    ),
    replaced(
        "a register of an SMMU that is missing",
        "crates/odo-drive-smmu/src/registers.rs",
        "0x98 | 0x9c =>",
        "0x98 =>",
        Gate::Machines,
        "smmu-sbsa: the program failed",
    ),
    replaced(
        "a register of a serial port that is missing",
        "crates/odo-drive-serial/src/registers.rs",
        "0x34 | 0x38 |",
        "0x34 |",
        Gate::Machines,
        "serial-virt: the program failed",
    ),
    replaced(
        "a register of a random number generator that is missing",
        "crates/odo-drive-random/src/registers.rs",
        "0x0c | 0x10 |",
        "0x0c |",
        Gate::Machines,
        "random-pi4: the program failed",
    ),
    replaced(
        "a program that expects more of the disk than was written",
        NVME_MACHINE,
        "    move |i| !(at",
        "    move |i| 1 ^ !(at",
        Gate::Machines,
        "nvme-pi5: block ",
    ),
];

/// What makes a core of the test program use a function of a specification.
const RUNS_A_SPECIFICATION: &str = "import OdoDrive.Words.Impl
import OdoDrive.Hardware.Bus.Spec

/-- F. -/
@[export odo_drive_f] def f (a : UInt64) : UInt64 := .ofNat (OdoDrive.bits a.toNat 0 8)
";

/// What makes the test program's core print a number.
const ALLOCATES: &str =
    "  else if (toString count).length = 99 then m.tick else m\n\nend OdoDrive.Test";

/// Plants every fault of one part, or of all, and says whether every gate caught its own.
pub(crate) fn all_caught(root: &Path, part: Option<Part>) -> bool {
    let wanted = |gate: Gate| part.is_none_or(|part| gate.part() == part);
    if wanted(Gate::Machines) && !crate::machines::emulator() {
        return false;
    }
    // Each copy begins with what is built here, and every gate has to pass before a fault is in it.
    for gate in GATES.into_iter().filter(|gate| wanted(*gate)) {
        if let (false, said) = ask(root, gate) {
            eprintln!("a gate fails without a fault: {said}");
            return false;
        }
    }
    let faults: Vec<&Fault> = FAULTS.iter().filter(|fault| wanted(fault.gate)).collect();
    let work = std::env::temp_dir().join(format!("odo-drive-gates-{}", std::process::id()));
    let next = AtomicUsize::new(0);
    let missed = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for worker in 0..WORKERS {
            let work = work.join(worker.to_string());
            let (faults, next, missed) = (&faults, &next, &missed);
            scope.spawn(move || {
                while let Some(fault) = faults.get(next.fetch_add(1, Ordering::Relaxed)) {
                    match plant(root, &work, fault) {
                        Ok(()) => println!("caught: {}", fault.name),
                        Err(why) => {
                            eprintln!("NOT caught: {}: {why}", fault.name);
                            missed.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(&work);
    missed.into_inner() == 0
}

fn plant(root: &Path, work: &Path, fault: &Fault) -> Result<(), String> {
    let _ = std::fs::remove_dir_all(work);
    std::fs::create_dir_all(work).map_err(|error| error.to_string())?;
    let copied = Command::new("sh")
        .args(["-c", "tar -c --exclude=./target . | tar -x -C \"$0\""])
        .arg(work)
        .current_dir(root)
        .status();
    if !copied.is_ok_and(|status| status.success()) {
        return Err("the tree could not be copied".to_owned());
    }
    let path = work.join(fault.file);
    let before = std::fs::read_to_string(&path).unwrap_or_default();
    let after = match fault.replaces {
        None => before + fault.text,
        Some(old) if before.matches(old).count() == 1 => before.replace(old, fault.text),
        Some(_) => return Err("the text to replace is not there once".to_owned()),
    };
    // A new module can lie in a new directory.
    if let Some(directory) = path.parent() {
        std::fs::create_dir_all(directory).map_err(|error| error.to_string())?;
    }
    std::fs::write(&path, after).map_err(|error| error.to_string())?;
    if let Some(module) = fault.imported {
        let path = work.join(ROOT_MODULE);
        let before = std::fs::read_to_string(&path).map_err(|error| error.to_string())?;
        let first = "import OdoDrive.Promises.Spec\n";
        if !before.contains(first) {
            return Err("the root module does not import the promises".to_owned());
        }
        let after = before.replace(first, &format!("{first}import {module}\n"));
        std::fs::write(&path, after).map_err(|error| error.to_string())?;
    }
    match ask(work, fault.gate) {
        (true, _) => Err("the gate passes".to_owned()),
        (false, said) if said.contains(fault.says) => Ok(()),
        (false, said) => Err(format!("it fails for another reason: {said}")),
    }
}

/// Runs a gate and returns whether it passed, and what it said.
fn ask(dir: &Path, gate: Gate) -> (bool, String) {
    let audit = ["env", "lean", "lean/OdoDriveAudit/Audit.lean"];
    match gate {
        Gate::Build => output(dir, "lake", &["build"]),
        // Only what it reads is built first, so that it is the audit that has to fail.
        Gate::Audit => match output(dir, "lake", &AUDITED) {
            (true, _) => output(dir, "lake", &audit),
            failed => failed,
        },
        Gate::Tree => itself(dir, "tree"),
        Gate::Unsafe => itself(dir, "unsafe"),
        Gate::Host => itself(dir, "host"),
        Gate::Emulated => itself(dir, "emulated"),
        Gate::Machines => itself(dir, "both"),
    }
}

/// Builds what the audit reads.
const AUDITED: [&str; 5] = [
    "build",
    "OdoDrive",
    "OdoDriveTest",
    "OdoDriveAudit.Kept",
    "OdoDriveAudit.Layout",
];

/// Runs one check of this program on another tree.
fn itself(dir: &Path, check: &str) -> (bool, String) {
    match std::env::current_exe() {
        Ok(me) => output(dir, &me.to_string_lossy(), &[check, &dir.to_string_lossy()]),
        Err(error) => (false, error.to_string()),
    }
}

fn output(dir: &Path, program: &str, args: &[&str]) -> (bool, String) {
    match Command::new(program).args(args).current_dir(dir).output() {
        Ok(output) => (
            output.status.success(),
            String::from_utf8_lossy(&output.stdout).into_owned()
                + &String::from_utf8_lossy(&output.stderr),
        ),
        Err(error) => (false, format!("{program} did not start: {error}")),
    }
}
