// SPDX-License-Identifier: MIT
//! One planted fault for each gate. Each goes into a copy of the tree, where the gate has to fail
//! and to say why.

use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

/// How many faults are tried at the same time.
const WORKERS: usize = 3;

/// The gate that has to catch a fault.
#[derive(Clone, Copy)]
enum Gate {
    /// `lake build`.
    Build,
    /// `lake build`, then the audit on its own.
    Audit,
    /// The checks in `checks.rs`.
    Tree,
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

const PROMISES: &str = "lean/OdoDrive/Promises.lean";
const ROOT_MODULE: &str = "lean/OdoDrive.lean";
const GEM: &str = "lean/OdoDrive/Hardware/Gem.lean";

const FAULTS: &[Fault] = &[
    added(
        "a sorry",
        PROMISES,
        "\n/-- F. -/\ntheorem f : 1 = 2 := sorry\n",
        Gate::Build,
        "sorry",
    ),
    added(
        "an axiom",
        PROMISES,
        "\n/-- F. -/\naxiom f : 1 = 2\n",
        Gate::Audit,
        "f is an axiom",
    ),
    added(
        "native_decide",
        PROMISES,
        "\n/-- F. -/\ntheorem f : 2 ^ 9 = 512 := by native_decide\n",
        Gate::Audit,
        "OdoDrive rests on",
    ),
    Fault {
        name: "an import of Lean",
        file: "lean/OdoDrive/Hardware/Bus.lean",
        replaces: Some("\n/-!\n# What passes"),
        text: "import Lean.Data.Json\n\n/-!\n# What passes",
        imported: None,
        gate: Gate::Audit,
        says: "is reachable from OdoDrive",
    },
    Fault {
        name: "hardware that imports a promise",
        file: "lean/OdoDrive/Hardware/Late.lean",
        replaces: None,
        text: "-- SPDX-License-Identifier: MIT\nimport OdoDrive.Promises\n",
        imported: Some("OdoDrive.Hardware.Late"),
        gate: Gate::Audit,
        says: "from a higher layer",
    },
    added(
        "a file that nothing imports",
        "lean/OdoDrive/Hardware/Alone.lean",
        "-- SPDX-License-Identifier: MIT\n",
        Gate::Audit,
        "is not imported from",
    ),
    Fault {
        name: "a controller that forgets the queues nobody uses",
        file: GEM,
        replaces: Some("queue = 0 ∨ queue < 16 ∧ ∀ v, .read design v ∈ t → bit v queue"),
        text: "queue = 0 ∧ t = t",
        imported: None,
        gate: Gate::Build,
        says: "Examples.lean",
    },
    added(
        "a definition without a docstring",
        PROMISES,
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
];

/// Plants every fault and says whether every gate caught its own.
pub(crate) fn all_caught(root: &Path) -> bool {
    // Each copy begins with what is built here, and every gate has to pass before a fault is in it.
    for gate in [Gate::Build, Gate::Audit, Gate::Tree] {
        if let (false, said) = ask(root, gate) {
            eprintln!("a gate fails without a fault: {said}");
            return false;
        }
    }
    let work = std::env::temp_dir().join(format!("odo-drive-gates-{}", std::process::id()));
    let next = AtomicUsize::new(0);
    let missed = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for worker in 0..WORKERS {
            let (work, next, missed) = (work.join(worker.to_string()), &next, &missed);
            scope.spawn(move || {
                while let Some(fault) = FAULTS.get(next.fetch_add(1, Ordering::Relaxed)) {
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
    std::fs::write(&path, after).map_err(|error| error.to_string())?;
    if let Some(module) = fault.imported {
        let path = work.join(ROOT_MODULE);
        let before = std::fs::read_to_string(&path).map_err(|error| error.to_string())?;
        let first = "import OdoDrive.Promises\n";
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
        // Only the library is built first, so that it is the audit that has to fail.
        Gate::Audit => match output(dir, "lake", &["build", "OdoDrive"]) {
            (true, _) => output(dir, "lake", &audit),
            failed => failed,
        },
        Gate::Tree => match std::env::current_exe() {
            Ok(me) => output(
                dir,
                &me.to_string_lossy(),
                &["tree", &dir.to_string_lossy()],
            ),
            Err(error) => (false, error.to_string()),
        },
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
