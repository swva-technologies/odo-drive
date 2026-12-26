// SPDX-License-Identifier: MIT
//! `cargo xtask`: builds and checks everything. CI runs these commands and no others.

mod checks;
mod faults;

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const HELP: &str = "\
cargo xtask <command>

  setup   install the pinned Lean toolchain
  fmt     rustfmt; with --check, only look
  lint    clippy, the text checks, the versions, markdownlint and shellcheck
  test    the tests of the tools
  lean    build the Lean side and run the audit
  gates   plant one fault for each gate and see that it is caught
  ci      everything CI runs, in one go";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let root = root();
    let good = match args.as_slice() {
        ["setup"] => run(&root, "bash", &["scripts/setup_lean.sh"]),
        ["fmt"] => run(&root, "cargo", &["fmt", "--all"]),
        ["fmt", "--check"] => format_check(&root),
        ["lint"] => lint(&root),
        ["test"] => test(&root),
        ["lean"] => lean(&root),
        ["gates"] => faults::all_caught(&root),
        // For `gates`: the text checks alone, on another tree.
        ["tree", dir] => checks::tree(Path::new(dir)),
        // Every part runs, so that one run shows every failure.
        ["ci"] => [format_check, lint, test, lean, faults::all_caught]
            .iter()
            .fold(true, |good, part| part(&root) && good),
        _ => {
            eprintln!("{HELP}");
            false
        }
    };
    if good {
        ExitCode::SUCCESS
    } else {
        eprintln!("xtask: failed");
        ExitCode::FAILURE
    }
}

/// The repository's own directory.
fn root() -> PathBuf {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    here.parent().unwrap_or(here).to_path_buf()
}

/// Runs a program in `dir` and says whether it succeeded.
fn run(dir: &Path, program: &str, args: &[&str]) -> bool {
    println!("$ {program} {}", args.join(" "));
    match Command::new(program).args(args).current_dir(dir).status() {
        Ok(status) => status.success(),
        Err(error) => {
            eprintln!("{program} did not start: {error}");
            false
        }
    }
}

fn format_check(root: &Path) -> bool {
    run(root, "cargo", &["fmt", "--all", "--", "--check"])
}

fn test(root: &Path) -> bool {
    run(root, "cargo", &["test", "--locked", "--workspace"])
}

fn lint(root: &Path) -> bool {
    let clippy = "clippy --locked --workspace --all-targets -- -D warnings";
    let clippy: Vec<&str> = clippy.split(' ').collect();
    let mut good = run(root, "cargo", &clippy);
    good &= checks::tree(root);
    good &= run(
        root,
        "shellcheck",
        &["scripts/setup_lean.sh", ".claude/hooks/session-start.sh"],
    );
    // Only CI has to have it.
    if std::env::var_os("CI").is_some() || on_path("markdownlint-cli2") {
        good &= run(
            root,
            "markdownlint-cli2",
            &["**/*.md", "!**/target/**", "!**/.lake/**"],
        );
    } else {
        println!("markdownlint-cli2 is not installed, so only CI checks the Markdown");
    }
    good
}

fn on_path(program: &str) -> bool {
    std::env::var_os("PATH")
        .is_some_and(|path| std::env::split_paths(&path).any(|dir| dir.join(program).is_file()))
}

fn lean(root: &Path) -> bool {
    // The audit again on its own: a cached build does not notice a file that nothing imports.
    run(root, "lake", &["build"])
        && run(
            root,
            "lake",
            &["env", "lean", "lean/OdoDriveAudit/Audit.lean"],
        )
}
