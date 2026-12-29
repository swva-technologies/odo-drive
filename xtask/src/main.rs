// SPDX-License-Identifier: MIT
//! `cargo xtask`: builds and checks everything. CI runs these commands and no others.

mod checks;
mod disks;
mod faults;
mod machines;
mod network;
mod ports;
mod unsafe_places;
mod usb_disks;
mod user;

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

/// Where the drivers run.
const TARGET: &str = "aarch64-unknown-none-softfloat";

const HELP: &str = "\
cargo xtask <command>

  setup     install the pinned Lean toolchain
  emulator  build the emulated Raspberry Pis from their pinned commit, once
  fmt       rustfmt; with --check, only look
  lint      clippy, where unsafe stands, the text checks, the versions, markdownlint and shellcheck
  test      the tests of the tools
  image     the test program on this machine and under QEMU, with its instruction counts
  machines  the drivers on emulated machines: an SD card, USB devices that a user types on, a network
            and an NVMe disk, also behind an SMMU
  board     make the programs and the card for the tests on a real board
  card      compare a card that was in that test, or a copy of it, with what has to be on it
  disk      the same for an NVMe disk
  lean      build the Lean side and run the audit
  gates     plant one fault for each gate and see that it is caught; with lean, program or
            machines, only those gates; after machines, first or second tries one half
  ci        everything CI runs, in one go";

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
        ["image"] => image(&root),
        ["emulator"] => machines::emulator(),
        ["machines"] => machines::run(&root),
        ["board"] => machines::board(&root),
        ["card", card] => machines::compare(Path::new(card)),
        ["disk", disk] => disks::compare(Path::new(disk)),
        ["lean"] => lean(&root),
        ["gates"] => faults::all_caught(&root, None, None),
        ["gates", "lean"] => faults::all_caught(&root, Some(faults::Part::Lean), None),
        ["gates", "program"] => faults::all_caught(&root, Some(faults::Part::Program), None),
        ["gates", "machines"] => faults::all_caught(&root, Some(faults::Part::Machines), None),
        ["gates", "machines", "first"] => faults::all_caught(
            &root,
            Some(faults::Part::Machines),
            Some(faults::Half::First),
        ),
        ["gates", "machines", "second"] => faults::all_caught(
            &root,
            Some(faults::Part::Machines),
            Some(faults::Half::Second),
        ),
        // For `gates`: one check alone, on another tree.
        ["tree", dir] => checks::tree(Path::new(dir)),
        ["unsafe", dir] => unsafe_places::check(Path::new(dir)),
        ["host", dir] => on_host(Path::new(dir)),
        ["emulated", dir] => emulated(Path::new(dir)),
        ["both", dir] => machines::both(Path::new(dir)),
        // Every part runs, so that one run shows every failure.
        ["ci"] => [
            format_check,
            lint,
            test,
            image,
            machines::run,
            lean,
            |root: &Path| faults::all_caught(root, None, None),
        ]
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

/// Runs the test program on this machine.
fn on_host(root: &Path) -> bool {
    run(root, "cargo", &["run", "--locked", "-p", "odo-drive-test"])
}

/// Runs the test program on an emulated Cortex-A76 that counts its instructions.
fn emulated(root: &Path) -> bool {
    let build = format!("build --locked --release -p odo-drive-test --target {TARGET}");
    let program = format!("target/{TARGET}/release/odo-drive-test");
    let machine = "60 qemu-system-aarch64 -machine virt -cpu cortex-a76 -m 128M -icount shift=0 \
                   -nodefaults -nographic -semihosting-config enable=on,target=native -kernel";
    let mut arguments: Vec<&str> = machine.split_whitespace().collect();
    arguments.push(&program);
    run(root, "cargo", &build.split(' ').collect::<Vec<_>>()) && run(root, "timeout", &arguments)
}

fn image(root: &Path) -> bool {
    let good = on_host(root);
    emulated(root) && good
}

fn lint(root: &Path) -> bool {
    let everything = "--workspace --all-targets".to_owned();
    // The code that only the target has.
    let there = format!(
        "-p odo-drive-core -p odo-drive-sd -p odo-drive-usb -p odo-drive-net -p odo-drive-nvme -p odo-drive-bridge -p odo-drive-smmu -p odo-drive-serial -p odo-drive-random -p odo-drive-test \
                 --target {TARGET}"
    );
    let board = format!("-p odo-drive-test --features usb --target {TARGET}");
    let mut good = true;
    for part in [everything, there, board] {
        let clippy = format!("clippy --locked {part} -- -D warnings");
        good &= run(root, "cargo", &clippy.split(' ').collect::<Vec<_>>());
    }
    good &= unsafe_places::check(root);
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
        && ["Audit", "Compiled"].iter().all(|audit| {
            let file = format!("lean/OdoDriveAudit/{audit}.lean");
            run(root, "lake", &["env", "lean", &file])
        })
}
