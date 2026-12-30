// SPDX-License-Identifier: MIT
//! Checks of the files themselves: license lines, spaces, session links, versions, dependencies.

use std::path::{Path, PathBuf};
use std::process::Command;

/// The kinds of file that begin with a license line. Others are in `BARE`, or are refused.
const LICENSED: &[&str] = &["rs", "lean", "ld", "sh", "toml", "yml", "md"];

/// Files that cannot have one, or need none.
const BARE: &[&str] = &[
    ".claude/settings.json",
    ".gitignore",
    ".markdownlint.jsonc",
    "Cargo.lock",
    "LICENSE",
    "lake-manifest.json",
    "lean-toolchain",
];

/// Where the version stands, with the text before it.
const VERSIONS: &[(&str, &str)] = &[
    ("Cargo.toml", "\nversion = \""),
    ("lakefile.toml", "\nversion = \""),
    ("CLAUDE.md", "workspace version `"),
    ("README.md", "Version `"),
    ("planning/PLAN.md", "version "),
];

/// Runs every check on the tree at `root`.
pub(crate) fn tree(root: &Path) -> bool {
    let mut faults = Vec::new();
    match files(root) {
        Ok(files) => {
            for file in files {
                match std::fs::read_to_string(root.join(&file)) {
                    Ok(text) => faults.extend(
                        text_faults(&file.to_string_lossy(), &text)
                            .into_iter()
                            .map(|fault| format!("{}: {fault}", file.display())),
                    ),
                    Err(error) => faults.push(format!("{}: {error}", file.display())),
                }
            }
        }
        Err(error) => faults.push(error),
    }
    faults.extend(version_faults(root));
    faults.extend(dependency_faults(root));
    for fault in &faults {
        eprintln!("{fault}");
    }
    faults.is_empty()
}

/// The files that git knows, or would add.
fn files(root: &Path) -> Result<Vec<PathBuf>, String> {
    let list = "ls-files -z --cached --others --exclude-standard";
    let output = Command::new("git")
        .args(list.split(' '))
        .current_dir(root)
        .output()
        .map_err(|error| format!("git did not start: {error}"))?;
    let text = String::from_utf8(output.stdout).map_err(|error| error.to_string())?;
    let files: Vec<PathBuf> = text
        .split('\0')
        .filter(|name| !name.is_empty())
        .map(PathBuf::from)
        .filter(|name| root.join(name).exists())
        .collect();
    if output.status.success() && !files.is_empty() {
        Ok(files)
    } else {
        Err("git listed no files".to_owned())
    }
}

/// What is wrong with one file.
fn text_faults(name: &str, text: &str) -> Vec<String> {
    let mut faults = Vec::new();
    let kind = Path::new(name).extension().and_then(|kind| kind.to_str());
    if kind.is_some_and(|kind| LICENSED.contains(&kind)) || name == ".github/CODEOWNERS" {
        let license = concat!("SPDX-License", "-Identifier: MIT");
        if !text.lines().take(2).any(|line| line.contains(license)) {
            faults.push("it does not begin with its license line".to_owned());
        }
    } else if !BARE.contains(&name) {
        faults.push("this kind of file is not known to the checks".to_owned());
    }
    // In two parts, so that this file does not have it.
    if text.contains(concat!("claude.ai/code/", "session_0")) {
        faults.push("it has a link to a session".to_owned());
    }
    for (number, line) in text.lines().enumerate() {
        if line.contains('\t') || line.trim_end() != line {
            faults.push(format!(
                "line {} has a tab or a space at its end",
                number + 1
            ));
        }
    }
    if !text.ends_with('\n') {
        faults.push("its last line does not end".to_owned());
    }
    faults
}

/// The version after `before` in `text`: digits and dots.
fn version_after(text: &str, before: &str) -> Option<String> {
    let rest = &text[text.find(before)? + before.len()..];
    let version: String = rest
        .chars()
        .take_while(|c| c.is_ascii_digit() || *c == '.')
        .collect();
    (version.split('.').count() == 3).then_some(version)
}

fn version_faults(root: &Path) -> Vec<String> {
    let found: Vec<Option<String>> = VERSIONS
        .iter()
        .map(|(file, before)| {
            let text = std::fs::read_to_string(root.join(file)).ok()?;
            version_after(&text, before)
        })
        .collect();
    VERSIONS
        .iter()
        .zip(&found)
        .filter(|(_, version)| version.is_none() || **version != found[0])
        .map(|((file, _), version)| {
            format!(
                "{file} has the version {version:?}, and {} has {:?}",
                VERSIONS[0].0, found[0]
            )
        })
        .collect()
}

/// Cargo and Lake list every package they use. Each has to be one of this repository.
fn dependency_faults(root: &Path) -> Vec<String> {
    let mut faults = Vec::new();
    // Cargo names a source for a package only if it comes from elsewhere.
    match std::fs::read_to_string(root.join("Cargo.lock")) {
        Ok(lock) if lock.contains("[[package]]") => faults.extend(
            lock.lines()
                .filter(|line| line.starts_with("source = "))
                .map(|line| format!("Cargo.lock: a package from elsewhere, {line}")),
        ),
        _ => faults.push("Cargo.lock has no packages".to_owned()),
    }
    match (
        std::fs::read_to_string(root.join("lake-manifest.json")),
        std::fs::read_to_string(root.join("lakefile.toml")),
    ) {
        (Ok(manifest), Ok(lakefile)) => faults.extend(package_faults(&manifest, &lakefile)),
        _ => faults.push("lake-manifest.json or lakefile.toml cannot be read".to_owned()),
    }
    faults
}

/// The one package that Lake may use: the model of the Arm SMMU (decision D105).
const PACKAGE_URL: &str = "https://github.com/swva-technologies/arm-smmu-model.git";

/// Lake uses one package, the model of the Arm SMMU, at the one commit that `lakefile.toml` names, and nothing
/// that package needs in turn.
fn package_faults(manifest: &str, lakefile: &str) -> Vec<String> {
    let values = |text: &str, key: &str| -> Vec<String> {
        text.lines()
            .filter_map(|line| {
                line.trim_start()
                    .trim_start_matches(['[', '{'])
                    .trim_start()
                    .strip_prefix(key)
            })
            .map(|rest| {
                rest.trim()
                    .trim_end_matches([',', '}', ']'])
                    .trim_matches('"')
                    .to_owned()
            })
            .collect()
    };
    let mut faults = Vec::new();
    let urls = values(manifest, "\"url\":");
    if urls != [PACKAGE_URL] {
        faults.push(format!(
            "lake-manifest.json: the packages are {urls:?}, not only {PACKAGE_URL}"
        ));
    }
    let pinned = values(lakefile, "rev =");
    let revs = values(manifest, "\"rev\":");
    let commit = |rev: &String| rev.len() == 40 && rev.bytes().all(|b| b.is_ascii_hexdigit());
    if pinned.len() != 1 || !pinned.iter().all(commit) || revs != pinned {
        faults.push(format!(
            "lake-manifest.json: the package is at {revs:?}, and lakefile.toml pins {pinned:?}"
        ));
    }
    if values(manifest, "\"inherited\":") != ["false"] {
        faults.push("lake-manifest.json: a package comes in through another".to_owned());
    }
    faults
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_good_file_has_no_faults() {
        let text = concat!("// SPDX-License", "-Identifier: MIT\nfn main() {}\n");
        assert!(text_faults("a.rs", text).is_empty());
    }

    #[test]
    fn each_fault_of_a_file_is_found() {
        let license = concat!("// SPDX-License", "-Identifier: MIT\n");
        for (name, text) in [
            ("a.rs", "fn main() {}\n".to_owned()),
            ("a.c", license.to_owned()),
            ("a.rs", format!("{license}a \n")),
            ("a.rs", format!("{license}\ta\n")),
            ("a.rs", format!("{license}a")),
            (
                "a.md",
                format!("{license}{}\n", concat!("claude.ai/code/", "session_01")),
            ),
        ] {
            assert_eq!(text_faults(name, &text).len(), 1, "{name}: {text}");
        }
    }

    #[test]
    fn a_version_has_three_parts() {
        assert_eq!(
            version_after("Version `1.2.3`.", "Version `").as_deref(),
            Some("1.2.3")
        );
        assert_eq!(version_after("Version `1.2`", "Version `"), None);
        assert_eq!(version_after("no such thing", "Version `"), None);
    }
}
