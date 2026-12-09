//! Public acceptance fixture for the held Darwin package workflow. Linux runs
//! the same CLI contract, while hosted macOS exercises the Darwin backend.
#![cfg(any(target_os = "linux", target_os = "macos"))]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn execute(program: &str, cwd: &Path, args: &[&str]) -> Vec<u8> {
    let output = Command::new(program)
        .current_dir(cwd)
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_AUTHOR_NAME", "Wosy package fixture")
        .env("GIT_AUTHOR_EMAIL", "fixture@example.invalid")
        .env("GIT_COMMITTER_NAME", "Wosy package fixture")
        .env("GIT_COMMITTER_EMAIL", "fixture@example.invalid")
        .args(args)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{program} {args:?} => {}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stderr),
    );
    output.stdout
}

struct Fixture(PathBuf);
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn public_add_pins_monorepo_and_sync_materializes_exact_revision() {
    let stamp = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH)
        .unwrap().as_nanos();
    let root = Fixture(std::env::temp_dir().join(format!("wosy-darwin-git-{}-{stamp}", std::process::id())));
    fs::create_dir(&root.0).unwrap();
    let project = root.0.join("project");
    let origin = root.0.join("upstream");
    let package = origin.join("packages/lib");
    fs::create_dir(&project).unwrap();
    fs::create_dir_all(package.join("src")).unwrap();
    let cli = env!("CARGO_BIN_EXE_wosy");
    let git = |args: &[&str]| execute("git", &origin, args);
    let wosy = |args: &[&str]| execute(cli, &project, args);
    wosy(&["init"]);
    git(&["init", "--quiet", "--template="]);
    fs::write(package.join("wosy.toml"), "[package]\nname = \"lib\"\nsource_root = \"src\"\n").unwrap();
    let before = b"%%start\nu8 value = 7;\n%%end\n";
    fs::write(package.join("src/library.w"), before).unwrap();
    fs::write(origin.join("outside.txt"), "outside selected package").unwrap();
    git(&["add", "."]);
    git(&["-c", "commit.gpgSign=false", "commit", "--quiet", "-m", "initial package"]);
    let head = git(&["rev-parse", "HEAD"]);
    let head = std::str::from_utf8(&head).unwrap().trim();

    wosy(&["dep", "add", "../upstream", "--path", "packages/lib/wosy.toml"]);
    let manifest = fs::read_to_string(project.join("wosy.toml")).unwrap();
    assert!(manifest.contains("[dependencies.lib]"));
    let lock = fs::read(project.join("wosy.lock")).unwrap();
    assert!(std::str::from_utf8(&lock).unwrap().contains(head));
    assert!(project.join("deps/std/src/bootstrap.w").is_file());
    assert!(!project.join("deps/lib").exists());

    fs::write(package.join("src/library.w"), b"%%start\nu8 value = 9;\n%%end\n").unwrap();
    git(&["add", "."]);
    git(&["-c", "commit.gpgSign=false", "commit", "--quiet", "-m", "move upstream HEAD"]);
    wosy(&["dep", "sync"]);
    wosy(&["dep", "sync"]);
    let checkout = project.join("deps/lib");
    assert_eq!(fs::read(checkout.join("src/library.w")).unwrap(), before);
    assert!(!checkout.join("outside.txt").exists());
    assert_eq!(fs::read(project.join("wosy.lock")).unwrap(), lock);
    assert!(project.join("deps/.wosy-pins/lib").is_file());
}
