//! Local Git acquisition without giving Git a live-origin pathname.
//!
//! Copy the primary object store into the *one* private staged repository,
//! rather than cloning the working tree or importing repository config,
//! remotes, hooks, alternates or index. Validate objects and the exact commit
//! in staging before letting the existing resolver inspect any package tree.

use super::{checked_output, held_stage_dir, isolated_git_in, GitDirectory, GitOid, StagedRepository};
use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::Path;

pub(super) struct LocalOrigin {
    metadata: GitDirectory,
}

impl LocalOrigin {
    pub(super) fn open(project: &GitDirectory, origin: &str) -> Result<Self, String> {
        let child = origin.strip_prefix("./")
            .ok_or("native macOS Git acquisition requires a project-child local repository")?;
        let child = Path::new(child);
        if !matches!(child.components().next(), Some(std::path::Component::Normal(name))
            if name == child.as_os_str())
        {
            return Err("native macOS Git requires one owned project-child repository name".into());
        }
        let repository = project.directory(child)?
            .ok_or("native macOS Git origin directory does not exist")?;
        let metadata = repository.directory(Path::new(".git"))?
            .ok_or("native macOS Git requires an ordinary local repository with a real .git directory")?;
        // An ordinary .git object store is self-contained. Worktrees,
        // shallow clones and alternates are different transport contracts.
        if ["commondir", "gitdir", "shallow"].into_iter()
            .try_fold(false, |found, name| {
                metadata.open(Path::new(name)).map(|entry| found || entry.is_some())
            })?
        {
            return Err("native macOS Git does not acquire shared or shallow repositories".into());
        }
        Ok(Self { metadata })
    }

    pub(super) fn import(
        &self,
        stage: &GitDirectory,
        repository: &StagedRepository,
        selected: Option<&GitOid>,
    ) -> Result<GitOid, String> {
        let commit = match selected {
            Some(oid) => oid.clone(),
            None => self.head()?,
        };
        let source = self.metadata.directory(Path::new("objects"))?
            .ok_or("native macOS Git origin has no primary object directory")?;
        if let Some(info) = source.directory(Path::new("info"))? {
            for forbidden in ["alternates", "http-alternates"] {
                if info.open(Path::new(forbidden))?.is_some() {
                    return Err("native macOS Git does not import alternate object stores".into());
                }
            }
        }

        let repositories = held_stage_dir(stage, Path::new("repositories"), false)?;
        let slot = repository.0.file_name().ok_or("private Git slot has no name")?;
        if repositories.open(Path::new(slot))?.is_some() {
            return Err("private Git repository slot already exists".into());
        }
        let format = if commit.as_str().len() == 64 { "--object-format=sha256" }
            else { "--object-format=sha1" };
        let mut init = isolated_git_in(&repositories);
        checked_output(init.arg("--git-dir").arg(slot)
            .args(["init", "--quiet", "--bare", "--template=", format]), "initialize local stage")?;
        let staged = repositories.directory(Path::new(slot))?
            .ok_or("initialized Git repository disappeared")?;
        let destination = staged.directory(Path::new("objects"))?
            .ok_or("initialized Git stage has no object directory")?;
        copy_objects(&source, &destination, commit.as_str().len())?;

        // Do not trust object filenames, hashes recorded in the live repo,
        // or tree-ID type tags alone. Git recomputes identities and checks
        // ancestry using only the copied objects in this isolated repository.
        let mut verify = isolated_git_in(&staged);
        checked_output(verify.args(["--git-dir", ".", "fsck", "--strict",
            "--no-reflogs", "--no-dangling"]).arg(commit.as_str()), "verify imported objects")?;
        let mut check_commit = isolated_git_in(&staged);
        let output = checked_output(check_commit.args(["--git-dir", ".", "rev-parse", "--verify"])
            .arg(format!("{}^{{commit}}", commit.as_str())), "verify imported commit")?;
        if GitOid::from_rev_parse(&output.stdout)? != commit {
            return Err("imported Git object is not the exact selected commit".into());
        }
        Ok(commit)
    }

    fn head(&self) -> Result<GitOid, String> {
        let contents = self.metadata.read_text(Path::new("HEAD"))?
            .ok_or("local Git repository has no HEAD")?;
        let mut reference = parse_ref_value(&contents)?;
        let mut seen = BTreeSet::new();
        loop {
            match reference {
                RefValue::Commit(oid) => return Ok(oid),
                RefValue::Symbolic(refname) => {
                    if !seen.insert(refname.clone()) {
                        return Err("local Git symbolic ref cycle".into());
                    }
                    reference = match ref_text(&self.metadata, &refname)? {
                        Some(text) => parse_ref_value(&text)?,
                        None => RefValue::Commit(self.packed_ref(&refname)?),
                    };
                }
            }
        }
    }

    fn packed_ref(&self, name: &str) -> Result<GitOid, String> {
        let packed = self.metadata.read_text(Path::new("packed-refs"))?
            .ok_or("local Git HEAD has no loose or packed target")?;
        find_packed_ref(&packed, name)
    }
}

enum RefValue {
    Commit(GitOid),
    Symbolic(String),
}

fn parse_ref_value(value: &str) -> Result<RefValue, String> {
    let value = value.strip_suffix('\n').unwrap_or(value);
    let Some(name) = value.strip_prefix("ref: ") else {
        return GitOid::parse(value).map(RefValue::Commit);
    };
    // Only a valid fully qualified ref may become a held-file selection.
    if !name.starts_with("refs/") || name.ends_with('.') || name.contains("..")
        || name.contains("@{") || name.bytes().any(|byte| byte <= b' ' || byte == 127
            || b"~^:?*[\\".contains(&byte))
        || name.split('/').any(|part| part.is_empty() || part.starts_with('.')
            || part.ends_with(".lock"))
    {
        return Err("invalid local Git symbolic refname".into());
    }
    Ok(RefValue::Symbolic(name.to_owned()))
}

fn ref_text(root: &GitDirectory, name: &str) -> Result<Option<String>, String> {
    let path = Path::new(name);
    let mut current = root.clone();
    for part in path.parent().expect("validated ref path has parent").components() {
        let std::path::Component::Normal(part) = part else {
            return Err("invalid local Git ref component".into());
        };
        let Some(next) = current.directory(Path::new(part))? else { return Ok(None); };
        current = next;
    }
    current.read_text(Path::new(path.file_name().expect("validated ref has leaf")))
}

fn find_packed_ref(source: &str, name: &str) -> Result<GitOid, String> {
    let mut result = None;
    for line in source.lines() {
        if line.is_empty() || line.starts_with(['#', '^']) { continue; }
        let Some((oid, reference)) = line.split_once(' ') else {
            return Err("invalid packed Git ref record".into());
        };
        if reference == name {
            if result.replace(GitOid::parse(oid)?).is_some() {
                return Err("duplicate packed Git ref".into());
            }
        }
    }
    result.ok_or_else(|| "local Git HEAD is unresolved".into())
}

fn hex_name(name: &str, length: usize) -> bool {
    name.len() == length && name.bytes().all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

fn copy_objects(source: &GitDirectory, destination: &GitDirectory, width: usize) -> Result<(), String> {
    for fanout in source.entries().map_err(|error| error.to_string())? {
        let Some(prefix) = fanout.to_str() else { continue; };
        if !hex_name(prefix, 2) { continue; }
        let from = source.directory(Path::new(prefix))?
            .ok_or("local loose object directory disappeared")?;
        let to = held_stage_dir(destination, Path::new(prefix), true)?;
        for name in from.entries().map_err(|error| error.to_string())? {
            if name.to_str().is_some_and(|name| hex_name(name, width - 2)) {
                copy_regular(&from, &to, Path::new(&name))?;
            }
        }
    }
    let Some(pack) = source.directory(Path::new("pack"))? else { return Ok(()); };
    let to = held_stage_dir(destination, Path::new("pack"), false)?;
    let mut files = BTreeMap::<String, u8>::new();
    for name in pack.entries().map_err(|error| error.to_string())? {
        let Some(name) = name.to_str() else { continue; };
        if name.ends_with(".promisor") {
            return Err("native macOS Git does not import promised object stores".into());
        }
        let Some((pack_id, ext)) = name.strip_prefix("pack-").and_then(|name| name.rsplit_once('.')) else {
            continue;
        };
        if !hex_name(pack_id, width) { continue; }
        let bit = match ext { "pack" => 1, "idx" => 2, _ => continue };
        *files.entry(pack_id.to_owned()).or_default() |= bit;
    }
    for (id, members) in files {
        if members != 3 { return Err("incomplete pack/index pair in local Git origin".into()); }
        for extension in ["pack", "idx"] {
            let filename = format!("pack-{id}.{extension}");
            copy_regular(&pack, &to, Path::new(&filename))?;
        }
    }
    Ok(())
}

fn copy_regular(source: &GitDirectory, destination: &GitDirectory, name: &Path) -> Result<(), String> {
    let mut from = source.source(name)?.ok_or("local Git object disappeared")?;
    let mut to = destination.create_private_file(name).map_err(|error| error.to_string())?;
    io::copy(&mut from, &mut to).map_err(|error| error.to_string())?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn qualify_git(cwd: &Path, args: &[&str]) -> String {
        // Fixture setup, not transport. No project or host Git config is
        // needed to create these known private bytes.
        let output = std::process::Command::new("git").current_dir(cwd)
            .env("GIT_CONFIG_NOSYSTEM", "1").env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env_remove("GIT_DIR").env_remove("GIT_WORK_TREE")
            .env_remove("GIT_CONFIG_COUNT").env_remove("GIT_CONFIG_PARAMETERS")
            .args(args).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8(output.stdout).unwrap().trim().to_owned()
    }

    #[test]
    fn darwin_git_package_transactions() {
        use crate::packages::{add_dependency, sync_dependencies, update_dependencies};
        use std::fs::{self, File};
        use std::path::PathBuf;

        let tmp = std::env::temp_dir().join(format!("wosy-darwin-git-{}", uuid::Uuid::now_v7()));
        fs::create_dir(&tmp).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
        }
        let _cleanup = Cleanup(tmp.clone());
        let app = tmp.join("app");
        let origin = app.join("upstream");
        let packages = origin.join("packages");
        for name in ["outer", "leaf"] {
            let dir = packages.join(name);
            fs::create_dir_all(dir.join("src")).unwrap();
            let mut manifest = format!("[package]\nname = \"{name}\"\nsource_root = \"src\"\n");
            if name == "outer" { manifest.push_str("\n[dependencies.leaf]\npath = \"../leaf\"\n"); }
            fs::write(dir.join("wosy.toml"), manifest).unwrap();
            fs::write(dir.join("src/library.w"), b"%%start\ni32 value = 17;\n%%end\n").unwrap();
        }
        fs::write(app.join("wosy.toml"), b"[package]\nname = \"app\"\n").unwrap();
        qualify_git(&origin, &["init", "-q", "--template=", "--object-format=sha1", "--initial-branch=main"]);
        let commit = |label: &str| {
            qualify_git(&origin, &["add", "--", "packages"]);
            qualify_git(&origin, &["-c", "user.name=Wosy QA", "-c", "user.email=fixture@example.invalid",
                "-c", "commit.gpgsign=false", "commit", "-qm", label]);
            qualify_git(&origin, &["rev-parse", "HEAD"])
        };
        let old = commit("initial graph");
        qualify_git(&origin, &["pack-refs", "--all"]);
        qualify_git(&origin, &["repack", "-ad"]);

        add_dependency(&app, "./upstream", Some("packages/outer")).unwrap();
        let lock_path = app.join("wosy.lock");
        let lock = fs::read_to_string(&lock_path).unwrap();
        assert_eq!(lock.lines().filter(|line| *line == format!("rev = \"{old}\"")).count(), 2);
        assert!(lock.contains("[packages.outer]") && lock.contains("[packages.leaf]"));
        let manifest = fs::read_to_string(app.join("wosy.toml")).unwrap();
        assert!(manifest.contains("[dependencies.outer]") && !manifest.contains("[dependencies.leaf]"));
        assert!(!app.join("deps").exists());

        for name in ["outer", "leaf"] {
            fs::write(packages.join(name).join("src/library.w"),
                b"%%start\ni32 value = 42;\n%%end\n").unwrap();
        }
        let new = commit("advanced graph");
        assert_ne!(old, new);
        sync_dependencies(&app).unwrap();
        assert_eq!(fs::read_to_string(&lock_path).unwrap(), lock);
        for name in ["outer", "leaf"] {
            assert_eq!(fs::read(app.join("deps").join(name).join("src/library.w")).unwrap(),
                b"%%start\ni32 value = 17;\n%%end\n");
        }
        update_dependencies(&app).unwrap();
        let new_lock = fs::read_to_string(&lock_path).unwrap();
        assert_eq!(new_lock.lines().filter(|line| *line == format!("rev = \"{new}\"")).count(), 2);
        for name in ["outer", "leaf"] {
            assert_eq!(fs::read(app.join("deps").join(name).join("src/library.w")).unwrap(),
                b"%%start\ni32 value = 42;\n%%end\n");
        }
        update_dependencies(&app).unwrap();
        assert_eq!(fs::read_to_string(&lock_path).unwrap(), new_lock);

        // Acquire the exact source directory first, then rename that ordinary
        // directory. The captured origin, not the new directory at the old
        // name, supplies the selected bytes and exact commit.
        let held = GitDirectory::new(File::open(&app).unwrap()).unwrap();
        let local = LocalOrigin::open(&held, "./upstream").unwrap();
        fs::rename(&origin, app.join("moved-source")).unwrap();
        fs::create_dir(&origin).unwrap();
        let mut stage = None;
        let temp = super::super::get_stage(&mut stage, &app, &held).unwrap();
        let (_, location) = temp.git_paths("ordinary-move").unwrap();
        assert_eq!(local.import(&temp.handle, &location, None).unwrap().as_str(), new);
        assert!(LocalOrigin::open(&held, "./upstream").is_err());
    }

    #[test]
    fn detached_loose_and_packed_refs_preserve_exact_ids() {
        let oid = "123456789abcdef0123456789abcdef012345678";
        assert!(matches!(parse_ref_value(&format!("{oid}\n")).unwrap(), RefValue::Commit(value) if value.as_str() == oid));
        assert!(matches!(parse_ref_value("ref: refs/heads/main\n").unwrap(), RefValue::Symbolic(name) if name == "refs/heads/main"));
        let packed = format!("# pack-refs with: sorted\n{oid} refs/heads/main\n");
        assert_eq!(find_packed_ref(&packed, "refs/heads/main").unwrap().as_str(), oid);
        assert!(find_packed_ref(&packed, "refs/heads/missing").is_err());
        assert!(find_packed_ref(&format!("{packed}{packed}"), "refs/heads/main").is_err());
    }
}
