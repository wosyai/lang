//! A pin policy may use this observation only after it also proves that the
//! successful artifact and semantic root belong to the same selected cut.
//! This is not an artifact authority, a Git lock, or a synthetic branch.

use super::Result;
use std::{ffi::OsStr, fs, io, os::unix::ffi::OsStrExt, path::{Path, PathBuf}, process::{Command, Output}};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GitPinObservation {
    worktree: PathBuf,
    branch: Option<String>,
    head: Option<String>,
    dirty: bool,
}

impl GitPinObservation {
    pub fn branch(&self) -> Option<&str> { self.branch.as_deref() }
    pub fn dirty(&self) -> bool { self.dirty }

    /// Read the actual project Git worktree, not files included in a target.
    /// An ordinary non-Git project returns no Git observation; a present
    /// repository with failed/invalid Git observations reports an error.
    pub fn capture(project: &Path) -> Result<Option<Self>> {
        let project = project.canonicalize()?;
        let mut expected_owner = None;
        for parent in project.ancestors() {
            match fs::symlink_metadata(parent.join(".git")) {
                Ok(meta) if meta.is_dir() || meta.is_file() => {
                    expected_owner = Some(parent);
                    break;
                }
                Ok(_) => return Err("Git worktree marker must be a directory or regular file".into()),
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => return Err(error.into()),
            }
        }
        let Some(expected_owner) = expected_owner else { return Ok(None); };
        let raw_owner = git(&project, &["rev-parse", "--show-toplevel"])?;
        let raw_owner = bytes(&raw_owner, "Git worktree")?.strip_suffix(b"\n").ok_or("unframed Git worktree path")?;
        let worktree = PathBuf::from(OsStr::from_bytes(raw_owner)).canonicalize()?;
        if worktree != expected_owner { return Err("Git resolved a different worktree from the project".into()); }
        let branch_before = branch(&worktree)?;
        let status = git(&worktree, &[
            "-c", "core.fsmonitor=false", "-c", "core.untrackedCache=false", "status",
            "--porcelain=v2", "--branch", "-z", "--untracked-files=normal", "--ignore-submodules=none",
        ])?;
        let status = bytes(&status, "Git worktree status")?;
        if !status.ends_with(&[0]) { return Err("invalid Git worktree status framing".into()); }
        let mut oid = None;
        let mut branch_header = None;
        let mut dirty = false;
        let mut rename_original = false;
        for record in status[..status.len() - 1].split(|&b| b == 0) {
            if rename_original {
                if record.is_empty() { return Err("truncated renamed Git path".into()); }
                rename_original = false;
            } else if let Some(value) = record.strip_prefix(b"# branch.oid ") {
                if oid.replace(parse_oid(value)?).is_some() { return Err("duplicate Git HEAD status".into()); }
            } else if let Some(value) = record.strip_prefix(b"# branch.head ") {
                if branch_header.replace(std::str::from_utf8(value)?).is_some() {
                    return Err("duplicate Git branch status".into());
                }
            } else if record.starts_with(b"# branch.upstream ") || record.starts_with(b"# branch.ab ") {
                // Tracking information does not alter the observed local branch.
            } else if record.starts_with(b"1 ") || record.starts_with(b"2 ") || record.starts_with(b"u ")
                || record.starts_with(b"? ")
            {
                dirty = true;
                rename_original = record.starts_with(b"2 ");
            } else {
                return Err("unrecognized Git worktree status record".into());
            }
        }
        if rename_original { return Err("missing renamed Git path".into()); }
        let head = oid.ok_or("missing Git HEAD status")?;
        let status_branch = branch_header.ok_or("missing Git branch status")?;
        let expected_branch = branch_before.as_deref()
            .map(|name| name.strip_prefix("refs/heads/").expect("verified branch namespace"))
            .unwrap_or("(detached)");
        if status_branch != expected_branch || branch(&worktree)? != branch_before {
            return Err("Git branch changed during pin observation".into());
        }
        let current = git(&worktree, &["rev-parse", "--verify", "--quiet", "HEAD"])?;
        match &head {
            Some(expected) if single_line(&current, "Git current HEAD")? == expected => {}
            None if current.status.code() == Some(1) && current.stdout.is_empty() && current.stderr.is_empty() => {}
            _ => return Err("Git HEAD changed during pin observation".into()),
        }
        Ok(Some(Self { worktree, branch: branch_before, head, dirty }))
    }
}

fn parse_oid(value: &[u8]) -> Result<Option<String>> {
    if value == b"(initial)" { return Ok(None); }
    if !matches!(value.len(), 40 | 64) || !value.iter().all(|&b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err("invalid full Git HEAD identity".into());
    }
    Ok(Some(std::str::from_utf8(value)?.to_owned()))
}

fn branch(root: &Path) -> Result<Option<String>> {
    let result = git(root, &["symbolic-ref", "--quiet", "HEAD"])?;
    if result.status.code() == Some(1) && result.stdout.is_empty() && result.stderr.is_empty() {
        return Ok(None);
    }
    let branch = single_line(&result, "Git branch")?;
    if !branch.strip_prefix("refs/heads/").is_some_and(|name| !name.is_empty()) {
        return Err("Git HEAD is not associated with a branch reference".into());
    }
    Ok(Some(branch.to_owned()))
}

fn git(root: &Path, args: &[&str]) -> io::Result<Output> {
    let mut command = Command::new("git");
    // An invocation may have tools' repository overrides, but the declared
    // project path is the only owner of this local pin observation.
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("GIT_") { command.env_remove(key); }
    }
    command.current_dir(root).arg("--no-optional-locks").args(args).output()
}

fn bytes<'a>(result: &'a Output, what: &str) -> Result<&'a [u8]> {
    if result.status.success() { return Ok(&result.stdout); }
    Err(format!("{what} failed: {}", String::from_utf8_lossy(&result.stderr).trim()).into())
}

fn single_line<'a>(result: &'a Output, what: &str) -> Result<&'a str> {
    let data = bytes(result, what)?;
    let data = data.strip_suffix(b"\n").ok_or("unframed Git line")?;
    if data.is_empty() || data.iter().any(u8::is_ascii_control) { return Err("invalid Git line".into()); }
    Ok(std::str::from_utf8(data)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{SystemTime, UNIX_EPOCH};

    #[test]
    fn reads_real_branch_detach_edits_and_untracked_state_without_creating_files() {
        let nonce = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        struct Scratch(PathBuf);
        impl Drop for Scratch { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
        let scratch = Scratch(std::env::temp_dir().join(format!("wosy-git-pin-{}-{nonce}", std::process::id())));
        let root = &scratch.0;
        fs::create_dir(root).unwrap();
        assert!(GitPinObservation::capture(root).unwrap().is_none());
        let checked = |args: &[&str]| {
            let out = git(root, args).unwrap();
            assert!(out.status.success(), "{args:?}: {}", String::from_utf8_lossy(&out.stderr));
        };
        checked(&["init","--initial-branch","retention"]);
        let unborn = GitPinObservation::capture(root).unwrap().unwrap();
        assert_eq!(unborn.branch(), Some("refs/heads/retention"));
        assert!(unborn.head.is_none() && !unborn.dirty());
        fs::write(root.join("source.w"), b"first").unwrap();
        assert!(GitPinObservation::capture(root).unwrap().unwrap().dirty());
        checked(&["add","source.w"]);
        checked(&["-c","user.name=Fixture","-c","user.email=fixture@example.invalid","-c","commit.gpgsign=false","commit","-m","authored"]);
        let initial = GitPinObservation::capture(root).unwrap().unwrap();
        assert!(!initial.dirty() && initial.head.is_some());
        fs::write(root.join("source.w"), b"edited").unwrap();
        let edited = GitPinObservation::capture(root).unwrap().unwrap();
        assert!(edited.dirty());
        assert_eq!(edited.branch(), initial.branch());
        assert_eq!(edited.head, initial.head);
        checked(&["checkout","--detach"]);
        let detached = GitPinObservation::capture(root).unwrap().unwrap();
        assert!(detached.dirty() && detached.branch().is_none());
        assert_eq!(detached.head, initial.head);
        assert!(!root.join(".wosy").exists());
    }
}
