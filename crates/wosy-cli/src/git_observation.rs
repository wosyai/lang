//! Read-only Git provenance for the selected workspace. Git is discovery,
//! not a substitute for hashing the actual selected source file bytes.
use std::{io, path::Path, process::{Command, Output}};
use wosy_protocol::GitSource;

pub struct GitObservation {
    pub source: GitSource,
    pub branch: Option<String>,
    pub dirty: bool,
}

pub fn observe(project: &Path) -> io::Result<Option<GitObservation>> {
    let run = |args: &[&str]| git(project, args);
    let inside = match run(&["rev-parse", "--is-inside-work-tree"]) {
        Ok(result) => result,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error),
    };
    if !inside.status.success() || inside.stdout != b"true\n" { return Ok(None); }

    let before = run(&["rev-parse", "--verify", "HEAD^{commit}"])?;
    if !before.status.success() {
        // A new repository without a first commit cannot claim a Git tree.
        return Ok(None);
    }
    let revision = exact_git_oid(&before)?;
    let tree_spec = format!("{revision}^{{tree}}");
    let tree = exact_git_oid(&run(&["rev-parse", "--verify", &tree_spec])?)?;
    if tree.len() != revision.len() { return Err(invalid("Git tree and commit use different hash formats")); }
    let branch = run(&["symbolic-ref", "--quiet", "--short", "HEAD"])?;
    let branch = if branch.status.success() {
        Some(text(&branch.stdout)?.to_owned())
    } else if branch.status.code() == Some(1) {
        None
    } else { return Err(invalid("cannot identify the workspace branch")); };
    let status = run(&["status", "--porcelain=v2", "-z", "--untracked-files=normal", "--", "."])?;
    if !status.status.success() { return Err(invalid("cannot observe the workspace Git worktree")); }
    let remote = run(&["config", "--get", "remote.origin.url"])?;
    let origin = remote.status.success().then(|| text(&remote.stdout).ok())
        .flatten().and_then(canonical_remote).unwrap_or_else(|| {
            let mut hash = blake3::Hasher::new_derive_key("Wosy Git workspace fallback origin v1");
            hash.update(project.as_os_str().as_encoded_bytes());
            format!("local-workspace:{}", hash.finalize().to_hex())
        });
    let after = exact_git_oid(&run(&["rev-parse", "--verify", "HEAD^{commit}"])?)?;
    let after_branch = run(&["symbolic-ref", "--quiet", "--short", "HEAD"])?;
    if revision != after || after_branch.stdout != branch.as_deref().map_or_else(Vec::new, |value| format!("{value}\n").into_bytes()) {
        return Err(io::Error::new(io::ErrorKind::WouldBlock, "Git HEAD changed during workspace observation"));
    }
    Ok(Some(GitObservation { source: GitSource { origin, revision, tree }, branch, dirty: !status.stdout.is_empty() }))
}

fn git(project: &Path, arguments: &[&str]) -> io::Result<Output> {
    let mut command = Command::new("git");
    // The project path chosen by the caller, not ambient Git process
    // overrides, determines the worktree. No fetch, hook or optional write.
    for variable in ["GIT_DIR", "GIT_COMMON_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_CONFIG", "GIT_CONFIG_COUNT", "GIT_CONFIG_PARAMETERS"]
    {
        command.env_remove(variable);
    }
    command.current_dir(project).env("GIT_TERMINAL_PROMPT", "0")
        .args(["--no-optional-locks", "-c", "core.fsmonitor=false", "-c", "core.untrackedCache=false"])
        .args(arguments).output()
}

fn text(bytes: &[u8]) -> io::Result<&str> {
    std::str::from_utf8(bytes).map(str::trim_end).map_err(io::Error::other)
}

fn exact_git_oid(result: &Output) -> io::Result<String> {
    let value = text(&result.stdout)?;
    if !result.status.success() || !matches!(value.len(), 40 | 64)
        || !value.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
    {
        return Err(invalid("Git returned no exact object identity"));
    }
    Ok(value.to_owned())
}

/// The configured remote is not fetched. It may contain credentials, which
/// are deliberately discarded before returning an origin to the protocol.
fn canonical_remote(raw: &str) -> Option<String> {
    let (authority, path, separate) = if let Some((scheme, rest)) = raw.split_once("://") {
        if !matches!(scheme, "https" | "ssh" | "git" | "http") { return None; }
        let (authority, path) = rest.split_once('/')?;
        (authority, path, "/")
    } else {
        let (authority, path) = raw.split_once(':')?;
        if !authority.contains('@') { return None; }
        (authority, path, "/")
    };
    let host = authority.rsplit('@').next()?;
    let path = path.split(['?', '#']).next()?.trim_end_matches('/').trim_end_matches(".git");
    if host.is_empty() || path.is_empty() || host.contains(['/', '\\']) || path.contains(['@', '\\'])
        || raw.chars().any(char::is_control)
    {
        return None;
    }
    Some(format!("remote:{}{separate}{path}", host.to_ascii_lowercase()))
}

fn invalid(message: &'static str) -> io::Error { io::Error::new(io::ErrorKind::InvalidData, message) }

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn git_provenance_never_keeps_remote_credentials_or_query() {
        let canonical = canonical_remote("https://user:password@Example.Com/team/repo.git?access_token=secret");
        assert_eq!(canonical.as_deref(), Some("remote:example.com/team/repo"));
        assert_eq!(canonical, canonical_remote("git@example.com:team/repo.git"));
        assert_eq!(canonical_remote("file:///path/owned/repo"), None);
    }
}
