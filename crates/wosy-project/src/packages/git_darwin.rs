//! Use child-local held working directories instead of reopening a project or
//! staging directory by its original name. A local origin uses a separate,
//! read-only Git producer; only its object pack reaches the private receiver.

use super::{GitDirectory, GitOid, GitProject, GitSource, checked_output, git_command, read_oid};
use std::fs::OpenOptions;
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::process::{Command, Stdio};

enum Origin<'a> {
    Remote(&'a str),
    Local(GitDirectory),
}

fn open_repository(project: &GitProject, origin: &str) -> Result<GitDirectory, String> {
    // The declared local origin can intentionally be a sibling or an
    // absolute path. Resolve the chosen input once; the project's stage and
    // all subsequent Git reads are independent of the input's display path.
    let root = project.root.join(origin).canonicalize()
        .map_err(|e| format!("cannot resolve local Git origin: {e}"))?;
    #[cfg(target_os = "macos")]
    let no_follow = libc::O_NOFOLLOW_ANY;
    #[cfg(target_os = "linux")]
    let no_follow = libc::O_NOFOLLOW;
    let file = OpenOptions::new().read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_CLOEXEC | no_follow)
        .open(root)
        .map_err(|e| format!("cannot hold local Git origin: {e}"))?;
    let root = GitDirectory::new(file)?;
    let metadata = root.directory(Path::new(".git"))?.unwrap_or(root);
    if metadata.source(Path::new("HEAD"))?.is_none()
        || metadata.directory(Path::new("objects"))?.is_none()
    {
        return Err("local Git origin requires a held ordinary or bare repository".to_owned());
    }
    // The transfer has no authority to read a different object store.
    for name in ["objects/info/alternates", "objects/info/http-alternates", "commondir"] {
        if metadata.open(Path::new(name))?.is_some() {
            return Err(format!("local Git origin requires an independent object store ({name})"));
        }
    }
    Ok(metadata)
}

fn identify_origin<'a>(project: &GitProject, origin: &'a str) -> Result<Origin<'a>, String> {
    if let Some((scheme, _)) = origin.split_once("://") {
        if matches!(scheme, "https" | "http" | "ssh" | "git") {
            return Ok(Origin::Remote(origin));
        }
        return Err(format!("unsupported Git URL scheme on macOS: {scheme}"));
    }
    if origin.contains("::") {
        return Err("external Git transport helpers are not supported".to_owned());
    }
    if origin.split_once(':').is_some_and(|(host, _)| !host.contains('/') && !host.is_empty()) {
        return Ok(Origin::Remote(origin));
    }
    open_repository(project, origin).map(Origin::Local)
}

fn local_command(origin: &GitDirectory) -> Result<Command, String> {
    let mut command = Command::new("git");
    origin.use_as_child_directory(&mut command).map_err(|e| e.to_string())?;
    command.args(["--git-dir", ".", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false"])
        .env_remove("GIT_CONFIG")
        .env_remove("GIT_CONFIG_COUNT")
        .env_remove("GIT_CONFIG_PARAMETERS")
        .env_remove("GIT_EXEC_PATH")
        .env("GIT_ALLOW_PROTOCOL", "")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null")
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .stdin(Stdio::null());
    for key in ["GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
        "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_NAMESPACE",
        "GIT_QUARANTINE_PATH", "GIT_SHALLOW_FILE"]
    {
        command.env_remove(key);
    }
    Ok(command)
}

fn remote_tip(git: &GitProject, stage: &GitDirectory, url: &str) -> Result<GitOid, String> {
    let result = checked_output(git_command(&git.directory, stage, None)?
        .env("GIT_ALLOW_PROTOCOL", "https:http:ssh:git")
        .args(["ls-remote", "--exit-code", "--"]).arg(url).arg("HEAD"),
        "resolve Git HEAD")?;
    let stdout = std::str::from_utf8(&result.stdout).map_err(|_| "Git HEAD response is not UTF-8")?;
    let mut lines = stdout.lines();
    let (oid, name) = lines.next().and_then(|row| row.split_once('\t'))
        .ok_or("Git did not provide a selected HEAD")?;
    if name != "HEAD" || lines.next().is_some() {
        return Err("Git HEAD response did not name a single revision".to_owned());
    }
    GitOid::from_rev_parse(format!("{oid}\n").as_bytes())
}

fn local_pack(
    origin: &GitDirectory,
    mut receiver: Command,
    receiver_dir: &GitDirectory,
    revision: &GitOid,
) -> Result<(), String> {
    // Preserve the local repository's declared shallow boundary. Never read
    // an arbitrary pathname supplied by the child process.
    if let Some(mut input) = origin.source(Path::new("shallow"))? {
        let mut out = receiver_dir.create_private_file(Path::new("shallow")).map_err(|e| e.to_string())?;
        std::io::copy(&mut input, &mut out).map_err(|e| format!("cannot copy Git shallow boundary: {e}"))?;
    }
    let mut producer = local_command(origin)?.args(["pack-objects", "--stdout", "--revs", "--quiet"])
        .stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null())
        .spawn().map_err(|e| format!("cannot start held local Git producer: {e}"))?;
    let mut input = producer.stdin.take().expect("piped Git producer stdin");
    let output = producer.stdout.take().expect("piped Git producer stdout");
    let input_result = input.write_all(format!("{}\n", revision.as_str()).as_bytes());
    drop(input);
    let result = match input_result {
        Ok(()) => checked_output(receiver.args(["index-pack", "--stdin", "--strict"])
            .stdin(Stdio::from(output)), "import held Git pack").map(|_| ()),
        Err(error) => { drop(output); Err(format!("cannot select local Git pack revision: {error}")) }
    };
    if result.is_err() { let _ = producer.kill(); }
    let status = producer.wait().map_err(|e| format!("cannot reap held Git producer: {e}"))?;
    result?;
    if !status.success() { return Err(format!("held local Git producer failed: {status}")); }
    Ok(())
}

pub(super) fn fetch(
    git: &GitProject,
    stage: &GitDirectory,
    receiver: &Path,
    source: &GitSource,
    exact: Option<&GitOid>,
    full_history: bool,
) -> Result<GitOid, String> {
    let origin = identify_origin(git, &source.origin)?;
    let revision = match (exact, &origin) {
        (Some(exact), _) => exact.clone(),
        (None, Origin::Remote(url)) => remote_tip(git, stage, url)?,
        (None, Origin::Local(origin)) => {
            let output = checked_output(local_command(origin)?.args(["rev-parse", "--verify", "HEAD^{commit}"]),
                "resolve held local Git HEAD")?;
            GitOid::from_rev_parse(&output.stdout)?
        }
    };
    let receiver_dir = stage.ensure_subdirectories(receiver)?;
    // Linux exercises the common transport routines in a test using its
    // existing descriptor path hookup (not an emulated macOS syscall).
    #[cfg(target_os = "linux")]
    let linux_receiver = stage.descriptor_path().map_err(|e| e.to_string())?.join(receiver);
    #[cfg(target_os = "linux")]
    let receiver = linux_receiver.as_path();
    let object_format = if revision.as_str().len() == 64 { "--object-format=sha256" } else { "--object-format=sha1" };
    let mut init = git_command(&git.directory, &receiver_dir, None)?;
    #[cfg(target_os = "linux")]
    init.current_dir(receiver_dir.descriptor_path().map_err(|e| e.to_string())?);
    init.env("GIT_ALLOW_PROTOCOL", "").env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", "/dev/null").env_remove("GIT_CONFIG_COUNT")
        .env_remove("GIT_CONFIG_PARAMETERS");
    checked_output(init.args(["init", "--quiet", "--bare", "--template=", object_format, "."]), "init held Git receiver")?;
    let command = git_command(&git.directory, stage, Some(receiver))?;
    match origin {
        Origin::Remote(url) => {
            let mut command = command;
            command.env("GIT_ALLOW_PROTOCOL", "https:http:ssh:git")
                .args(["fetch", "--quiet", "--no-tags", "--no-recurse-submodules"]);
            if !full_history { command.arg("--depth=1"); }
            checked_output(command.arg("--").arg(url).arg(revision.as_str()), "fetch held Git revision")?;
            if read_oid(&git.directory, stage, receiver, "FETCH_HEAD^{commit}")? != revision {
                return Err("remote Git fetch did not produce the selected revision".to_owned());
            }
        }
        Origin::Local(origin) => local_pack(&origin, command, &receiver_dir, &revision)?,
    }
    let selector = format!("{}^{{commit}}", revision.as_str());
    if read_oid(&git.directory, stage, receiver, &selector)? != revision {
        return Err("held Git receiver did not produce the selected revision".to_owned());
    }
    Ok(revision)
}


#[cfg(test)]
mod tests {
    use super::*;
    use std::fs::{self, File};
    use std::path::PathBuf;

    #[test]
    fn held_local_transport_records_selected_tip_and_exact_replay() {
        let root = std::env::temp_dir().join(format!("wosy-local-git-{}", uuid::Uuid::now_v7()));
        fs::create_dir(&root).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
        }
        let _cleanup = Cleanup(root.clone());
        let project = root.join("project");
        let origin = root.join("upstream");
        let stage = root.join("stage");
        for dir in [&project, &origin, &stage] { fs::create_dir(dir).unwrap(); }
        let git = |args: &[&str]| {
            let output = Command::new("git").current_dir(&origin)
                .env("GIT_CONFIG_GLOBAL", "/dev/null").env("GIT_CONFIG_NOSYSTEM", "1")
                .args(args).output().unwrap();
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            output.stdout
        };
        git(&["init", "--quiet", "--template="]);
        fs::write(origin.join("fixture"), b"initial content").unwrap();
        git(&["add", "fixture"]);
        git(&["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
            "-c", "commit.gpgSign=false", "commit", "--quiet", "-m", "initial"]);
        let project = GitProject { directory: GitDirectory::new(File::open(&project).unwrap()).unwrap(),
            root: project };
        let stage = GitDirectory::new(File::open(&stage).unwrap()).unwrap();
        let source = GitSource { origin: "../upstream".to_owned(), package_path: ".".to_owned() };
        let initial = fetch(&project, &stage, Path::new("first"), &source, None, false).unwrap();
        assert_eq!(initial, GitOid::from_rev_parse(&git(&["rev-parse", "HEAD"])).unwrap());
        fs::write(origin.join("fixture"), b"new content").unwrap();
        git(&["add", "fixture"]);
        git(&["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
            "-c", "commit.gpgSign=false", "commit", "--quiet", "-m", "next"]);
        let pinned = fetch(&project, &stage, Path::new("second"), &source, Some(&initial), false).unwrap();
        assert_eq!(initial, pinned);
        assert_ne!(initial, GitOid::from_rev_parse(&git(&["rev-parse", "HEAD"])).unwrap());
    }
}
