//! Narrow installed handoff. Only trusted package builds may advertise this
//! owner; no project, CLI flag, caller environment, or PATH selects an image.

const PACKAGED_OWNER_BLAKE3: Option<&str> = option_env!("WOSY_INSTALLED_MAIN_FLOW_OWNER_BLAKE3");

/// Unbound developer builds intentionally keep their incumbent Check. A
/// bound installation must use its pinned owner or fail; it never retries
/// through the unpaired checker.
pub(crate) fn dispatch(target: Option<&str>, profile: &str) -> Option<Result<u8, String>> {
    PACKAGED_OWNER_BLAKE3.map(|digest| run_installed(digest, target, profile))
}

#[cfg(not(target_os = "linux"))]
fn run_installed(_: &str, _: Option<&str>, _: &str) -> Result<u8, String> {
    Err("check: this binary has a packaged MainFlow owner but its platform cannot verify that installation".into())
}

#[cfg(target_os = "linux")]
fn run_installed(digest: &str, target: Option<&str>, profile: &str) -> Result<u8, String> {
    use std::{fs::{File, OpenOptions}, io::{Seek, SeekFrom, Write}, net::Shutdown,
        os::fd::{AsRawFd, OwnedFd}, os::unix::{fs::OpenOptionsExt, net::UnixStream},
        path::Path, process::{Command, Stdio}};

    #[derive(serde::Serialize)]
    struct SelectedCheck<'a> {
        version: u16,
        root: &'a Path,
        target: Option<&'a str>,
        profile: &'a str,
        provider_blake3: String,
    }

    let error = |message: &str| format!("check: installed MainFlow owner: {message}");
    let pin = blake3::Hash::from_hex(digest).map_err(|_| error("invalid packaging digest"))?;
    let executable = std::fs::read_link("/proc/self/exe").map_err(|_| error("cannot identify the running Check image"))?;
    let directory = executable.parent().filter(|path| path.file_name() == Some(std::ffi::OsStr::new("bin")))
        .ok_or_else(|| error("the running image is not installed as bin/wosy"))?;
    if executable.file_name() != Some(std::ffi::OsStr::new("wosy")) {
        return Err(error("the running image is not installed as bin/wosy"));
    }
    let prefix = directory.parent().ok_or_else(|| error("invalid installation prefix"))?;
    let companion = prefix.join("libexec/wosy-main-flow-owner");
    let flags = rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::NONBLOCK;
    let mut owner = OpenOptions::new().read(true).custom_flags(flags.bits() as i32)
        .open(&companion).map_err(|_| error("cannot open the packaged companion"))?;
    let metadata = owner.metadata().map_err(|_| error("cannot inspect the packaged companion"))?;
    if !metadata.is_file() { return Err(error("the packaged companion is not a regular file")); }
    let owned = blake3::Hasher::new().update_reader(&mut owner)
        .map_err(|_| error("cannot hash the packaged companion"))?.finalize();
    if owned != pin { return Err(error("packaged companion digest does not match")); }
    owner.seek(SeekFrom::Start(0)).map_err(|_| error("cannot rewind the verified companion"))?;

    let current = std::env::current_dir().map_err(|e| error(&e.to_string()))?;
    let root = wosy_project::discover_root(&current).map_err(|e| error(&e))?
        .canonicalize().map_err(|e| error(&e.to_string()))?;
    let mut running = File::open("/proc/self/exe").map_err(|_| error("cannot open the running Check image"))?;
    let provider_blake3 = blake3::Hasher::new().update_reader(&mut running)
        .map_err(|_| error("cannot hash the running Check image"))?.finalize().to_hex().to_string();
    let mut payload = serde_json::to_vec(&SelectedCheck { version: 1, root: &root, target, profile, provider_blake3 })
        .map_err(|e| error(&e.to_string()))?;
    payload.push(b'\n');
    let (mut channel, peer) = UnixStream::pair().map_err(|e| error(&e.to_string()))?;
    // Exec the file descriptor we actually hashed. A rename after opening
    // does not turn verification into a claim about another binary.
    let mut child = Command::new(format!("/proc/self/fd/{}", owner.as_raw_fd()))
        .arg("main-flow-owner").env_clear().stdin(Stdio::from(OwnedFd::from(peer)))
        .stdout(Stdio::inherit()).stderr(Stdio::inherit())
        .spawn().map_err(|e| error(&e.to_string()))?;
    if let Err(cause) = channel.write_all(&payload).and_then(|_| channel.shutdown(Shutdown::Write)) {
        let _ = child.kill();
        let _ = child.wait();
        return Err(error(&cause.to_string()));
    }
    drop(channel);
    let status = child.wait().map_err(|e| error(&e.to_string()))?;
    status.code().and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| error("companion terminated without an exit status"))
}
