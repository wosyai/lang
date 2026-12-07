//! Installed one-shot Check custody helper. No project or command-line provider selector.
use std::process::ExitCode;

#[cfg(target_os = "linux")]
mod canonical_check_owner;

#[cfg(target_os = "linux")]
mod canonical_check_queries;

#[cfg(target_os = "linux")]
mod linux {
    use serde::Deserialize;
    use std::{fs::File, io::{self, Read}, os::unix::{fs::MetadataExt, net::UnixStream},
        path::PathBuf, process::ExitCode, time::Duration};
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        version: u8,
        root: PathBuf,
        target: Option<String>,
        profile: String,
        demand: super::canonical_check_owner::CheckDemand,
        provider_blake3: String,
    }

    pub fn run() -> Result<ExitCode, Box<dyn std::error::Error + Send + Sync>> {
        if !std::env::args_os().skip(1).eq([std::ffi::OsString::from("main-flow-owner")]) {
            return Err("expected the installed Check owner launch".into());
        }
        let socket = UnixStream::from(rustix::io::dup(io::stdin())?);
        let peer = rustix::net::sockopt::socket_peercred(&socket)?;
        if Some(peer.pid) != rustix::process::getppid() || peer.uid != rustix::process::geteuid() {
            return Err("Check owner channel is not attached to its launching process".into());
        }
        let own = std::env::current_exe()?;
        let libexec = own.parent().ok_or("missing Check owner installation directory")?;
        if own.file_name().and_then(|s| s.to_str()) != Some("wosy-main-flow-owner")
            || libexec.file_name().and_then(|s| s.to_str()) != Some("libexec") {
            return Err("Check owner is outside its installed layout".into());
        }
        let prefix = libexec.parent().ok_or("missing Check installation prefix")?;
        let provider = File::open(format!("/proc/{}/exe", peer.pid.as_raw_nonzero()))?;
        let expected = File::open(prefix.join("bin/wosy"))?.metadata()?;
        let actual = provider.metadata()?;
        if !actual.is_file() || (actual.dev(), actual.ino()) != (expected.dev(), expected.ino()) {
            return Err("Check provider is not the installed sibling executable".into());
        }
        socket.set_read_timeout(Some(Duration::from_secs(5)))?;
        let mut reader=std::io::BufReader::new(socket.try_clone()?);
        let mut bytes=Vec::new();
        std::io::BufRead::read_until(&mut (&mut reader).take(32769),b'\n',&mut bytes)?;
        if bytes.len() > 32768 { return Err("oversized Check owner request".into()); }
        let request: Request = serde_json::from_slice(&bytes)?;
        if request.version != 4 || (!request.demand.main_flow_only && request.demand.limit.is_none())
            || !request.root.is_absolute()
            || request.root.canonicalize()? != request.root {
            return Err("invalid installed Check owner request".into());
        }
        let hash = blake3::Hash::from_hex(&request.provider_blake3)?;
        if hash.to_hex().as_str() != request.provider_blake3 {
            return Err("Check provider pin must be canonical BLAKE3".into());
        }
        let actual=blake3::Hasher::new().update_reader(&provider)?.finalize();
        if actual!=hash{return Err("canonical evaluator differs from its declared image".into())}
        socket.set_read_timeout(None)?;
        let mut socket=socket;
        tokio::runtime::Builder::new_current_thread().enable_all().build()?.block_on(
            super::canonical_check_owner::run(&request.root,request.target.as_deref(),&request.profile,
                request.demand,*hash.as_bytes(),&mut reader,&mut socket))?;
        Ok(ExitCode::SUCCESS)
    }
}

#[cfg(target_os = "linux")]
fn main() -> ExitCode {
    match linux::run() {
        Ok(status) => status,
        Err(error) => { eprintln!("wosy: {error}"); 2.into() }
    }
}

#[cfg(not(target_os = "linux"))]
fn main() -> ExitCode {
    eprintln!("wosy: this Check owner is only installed on Linux");
    2.into()
}
