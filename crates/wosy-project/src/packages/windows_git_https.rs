use super::{GitDirectory, Path, Command, validate_windows_blob_path};

/// Network acquisition is explicitly anonymous HTTPS. Do not inherit an
/// ambient credential helper, proxy, redirect or TLS-verification override.
pub(super) enum Transport {
    Local { _origin: GitDirectory, _metadata: GitDirectory },
    Https,
}

impl Transport {
    pub(super) fn open(project: &GitDirectory, source: &str) -> Result<Self, String> {
        if !project.is_detached_windows() {
            return Err("native Windows Git requires a held project directory".into());
        }
        if source.starts_with("https://") {
            validate_https(source)?;
            // Do not silently expand a more restrictive host transport rule.
            if let Some(allowed) = std::env::var_os("GIT_ALLOW_PROTOCOL") {
                if !allowed.to_str().is_some_and(|allowed| allowed.split(':').any(|name| name == "https")) {
                    return Err("native HTTPS Git is excluded by GIT_ALLOW_PROTOCOL".into());
                }
            }
            return Ok(Self::Https);
        }
        let path = source.strip_prefix("./").ok_or(
            "native Windows Git accepts only an owned project-relative repository or anonymous HTTPS",
        )?;
        let relative = Path::new(path);
        let mut components = relative.components();
        if !matches!(components.next(), Some(std::path::Component::Normal(component)) if component == relative.as_os_str())
            || components.next().is_some() {
            return Err("native Windows Git accepts only an owned project-relative repository or anonymous HTTPS".into());
        }
        validate_windows_blob_path(relative)?;
        let origin = project.directory(relative)?.ok_or("native Git repository is not an owned directory")?;
        let metadata = origin.directory(Path::new(".git"))?
            .ok_or("native Windows Git requires an ordinary local repository with a held .git directory")?;
        Ok(Self::Local { _origin: origin, _metadata: metadata })
    }

    pub(super) fn configure(&self, mut command: Command, stage: &GitDirectory) -> Result<Command, String> {
        if let Self::Https = self {
            let cwd = stage.descriptor_path().map_err(|error| format!("cannot resolve owned HTTPS stage: {error}"))?;
            configure_https(&mut command, &cwd)?;
        }
        Ok(command)
    }
}

fn validate_https(origin: &str) -> Result<(), String> {
    let invalid = || "native Windows Git requires an anonymous HTTPS URL with an explicit repository path and no credentials".to_owned();
    let (authority, path) = origin.strip_prefix("https://").and_then(|rest| rest.split_once('/'))
        .ok_or_else(invalid)?;
    let (host, port) = match authority.split_once(':') {
        Some((host, port)) => (host, Some(port)),
        None => (authority, None),
    };
    let valid_port = port.is_none_or(|port| !port.is_empty()
        && port.bytes().all(|byte| byte.is_ascii_digit())
        && port.parse::<u16>().is_ok_and(|value| value != 0));
    let valid_host = host.split('.').all(|label| !label.is_empty() && label.len() <= 63
        && label.as_bytes()[0].is_ascii_alphanumeric()
        && label.as_bytes()[label.len() - 1].is_ascii_alphanumeric()
        && label.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'-'));
    let valid_path = path.split('/').all(|segment| !segment.is_empty()
        && !matches!(segment, "." | "..")
        && segment.bytes().all(|byte| byte.is_ascii_alphanumeric() || b"-._~".contains(&byte)));
    if !valid_port || !valid_host || !valid_path { return Err(invalid()); }
    Ok(())
}

fn configure_https(command: &mut Command, stage: &Path) -> Result<(), String> {
    let parent = stage.parent().ok_or("native HTTPS stage has no verified parent")?;
    if parent.to_string_lossy().contains([';', '"']) {
        return Err("native HTTPS worktree path cannot be used as a Git config-discovery boundary".into());
    }
    // clone does not have a --git-dir yet. Its current directory is our
    // private stage and Git cannot walk up into a customer repository's config.
    command.current_dir(stage)
        .env("GIT_CEILING_DIRECTORIES", parent)
        .env("GIT_ALLOW_PROTOCOL", "https")
        // Git/libcurl may look for a netrc file outside gitconfig. The stage
        // root is owned by this one acquisition and has no caller home files.
        .env("HOME", stage)
        .env("USERPROFILE", stage)
        .env("XDG_CONFIG_HOME", stage)
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GCM_INTERACTIVE", "never")
        .args([
            "-c", "protocol.allow=never",
            "-c", "protocol.https.allow=always",
            "-c", "http.sslVerify=true",
            "-c", "http.followRedirects=false",
            "-c", "http.proxy=",
            "-c", "http.extraHeader=",
            "-c", "http.emptyAuth=false",
            "-c", "http.delegation=none",
            "-c", "credential.helper=",
            "-c", "core.askPass=",
        ]);
    for key in [
        "GIT_ASKPASS", "SSH_ASKPASS", "GIT_SSL_NO_VERIFY", "GIT_SSL_CAINFO",
        "GIT_SSL_CAPATH", "GIT_SSL_CERT", "GIT_SSL_KEY", "GIT_SSL_CERT_PASSWORD_PROTECTED",
        "GIT_SSL_VERSION", "GIT_SSL_CIPHER_LIST", "CURL_CA_BUNDLE", "SSL_CERT_FILE",
        "SSL_CERT_DIR", "HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY", "NO_PROXY", "NETRC",
        "GIT_TRACE", "GIT_TRACE_CURL", "GIT_CURL_VERBOSE", "SSLKEYLOGFILE",
        "GIT_TRACE2", "GIT_TRACE2_EVENT", "GIT_TRACE2_PERF",
    ] {
        command.env_remove(key);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn https_admission_preserves_exact_provider_origin_and_repository_path() {
        for url in [
            "https://git.example.test/Group/loader.git",
            "https://git.example.test:8443/Group/subgroup/repository",
            "https://localhost/source.repo",
        ] {
            assert_eq!(validate_https(url), Ok(()), "{url}");
        }
        for url in [
            "http://git.example.test/Group/loader.git",
            "ssh://git.example.test/Group/loader.git",
            "https://name:secret@git.example.test/Group/loader.git",
            "https://git.example.test",
            "https://git.example.test/Group/../loader.git",
            "https://git.example.test/Group//loader.git",
            "https://git.example.test/Group%2floader.git",
            "https://git.example.test/Group/loader.git?token=value",
            "https://git.example.test/Group/loader.git#fragment",
        ] {
            assert!(validate_https(url).is_err(), "{url}");
        }
    }

    #[test]
    fn https_git_command_cannot_inherit_credentials_redirects_or_a_caller_worktree_config() {
        let mut command = Command::new("git");
        super::super::isolate_local_fixture_git(&mut command);
        let stage = Path::new(r"C:\fixture\owned-stage");
        configure_https(&mut command, stage).unwrap();
        assert_eq!(command.get_current_dir(), Some(stage));
        let env = command.get_envs().collect::<std::collections::BTreeMap<_, _>>();
        let setting = |key| env[std::ffi::OsStr::new(key)].map(|s| s.to_str().unwrap());
        assert_eq!(setting("GIT_CEILING_DIRECTORIES"), Some(r"C:\fixture"));
        assert_eq!(setting("GIT_ALLOW_PROTOCOL"), Some("https"));
        assert_eq!(setting("GIT_CONFIG_GLOBAL"), Some("NUL"));
        assert_eq!(setting("HOME"), stage.to_str());
        assert_eq!(setting("USERPROFILE"), stage.to_str());
        for key in ["GIT_ASKPASS", "SSH_ASKPASS", "GIT_SSL_NO_VERIFY", "GIT_SSL_CAINFO", "HTTPS_PROXY"] {
            assert_eq!(setting(key), None);
        }
        let args = command.get_args().map(|s| s.to_str().unwrap()).collect::<Vec<_>>();
        for rule in ["http.sslVerify=true", "http.followRedirects=false", "credential.helper=", "core.askPass="] {
            assert!(args.windows(2).any(|pair| pair == ["-c", rule]), "{rule}");
        }
    }
}
