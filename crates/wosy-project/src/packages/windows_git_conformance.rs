use super::*;
use std::{
    ffi::OsStr,
    fs,
    os::windows::ffi::OsStrExt,
    process::{Command, Stdio},
};
use windows_sys::Win32::{
    Security::{
        Authorization::{ConvertStringSecurityDescriptorToSecurityDescriptorW, SDDL_REVISION_1},
        SECURITY_ATTRIBUTES,
    },
    Storage::FileSystem::{
        CreateDirectoryW, FILE_ID_INFO, FileIdInfo,
    },
};

pub(in crate::packages) fn private_root(path: &Path) {
    let sddl: Vec<_> = "D:P(A;OICI;FA;;;OW)(A;OICI;FA;;;SY)"
        .encode_utf16().chain([0]).collect();
    let path: Vec<_> = path.as_os_str().encode_wide().chain([0]).collect();
    let mut descriptor = null_mut();
    // SAFETY: NUL-terminated SDDL and one valid output descriptor pointer.
    let ok = unsafe {
        ConvertStringSecurityDescriptorToSecurityDescriptorW(
            sddl.as_ptr(), SDDL_REVISION_1, &mut descriptor, null_mut())
    };
    assert_ne!(ok, 0, "{}", io::Error::last_os_error());
    let mut attributes = SECURITY_ATTRIBUTES {
        nLength: size_of::<SECURITY_ATTRIBUTES>() as u32,
        lpSecurityDescriptor: descriptor.cast(),
        bInheritHandle: 0,
    };
    // SAFETY: NUL-terminated path and populated attributes; descriptor is LocalFree-owned.
    let (ok, error) = unsafe {
        let ok = CreateDirectoryW(path.as_ptr(), &mut attributes);
        let error = io::Error::last_os_error();
        LocalFree(descriptor.cast());
        (ok, error)
    };
    assert_ne!(ok, 0, "{error}");
}

fn identity(file: &File) -> (u64, [u8; 16]) {
    let mut id = FILE_ID_INFO::default();
    // SAFETY: Query writes to a matching, live output buffer.
    let ok = unsafe {
        GetFileInformationByHandleEx(file.as_raw_handle(), FileIdInfo,
            (&mut id as *mut FILE_ID_INFO).cast(), size_of::<FILE_ID_INFO>() as u32)
    };
    assert_ne!(ok, 0, "{}", io::Error::last_os_error());
    (id.VolumeSerialNumber, id.FileId.Identifier)
}

pub(in crate::packages) fn git(cwd: &Path, args: &[&OsStr]) -> Vec<u8> {
    let mut command = Command::new("git");
    command.current_dir(cwd).stdin(Stdio::null())
        .env("GIT_ALLOW_PROTOCOL", "file:https:http:ssh:git")
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .env("GIT_CONFIG_NOSYSTEM", "1").env("GIT_CONFIG_GLOBAL", "NUL");
    for key in ["GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE",
                "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES",
                "GIT_NAMESPACE", "GIT_QUARANTINE_PATH"] {
        command.env_remove(key);
    }
    crate::packages::git_sync::isolate_local_fixture_git(&mut command);
    let output = command.args(args).output().unwrap();
    assert!(output.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&output.stderr));
    output.stdout
}

#[test]
fn windows_private_git_stage_fetches_exact_local_pin() {
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let workspace = std::env::temp_dir().canonicalize().unwrap()
        .join(format!("wosy git stage {}", uuid::Uuid::now_v7()));
    private_root(&workspace);
    let scratch = Scratch(workspace);
    let root = open_root(&scratch.0).unwrap();
    let subdirectory = |leaf| child(&root, leaf, DIRECTORY_ACCESS,
        FILE_SHARE_READ | FILE_SHARE_WRITE, FILE_CREATE, FILE_DIRECTORY_FILE).unwrap();
    let origin = subdirectory("source repo");
    let stage = subdirectory("private stage");
    let origin_path = scratch.0.join("source repo");
    let stage_path = scratch.0.join("private stage");
    assert_eq!(identity(&root).0, identity(&stage).0);
    assert_eq!(identity(&root).0, identity(&origin).0);

    let run = |cwd: &Path, args: &[&str]| {
        git(cwd, &args.iter().map(OsStr::new).collect::<Vec<_>>())
    };
    run(&origin_path, &["init", "--quiet", "--template="]);
    let package = b"[package]\nname = \"scratch\"\n";
    fs::write(origin_path.join("wosy.toml"), package).unwrap();
    run(&origin_path, &["add", "--", "wosy.toml"]);
    run(&origin_path, &["-c", "user.name=Wosy fixture", "-c", "user.email=fixture@example.invalid",
        "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "fixture"]);
    let expected = run(&origin_path, &["rev-parse", "HEAD"]);
    run(&stage_path, &["init", "--bare", "--quiet", "--template="]);
    // The inherited current directory is the held stage. The sibling is an
    // explicitly relative Git path, not a Win32 verbatim device path or URL.
    // Both directories and their shared parent stay held throughout the fetch.
    assert_eq!(identity(&open_root(&stage_path).unwrap()), identity(&stage));
    assert_eq!(identity(&open_root(&origin_path).unwrap()), identity(&origin));
    run(&stage_path, &["fetch", "--quiet", "--no-tags", "--", "../source repo", "HEAD"]);
    assert_eq!(run(&stage_path, &["rev-parse", "FETCH_HEAD"]), expected);
    assert_eq!(run(&stage_path, &["cat-file", "blob", "FETCH_HEAD:wosy.toml"]), package);
    assert_eq!(identity(&open_root(&stage_path).unwrap()), identity(&stage));

    drop((stage, origin, root));
    fs::remove_dir_all(&scratch.0).unwrap();
    assert!(!scratch.0.exists());
}
