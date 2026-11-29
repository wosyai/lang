use super::*;
use super::native_git_selection::ALIAS;
use crate::packages::{
    GitSource, ProjectSnapshot, add::manifest_with_dependency, git_wire::GitOid,
    windows_fs::windows_git_conformance::{git, private_root},
};
use crate::DependencySource;
use std::{ffi::OsStr, fs};

#[test]
fn windows_public_dependency_dispatch_pins_syncs_updates_and_retains_open_readers() {
    use crate::packages::{add_dependency, sync_dependencies, update_dependencies};
    struct Root(std::path::PathBuf);
    impl Drop for Root {
        fn drop(&mut self) {
            for name in ["deps", ".wosy-native-next-alias"] {
                let path = self.0.join(name);
                if let Ok(metadata) = fs::symlink_metadata(&path) {
                    if metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT == 0
                        || fs::remove_dir(&path).is_err() { return; }
                }
            }
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let token = uuid::Uuid::now_v7().simple().to_string();
    let root = Root(std::env::temp_dir().join(format!("ng-{}", &token[16..])));
    private_root(&root.0);
    fs::write(root.0.join(MANIFEST), b"[package]\nname = \"app\"\n").unwrap();
    let origin = root.0.join("up");
    fs::create_dir(&origin).unwrap();
    let run = |args: &[&str]| git(&origin, &args.iter().map(OsStr::new).collect::<Vec<_>>());
    run(&["init", "--quiet", "--template="]);
    fs::write(origin.join(MANIFEST), b"[package]\nname = \"sample\"\nsource_root = \"source\"\n").unwrap();
    fs::create_dir(origin.join("source")).unwrap();
    let code = Path::new("source/main.w");
    let commit = |value: &[u8], message| {
        fs::write(origin.join(code), value).unwrap();
        run(&["add", "--", "."]);
        run(&["update-index", "--chmod=+x", "--", "source/main.w"]);
        run(&["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
            "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", message]);
        GitOid::from_rev_parse(&run(&["rev-parse", "HEAD"])).unwrap()
    };
    let leaf = root.0.join("leaf");
    fs::create_dir_all(leaf.join("source")).unwrap();
    let leaf_run = |args: &[&str]| git(&leaf, &args.iter().map(OsStr::new).collect::<Vec<_>>());
    leaf_run(&["init", "--quiet", "--template="]);
    fs::write(leaf.join(MANIFEST), b"[package]\nname = \"leaf\"\nsource_root = \"source\"\n").unwrap();
    let leaf_commit = |value: &[u8], message| {
        fs::write(leaf.join(code), value).unwrap();
        leaf_run(&["add", "--", "."]);
        leaf_run(&["update-index", "--chmod=+x", "--", "source/main.w"]);
        leaf_run(&["-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
            "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", message]);
        GitOid::from_rev_parse(&leaf_run(&["rev-parse", "HEAD"])).unwrap()
    };
    let first_leaf = leaf_commit(b"let leaf = 10\n", "first leaf");
    let sample = toml_edit::ImDocument::parse(fs::read_to_string(origin.join(MANIFEST)).unwrap()).unwrap();
    let source = GitSource { origin: "./leaf".into(), package_path: ".".into() };
    let sample = manifest_with_dependency(sample, "leaf", &DependencySource::Git(source)).unwrap();
    fs::write(origin.join(MANIFEST), sample.to_string()).unwrap();
    let first = commit(b"let first = 1\n", "first");
    let dispatch = |argv: &[&str]| match argv {
        ["wosy", "add", source, "--path", path] => add_dependency(&root.0, source, Some(path)),
        ["wosy", "sync"] => sync_dependencies(&root.0),
        ["wosy", "update"] => update_dependencies(&root.0),
        _ => panic!("not a package acceptance case: {argv:?}"),
    };
    let prior = fs::read(root.0.join(MANIFEST)).unwrap();
    assert!(dispatch(&["wosy", "add", "https://example.invalid/no-network", "--path", "."])
        .unwrap_err().contains("owned project-relative"));
    assert_eq!(fs::read(root.0.join(MANIFEST)).unwrap(), prior);
    assert!(!root.0.join(LOCKFILE).exists());
    dispatch(&["wosy", "add", "./up", "--path", "."]).unwrap();
    assert!(!root.0.join(ALIAS).exists());
    let old_lock = fs::read(root.0.join(LOCKFILE)).unwrap();
    let reopen = |name| {
        let snapshot = ProjectSnapshot::reader(&root.0).unwrap();
        let lock = snapshot.parsed_lock().unwrap().unwrap();
        let pin = &lock.packages[name];
        let git = snapshot.git_project().unwrap();
        let installed = git.installed(name, pin).unwrap().unwrap();
        assert!(installed.working_tree().unwrap().executable_paths.contains("source/main.w"));
        (pin.revision.clone(), installed.checkout)
    };
    let second = commit(b"let after = 2\n", "successor");
    dispatch(&["wosy", "sync"]).unwrap();
    let (revision, old) = reopen("sample");
    assert_eq!(revision, first);
    assert_eq!(old.read_text(code).unwrap().as_deref(), Some("let first = 1\n"));
    dispatch(&["wosy", "sync"]).unwrap();
    assert_eq!(reopen("sample").1, old);
    assert_eq!(fs::read(root.0.join(LOCKFILE)).unwrap(), old_lock);
    let visible = root.0.join(ALIAS).join("sample").join(code);
    fs::write(&visible, b"dirty edit\n").unwrap();
    assert!(dispatch(&["wosy", "update"]).unwrap_err().contains("unsnapshotted edits"));
    assert_eq!(fs::read(root.0.join(LOCKFILE)).unwrap(), old_lock);
    fs::write(&visible, b"let first = 1\n").unwrap();
    dispatch(&["wosy", "update"]).unwrap();
    let (revision, new) = reopen("sample");
    assert_eq!(revision, second);
    assert_ne!(new, old);
    assert_eq!(new.read_text(code).unwrap().as_deref(), Some("let after = 2\n"));
    assert_eq!(old.read_text(code).unwrap().as_deref(), Some("let first = 1\n"));
    drop(old);
    dispatch(&["wosy", "update"]).unwrap();
    assert_eq!(reopen("sample").1, new);
    let (pristine_leaf, before_leaf) = reopen("leaf");
    assert_eq!(pristine_leaf, first_leaf);
    assert_eq!(before_leaf.read_text(code).unwrap().as_deref(), Some("let leaf = 10\n"));
    let advanced_leaf = leaf_commit(b"let leaf = 11\n", "advanced leaf");
    dispatch(&["wosy", "update"]).unwrap();
    let (parent, newest_parent) = reopen("sample");
    let (current_leaf, newest_leaf) = reopen("leaf");
    assert_eq!(parent, second);
    assert_eq!(newest_parent.read_text(code).unwrap().as_deref(), Some("let after = 2\n"));
    assert_eq!(current_leaf, advanced_leaf);
    assert_eq!(newest_leaf.read_text(code).unwrap().as_deref(), Some("let leaf = 11\n"));
    assert_eq!(before_leaf.read_text(code).unwrap().as_deref(), Some("let leaf = 10\n"));
    drop((before_leaf, newest_leaf, new));

    use crate::packages::snapshot::windows::native_git_backend::{Cut, READY, arm_interruption};
    assert!(!root.0.join(READY).exists());

    // Use the real public update path to leave a retained marker after each
    // durable operation. Reopen via public dispatch, never a test-only resume.
    let mut incumbent = newest_parent;
    let mut old_code: &[u8] = b"let after = 2\n";
    for (cut, code_bytes) in [(Cut::Ready, b"let ready = 3\n".as_slice()),
                             (Cut::Lock, b"let lock = 4\n".as_slice()),
                             (Cut::Alias, b"let alias = 5\n".as_slice())] {
        let revision = commit(code_bytes, "interruptible successor");
        let incumbent_lock = fs::read(root.0.join(LOCKFILE)).unwrap();
        arm_interruption(cut);
        let error = dispatch(&["wosy", "update"]).unwrap_err();
        assert!(error.contains("fixture interruption"), "{error}");
        assert!(root.0.join(READY).exists());
        assert!(ProjectSnapshot::reader(&root.0).err().unwrap().contains("publication pending"));
        if cut == Cut::Ready {
            assert_eq!(fs::read(root.0.join(LOCKFILE)).unwrap(), incumbent_lock);
        } else {
            assert_ne!(fs::read(root.0.join(LOCKFILE)).unwrap(), incumbent_lock);
        }
        let expected_visible = if cut == Cut::Alias { code_bytes } else { old_code };
        assert_eq!(fs::read(&visible).unwrap(), expected_visible);
        // Sync consumes the recovered lock and does not advance Git HEAD.
        dispatch(&["wosy", "sync"]).unwrap();
        let (_, recovered) = reopen("sample");
        assert_eq!(recovered.read_text(code).unwrap().unwrap().as_bytes(), expected_visible);
        assert!(!root.0.join(READY).exists());
        dispatch(&["wosy", "update"]).unwrap();
        let (actual, live) = reopen("sample");
        assert_eq!(actual, revision);
        assert_eq!(live.read_text(code).unwrap().unwrap().as_bytes(), code_bytes);
        assert_eq!(incumbent.read_text(code).unwrap().unwrap().as_bytes(), old_code);
        incumbent = live;
        old_code = code_bytes;
    }
}
