use super::select_current_run;
use crate::{
    cst_store::CstStore, project_sources::{observe_target, LocalTarget},
    workspace_observer::{observe_canonical_sources, ObservationError},
};
use std::{collections::BTreeMap, ffi::OsStr, fs, io, path::{Path, PathBuf}};
use toml_edit::{value, DocumentMut, Item, Table};
use wosy_project::incremental_state::ClientState;
use wosy_protocol::Projection;

// Diagnostic of Run's preflight only. There is no acknowledged Build, manifest
// or runnable artifact in this test. Do not infer the loss of a published one.
#[test]
fn run_preflight_without_build_override_advances_the_same_profile_observation() {
    struct Directory(PathBuf);
    impl Drop for Directory {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let root = std::env::temp_dir().join(format!("wosy-run-preflight-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    let _clean = Directory(root.clone());
    let project = root.canonicalize().unwrap();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/build/scalar_base/project");
    for dir in ["src", "scripts"] { fs::create_dir(project.join(dir)).unwrap(); }
    for file in ["src/main.w", "scripts/build-native", "scripts/run-native"] {
        fs::copy(fixture.join(file), project.join(file)).unwrap();
    }
    let mut manifest = fs::read_to_string(fixture.join("wosy.toml")).unwrap().parse::<DocumentMut>().unwrap();
    let mut limits = Table::new();
    limits["max_lowered_statements_per_file"] = value(65_536_i64);
    manifest["limits"] = Item::Table(limits);
    manifest["targets"]["app"]["default_profile"] = value("dev");
    let profiles = &mut manifest["targets"]["app"]["profiles"];
    profiles["release"] = profiles["dev"].clone();
    let artifacts = &mut manifest["targets"]["app"]["artifacts"]["main"]["profiles"];
    artifacts["release"] = artifacts["dev"].clone();
    fs::write(project.join("wosy.toml"), manifest.to_string()).unwrap();

    let overrides = BTreeMap::from([("quota".to_owned(), "01".to_owned())]);
    let empty = BTreeMap::new();
    let load = |profile, params: &BTreeMap<String, String>|
        LocalTarget::load(&project, Some("app"), Some(profile), params).unwrap();
    let observe_build = |target: LocalTarget| {
        let worktree = target.selected.worktree_key().unwrap();
        let mut state = ClientState::open(&project).unwrap();
        let cst = CstStore::open(&project).unwrap();
        let (inputs, files) = observe_target(&cst, &mut state, &worktree, target.selected, Projection::Build).unwrap();
        let observed = observe_canonical_sources(&mut state, &cst, &worktree, inputs, Projection::Build, files).unwrap();
        (worktree, observed.request.local)
    };
    let current = |worktree: &str| ClientState::open(&project).unwrap().current(worktree).unwrap().unwrap();
    let preflight = |target| match select_current_run(target, OsStr::new("main")) {
        Err(ObservationError::Io(error)) => {
            assert_eq!(error.kind(), io::ErrorKind::NotFound);
            assert_eq!(error.to_string(), "no manifest selected for the current Build");
        }
        Err(error) => panic!("unexpected preflight error: {error}"),
        Ok(_) => panic!("no artifact was published"),
    };

    let (dev, original) = observe_build(load("dev", &overrides));
    assert_eq!(current(&dev), original);
    preflight(load("dev", &overrides));
    assert_eq!(current(&dev), original);

    let release = load("release", &empty);
    let release_key = release.selected.worktree_key().unwrap();
    assert_ne!(release_key, dev);
    preflight(release);
    let other = current(&release_key);
    assert_eq!(current(&dev), original);

    preflight(load("dev", &empty));
    let after = current(&dev);
    assert_eq!(after.lineage, original.lineage);
    assert_eq!(after.event, original.event + 1);
    assert_ne!(after.roots.input, original.roots.input);
    assert_eq!(after.roots.executable, original.roots.executable);
    assert_eq!(after.roots.annotations, original.roots.annotations);
    assert_eq!(current(&release_key), other);
    preflight(load("dev", &empty));
    assert_eq!(current(&dev), after);
}
