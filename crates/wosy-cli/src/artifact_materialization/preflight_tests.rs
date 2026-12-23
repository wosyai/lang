use super::select_current_run;
use crate::{
    cst_store::CstStore, project_sources::{observe_target, LocalTarget},
    workspace_observer::{observe_canonical_sources, ObservationError},
};
use std::{collections::BTreeMap, ffi::OsStr, fs, io, path::{Path, PathBuf}};
use toml_edit::{value, DocumentMut, Item, Table};
use wosy_project::incremental_state::ClientState;
use wosy_protocol::Projection;

// No Build or manifest is published. Run must not change an observation
// or create one for another profile just to report that nothing can run.
#[test]
fn run_without_a_selected_manifest_preserves_worktree_observations() {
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
    let current = |worktree: &str| ClientState::open(&project).unwrap().current(worktree).unwrap();
    let preflight = |target| match select_current_run(target, OsStr::new("main")) {
        Err(ObservationError::Io(error)) => {
            assert_eq!(error.kind(), io::ErrorKind::NotFound);
            assert_eq!(error.to_string(), "no manifest selected for the current Build");
        }
        Err(error) => panic!("unexpected preflight error: {error}"),
        Ok(_) => panic!("no artifact was published"),
    };

    let (dev, original) = observe_build(load("dev", &overrides));
    assert_eq!(current(&dev).as_ref(), Some(&original));
    preflight(load("dev", &overrides));
    assert_eq!(current(&dev).as_ref(), Some(&original));

    let release = load("release", &empty);
    let release_key = release.selected.worktree_key().unwrap();
    assert_ne!(release_key, dev);
    assert!(current(&release_key).is_none());
    preflight(release);
    assert!(current(&release_key).is_none());
    assert_eq!(current(&dev).as_ref(), Some(&original));

    preflight(load("dev", &empty));
    assert_eq!(current(&dev).as_ref(), Some(&original));

    fs::write(project.join("src/main.w"), "%%start\ni32 result = (\n").unwrap();
    preflight(load("dev", &empty));
    assert_eq!(current(&dev).as_ref(), Some(&original));
    assert!(current(&release_key).is_none());
}
