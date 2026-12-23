use super::CommandPlan;
use crate::{
    graph::{Error, GraphStore, LeaseGrant, LeaseId, Retainer, RootKind},
    prepare::{prepare_revision, PreparationRequest, PreparationResponse, PreparationScope},
    source_revision::ProducerSchema,
};
use std::{collections::BTreeMap, fs, path::PathBuf};
use wosy_compiler::{SemanticFact, SemanticLookup, SemanticModuleId};
use wosy_project::compilation_selection::Selection;
use wosy_protocol::{source::FileStructure, CommandTarget, Identity, Projection, WorkspaceRevision};

const MANIFEST: &str = r#"
[package]
name = "app"
default_target = "tool"
[dependencies.library]
path = "library"
[limits]
max_lowered_statements_per_file = 100
[builders.llvm]
command = ["clang"]
toolchain_identity = "llvm-18"
[runners.native]
command = ["scripts/run-native"]
[targets.tool]
root = "sources/tool.w"
default_profile = "dev"
[targets.tool.artifacts.binary]
artifact = "Tool"
[targets.tool.artifacts.binary.profiles.dev]
backend = "llvm"
output = "native"
builder = "llvm"
run_runner = "native"
[targets.tool.profiles.dev]
main_artifact = "binary"
"#;
const LIBRARY: &str = "[package]\nname = \"library\"\nsource_root = \"src\"\n";

#[tokio::test]
async fn manifest_selected_build_routes_an_installed_member_and_rejects_stale_inputs_before_build() {
    struct Directory(PathBuf);
    impl Drop for Directory {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }
    let path = std::env::temp_dir().join(format!("wosy-manifest-selected-prepare-{}", std::process::id()));
    fs::create_dir(&path).unwrap();
    let _clean = Directory(path.clone());
    let root = path.canonicalize().unwrap();
    fs::create_dir(root.join("sources")).unwrap();
    fs::create_dir_all(root.join("library/src")).unwrap();
    fs::write(root.join("wosy.toml"), MANIFEST).unwrap();
    let library_manifest = root.join("library/wosy.toml");
    fs::write(&library_manifest, LIBRARY).unwrap();
    fs::write(root.join("sources/tool.w"), "%%start\nlib = namespace library \"api.w\";\ni32() entry = fn { lib.answer() };\n%%end").unwrap();
    fs::write(root.join("library/src/api.w"), "%%start\ni32() answer = fn { 42 };\n%%end").unwrap();

    let overrides = BTreeMap::from([("amount".to_owned(), "01".to_owned())]);
    let select = |values: &BTreeMap<String, String>| Selection::load(&root, Some("tool"), Some("dev"), values).unwrap();
    let selected = select(&overrides);
    let package = Identity(selected.local_package);
    let library = &selected.configuration.resolved_packages["library"];
    let library_package = Identity(selected.package_sources[&(library.identity.project.clone(), library.name.clone())]);
    let schema = ProducerSchema { grammar: Identity([5; 32]), lowering: Identity([6; 32]) };
    let request = || PreparationRequest {
        projection: Projection::Build, base: None,
        revision: WorkspaceRevision {
            event: Identity([1; 32]), previous_observation: None, executable_inputs: Identity([2; 32]), git: None,
            project_config: Identity(selected.project_configuration), dependencies: Identity(selected.dependency_inputs),
            grammar: schema.grammar, lowering: schema.lowering, profile: Identity(selected.profile_inputs),
            target: Some(CommandTarget { target: selected.target.clone(), profile: selected.profile.clone(), dependency_check: None }),
            parameter_overrides: overrides.clone(),
        },
        deltas: Vec::new(),
    };
    let mut current = request();
    let plan = CommandPlan::load(&root, &current).unwrap();
    let (owner, entry) = plan.entry_source().unwrap();
    assert_eq!(owner, package);
    assert_eq!(entry.project, root.to_str().unwrap());
    assert_eq!(entry.package, "app");
    assert_eq!(entry.path.as_path(), std::path::Path::new("sources/tool.w"));
    let config = plan.configuration().unwrap();
    assert_eq!(config.dependency_roots.len(), 1);
    for (addr, project, name, relative) in [
        (package, &entry.project, &entry.package, "sources/tool.w"),
        (library_package, &library.identity.project, &library.name, "src/api.w"),
    ] {
        let identity = wosy_syntax::SourceIdentity::new(project.clone(), name.clone(), relative.into(), String::new());
        let parsed = wosy_syntax::parse(identity, fs::read_to_string(std::path::Path::new(project).join(relative)).unwrap(), &[]);
        assert!(parsed.errors.is_empty());
        let structure = FileStructure::from_lowered(&parsed.canonical_cst().snapshot().root).unwrap();
        current.deltas.push(structure.delta(addr, relative.into(), None).unwrap());
    }
    let store = GraphStore::open(&root.join("graph"), 1_048_576, 1_048_576).await.unwrap();
    let lease = |id| LeaseGrant {
        principal: Retainer::from_authenticated([7; 32]), lease: LeaseId([id; 32]), expires_unix_millis: 1000,
    };
    let scope = PreparationScope {
        source: lease(1), prepared: lease(2), derive_inputs: lease(3), result: lease(4),
        now_unix_millis: 500, schema, prepare_producer: [12; 32],
    };
    let response = prepare_revision(&store, scope, current, config, |catalog| plan.route(catalog)).await.unwrap();
    let PreparationResponse::Prepared(prepared) = response else { panic!("manifest route was not prepared"); };
    let entry_module = SemanticModuleId { project: entry.project, package: entry.package, path: "sources/tool.w".into() };
    let typed = prepared.typed(&store).unwrap();
    assert_eq!(typed.project().modules.len(), 2);
    assert!(matches!(typed.semantic_queries().namespace_member(&entry_module, "lib", "answer"),
        SemanticLookup::Found(SemanticFact::MemberType(_))));
    assert!(!store.snapshot(prepared.snapshot).unwrap().unwrap().roots.contains_key(&RootKind::Build));

    let mut changed_profile = request();
    changed_profile.revision.parameter_overrides.insert("amount".into(), "02".into());
    let other = select(&changed_profile.revision.parameter_overrides);
    assert_eq!(other.project_configuration, selected.project_configuration);
    assert_eq!(other.dependency_inputs, selected.dependency_inputs);
    assert_ne!(other.profile_inputs, selected.profile_inputs);
    assert!(matches!(CommandPlan::load(&root, &changed_profile), Err(Error::ObservationChanged)));
    changed_profile.revision.profile = Identity(other.profile_inputs);
    CommandPlan::load(&root, &changed_profile).unwrap();

    // Only the installed package's comment-category declaration changes.
    // The target, consuming manifest and selection of source bytes stay put.
    fs::write(library_manifest, format!("{LIBRARY}[comments]\ncategories = [\"review\"]\n")).unwrap();
    let other = select(&overrides);
    assert_eq!(other.project_configuration, selected.project_configuration);
    assert_eq!(other.profile_inputs, selected.profile_inputs);
    assert_ne!(other.dependency_inputs, selected.dependency_inputs);
    let mut changed_dependency = request();
    assert!(matches!(CommandPlan::load(&root, &changed_dependency), Err(Error::ObservationChanged)));
    changed_dependency.revision.dependencies = Identity(other.dependency_inputs);
    CommandPlan::load(&root, &changed_dependency).unwrap();
    store.close().await.unwrap();
}
