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
[comments]
categories = ["WHY"]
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
[targets.tool.profiles.dev.params]
quota = 7
"library.quota" = 19
typed_text = "7"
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
    let entry_text = "%%start\n#WHY: first\nlib = namespace library \"api.w\";\ni32() entry = fn { lib.answer() };\n%%end";
    fs::write(root.join("sources/tool.w"), entry_text).unwrap();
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
        let categories = if addr == package { vec!["WHY".into()] } else { vec![] };
        let parsed = wosy_syntax::parse(identity, fs::read_to_string(std::path::Path::new(project).join(relative)).unwrap(), &categories);
        assert!(parsed.errors.is_empty());
        let structure = FileStructure::from_lowered(&parsed.canonical_cst().snapshot().root).unwrap();
        current.deltas.push(structure.delta(addr, relative.into(), None).unwrap());
    }
    let store = GraphStore::open(&root.join("graph"), 1_048_576, 1_048_576).await.unwrap();
    let lease = |id| LeaseGrant {
        principal: Retainer::from_authenticated([7; 32]), lease: LeaseId([id; 32]), expires_unix_millis: 1000,
    };
    let scope = |first| PreparationScope {
        source: lease(first), prepared: lease(first + 1), derive_inputs: lease(first + 2), result: lease(first + 3),
        now_unix_millis: 500, schema, prepare_producer: [12; 32],
    };
    // PublishSyntax has no resolved dependency edges yet. Prepare can add
    // them without changing the observed revision or resending any files.
    let syntax = crate::source_revision::SourcePublication::syntax(
        None, &current.revision, &current.deltas, schema,
    ).unwrap().publish_for_session(&store, lease(30)).await.unwrap();
    let independent_deltas = std::mem::take(&mut current.deltas);
    current.base = Some(syntax.wire());
    let mut stale_revision = current.revision.clone();
    stale_revision.executable_inputs = Identity([42; 32]);
    let stale = PreparationRequest {
        projection: Projection::Build, base: current.base, revision: stale_revision, deltas: vec![],
    };
    assert!(matches!(
        prepare_revision(&store, scope(31), stale, plan.configuration().unwrap(), |_| panic!("stale event reached routing")).await,
        Err(crate::prepare::PrepareError::Graph(Error::Invalid("one exact revision event cannot have two observed input identities")))
    ));
    let response = prepare_revision(&store, scope(1), current, config, |catalog| plan.route(catalog)).await.unwrap();
    let PreparationResponse::Prepared(prepared) = response else { panic!("manifest route was not prepared"); };
    assert!(prepared.typed_is_resident());
    // A different principal can select the same files independently. AST
    // sharing still works, but the first principal's Prepare is not a hit.
    let mut independent = request();
    independent.deltas = independent_deltas;
    let mut separate = scope(61);
    for grant in [&mut separate.source, &mut separate.prepared, &mut separate.derive_inputs, &mut separate.result] {
        grant.principal = Retainer::from_authenticated([8; 32]);
    }
    let response = prepare_revision(&store, separate, independent, plan.configuration().unwrap(), |catalog| plan.route(catalog)).await.unwrap();
    let PreparationResponse::Prepared(other_owner) = response else { panic!("separate project was not prepared"); };
    assert_eq!((other_owner.files_rederived, other_owner.files_reused), (0, 2));
    assert!(other_owner.typed_is_resident());
    let parse_snapshot = store.snapshot(syntax).unwrap().unwrap();
    let build_inputs = store.snapshot(prepared.snapshot).unwrap().unwrap();
    assert_eq!(parse_snapshot.event, build_inputs.event);
    assert_eq!(parse_snapshot.roots[&RootKind::ExecutableSource], build_inputs.roots[&RootKind::ExecutableSource]);
    assert_ne!(parse_snapshot.roots[&RootKind::Dependencies], build_inputs.roots[&RootKind::Dependencies]);
    // Reobserve a typed-comment edit through Parse after the resolver has
    // grounded the installed dependency. Syntax alone publishes no verdict.
    let mut annotated = request();
    annotated.revision.previous_observation = Some(annotated.revision.event);
    annotated.revision.event = Identity([41; 32]);
    let edited_text = entry_text.replace("first", "second");
    annotated.revision.executable_inputs = Identity(*blake3::hash(edited_text.as_bytes()).as_bytes());
    let source_file = |text: &str| {
        let id = wosy_syntax::SourceIdentity::new(entry.project.clone(), entry.package.clone(),
            "sources/tool.w".into(), blake3::hash(text.as_bytes()).to_hex().to_string());
        let parsed = wosy_syntax::parse(id, text.to_owned(), &["WHY".into()]);
        assert!(parsed.errors.is_empty());
        FileStructure::from_lowered(&parsed.canonical_cst().snapshot().root).unwrap()
    };
    let delta = source_file(&edited_text).delta(package, "sources/tool.w".into(), Some(&source_file(entry_text))).unwrap();
    let (_, read) = store.read_authorized(prepared.snapshot.wire(), lease(1).principal, 500).await.unwrap().unwrap();
    // Both source roots describe one observation. Only a new observation
    // may change the typed-comment payload, even when the code is unchanged.
    assert!(matches!(
        crate::source_revision::SourcePublication::syntax(
            Some(&read), &request().revision, std::slice::from_ref(&delta), schema),
        Err(Error::Invalid("one exact revision event cannot have two annotation roots"))
    ));
    let parsed = crate::source_revision::SourcePublication::syntax(Some(&read), &annotated.revision, &[delta], schema).unwrap();
    drop(read);
    let annotated_base = parsed.publish_for_session(&store, lease(40)).await.unwrap();
    let view = store.snapshot(annotated_base).unwrap().unwrap();
    assert_eq!(view.roots[&RootKind::Dependencies], build_inputs.roots[&RootKind::Dependencies]);
    assert_eq!(view.roots[&RootKind::ExecutableSource], build_inputs.roots[&RootKind::ExecutableSource]);
    assert_ne!(view.roots[&RootKind::Annotations], build_inputs.roots[&RootKind::Annotations]);
    for role in [RootKind::Preparation, RootKind::Check, RootKind::Build] { assert!(!view.roots.contains_key(&role)); }
    annotated.base = Some(annotated_base.wire());
    let response = prepare_revision(&store, scope(41), annotated, plan.configuration().unwrap(), |catalog| plan.route(catalog)).await.unwrap();
    let PreparationResponse::Prepared(after_parse) = response else { panic!("annotation-only input rejected"); };
    assert_eq!((after_parse.files_rederived, after_parse.files_reused), (0, 2));
    assert!(!after_parse.typed_is_resident());
    assert_eq!(after_parse.occurrence_context, prepared.occurrence_context);
    assert_eq!(store.snapshot(after_parse.snapshot).unwrap().unwrap().roots[&RootKind::Preparation], build_inputs.roots[&RootKind::Preparation]);
    let kernel = build_inputs.roots[&RootKind::Preparation];
    let owner = lease(1).principal;
    let other = Retainer::from_authenticated([8; 32]);
    let cas = crate::graph::CasStore::open(&root.join("cas"), &store).unwrap();
    assert!(store.has_retained_preparation(kernel, owner, 999).await.unwrap());
    assert!(!store.has_retained_preparation(kernel, owner, 1000).await.unwrap());
    assert!(store.pin_selected(owner, "retained-prepare", prepared.snapshot.wire(), &cas, 999).await.unwrap());
    assert!(store.has_retained_preparation(kernel, owner, 1000).await.unwrap());
    assert!(!store.has_retained_preparation(kernel, other, 1000).await.unwrap());
    store.unpin(owner, "retained-prepare").await.unwrap();
    assert!(!store.has_retained_preparation(kernel, owner, 1000).await.unwrap());
    let entry_module = SemanticModuleId { project: entry.project, package: entry.package, path: "sources/tool.w".into() };
    let typed = prepared.typed(&store).unwrap();
    assert_eq!(typed.project().modules.len(), 2);
    assert!(matches!(typed.semantic_queries().namespace_member(&entry_module, "lib", "answer"),
        SemanticLookup::Found(SemanticFact::MemberType(_))));
    assert!(!store.snapshot(prepared.snapshot).unwrap().unwrap().roots.contains_key(&RootKind::Build));

    // Read through the actual configured-input port, not through a fabricated
    // comp_param occurrence. No configured value is embedded by this fixture.
    use wosy_project::compile_parameters::ConfiguredValue::{Integer, Override};
    let rows = async |store: &GraphStore, plan: &CommandPlan, p: &crate::prepare::PreparedRevision| {
        let typed = p.typed(store).unwrap();
        let (_, read) = store.read_authorized(p.snapshot.wire(), lease(1).principal, 500)
            .await.unwrap().unwrap();
        let source = |owner: &str| &typed.project().modules.iter()
            .find(|module| module.source.package == owner).unwrap().source;
        let get = |owner: &str, name: &str, pkg: Identity| {
            let found = plan.configured_parameter(&read, source(owner), name).unwrap();
            assert_eq!(found.dependency.kind(), crate::graph::NodeKind::TargetInput);
            let (_schema, owner_key, target, profile, key, _value):
                (String, Identity, String, String, String, serde_json::Value) =
                serde_json::from_slice(found.dependency.data()).unwrap();
            assert_eq!(owner_key, pkg);
            assert_eq!((target.as_str(), profile.as_str(), key.as_str()), ("tool", "dev", name));
            (found.value.cloned(), found.dependency.id().unwrap(),
                wosy_compiler::contextual_i32_parameter(found.i32_input()))
        };
        [
            get("app", "quota", package), get("library", "quota", library_package),
            get("app", "library.quota", package), get("app", "later", package),
            get("app", "typed_text", package), get("app", "oversize", package),
        ]
    };
    let before = rows(&store, &plan, &prepared).await;
    assert_eq!(before[0].0, Some(Integer(7)));
    assert_eq!(before[0].2, Ok(Some(wosy_compiler::SemanticConstant::Integer(7.into()))));
    assert_eq!(before[1].0, Some(Integer(19)));
    assert_ne!(before[0].1, before[1].1);
    assert_eq!(before[2].0, None); // sibling namespace cannot be read as a root-owned key
    assert_eq!(before[3].0, None);
    assert_eq!(before[3].2, Ok(None));
    assert_eq!(before[4].2, Err(wosy_compiler::I32ParameterError::WrongConfiguredType));
    assert_eq!(before[5].2, Ok(None));

    let mut changed_profile = request();
    changed_profile.revision.parameter_overrides.insert("amount".into(), "02".into());
    changed_profile.revision.parameter_overrides.insert("quota".into(), "01".into());
    changed_profile.revision.parameter_overrides.insert("later".into(), "11".into());
    changed_profile.revision.parameter_overrides.insert("typed_text".into(), "1x".into());
    changed_profile.revision.parameter_overrides.insert("oversize".into(), "2147483648".into());
    let other = select(&changed_profile.revision.parameter_overrides);
    assert_eq!(other.project_configuration, selected.project_configuration);
    assert_eq!(other.dependency_inputs, selected.dependency_inputs);
    assert_ne!(other.profile_inputs, selected.profile_inputs);
    assert!(matches!(CommandPlan::load(&root, &changed_profile), Err(Error::ObservationChanged)));
    changed_profile.revision.profile = Identity(other.profile_inputs);
    changed_profile.base = Some(prepared.snapshot.wire());
    let (_, read) = store.read_authorized(prepared.snapshot.wire(), lease(1).principal, 500).await.unwrap().unwrap();
    assert!(matches!(crate::source_revision::SourcePublication::syntax(Some(&read), &changed_profile.revision, &[], schema),
        Err(Error::Invalid("one exact revision event cannot have two compiler configurations"))));
    drop(read);
    changed_profile.revision.previous_observation = Some(changed_profile.revision.event);
    changed_profile.revision.event = Identity([2; 32]);
    let configured_revision = changed_profile.revision.clone();
    let revised_plan = CommandPlan::load(&root, &changed_profile).unwrap();
    let response = prepare_revision(&store, scope(5), changed_profile, revised_plan.configuration().unwrap(),
        |catalog| revised_plan.route(catalog)).await.unwrap();
    let PreparationResponse::Prepared(revised) = response else { panic!("changed configuration was not prepared"); };
    assert_ne!(revised.snapshot, prepared.snapshot);
    let after = rows(&store, &revised_plan, &revised).await;
    assert_eq!(after[0].0, Some(Override("01".into())));
    assert_eq!(after[0].2, Ok(Some(wosy_compiler::SemanticConstant::Integer(1.into()))));
    assert_ne!(after[0].1, before[0].1);
    assert_eq!(after[1], before[1]);
    assert_eq!(after[2], before[2]);
    assert_eq!(after[3].0, Some(Override("11".into())));
    assert_ne!(after[3].1, before[3].1);
    assert_eq!(after[4].2, Err(wosy_compiler::I32ParameterError::InvalidInteger));
    assert_eq!(after[5].2, Err(wosy_compiler::I32ParameterError::OutOfRange));

    // Both reads are authorized, and the file did not change: it is the
    // effective configuration, not a new source identity, that invalidates
    // using either plan against the other's snapshot.
    let app_source = |p: &crate::prepare::PreparedRevision| p.typed(&store).unwrap().project().modules.iter()
        .find(|m| m.source.package == "app").unwrap().source.clone();
    let authored = app_source(&prepared);
    assert_eq!(authored, app_source(&revised));
    for (matching, wrong_plan, snapshot) in [
        (&revised_plan, &plan, revised.snapshot), (&plan, &revised_plan, prepared.snapshot),
    ] {
        let (_, read) = store.read_authorized(snapshot.wire(), lease(1).principal, 500)
            .await.unwrap().unwrap();
        // This package declares no std dependency. That is a valid
        // resolution for its own plan, not evidence for the other profile.
        matching.policy_sources(&read).unwrap();
        assert!(matches!(wrong_plan.policy_sources(&read), Err(Error::ObservationChanged)));
        for key in ["quota", "later"] {
            assert!(matches!(wrong_plan.configured_parameter(&read, &authored, key), Err(Error::ObservationChanged)));
        }
    }

    // Discard the actual kernel and both plans, close SurrealKV, then open
    // two fresh requests against the previously authorized roots. This
    // compares re-queried input evidence, not persisted parameter Uses.
    let checkpoints = [
        (prepared.snapshot, request().revision, before),
        (revised.snapshot, configured_revision, after),
    ];
    drop((prepared, revised, plan, revised_plan));
    store.close().await.unwrap();
    drop(store);
    let store = GraphStore::open(&root.join("graph"), 1_048_576, 1_048_576).await.unwrap();
    for (index, (base, mut revision, expected)) in checkpoints.into_iter().enumerate() {
        let previous_root = store.snapshot(base).unwrap().unwrap().roots[&RootKind::Preparation];
        revision.previous_observation = Some(revision.event);
        revision.event = Identity([11 + index as u8; 32]);
        let request = PreparationRequest { projection: Projection::Build, base: Some(base.wire()), revision, deltas: vec![] };
        let reopened_plan = CommandPlan::load(&root, &request).unwrap();
        let response = prepare_revision(&store, scope(11 + index as u8 * 4), request,
            reopened_plan.configuration().unwrap(), |catalog| reopened_plan.route(catalog)).await.unwrap();
        let PreparationResponse::Prepared(reopened) = response else { panic!("retained Prepare missing"); };
        assert_eq!(store.snapshot(reopened.snapshot).unwrap().unwrap().roots[&RootKind::Preparation], previous_root);
        assert!(!reopened.typed_is_resident());
        assert_eq!((reopened.files_rederived, reopened.files_reused), (0, 2));
        assert_eq!(rows(&store, &reopened_plan, &reopened).await, expected);
        assert!(reopened.typed_is_resident());
        let SemanticLookup::Found(SemanticFact::MemberType(_)) =
            reopened.typed(&store).unwrap().semantic_queries().namespace_member(&entry_module, "lib", "answer")
            else { panic!("reopened compiler lost the selected library member"); };
    }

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
    let new_dependency_plan = CommandPlan::load(&root, &changed_dependency).unwrap();
    let (_, prior) = store.read_authorized(syntax.wire(), lease(30).principal, 500).await.unwrap().unwrap();
    assert!(matches!(new_dependency_plan.policy_sources(&prior), Err(Error::ObservationChanged)));
    assert!(matches!(crate::source_revision::SourcePublication::syntax(Some(&prior), &changed_dependency.revision, &[], schema),
        Err(Error::Invalid("one exact revision event cannot have two dependency input identities"))));
    drop(prior);
    // No resolver runs during Parse. A changed real dependency input cannot
    // inherit the previous closure while awaiting its own Prepare.
    changed_dependency.revision.previous_observation = Some(changed_dependency.revision.event);
    changed_dependency.revision.event = Identity([51; 32]);
    changed_dependency.revision.executable_inputs = Identity([52; 32]);
    let (_, read) = store.read_authorized(after_parse.snapshot.wire(), lease(1).principal, 500).await.unwrap().unwrap();
    let syntax = crate::source_revision::SourcePublication::syntax(Some(&read), &changed_dependency.revision, &[], schema).unwrap();
    drop(read);
    let syntax = syntax.publish_for_session(&store, lease(51)).await.unwrap();
    let (_, read) = store.read_authorized(syntax.wire(), lease(1).principal, 500).await.unwrap().unwrap();
    let dependency = read.component(RootKind::Dependencies).unwrap().unwrap();
    assert_eq!(dependency.data(), changed_dependency.revision.dependencies.0);
    assert!(dependency.edges().is_empty());
    new_dependency_plan.policy_sources(&read).unwrap();
    drop(read);
    store.close().await.unwrap();
}
