use super::*;
use crate::parse_source;
use reference::stage_observations::{Counts, Scope};

mod occurrence_inventory;

mod occurrence_completeness;

mod neutral_assignments;

mod neutral_branches;

mod neutral_blocks;

mod assignment_slot_types;

mod checked_call_signatures;

mod callable_body_call_nodes;

mod call_points;
mod checked_forwarding;
mod self_tail;

fn parsed(text: &str) -> wosy_syntax::ParseResult {
    let identity = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "phase.w".into(),
        "r1".into(),
    );
    let parsed = parse_source(identity, text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    parsed.result
}

fn raw_project(
    declarations: ScalarSourceDeclarations,
    target: ScalarTargetLayout,
) -> ScalarProject {
    assert!(declarations.diagnostics.is_empty());
    let order = vec![declarations.source.clone()];
    let mut module = ScalarModule::new(declarations.source, declarations.items, Vec::new());
    module.structs = declarations.structs;
    module.enums = declarations.enums;
    module.target_layout = target;
    ScalarProject::new(vec![module], order)
}

fn assert_query_stages(counts: Counts, valid: bool) {
    assert_eq!(
        counts,
        Counts {
            call_sites: 0,
            reference_origins: 1,
            output_contracts: 1,
            copy_specialization: usize::from(valid),
        }
    );
}

const OWNERSHIP_INVALID: &str = "%%start\nstruct Payload { u8 value; }\nPayload(Payload) consume = fn(input) { next = input; next; next };\n%%end";

fn prepare_extracted(
    parsed: &wosy_syntax::ParseResult,
    target_layout: ScalarTargetLayout,
) -> crate::PreparedScalarProject {
    let declarations = derive_scalar_declarations_from_cst(parsed.canonical_cst());
    let order = vec![declarations.source().clone()];
    crate::prepare_scalar_project(
        vec![(declarations, Vec::new())],
        order,
        crate::ScalarPreparationInputs { target_layout },
    )
    .unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
}

#[test]
fn prepare_ownership_invalid_source_without_build_query() {
    let parsed = parsed(OWNERSHIP_INVALID);
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let scope = Scope::new();
        let copies = layout::observations::Scope::new();
        let prepared = prepare_extracted(&parsed, target);
        assert_eq!(
            scope.counts(),
            Counts {
                call_sites: 1,
                ..Counts::default()
            }
        );
        assert_eq!(copies.counts().program_copies, 0);
        assert_eq!(copies.counts().module_copies, 0);
        assert_eq!(copies.counts().cfg_copies, 0);
        let project = prepared.project();
        assert_eq!(
            project.initialization_order.as_slice(),
            std::slice::from_ref(&parsed.source)
        );
        let module = &project.modules[0];
        assert_eq!(module.source, parsed.source);
        assert_eq!(module.target_layout, target);
        assert_eq!(module.resolved_assignment_outputs.len(), 1);
    }
}

#[test]
fn explicit_build_preserves_current_ownership_diagnostics() {
    let invalid = "%%start
struct Payload { u8 value; }
Payload(Payload) first = fn(input) { next = input; next; next };
Payload(Payload) second = fn(input) { next = input; next; next };
%%end";
    let valid = "%%start
u8(u8) identity = fn(input) { next = input; next };
u8(u8) caller = fn(input) { identity(input) };
%%end";
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        for (text, valid) in [(invalid, false), (valid, true)] {
            let parsed = parsed(text);
            let legacy = crate::validate_scalar_project(raw_project(
                derive_scalar_declarations_from_cst(parsed.canonical_cst()),
                target,
            ));
            assert_eq!(legacy.diagnostics.len(), if valid { 0 } else { 2 });
            for diagnostic in &legacy.diagnostics {
                assert_eq!(diagnostic.code, "B0003");
                assert_eq!(diagnostic.message, "read or move of unavailable place");
            }
            let prepared = prepare_extracted(&parsed, target);
            let before = prepared.project().clone();
            let builds = [(), ()].map(|()| {
                let scope = Scope::new();
                let copies = layout::observations::Scope::new();
                let build = crate::analyze_scalar_build(&prepared);
                assert_query_stages(scope.counts(), valid);
                assert_eq!(copies.counts().program_copies, 0);
                assert_eq!(copies.counts().module_copies, 0);
                assert_eq!(copies.counts().cfg_copies, 0);
                build
            });
            for build in builds {
                assert!(std::ptr::eq(build.prepared(), &prepared));
                assert_eq!(build.diagnostics(), legacy.diagnostics.as_slice());
            }
            assert_eq!(prepared.project(), &before);
            for item in &prepared.project().modules[0].items {
                let ScalarItem::Function(function) = item else {
                    continue;
                };
                assert!(function.reference_cfg.facts.is_empty());
                assert!(function.reference_cfg.points.is_empty());
                assert!(function.reference_cfg.initial_points.is_empty());
                assert!(function.reference_cfg.allocations.is_empty());
                assert!(function.reference_cfg.specialized_policies.is_empty());
            }
            if valid {
                let ScalarItem::Function(caller) = &legacy.project.modules[0].items[1] else {
                    panic!("caller")
                };
                assert!(!caller.reference_cfg.points.is_empty());
            }
        }
    }
}

#[test]
fn project_preparation_reports_extraction_diagnostics_in_module_order() {
    for target_layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let declarations = [
            ("z.w", "%%start\nchar letter = 'ab';\n%%end"),
            ("a.w", "%%start\ni32 number = 1__2;\n%%end"),
        ]
        .map(|(path, text)| {
            let source =
                SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into());
            let parsed = parse_source(source, text.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
        });
        let sources = declarations
            .each_ref()
            .map(|declarations| declarations.source().clone());
        let expected: Vec<_> = declarations
            .iter()
            .flat_map(|declarations| {
                assert_eq!(declarations.diagnostics().len(), 1);
                declarations.diagnostics().iter().cloned()
            })
            .collect();
        let order = vec![sources[1].clone(), sources[0].clone()];
        let stages = Scope::new();
        let layouts = layout::observations::Scope::new();
        let Err(rejected) = crate::prepare_scalar_project(
            declarations
                .map(|declarations| (declarations, Vec::new()))
                .into(),
            order.clone(),
            crate::ScalarPreparationInputs { target_layout },
        ) else {
            panic!("extraction rejection")
        };
        assert_eq!(stages.counts(), Counts::default());
        assert_eq!(layouts.counts().contexts, 0);
        assert_eq!(rejected.diagnostics, expected);
        assert_eq!(rejected.project.initialization_order, order);
        assert_eq!(rejected.project.modules.len(), sources.len());
        for (module, source) in rejected.project.modules.iter().zip(sources) {
            assert_eq!(module.source, source);
            assert_eq!(module.items.len(), 1);
            assert_eq!(module.layouts.target, target_layout);
        }
        assert_eq!(rejected.into_ordered_diagnostics(), expected);
        assert_eq!(stages.counts(), Counts::default());
    }
}

#[test]
fn standalone_preparation_retains_static_inputs_for_repeatable_owned_queries_and_legacy_output() {
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        for (text, valid) in [
            ("%%start\nu8(u8) identity = fn(input) { next = input; next };\nu8(u8) caller = fn(input) { identity(input) };\n%%end", true),
            ("%%start\nstruct Payload { u8 value; }\nPayload(Payload) consume = fn(input) { next = input; next; next };\n%%end", false),
        ] {
            let parsed = parsed(text);
            let declarations = derive_scalar_declarations_from_cst(parsed.canonical_cst());
            let scope = Scope::new();
            let copies = layout::observations::Scope::new();
            let prepared = PreparedProgram::new(declarations, target).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
            assert_eq!(scope.counts(), Counts { call_sites: 1, ..Counts::default() });
            assert_eq!(copies.counts().program_copies, 0);
            assert_eq!(copies.counts().module_copies, 0);
            assert_eq!(copies.counts().cfg_copies, 0);
            drop(copies);
            drop(scope);
            let before = prepared.program.clone();
            assert!(!before.resolved_assignment_outputs.is_empty());
            let mut installed = Vec::new();
            let mut ordered_errors = Vec::new();
            for _ in 0..2 {
                let scope = Scope::new();
                let copies = layout::observations::Scope::new();
                let result = prepared.analyze();
                assert_query_stages(scope.counts(), valid);
                assert_eq!(copies.counts().program_copies, 0);
                assert_eq!(copies.counts().module_copies, 0);
                assert_eq!(copies.counts().cfg_copies, 0);
                drop(copies);
                drop(scope);
                assert_eq!(prepared.program, before);
                let mut output = before.clone();
                let errors = result.install(&mut output);
                assert_eq!(errors.is_empty(), valid);
                installed.push(output);
                ordered_errors.push(errors);
            }
            assert_eq!(installed[0], installed[1]);
            assert_eq!(ordered_errors[0], ordered_errors[1]);
            let finished = prepared.finish();
            assert_eq!(finished.program, installed[0]);
            assert_eq!(finished.diagnostics, ordered_errors[0].iter().map(ReferenceAnalysisError::diagnostic).collect::<Vec<_>>());
            let public = derive_scalar_program_from_cst_with_layout(parsed.canonical_cst(), target);
            assert_eq!(public.program, finished.program);
            assert_eq!(public.diagnostics, finished.diagnostics);
        }
    }
}

#[test]
fn project_preparation_retains_static_inputs_for_repeatable_owned_queries_and_legacy_output() {
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        for (text, valid) in [
            ("%%start\nu8(u8) identity = fn(input) { next = input; next };\nu8(u8) caller = fn(input) { identity(input) };\n%%end", true),
            ("%%start\nstruct Payload { u8 value; }\nPayload(Payload) consume = fn(input) { next = input; next; next };\n%%end", false),
        ] {
            let parsed = parsed(text);
            let raw = raw_project(derive_scalar_declarations_from_cst(parsed.canonical_cst()), target);
            let public_input = raw.clone();
            let scope = Scope::new();
            let copies = layout::observations::Scope::new();
            let prepared = PreparedScalarProject::new(raw)
                .unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
            assert_eq!(scope.counts(), Counts { call_sites: 1, ..Counts::default() });
            assert_eq!(copies.counts().program_copies, 0);
            assert_eq!(copies.counts().module_copies, 0);
            assert_eq!(copies.counts().cfg_copies, 0);
            drop(copies);
            drop(scope);
            let before = prepared.project.clone();
            assert!(!before.modules[0].resolved_assignment_outputs.is_empty());
            let mut installed = Vec::new();
            let mut ordered_errors = Vec::new();
            for _ in 0..2 {
                let scope = Scope::new();
                let copies = layout::observations::Scope::new();
                let result = prepared.analyze();
                assert_query_stages(scope.counts(), valid);
                assert_eq!(copies.counts().program_copies, 0);
                assert_eq!(copies.counts().module_copies, 0);
                assert_eq!(copies.counts().cfg_copies, 0);
                drop(copies);
                drop(scope);
                assert_eq!(prepared.project, before);
                let mut output = before.clone();
                let errors = result.install(&mut output.modules);
                assert_eq!(errors.is_empty(), valid);
                installed.push(output);
                ordered_errors.push(errors);
            }
            assert_eq!(installed[0], installed[1]);
            assert_eq!(ordered_errors[0], ordered_errors[1]);
            let finished = prepared.finish();
            assert_eq!(finished.project, installed[0]);
            assert_eq!(finished.diagnostics, ordered_errors[0].iter().map(ReferenceAnalysisError::diagnostic).collect::<Vec<_>>());
            let public = validate_scalar_project(public_input);
            assert_eq!(public.project, finished.project);
            assert_eq!(public.diagnostics, finished.diagnostics);
        }
    }
}

#[test]
fn standalone_static_lookup_rejection_preserves_typed_program_and_exact_diagnostic() {
    let text = "%%start\nstruct Callback { i32(i32) run; }\ni32(i32) identity = fn(input) { input };\nCallback handler = { .run = identity; };\ni32(i32) invoke = fn(input) { handler.run(input) };\n%%end";
    let parsed = parsed(text);
    let declarations = || derive_scalar_declarations_from_cst(parsed.canonical_cst());
    let message = "missing resolved call target";
    let call = "handler.run(input)";
    let start = text.find(call).unwrap() as u32;
    let expected = vec![Diagnostic {
        code: "B0003".into(),
        severity: DiagnosticSeverity::Error,
        message: message.into(),
        labels: vec![DiagnosticLabel {
            kind: DiagnosticLabelKind::Primary,
            span: SourceSpan::new(
                declarations().source().clone(),
                ByteSpan::new(start, start + call.len() as u32),
            ),
            message: message.into(),
        }],
        notes: Vec::new(),
    }];
    let lookup_only = Counts {
        call_sites: 1,
        ..Counts::default()
    };
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let scope = Scope::new();
        let (typed, _) = typecheck_scalar_program_with_occurrences(declarations(), target);
        assert!(typed.diagnostics.is_empty(), "{:?}", typed.diagnostics);
        assert_eq!(scope.counts(), Counts::default());
        drop(scope);

        let scope = Scope::new();
        let Err(rejected) = PreparedProgram::new(declarations(), target) else {
            panic!("static lookup must reject standalone preparation");
        };
        assert_eq!(scope.counts(), lookup_only);
        drop(scope);
        assert_eq!(rejected.program, typed.program);
        assert_eq!(rejected.diagnostics, expected);

        let scope = Scope::new();
        let public = derive_scalar_program_from_cst_with_layout(parsed.canonical_cst(), target);
        assert_eq!(scope.counts(), lookup_only);
        assert_eq!(public.program, rejected.program);
        assert_eq!(public.diagnostics, expected);
    }
}

#[test]
fn static_rejection_returns_original_validation_with_zero_lookup_or_ownership_entries() {
    let text = "%%start\ni32(i32) bad = fn(input) { bool next = input; next };\n%%end";
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parsed(text);
        let expected = typecheck_scalar_program(
            derive_scalar_declarations_from_cst(parsed.canonical_cst()),
            target,
        );
        assert!(!expected.diagnostics.is_empty());
        let declarations = derive_scalar_declarations_from_cst(parsed.canonical_cst());
        let scope = Scope::new();
        let Err(actual) = PreparedProgram::new(declarations, target) else {
            panic!("static rejection")
        };
        assert_eq!(scope.counts(), Counts::default());
        drop(scope);
        assert_eq!(actual.program, expected.program);
        assert_eq!(actual.diagnostics, expected.diagnostics);
        let raw = raw_project(
            derive_scalar_declarations_from_cst(parsed.canonical_cst()),
            target,
        );
        let expected = typecheck_scalar_project(raw.clone());
        let scope = Scope::new();
        let Err(actual) = PreparedScalarProject::new(raw) else {
            panic!("static project rejection")
        };
        assert_eq!(scope.counts(), Counts::default());
        assert_eq!(actual.project, expected.project);
        assert_eq!(actual.diagnostics, expected.diagnostics);
        assert_eq!(actual.into_ordered_diagnostics(), expected.diagnostics);
        assert_eq!(scope.counts(), Counts::default());
    }
}

#[test]
fn rereading_a_generic_proof_flow_revalidates_its_typing_without_a_verdict() {
    let prepare = |name| {
        let source = parsed(&format!(r#"%%start
generic T;
T(T) identity = fn(input) {{ input }};
proof {name} for identity(input) -> (out) ensures (out == input) {{}}
%%end"#));
        let source = source.canonical_root;
        let identity = source.source.clone();
        prepare_scalar_project(vec![(crate::derive_scalar_declarations_from_cst(&source), Vec::new())],
            vec![identity], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 }).unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
    };
    let before = prepare("identity_law");
    let SemanticLookup::Found(mut candidates) = before.semantic_proof_logical_candidates(
        0, &[SemanticType::Primitive(crate::SemanticPrimitive::U8)])
    else { panic!("the proof should resolve through exact generic typing"); };
    assert_eq!(candidates.len(), 1);
    let instance = candidates.pop().unwrap();
    let materialized = std::thread::scope(|scope| {
        let first = scope.spawn(|| before.materialize_proof_instance(0, &instance).unwrap());
        let second = scope.spawn(|| before.materialize_proof_instance(0, &instance).unwrap());
        let first = first.join().unwrap();
        let second = second.join().unwrap();
        assert!(std::sync::Arc::ptr_eq(&first, &second));
        first
    });
    let region = materialized.address(materialized.binding().plan.as_ref().unwrap().conclusion).unwrap();
    let flow = crate::SemanticQuery::Flow(region);
    let mut reads = before.semantic_queries();
    assert!(matches!(reads.read(flow.clone()), SemanticLookup::Found(crate::SemanticFact::Flow(_))));
    let reads = reads.finish();
    assert!(reads.changed(&prepare("identity_law")).is_empty());
    assert_eq!(reads.changed(&prepare("other_law")), vec![flow]);
}

#[test]
fn a_nested_proof_lexical_position_refers_to_its_canonical_formal_capture() {
    let source = parsed(r#"%%start
u8 payload = 7;
*u8(bool) address = fn(flag) { flag; &payload };
proof conditional for address(flag) -> (out)
ensures (if (flag) { exists (*u8 candidate) { *candidate == *out } } else { true }) {
    if (flag) { core.witness(out); }
}
%%end"#).canonical_root;
    let module = SemanticModuleId::from(&source.source);
    let prepared = prepare_scalar_project(vec![(crate::derive_scalar_declarations_from_cst(&source), Vec::new())],
        vec![source.source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 }).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let plan = &prepared.proof_plans(0)[0];
    let conclusion = plan.plan.as_ref().unwrap().conclusion;
    let crate::ProofTypedForm::Apply { operands, .. } = &plan.terms[conclusion].graph.form
        else { panic!("typed conditional proof"); };
    let crate::ProofTypedForm::Logical(crate::ProofLogicalBinding::Existential { predicate, .. }) =
        &operands[1].transparent_goal().form else { panic!("lexical existential in selected arm"); };
    let address = |term| crate::SemanticExecutionAddress::ProofTerm {
        module: module.clone(), proof: "conditional".into(), ordinal: plan.region_ordinal(term),
    };
    let mut reads = prepared.semantic_queries();
    let SemanticLookup::Found(crate::SemanticFact::Capture(capture)) = reads.read(
        crate::SemanticQuery::ProofLexicalCapture { root: address(*predicate), position: 0 })
    else { panic!("actual typed out capture"); };
    assert_eq!(capture.owner, address(conclusion));
    let crate::SemanticStorageFact::Local(crate::SemanticLocalSlot::Parameter { position }) = capture.storage
        else { panic!("lexical position must resolve to the real parent proof formal"); };
    let SemanticLookup::Found(parameters) = prepared.semantic_proof_inputs(
        &module, "conditional", plan.region_ordinal(conclusion),
    ) else { panic!("missing typed proof formals"); };
    assert_eq!(parameters.get(position), Some(&crate::PreparedProofInput::CallOutput(0)));
}
