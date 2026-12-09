use super::*;

fn prepare(source: SourceIdentity, declarations: &str, layout: ScalarTargetLayout) -> PreparedScalarProject {
    let text = format!("%%start\n{declarations}\n%%end");
    let parsed = crate::parse_source(source.clone(), text, &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
        vec![source],
        ScalarPreparationInputs { target_layout: layout },
    )
    .unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics))
}

fn source(package: &str, revision: &str) -> SourceIdentity {
    SourceIdentity::new("project".into(), package.into(), "main.w".into(), revision.into())
}

fn event(event: u64) -> SemanticRevision {
    SemanticRevision { lineage: "test graph".to_owned(), event }
}

#[test]
fn layout_is_read_only_by_consumers_that_ask_for_it() {
    let from = source("p", "layout");
    let id = SemanticNominalId {
        module: (&from).into(), name: "Reading".to_owned(), kind: SemanticNominalKind::Struct,
    };
    let text = "struct Reading { *?u8 data; }";
    let native = prepare(from.clone(), text, ScalarTargetLayout::NATIVE64);
    let wasm = prepare(from, text, ScalarTargetLayout::WASM32);
    let mut reads = native.semantic_queries();
    let definition = SemanticQuery::NominalDefinition(id.clone());
    let layout = SemanticQuery::NominalLayout(id);
    assert!(matches!(reads.read(definition), SemanticLookup::Found(SemanticFact::Definition(_))));
    assert!(matches!(reads.read(layout.clone()), SemanticLookup::Found(SemanticFact::Layout(_))));
    assert_eq!(reads.finish().changed(&wasm), vec![layout]);
}

#[test]
fn previous_values_are_observed_after_all_places_and_before_first_write() {
    let from = source("p", "assignment");
    let id = SemanticBodyId { module: (&from).into(), name: "f".into() };
    let prepared = prepare(from,
        "i32() f = fn() { i32 left = 1; i32 right = 2; left, right = 3, 4; left + right };",
        ScalarTargetLayout::NATIVE64);
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("f"); };
    let block = body.root_block();
    let assignments = body.assignments(block).expect("root block");
    let [record] = assignments.as_slice() else { panic!("one authored assignment: {assignments:?}"); };
    assert_eq!(record.destinations.len(), 2);
    let flow = body.flow();
    let previous = SemanticFlowPoint::PreviousValues(SemanticAssignmentSite::Block { block, item: 2 });
    assert!(flow.edges.iter().any(|edge|
        edge.from == SemanticFlowPoint::Leave(SemanticNode::Place(record.destinations[1]))
            && edge.to == previous));
    assert!(flow.edges.iter().any(|edge| edge.from == previous
        && edge.to == (SemanticFlowPoint::Install { block, item: 2 })));
}

#[test]
fn short_circuit_cfg_orders_operands_and_only_enters_the_selected_branch() {
    let from = source("p", "flow");
    let id = SemanticBodyId { module: (&from).into(), name: "route".into() };
    let text = "bool(bool, bool) route = fn(left, right) { left && right };";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare(from.clone(), text, layout);
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("body"); };
        let branches = body.branches();
        let [SemanticControl::ShortCircuit { occurrence, left, right, .. }] = branches.as_slice() else { panic!("one short circuit"); };
        let chart = body.flow();
        let left = SemanticNode::Expression(*left);
        assert!(chart.edges.iter().any(|edge| edge.from == SemanticFlowPoint::Leave(left)
            && edge.to == SemanticFlowPoint::Enter(SemanticNode::Expression(*right))
            && matches!(edge.guard, SemanticFlowGuard::Boolean { value: true, .. })));
        assert!(chart.edges.iter().any(|edge| edge.from == SemanticFlowPoint::Leave(left)
            && edge.to == SemanticFlowPoint::Execute(SemanticNode::Expression(*occurrence))
            && matches!(edge.guard, SemanticFlowGuard::Boolean { value: false, .. })));
    }
}

#[test]
fn exposes_checked_occurrences_without_running_build() {
    let from = source("p", "first");
    let id = SemanticBodyId { module: (&from).into(), name: "caller".into() };
    let text = "u8(u8) id = fn(value) { value };\n u8(u8) caller = fn(input) { id(input) };";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare(from.clone(), text, layout);
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else {
            panic!("unique ordinary callable");
        };
        let rows = body.occurrences().collect::<Vec<_>>();
        assert_eq!(rows.iter().filter(|row| row.call_target.is_some()).count(), 1);
        assert!(rows.iter().any(|row| row.resolved_type.is_some_and(|ty| *ty == ScalarType::U8)));
        assert_eq!(body.assignments(body.root_block()), Some(Vec::new()));
        let steps = body.block_steps(body.root_block()).expect("root block");
        let [SemanticBlockStep::PublishOutput { output: 0, occurrence, .. }] =
            steps.as_slice() else { panic!("one final output: {steps:?}"); };
        assert!(rows.iter().any(|row| row.ordinal == *occurrence && row.call_target.is_some()));
        let call = rows.iter().find(|row| row.call_target.is_some()).unwrap();
        assert_eq!(call.symbol.unwrap().name, "id");
        assert_eq!(call.operation, SemanticOperation::InvokeName);
        assert_eq!(call.immediate_effect(), Some(SemanticEffect::Invoke));
        let SemanticLookup::Found(invocation) = body.invocation(call.ordinal).clone() else { panic!("resolved invocation"); };
        assert!(matches!(invocation.target, SemanticInvocationTarget::Instance(id) if id.template.function.name == "id"));
        assert_eq!(invocation.signature.outputs, vec![SemanticType::Primitive(SemanticPrimitive::U8)]);
        let mut observer = prepared.semantic_queries();
        assert!(matches!(observer.selected_invocation(&body, call.ordinal), SemanticLookup::Found(_)));
        assert!(observer.finish().reads().any(|(query, _)| matches!(
            query, SemanticQuery::CallableTemplates(callee) if callee.name == "id"
        )));
        assert!(body.operand_graph().iter().any(|edge|
            edge.parent == SemanticNode::Expression(call.ordinal)
                && edge.role == SemanticOperandRole::CallArgument(0)
                && matches!(edge.child, SemanticNode::Expression(_))));
        assert!(rows.iter().any(|row| row.storage == Some(
            SemanticStorage::Local(SemanticLocalSlot::Parameter { position: 0 }))));
        assert!(body.branches().is_empty());
    }
}

#[test]
fn nested_callable_reads_exact_captured_binding_without_ownership_pass() {
    let from = source("p", "capture");
    let id = SemanticBodyId { module: (&from).into(), name: "outer".into() };
    let text = "i32(i32) outer = fn(bias) { i32(i32) inner = fn(input) { input + bias }; inner(1) };";
    let prepared = prepare(from, text, ScalarTargetLayout::NATIVE64);
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("outer"); };
    let site = SemanticClosureSite::LocalFunction { block: body.root_block(), item: 0 };
    let SemanticLookup::Found(closure) = body.closure(site) else { panic!("inner"); };
    let capture = closure.captures().next().expect("captures bias");
    assert_eq!(capture.name, "bias");
    let identity = body.snapshot(event(0), None);
    let SemanticLookup::Found(nested) = identity.closure(site) else { panic!("inner snapshot"); };
    assert!(nested.occurrence_id(0).is_some());
    let after = prepare(source("p", "relocated"), &format!("\n{text}"), ScalarTargetLayout::NATIVE64);
    let SemanticLookup::Found(after) = after.semantic_ordinary_body(&id).result else { panic!("relocated outer"); };
    let relocation = after.snapshot(event(1), Some(&identity));
    let SemanticLookup::Found(relocated) = relocation.closure(site) else { panic!("relocated inner"); };
    assert_eq!(nested.occurrence_id(0), relocated.occurrence_id(0));
    assert!(identity.storage_id(SemanticLocalSlot::Parameter { position: 0 }).is_some());
    assert_eq!(*capture.ty, ScalarType::I32);
    assert!(closure.occurrences().any(|row| row.storage == Some(SemanticStorage::Capture { slot: 0 })));
    assert!(closure.occurrences().any(|row| row.storage == Some(
        SemanticStorage::Local(SemanticLocalSlot::Parameter { position: 0 }))));
}

#[test]
fn overload_template_keys_do_not_use_source_arm_order() {
    let from = source("p", "overloads");
    let id = SemanticBodyId { module: (&from).into(), name: "convert".into() };
    let low = "u8(u8) => fn(value) { value };";
    let high = "u16(u16) => fn(value) { value };";
    let layout = ScalarTargetLayout::NATIVE64;
    let before = prepare(from, &format!("convert = overload {{ {low} {high} }};"), layout);
    let after = prepare(source("p", "reordered"), &format!("convert = overload {{ {high} {low} }};"), layout);
    let mut reads = before.semantic_queries();
    let query = SemanticQuery::CallableTemplates(id.clone());
    assert!(matches!(reads.read(query.clone()), SemanticLookup::Found(_)));
    let extra = "u32(u32) => fn(value) { value };";
    let added = prepare(source("p", "added"),
        &format!("convert = overload {{ {high} {low} {extra} }};"), layout);
    let receipts = reads.finish();
    assert!(receipts.changed(&after).is_empty());
    assert_eq!(receipts.changed(&added), vec![query]);
    let SemanticLookup::Found(before) = before.semantic_templates(&id).result else { panic!("original arms"); };
    let SemanticLookup::Found(after) = after.semantic_templates(&id).result else { panic!("reordered arms"); };
    assert_eq!(before.len(), 2);
    assert_ne!(before[0].id, before[1].id);
    assert_eq!(before[0].id, after[1].id);
    assert_eq!(before[1].id, after[0].id);
    let before_ids = before[0].body.snapshot(event(0), None);
    let after_ids = after[1].body.snapshot(event(1), Some(&before_ids));
    assert_eq!(before_ids.occurrence_id(0), after_ids.occurrence_id(0));
    assert_ne!(before_ids.occurrence_id(0), before[1].body.snapshot(event(0), None).occurrence_id(0));
    assert!(before[0].id.instance(vec![]).is_some());
    assert!(before[0].id.instance(vec![SemanticType::Primitive(SemanticPrimitive::U8)]).is_none());
}

#[test]
fn initializer_exposes_order_and_checked_invocation_without_build() {
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let from = source("p", "init");
        let module = SemanticModuleId::from(&from);
        let prepared = prepare(from, "u8() id = fn() { 7 }; u8 a = id(); u8 b = a;", layout);
        let read = prepared.semantic_initialization(&module);
        assert_eq!(read.query, SemanticQuery::ModuleInitialization(module));
        let SemanticLookup::Found(init) = read.result else { panic!("typed initializer"); };
        assert_eq!(init.steps().collect::<Vec<_>>(), vec![
            SemanticInitializationStep::Binding { item: 1 },
            SemanticInitializationStep::Binding { item: 2 },
        ]);
        let row = init.occurrences().find(|row| row.initializer_call.is_some()).expect("prepared call");
        assert!(row.initializer_call.unwrap().declaration_provenance().is_some());
        assert_eq!(init.call_outputs(row.ordinal).unwrap().outputs[0].ty, ScalarType::U8);
    }
}

#[test]
fn retains_correspondence_across_relocation_without_merging_twins() {
    let first = source("p", "first");
    let id = SemanticBodyId { module: (&first).into(), name: "caller".into() };
    let text = "u8() id = fn() { 7 };\n u8() caller = fn() { id(); id() };";
    let layout = ScalarTargetLayout::WASM32;
    let one = prepare(first, text, layout);
    let two = prepare(source("p", "second"), &format!("\n\n{text}"), layout);
    let three = prepare(source("p", "third"), &text.replace("id(); id()", "id()"), layout);
    let SemanticLookup::Found(one) = one.semantic_ordinary_body(&id).result else { panic!("caller"); };
    let SemanticLookup::Found(two) = two.semantic_ordinary_body(&id).result else { panic!("caller"); };
    let SemanticLookup::Found(three) = three.semantic_ordinary_body(&id).result else { panic!("caller"); };
    let first = one.snapshot(event(0), None);
    let moved = two.snapshot(event(1), Some(&first));
    let edited = three.snapshot(event(2), Some(&moved));
    let calls = one.occurrences().filter(|row| row.call_target.is_some()).collect::<Vec<_>>();
    assert_eq!(calls.len(), 2);
    assert_ne!(first.occurrence_id(calls[0].ordinal), first.occurrence_id(calls[1].ordinal));
    let moved_rows = two.occurrences().filter(|row| row.call_target.is_some()).collect::<Vec<_>>();
    for (before, after) in calls.iter().zip(moved_rows) {
        assert_ne!(before.provenance, after.provenance);
        assert_eq!(first.occurrence_id(before.ordinal), moved.occurrence_id(after.ordinal));
    }
    let remaining = three.occurrences().find(|row| row.call_target.is_some()).expect("remaining call");
    assert!(calls.iter().all(|row| first.occurrence_id(row.ordinal) != edited.occurrence_id(remaining.ordinal)));
    let reintroduced = one.snapshot(event(3), None);
    assert_ne!(first.occurrence_id(calls[0].ordinal), reintroduced.occurrence_id(calls[0].ordinal));
}

#[test]
fn observes_named_scope_including_absence_without_build() {
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let original = source("package", "r1");
        let module = SemanticModuleId::from(&original);
        let before = prepare(original, "u8 first = 3;", layout);
        let after = prepare(source("package", "r2"), "\n\nu8 first = 4;\nu16 second = 5;", layout);
        let first = before.semantic_module_member(&module, "first");
        assert_eq!(first.result, SemanticLookup::Found(SemanticType::Primitive(SemanticPrimitive::U8)));
        assert_eq!(first, after.semantic_module_member(&module, "first"));
        let missing = before.semantic_module_member(&module, "second");
        let present = after.semantic_module_member(&module, "second");
        assert_eq!(missing.query, present.query);
        assert_eq!(missing.result, SemanticLookup::Absent);
        assert_eq!(present.result, SemanticLookup::Found(SemanticType::Primitive(SemanticPrimitive::U16)));
        let mut session = before.semantic_queries();
        assert_eq!(session.read(first.query), first.result.map(SemanticFact::MemberType));
        assert_eq!(session.read(missing.query.clone()), SemanticLookup::Absent);
        let missing_template = SemanticQuery::CallableTemplates(SemanticBodyId {
            module: module.clone(), name: "not_a_function".to_owned(),
        });
        assert_eq!(session.read(missing_template), SemanticLookup::Absent);
        assert_eq!(session.namespace_member(&module, "absent_namespace", "unread"), SemanticLookup::Absent);
        let reads = session.finish();
        assert_eq!(reads.reads().count(), 4);
        for receipt in reads.receipts() {
            let encoded = serde_json::to_vec(&receipt).unwrap();
            let decoded: SemanticReceipt = serde_json::from_slice(&encoded).unwrap();
            assert_eq!(receipt, decoded);
        }
        assert!(!reads.reads().any(|(query, _)| matches!(query, SemanticQuery::ModuleMember { name, .. } if name == "unread")));
        assert!(reads.changed(&before).is_empty());
        assert_eq!(reads.changed(&after), vec![missing.query]);
        let other_package = SemanticModuleId::from(&source("other", "r1"));
        assert_ne!(other_package, module);
        assert_eq!(before.semantic_module_member(&other_package, "first").result, SemanticLookup::Absent);
    }
}
