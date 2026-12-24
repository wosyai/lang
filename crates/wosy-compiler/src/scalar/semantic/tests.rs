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
fn repeated_namespace_reads_keep_absence_duplicates_and_exact_target_revision_distinct() {
    let owner = source("consumer", "v1");
    let target = source("provider", "v2");
    let colliding = source("collision", "one");
    let bindings = [
        ("a", target.clone()), ("b", target.clone()),
        ("old", source("provider", "v1")),
        ("duplicate", target.clone()), ("duplicate", target.clone()),
        ("collision", colliding.clone()),
    ].into_iter().map(|(name, target)| ScalarNamespaceBinding {
        binding: name.to_owned(), target, span: ByteSpan::new(0, 0),
    }).collect();
    let project = ScalarProject {
        modules: vec![
            ScalarModule::new(owner.clone(), vec![], bindings),
            ScalarModule::new(target.clone(), vec![], vec![]),
            ScalarModule::new(colliding, vec![], vec![]),
            ScalarModule::new(source("collision", "two"), vec![], vec![]),
        ],
        initialization_order: vec![],
    };
    let directory = SemanticModuleDirectory::new(&project);
    let module = SemanticModuleId::from(&owner);
    let lookup = |name| directory.namespace_target(&project, &module, name);
    for _ in 0..2 {
        assert_eq!(lookup("a"), SemanticLookup::Found((&target).into()));
        assert_eq!(lookup("absent"), SemanticLookup::Absent);
        assert_eq!(lookup("duplicate"), SemanticLookup::Unavailable);
        assert_eq!(lookup("old"), SemanticLookup::Unavailable);
        assert_eq!(lookup("collision"), SemanticLookup::AmbiguousModule);
        assert_eq!(lookup("b"), SemanticLookup::Found((&target).into()));
    }
}

#[test]
fn callable_members_preserve_enum_and_raw_field_projection() {
    let from = source("p", "member_kinds");
    let root = SemanticModuleId::from(&from);
    let text = "enum Mode { pending; ready; } struct Record { u8 value; } Mode() choose = fn { Mode.ready }; u8(*?Record) read_value = fn(pointer) { unsafe { pointer.value } };";
    let prepared = prepare(from, text, ScalarTargetLayout::NATIVE64);
    let choose = SemanticBodyId { module: root.clone(), name: "choose".to_owned() };
    let read = SemanticBodyId { module: root, name: "read_value".to_owned() };
    let SemanticLookup::Found(choose) = prepared.semantic_ordinary_body(&choose).result else { panic!("choose"); };
    let SemanticLookup::Found(read) = prepared.semantic_ordinary_body(&read).result else { panic!("read_value"); };
    assert!(choose.occurrences().any(|row| matches!(choose.projection(row.ordinal),
        Some(SemanticProjection::Variant { owner, name, .. })
            if owner.name == "Mode" && name == "ready")));
    assert!(read.occurrences().any(|row| matches!(read.projection(row.ordinal),
        Some(SemanticProjection::Field { raw_receiver: true, owner, name, .. })
            if owner.name == "Record" && name == "value")
        && row.storage == Some(SemanticStorage::Local(SemanticLocalSlot::Parameter { position: 0 }))));
}

#[test]
fn field_and_variant_projections_keep_their_owners_after_declarations_move() {
    let selected = "struct Selected { u8 item; } enum Tone { quiet; bright; }";
    let other = "struct Other { u8 item; } enum OtherTone { quiet; bright; }";
    let functions = "u8(Selected) read = fn(x) { x.item }; Tone() choose = fn { Tone.bright };";
    let observe = |revision: &str, text: String| {
        let from = source("nominal_projections", revision);
        let module = SemanticModuleId::from(&from);
        let prepared = prepare(from, &text, ScalarTargetLayout::NATIVE64);
        let source_row = &prepared.project().modules[0];
        let declaration_positions = (
            source_row.structs.iter().find(|s| s.name == "Selected").unwrap().id.index,
            source_row.enums.iter().find(|e| e.name == "Tone").unwrap().id.index,
        );
        let select = |name: &str| {
            let id = SemanticBodyId { module: module.clone(), name: name.into() };
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("{name}"); };
            let projections: Vec<_> = body.occurrences().filter_map(|row| body.projection(row.ordinal)).collect();
            projections
        };
        let fields = select("read");
        assert_eq!(prepared.semantic_nominal_kinds_indexed(), (1, 0));
        let variants = select("choose");
        assert_eq!(prepared.semantic_nominal_kinds_indexed(), (1, 1));
        (declaration_positions, fields, variants)
    };
    let (old_positions, fields, variants) = observe("one", format!("{selected} {other} {functions}"));
    let (new_positions, new_fields, new_variants) = observe("two", format!("{other} {selected} {functions}"));
    assert_ne!(old_positions.0, new_positions.0);
    assert_ne!(old_positions.1, new_positions.1);
    assert!(!fields.is_empty() && fields.iter().all(|field| matches!(field,
        SemanticProjection::Field { owner, name, raw_receiver: false, .. } if owner.name == "Selected" && name == "item")));
    assert!(!variants.is_empty() && variants.iter().all(|variant| matches!(variant,
        SemanticProjection::Variant { owner, name, tag: 1 } if owner.name == "Tone" && name == "bright")));
    assert_eq!(fields, new_fields);
    assert_eq!(variants, new_variants);
}

#[test]
fn implicit_callable_field_receiver_is_not_anonymous() {
    let a = source("p", "implicit_receiver");
    let id = SemanticBodyId { module: (&a).into(), name: "f".to_owned() };
    let text = "struct Handler { u8(u8) invoke; } u8(Handler) f = fn(handler) { handler.invoke(7) };";
    let prepared = prepare(a, text, ScalarTargetLayout::NATIVE64);
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("f"); };
    let call = body.occurrences().find(|row| row.call_target.is_some()).unwrap();
    assert!(matches!(body.invocation(call.ordinal), SemanticLookup::Found(SemanticInvocation {
        target: SemanticInvocationTarget::Field {
            receiver: SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position: 0 }),
            field: SemanticProjection::Field { owner, name, .. },
        }, ..
    }) if owner.name == "Handler" && name == "invoke"));
    let argument = body.occurrences().find(|row| matches!(row.constant, Some(SemanticConstant::Integer(_)))).unwrap();
    let flow = body.flow();
    assert!(flow.edges.iter().any(|edge|
        edge.from == (SemanticFlowPoint::SelectInvocation { occurrence: call.ordinal })
            && edge.to == SemanticFlowPoint::Enter(SemanticNode::Expression(argument.ordinal))));

}

#[test]
fn qualified_storage_is_selected_from_the_resolved_package() {
    let a = source("p", "main");
    let b = source("other", "dependency");
    let id = SemanticBodyId { module: (&a).into(), name: "f".to_owned() };
    let declarations = |from: &SourceIdentity, text: &str| {
        let parsed = crate::parse_source(from.clone(), format!("%%start\n{text}\n%%end"), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    let consumer = declarations(&a, "dep = namespace other \"main.w\"; u8() f = fn { dep.value };");
    let provider = declarations(&b, "u8 value = 7;");
    let span = match &consumer.items[0] {
        ScalarItem::Namespace(node) => node.span,
        _ => panic!("namespace declaration"),
    };
    let edge = ScalarNamespaceBinding { binding: "dep".to_owned(), target: b.clone(), span };
    let prepared = prepare_scalar_project(
        vec![(consumer, vec![edge]), (provider, Vec::new())], vec![b.clone(), a],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("resolved import: {:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("f"); };
    let value = body.occurrences().find(|row| row.operation == SemanticOperation::ReadMember).unwrap();
    let key = SemanticQuery::Storage { root: body.template.clone().unwrap().into(), ordinal: value.ordinal };
    let mut reads = prepared.semantic_queries();
    assert!(matches!(reads.read(key), SemanticLookup::Found(SemanticFact::Storage(
        SemanticStorageFact::Module(symbol)
    )) if symbol.module == SemanticModuleId::from(&b) && symbol.name == "value"));
    assert_eq!(reads.namespace_member(&id.module, "dep", "non_existent"), SemanticLookup::Absent);
    assert_eq!(reads.finish().reads().count(), 3);
}

#[test]
fn allocation_failure_does_not_enter_literal_or_call_initializer() {
    let a = source("p", "attempt");
    let id = SemanticBodyId { module: (&a).into(), name: "f".to_owned() };
    let text = "u8(u8) emit = fn(value) { value }; i32() f = fn { u8[2] data =? [emit(2), emit(3)]; if (&data == null) { 0 } else { 1 } };";
    let prepared = prepare(a, text, ScalarTargetLayout::NATIVE64);
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("f"); };
    let block = body.root_block();
    let graph = body.flow();
    let attempt = SemanticFlowPoint::MaterializeBinding { block, item: 0 };
    let failure = SemanticFlowPoint::MaterializationFailed { block, item: 0 };
    let literal = body.occurrences().find(|row| row.operation == SemanticOperation::ConstructArray).unwrap();
    assert!(graph.edges.iter().any(|edge| edge.from == attempt && edge.to == failure
        && edge.guard == (SemanticFlowGuard::Materialized { success: false })));
    assert!(graph.edges.iter().any(|edge| edge.from == attempt
        && edge.to == SemanticFlowPoint::Enter(SemanticNode::Expression(literal.ordinal))
        && edge.guard == (SemanticFlowGuard::Materialized { success: true })));
    assert!(graph.edges.iter().any(|edge| edge.from == failure
        && edge.to == (SemanticFlowPoint::Install { block, item: 0 })));
}

#[test]
fn layout_core_call_retains_explicit_type_arguments() {
    let a = source("p", "u8_size");
    let id = SemanticBodyId { module: (&a).into(), name: "f".to_owned() };
    let text = "u64() f = fn { core.size_of<u8>() };";
    let before = prepare(a, text, ScalarTargetLayout::NATIVE64);
    let after = prepare(source("p", "u64_size"), &text.replace("<u8>", "<u64>"), ScalarTargetLayout::NATIVE64);
    let SemanticLookup::Found(body) = before.semantic_ordinary_body(&id).result else { panic!("f"); };
    let call = body.occurrences().find(|row| row.call_target.is_some()).unwrap();
    let key = SemanticQuery::Invocation { root: body.template.clone().unwrap().into(), ordinal: call.ordinal };
    let mut reads = before.semantic_queries();
    assert!(matches!(reads.read(key.clone()), SemanticLookup::Found(SemanticFact::Invocation(
        SemanticInvocation { target: SemanticInvocationTarget::Core(CoreOperationId::SizeOf), type_arguments, .. }
    )) if type_arguments == vec![SemanticType::Primitive(SemanticPrimitive::U8)]));
    assert_eq!(reads.finish().changed(&after), vec![key]);
}

#[test]
fn indexed_invocation_keeps_its_callable_type() {
    let a = source("p", "indexed");
    let id = SemanticBodyId { module: (&a).into(), name: "f".to_owned() };
    let text = "u64() f = fn { u64()[2] results = [fn { 1 }, fn { 2 }]; results[0]() };";
    let prepared = prepare(a, text, ScalarTargetLayout::WASM32);
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("f"); };
    let call = body.occurrences().find(|row| row.operation == SemanticOperation::InvokePlace).unwrap();
    assert!(matches!(body.invocation(call.ordinal), SemanticLookup::Found(SemanticInvocation {
        target: SemanticInvocationTarget::Indirect,
        signature: SemanticInvocationSignature { inputs, outputs }, ..
    }) if inputs.is_empty() && outputs == vec![SemanticType::Primitive(SemanticPrimitive::U64)]));
}

#[test]
fn linked_import_changes_even_with_same_nominal_declaration_and_signature() {
    let a = source("p", "first_link");
    let id = SemanticBodyId { module: (&a).into(), name: "f".to_owned() };
    let text = "env = extern wasm \"old_module\" { i32() read; }; i32() f = fn { env.read() };";
    let layout = ScalarTargetLayout::WASM32;
    let before = prepare(a, text, layout);
    let after = prepare(source("p", "new_link"), &text.replace("old_module", "new_module"), layout);
    let SemanticLookup::Found(body) = before.semantic_ordinary_body(&id).result else { panic!("f"); };
    let call = body.occurrences().find(|row| row.call_target.is_some()).unwrap();
    let key = SemanticQuery::Invocation { root: body.template.clone().unwrap().into(), ordinal: call.ordinal };
    let mut reads = before.semantic_queries();
    assert!(matches!(reads.read(key.clone()), SemanticLookup::Found(SemanticFact::Invocation(
        SemanticInvocation { target: SemanticInvocationTarget::External { link, .. }, .. }
    )) if link.module == "old_module"));
    assert_eq!(reads.finish().changed(&after), vec![key]);
}

#[test]
fn unrelated_callable_edit_keeps_actual_observation_valid() {
    let from = source("p", "original");
    let module = SemanticModuleId::from(&from);
    let text = "u8() first = fn() { 1 }; u8() second = fn() { 2 };";
    let layout = ScalarTargetLayout::WASM32;
    let before = prepare(from, text, layout);
    let after = prepare(source("p", "edited"), &text.replace("{ 1 }", "{ 3 }"), layout);
    let first = SemanticBodyId { module: module.clone(), name: "first".to_owned() };
    let second = SemanticBodyId { module, name: "second".to_owned() };
    let SemanticLookup::Found(first) = before.semantic_ordinary_body(&first).result else { panic!("first"); };
    let SemanticLookup::Found(second) = before.semantic_ordinary_body(&second).result else { panic!("second"); };
    let first_root: SemanticExecutionAddress = first.template.clone().unwrap().into();
    let first = SemanticQuery::Operation { root: first_root.clone(), ordinal: 0 };
    let second = SemanticQuery::Operation { root: second.template.clone().unwrap().into(), ordinal: 0 };
    let mut reads = before.semantic_queries();
    assert!(matches!(reads.read(first.clone()), SemanticLookup::Found(SemanticFact::Operation {
        constant: Some(SemanticConstant::Integer(value)), ..
    }) if value == 1.into()));
    assert_eq!(reads.read(SemanticQuery::Projection { root: first_root.clone(), ordinal: 0 }),
        SemanticLookup::Absent);
    assert!(matches!(reads.read(SemanticQuery::Flow(first_root.clone())),
        SemanticLookup::Found(SemanticFact::Flow(_))));
    assert_eq!((reads.comparisons, reads.execution_selections()), (3, 1));
    assert!(matches!(reads.read(second), SemanticLookup::Found(SemanticFact::Operation {
        constant: Some(SemanticConstant::Integer(value)), ..
    }) if value == 2.into()));
    assert_eq!(reads.execution_selections(), 2);
    assert_eq!(reads.read(SemanticQuery::Storage { root: first_root, ordinal: 0 }), SemanticLookup::Absent);
    // Interleaving other scopes must not rebuild the selected view.
    assert_eq!((reads.comparisons, reads.execution_selections()), (5, 2));
    assert_eq!(reads.finish().changed(&after), vec![first]);
}

#[test]
fn identical_bytes_in_distinct_resolved_packages_do_not_merge_occurrences() {
    let a = source("one", "same-content");
    let b = source("two", "same-content");
    let code = "%%start\nu8() f = fn() { 1 };\n%%end";
    let module = |from: &SourceIdentity| {
        let parsed = crate::parse_source(from.clone(), code.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty());
        (derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())
    };
    let prepared = prepare_scalar_project(
        vec![module(&a), module(&b)], vec![a.clone(), b.clone()],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("independent packages: {:?}", error.diagnostics));
    let identity = |source: &SourceIdentity| {
        let id = SemanticBodyId { module: source.into(), name: "f".to_owned() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("f"); };
        body.snapshot(event(0), None).occurrence_id(0).unwrap()
    };
    assert_eq!(prepared.semantic_declaration_modules_indexed(), 0);
    let first = identity(&a);
    assert_eq!(prepared.semantic_declaration_modules_indexed(), 1);
    assert_eq!(identity(&a), first);
    assert_eq!(prepared.semantic_declaration_modules_indexed(), 1);
    assert_ne!(first, identity(&b));
    assert_eq!(prepared.semantic_declaration_modules_indexed(), 2);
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
    assert_eq!(native.semantic_indexes_initialized(), (false, false));
    let mut reads = native.semantic_queries();
    let definition = SemanticQuery::NominalDefinition(id.clone());
    let layout = SemanticQuery::NominalLayout(id);
    assert!(matches!(reads.read(definition), SemanticLookup::Found(SemanticFact::Definition(_))));
    assert!(matches!(reads.read(layout.clone()), SemanticLookup::Found(SemanticFact::Layout(_))));
    assert_eq!(reads.finish().changed(&wasm), vec![layout]);
    assert_eq!(native.semantic_indexes_initialized(), (true, false));
    assert_eq!(wasm.semantic_indexes_initialized(), (true, false));
}

#[test]
fn single_enum_layout_reads_the_prepared_row_without_indexing_unrelated_aggregates() {
    use crate::scalar::layout::{observations::Scope, ScalarLayoutIndex};
    let declarations = (0..24).map(|i| format!("struct Ignore{i} {{ u32 number; }}"))
        .collect::<Vec<_>>().join(" ");
    let text = format!("{declarations} enum First {{ value(u8); }} enum Payload {{ none; item(u64, u8); }}");
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let from = source("enum_rows", "layout");
        let wanted = SemanticNominalId { module: (&from).into(), name: "Payload".into(), kind: SemanticNominalKind::Enum };
        let prepared = prepare(from, &text, target);
        let module = &prepared.project().modules[0];
        let enumeration = module.enums.iter().find(|row| row.name == wanted.name).unwrap();
        let expected = {
            let build_index = Scope::new();
            let layouts = ScalarLayoutIndex::program(&module.layouts);
            let row = layouts.enumeration(&enumeration.id).unwrap();
            assert_eq!((build_index.counts().lookups, build_index.counts().lookup_entries), (1, 24));
            SemanticLayout::Enum { target, layout: row.layout.clone(),
                payload_offset: row.payload_offset, fields: row.variant_fields.clone() }
        };
        let lookup = Scope::new();
        assert_eq!(prepared.semantic_layout(&wanted), SemanticLookup::Found(expected));
        let missing = SemanticNominalId { name: "NotDeclared".into(), ..wanted };
        assert_eq!(prepared.semantic_layout(&missing), SemanticLookup::Absent);
        assert_eq!((lookup.counts().lookups, lookup.counts().lookup_entries), (0, 0));
    }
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
        assert_eq!(observer.comparisons, 2); // Invocation and its candidate set.
        let witness = observer.finish();
        assert!(witness.belongs_to(&prepared));
        assert!(witness.reads().any(|(query, _)| matches!(
            query, SemanticQuery::CallableTemplates(callee) if callee.name == "id"
        )));
        // Daemon revalidation explicitly visits both rows, even though
        // reading the invocation itself also reads the candidate set.
        let mut replay = prepared.semantic_queries();
        for (query, value) in witness.reads() {
            assert_eq!(&replay.read(query.clone()), value);
        }
        assert_eq!(replay.comparisons, 2);
        assert_eq!(replay.finish(), witness);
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
    let captured = closure.occurrences().find(|row| row.storage == Some(SemanticStorage::Capture { slot: 0 })).unwrap();
    let mut reads = prepared.semantic_queries();
    let root = SemanticExecutionAddress::Closure {
        root: SemanticLexicalRoot::Callable(body.template.clone().unwrap()),
        path: vec![site],
    };
    assert_eq!(reads.read(SemanticQuery::Storage { root: root.clone(), ordinal: captured.ordinal }),
        SemanticLookup::Found(SemanticFact::Storage(SemanticStorageFact::Capture { slot: 0 })));
    assert!(matches!(reads.read(SemanticQuery::Flow(root.clone())), SemanticLookup::Found(SemanticFact::Flow(_))));
    assert_eq!(reads.read(SemanticQuery::Capture { root, slot: 0 }),
        SemanticLookup::Found(SemanticFact::Capture(SemanticCaptureFact {
            owner: body.template.clone().unwrap().into(),
            storage: SemanticStorageFact::Local(SemanticLocalSlot::Parameter { position: 0 }),
            ty: SemanticType::Primitive(SemanticPrimitive::I32),
        })));
    assert!(closure.occurrences().any(|row| row.storage == Some(
        SemanticStorage::Local(SemanticLocalSlot::Parameter { position: 0 }))));
}

#[test]
fn nominal_names_share_the_declaration_slots_with_resolved_types() {
    let from = source("p", "nominal_names");
    let module = SemanticModuleId::from(&from);
    let code = "struct Record { u8 item; } enum Tone { quiet; bright; } Record(Record) echo = fn(x) { x };";
    let prepared = prepare(from, code, ScalarTargetLayout::NATIVE64);
    let id = |name: &str, kind| SemanticNominalId { module: module.clone(), name: name.into(), kind };
    let record = id("Record", SemanticNominalKind::Struct);
    let missing = id("missing", SemanticNominalKind::Struct);
    assert_eq!(prepared.semantic_nominal_kinds_indexed(), (0, 0));
    assert!(matches!(prepared.semantic_definition(&record), SemanticLookup::Found(SemanticDefinition::Struct { .. })));
    assert_eq!(prepared.semantic_nominal_kinds_indexed(), (1, 0));
    assert!(matches!(prepared.semantic_layout(&record), SemanticLookup::Found(SemanticLayout::Struct { .. })));
    assert_eq!(prepared.semantic_definition(&missing), SemanticLookup::Absent);
    let callable = SemanticBodyId { module: module.clone(), name: "echo".into() };
    assert!(matches!(prepared.semantic_templates(&callable).result, SemanticLookup::Found(_)));
    assert_eq!(prepared.semantic_nominal_kinds_indexed(), (1, 0));
    let tone = id("Tone", SemanticNominalKind::Enum);
    assert!(matches!(prepared.semantic_definition(&tone), SemanticLookup::Found(SemanticDefinition::Enum { .. })));
    assert!(matches!(prepared.semantic_layout(&tone), SemanticLookup::Found(SemanticLayout::Enum { .. })));
    assert_eq!(prepared.semantic_nominal_kinds_indexed(), (1, 1));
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
fn overload_family_preserves_authored_order_and_nominal_signatures_after_reordering() {
    let from = source("p", "nominal_arms_forward");
    let module = SemanticModuleId::from(&from);
    let id = SemanticBodyId { module: module.clone(), name: "pick".to_owned() };
    let declarations = (0..24).map(|i| format!("struct Case{i} {{ u8 value; }}"))
        .collect::<Vec<_>>().join(" ");
    let arms: Vec<_> = (0..24).map(|i| format!("Case{i}(Case{i}) => fn(x) {{ x }};")).collect();
    let code = |arms: Vec<&str>| format!(
        "{declarations} enum Kind {{ plain; detail(u16); }} Kind(Kind) echo = fn(x) {{ x }}; pick = overload {{ {} }}; Case17(Case17) call_pick = fn(x) {{ pick(x) }};",
        arms.join(" "));
    let before = prepare(from, &code(arms.iter().map(String::as_str).collect()), ScalarTargetLayout::NATIVE64);
    let after = prepare(source("p", "nominal_arms_reverse"),
        &code(arms.iter().rev().map(String::as_str).collect()), ScalarTargetLayout::NATIVE64);
    assert_eq!(before.semantic_nominal_kinds_indexed(), (0, 0));
    let SemanticLookup::Found(left) = before.semantic_templates(&id).result else { panic!("forward"); };
    assert_eq!(before.semantic_nominal_kinds_indexed(), (1, 0));
    let SemanticLookup::Found(right) = after.semantic_templates(&id).result else { panic!("reverse"); };
    assert_eq!((left.len(), right.len()), (24, 24));
    assert_eq!(before.semantic_template_ids(&id),
        SemanticLookup::Found(left.iter().map(|row| row.id.clone()).collect()));
    let selected = &left[17].id;
    let SemanticLookup::Found(body) = after.semantic_template_body(selected) else { panic!("selected after reorder"); };
    assert_eq!(body.template_id(), Some(selected));
    assert_eq!(body.occurrences().count(), right[6].body.occurrences().count());
    let mut absent = selected.clone();
    absent.generic_arity += 1;
    assert!(matches!(after.semantic_template_body(&absent), SemanticLookup::Absent));
    for (i, (forward, reverse)) in left.iter().zip(right.iter().rev()).enumerate() {
        let ty = SemanticType::Struct { module: module.clone(), name: format!("Case{i}") };
        assert_eq!(forward.id.signature, SemanticType::Callable { outputs: vec![ty.clone()], parameters: vec![ty] });
        assert_eq!(forward.id, reverse.id);
    }
    let mut reads = before.semantic_queries();
    assert!(matches!(reads.read(SemanticQuery::CallableTemplates(id)), SemanticLookup::Found(_)));
    assert!(reads.finish().changed(&after).is_empty());
    assert_eq!(before.semantic_nominal_kinds_indexed(), (1, 0));
    let echo = SemanticBodyId { module: module.clone(), name: "echo".into() };
    let SemanticLookup::Found(echo) = before.semantic_templates(&echo).result else { panic!("enum identity"); };
    let ty = SemanticType::Enum { module: module.clone(), name: "Kind".into() };
    assert_eq!(echo[0].id.signature, SemanticType::Callable { outputs: vec![ty.clone()], parameters: vec![ty] });
    assert_eq!(before.semantic_nominal_kinds_indexed(), (1, 1));
    let caller = SemanticBodyId { module, name: "call_pick".into() };
    let SemanticLookup::Found(caller) = before.semantic_ordinary_body(&caller).result else { panic!("caller"); };
    let ordinal = caller.occurrences().find(|row| row.call_target.is_some()).unwrap().ordinal;
    let mut observed = before.semantic_queries();
    let SemanticLookup::Found(invocation) = observed.selected_invocation(&caller, ordinal) else { panic!("call to pick"); };
    assert!(matches!(invocation.target, SemanticInvocationTarget::Instance(instance) if instance.template == left[17].id));
    assert_eq!(observed.comparisons, 2);
    let candidates = SemanticQuery::CallableTemplates(left[17].id.function.clone());
    let SemanticLookup::Found(SemanticFact::CallableTemplates(ids)) = observed.read(candidates) else { panic!("candidates"); };
    assert_eq!(ids.len(), 24);
    assert!(ids.contains(&left[17].id));
    assert_eq!(observed.comparisons, 2);
    assert!(observed.finish().changed(&after).is_empty());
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
        let root = SemanticExecutionAddress::ModuleInitialization(init.module_id().clone());
        let mut reads = prepared.semantic_queries();
        assert!(matches!(reads.read(SemanticQuery::Invocation { root, ordinal: row.ordinal }),
            SemanticLookup::Found(SemanticFact::Invocation(SemanticInvocation {
                target: SemanticInvocationTarget::Instance(instance), ..
            })) if instance.template.function.name == "id"));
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
        assert_eq!(before.semantic_indexes_initialized(), (false, false));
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
        assert_eq!(session.read(missing.query.clone()), SemanticLookup::Absent);
        assert_eq!(session.comparisons, 2); // first and second; no duplicate absent lookup.
        assert_eq!(before.semantic_indexes_initialized(), (true, false));
        let missing_template = SemanticQuery::CallableTemplates(SemanticBodyId {
            module: module.clone(), name: "not_a_function".to_owned(),
        });
        assert_eq!(session.namespace_member(&module, "absent_namespace", "unread"), SemanticLookup::Absent);
        assert_eq!(before.semantic_indexes_initialized(), (true, false));
        assert_eq!(session.read(missing_template), SemanticLookup::Absent);
        assert_eq!(before.semantic_indexes_initialized(), (true, true));
        let reads = session.finish();
        assert_eq!(reads.reads().count(), 4);
        for receipt in reads.receipts() {
            let encoded = serde_json::to_vec(&receipt).unwrap();
            let decoded: SemanticReceipt = serde_json::from_slice(&encoded).unwrap();
            assert_eq!(receipt, decoded);
        }
        assert!(!reads.reads().any(|(query, _)| matches!(query, SemanticQuery::ModuleMember { name, .. } if name == "unread")));
        assert!(reads.changed(&before).is_empty());
        assert_eq!(reads.changed(&after), vec![missing.query.clone()]);
        let mut edited = after.semantic_queries();
        assert_eq!(edited.read(missing.query), present.result.map(SemanticFact::MemberType));
        assert_eq!(edited.comparisons, 1);
        assert!(!reads.belongs_to(&after));
        let other_package = SemanticModuleId::from(&source("other", "r1"));
        assert_ne!(other_package, module);
        assert_eq!(before.semantic_module_member(&other_package, "first").result, SemanticLookup::Absent);
    }
}
