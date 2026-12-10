//! A small public-interface harness; no whole-compiler unit-test codegen.
use std::sync::Arc;
use wosy_compiler::{
    BinaryOperator, derive_scalar_declarations_from_cst, parse_source, prepare_scalar_project, ScalarPreparationInputs,
    ScalarTargetLayout, SemanticBodyId, SemanticExecutionAddress as Root, SemanticInstanceId, SemanticInvocationTarget, SemanticLookup, SemanticPrimitive, SemanticType,
};
use wosy_compiler::symbolic::{
    AuthoredFileContent, CheckRoots, ClosedContracts, CompileParameterInput, CompileParameterSelection, CompileParameterSite,
    CompileParameterValue, Condition, ConditionFact, EvaluationIds, IntegerType, PathCondition, PureOp, Relation, Variable, PreparedExecution, PreparedSourceSite, RegionDemand, RegionInputOutcome,
    RegionInput, RegionInputs, RootCoverage, StaticSourceMetadata, Term, TraceStep, Value,
};
use wosy_syntax::{ByteSpan, SourceIdentity, SourceSpan};

struct Host;

impl RegionInputs for Host {
    fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
        -> Option<Vec<RegionInputOutcome>> { None }

    fn compile_parameter(&mut self, site: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
        assert_eq!(site.source.package, "fixture");
        assert_eq!(site.name, "limit");
        Some(CompileParameterSelection::Configured(CompileParameterValue::contextual_input(
            site.expected, CompileParameterInput::Integer(9),
        )?))
    }

    fn source_metadata(&mut self, site: PreparedSourceSite<'_>) -> Option<StaticSourceMetadata> {
        Some(StaticSourceMetadata {
            original: SourceSpan::new(site.canonical.source.clone(), ByteSpan::new(80, 93)),
            ast_selector: "0.4.0".into(), language_version: "test-profile".into(),
            file_hash: "fixture-hash".into(), line: ".source = core.source();".into(),
        })
    }
}

#[test]
fn authored_failure_uses_actual_typed_parameter_and_original_source() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
i32 limit = core.comp_param("limit", 7);
core.require(limit == 7, {
    .stdout = "";
    .stderr = "configured value differs";
    .code = 1;
    .files = [{.path = "check.analysis.json"; .state = {.actual = limit; .source = core.source();};}];
});
%%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("typed execution"); };
    let conclusion = engine.finish_closed_contracts(&roots).unwrap();
    let Some(ClosedContracts::FirstViolation(output)) = conclusion else {
        if let SemanticLookup::Found(main) = &roots.main {
            for pending in &main.pending {
                if let wosy_compiler::SemanticFlowPoint::Execute(wosy_compiler::SemanticNode::Expression(ordinal)) = pending.point {
                    eprintln!("pending {ordinal}: {:?}", engine.operation(&pending.root, ordinal));
                }
                eprintln!("pending at {:?}; trace {:?}", pending.point, pending.trace.steps());
            }
            eprintln!("root: {} returns; {} contract failures", main.returns.len(), main.contract_failures.len());
        }
        panic!("configured value violated the authored requirement: {conclusion:?}");
    };
    assert_eq!(output.stderr, "configured value differs");
    let [file] = output.files.as_slice() else { panic!("exactly one authored file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("author selected typed state"); };
    assert_eq!(state["value"]["actual"]["value"], 9);
    assert_eq!(state["value"]["source"]["value"]["pkg"]["value"], "fixture");
    assert!(state.get("trace").is_none());
}

#[test]
fn closure_demands_the_same_captured_value_only_at_first_actual_read() {
    #[derive(Default)]
    struct DeferredReads(usize);
    impl RegionInputs for DeferredReads {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, demand: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> {
            assert_eq!(demand.input, 49);
            assert!(matches!(demand.root, Root::Closure { .. }));
            self.0 += 1;
            Some(vec![RegionInputOutcome { value: Value::Integer(Term::constant(6)),
                path: demand.path.clone(), observations: demand.observations.clone() }])
        }
    }
    let source = SourceIdentity::new("p".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(u8, bool) captured = fn(value, take) {
            u8() twice = fn { core.add_wrapping<u8>(value, value) };
            if (take) { twice() } else { 0 }
        };
    %%end"#.into(), &[]);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let body = SemanticBodyId { module: (&source).into(), name: "captured".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body).result else { panic!("typed closure"); };
    let root: Root = body.template_id().unwrap().clone().into();
    let mut executor = PreparedExecution::new(&prepared);
    for (take, calls, expected) in [(false, 0, 0), (true, 1, 12)] {
        let mut host = DeferredReads::default();
        let args = Arc::from([RegionInput::Demand(49), RegionInput::Ready(Value::Bool(Condition::Constant(take)))]);
        let SemanticLookup::Found(run) = executor.partition_callable_with_inputs(&root, PathCondition::default(), args, &mut host)
            else { panic!("concrete root"); };
        assert!(run.pending.is_empty(), "closure did not lose its lexical input");
        assert_eq!(host.0, calls);
        let [returned] = run.returns.as_slice() else { panic!("one actual return"); };
        assert!(matches!(returned.outputs.as_slice(), [Value::Integer(value)] if value == &Term::constant(expected)));
    }
}

#[test]
fn compile_parameter_array_override_preserves_typed_values_without_evaluating_terms() {
    let ty = SemanticType::Array {
        element: Box::new(SemanticType::Primitive(SemanticPrimitive::I8)),
        length: 2,
    };
    let value = CompileParameterValue::contextual_override(&ty, "[-128, 127]");
    assert!(matches!(value, Some(CompileParameterValue::Array(values)) if values.len() == 2));
    assert!(CompileParameterValue::contextual_override(&ty, "[-129, 127]").is_none());
    assert!(CompileParameterValue::contextual_override(&ty, "[1 + 2, 127]").is_none());
    assert!(CompileParameterValue::contextual_override(&ty, "[1, 2]; i8 other = 3").is_none());
}

#[test]
fn complement_of_symbolic_wide_integer_stays_related_and_concrete_shift_keeps_width() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U128).unwrap();
    let (path, term) = ty.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
    let input = Value::Integer(term);
    let apply = |op: PureOp, arguments: &[Value]| {
        let partition = op.transfer(&path, arguments).expect("known transfer");
        let [(_, result)]: [(PathCondition, Value); 1] = partition.values.try_into().unwrap_or_else(|_| panic!("unique result"));
        result
    };
    let mask = Value::Integer(Term::constant(u128::MAX));
    let complement = apply(PureOp::Bitwise(BinaryOperator::BitXor, ty.clone()), &[input.clone(), mask]);
    let again = apply(PureOp::BitwiseNot(ty.clone()), &[complement]);
    let equal = apply(PureOp::CompareIntegers(Relation::Eq), &[input, again]);
    assert_eq!(path.fact(equal.as_bool().unwrap()), ConditionFact::AlwaysTrue);
    let i8_type = IntegerType::from_primitive(SemanticPrimitive::I8).unwrap();
    let rhs = Value::Integer(Term::constant(7));
    let value = Value::Integer(Term::constant(-8));
    let shifted = apply(PureOp::Bitwise(BinaryOperator::ShiftRight, i8_type.clone()), &[value.clone(), rhs]);
    assert!(matches!(shifted, Value::Integer(term) if term == Term::constant(-1)));
    assert!(PureOp::Bitwise(BinaryOperator::ShiftRight, i8_type).transfer(&path,
        &[value, Value::Integer(Term::constant(8))]).is_none());
}

#[test]
fn authored_state_exports_a_typed_null_without_a_runtime_address() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        *?u8 pointer = null;
        core.require(false, {.stdout = ""; .stderr = ""; .code = 1;
            .files = [{.path = "selected.json"; .state = {.selected = pointer;};}];});
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(
        &(&source).into(), RootCoverage::MainFlowOnly, &mut Host,
    ) else { panic!("typed target"); };
    let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
        else { panic!("reachable failing requirement"); };
    let AuthoredFileContent::State(state) = &output.files[0].content else { panic!("typed state"); };
    assert_eq!(state["value"]["selected"]["type"]["kind"], "raw_pointer");
    assert_eq!(state["value"]["selected"]["type"]["target"]["kind"], "u8");
    assert!(state["value"]["selected"].get("value").unwrap().is_null());
}

#[test]
fn symbolic_extent_uses_exact_factory_index_without_enumerating_invocations() {
    struct FactoryGate;
    impl RegionInputs for FactoryGate {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_generator(&self, target: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool {
            target.template.function.name == "factory"
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) factory = fn(index) { index };
        u64(u64) select = fn(count) {
            u64[] generated = [factory; count];
            if (count > 1) { generated[1] } else { 3 }
        };
        unit(u64) report = fn(count) {
            u64[] generated = [factory; count];
            core.require(count == 0, {.stdout = ""; .stderr = ""; .code = 1;
                .files = [{.path = "selected.json"; .state = {.selected_count = core.array_len(&generated);};}];});
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let body = SemanticBodyId { module: (&source).into(), name: "select".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body).result else { panic!("typed callable"); };
    let root: Root = body.template_id().unwrap().clone().into();
    let mut execution = PreparedExecution::new(&prepared);
    let ty = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (path, extent) = ty.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
    let SemanticLookup::Found(run) = execution.partition_callable_with_inputs(&root, path,
        Arc::from([RegionInput::Ready(Value::Integer(extent))]), &mut FactoryGate) else { panic!("prepared execution"); };
    assert!(run.pending.is_empty(), "open points: {:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(run.calls.is_empty(), "no hosts allocate or enumerate the uint64 domain");
    assert!(run.returns.iter().any(|row| row.trace.steps().iter().any(|event| matches!(event, TraceStep::ExactGenerator { .. }))
        && matches!(row.outputs.as_slice(), [Value::Integer(value)] if value == &Term::constant(1))));
    assert!(run.returns.iter().any(|row|
        matches!(row.outputs.as_slice(), [Value::Integer(value)] if value == &Term::constant(3))));

    let body = SemanticBodyId { module: (&source).into(), name: "report".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body).result else { panic!("typed reporter"); };
    let root: Root = body.template_id().unwrap().clone().into();
    let (path, extent) = ty.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
    let main = execution.partition_callable_with_inputs(&root, path,
        Arc::from([RegionInput::Ready(Value::Integer(extent))]), &mut FactoryGate);
    let roots = CheckRoots { main, additional: vec![], missing_templates: vec![] };
    let Some(ClosedContracts::FirstViolation(witness)) = execution.finish_closed_contracts(&roots).unwrap()
        else { panic!("one selected structural call count"); };
    let AuthoredFileContent::State(state) = &witness.files[0].content else { panic!("typed witness"); };
    assert_eq!(state["value"]["selected_count"]["value"], 1);
}
