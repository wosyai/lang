//! A small public-interface harness; no whole-compiler unit-test codegen.
use std::sync::Arc;
use wosy_compiler::{
    BinaryOperator, derive_scalar_declarations_from_cst, parse_source, prepare_scalar_project, ScalarPreparationInputs,
    ScalarTargetLayout, SemanticBodyId, SemanticExecutionAddress as Root, SemanticInstanceId, SemanticInvocationTarget, SemanticLookup, SemanticFlowPoint, SemanticFact, SemanticNode, SemanticOperandRole, SemanticPrimitive, SemanticQuery, SemanticType,
};
use wosy_compiler::symbolic::{
    AuthoredFileContent, CheckRoots, ClosedContracts, CompileParameterInput, CompileParameterSelection, CompileParameterSite,
    CompileParameterValue, Condition, ConditionFact, ConcreteCompileLiteral, Difference, EvaluationIds, IntegerType, PathCondition, PureOp, Relation, Variable, PlaceObservations, PreparedExecution, PreparedSourceSite, RegionDemand, RegionInputOutcome,
    RegionInput, RegionInputs, RootCoverage, SelectedCompileParameter, StaticSourceMetadata, Term, TraceStep, Value,
};
use wosy_syntax::{ByteSpan, SourceIdentity, SourceSpan};

#[test]
fn leaf_facts_agree_with_partition_on_the_original_difference_domain() {
    let x = Term::variable(Variable(0));
    let y = Term::variable(Variable(1));
    let z = Term::variable(Variable(2));
    let default = PathCondition::default();
    let limit = |a: &Term, b: &Term, relation| Condition::Compare(Difference::new(a.clone(), b.clone()), relation);
    let one_sided = default.refine(&limit(&x, &y, Relation::Le), true).pop().unwrap();
    let strict = one_sided.refine(&limit(&y, &z, Relation::Lt), true).pop().unwrap();
    let exact = one_sided.refine(&limit(&y, &x, Relation::Le), true).pop().unwrap();
    for path in [default, one_sided, strict, exact] {
        for (a, b) in [(&x, &y), (&x, &z), (&z, &x), (&y, &y)] {
            for displacement in [-2, -1, 0, 1, 2] {
                for relation in [Relation::Eq, Relation::Ne, Relation::Lt, Relation::Le, Relation::Gt, Relation::Ge] {
                    let predicate = limit(&a.translate(displacement), b, relation);
                    let oracle = if path.refine(&predicate, false).is_empty() { ConditionFact::AlwaysTrue }
                        else if path.refine(&predicate, true).is_empty() { ConditionFact::AlwaysFalse }
                        else { ConditionFact::BothPossible };
                    assert_eq!(path.fact(&predicate), oracle, "{predicate:?}");
                }
            }
        }
    }
}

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
        *u8 checked = null;
        unsafe {
            region = core.global_region();
            core.require(false, {.stdout = ""; .stderr = ""; .code = 1;
                .files = [{.path = "selected.json";
                           .state = {.selected = pointer; .checked = checked; .region = region;};}];});
        };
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
    assert_eq!(state["value"]["checked"]["type"]["kind"], "checked_reference");
    assert!(state["value"]["checked"]["value"].is_null());
    assert!(state["value"]["selected"].get("value").unwrap().is_null());
    let region = &state["value"]["region"];
    assert_eq!(region["type"]["kind"], "storage_region");
    assert_eq!(region["value"]["kind"], "global");
    assert_eq!(region["value"].as_object().unwrap().len(), 1);
}

#[test]
fn authored_generic_state_uses_the_actual_substitution_or_its_parametric_type() {
    for (suffix, abstract_root) in [("fail<u8>(23);", false), ("", true)] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "generic-report.w".into(), "r1".into());
        let text = format!(r#"%%start
            generic T;
            unit(T) fail = fn(payload) {{
                core.require(false, {{.stdout = ""; .stderr = ""; .code = 1;
                    .files = [{{.path = "selected.json"; .state = {{.selected = payload;}};}}];}});
            }};
            {suffix}
        %%end"#);
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(
            &(&source).into(), RootCoverage::Package, &mut Host,
        ) else { panic!("typed target"); };
        let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
            else { panic!("real authored generic report {suffix}"); };
        let AuthoredFileContent::State(state) = &output.files[0].content else { panic!("typed authored state"); };
        let selected = &state["value"]["selected"];
        if abstract_root {
            assert_eq!(selected["type"]["kind"], "type_parameter");
            assert_eq!(selected["type"]["index"].as_u64(), Some(0));
            assert_eq!(selected["value"]["kind"], "symbolic_value");
            assert_eq!(selected["value"].as_object().unwrap().len(), 1);
        } else {
            assert_eq!(selected["type"]["kind"], "u8");
            assert_eq!(selected["value"].as_u64(), Some(23));
        }
    }
}

#[test]
fn runtime_array_access_observes_the_selected_std_requirement_before_any_element_read() {
    use wosy_compiler::StdlibPolicySource;
    use wosy_compiler::symbolic::ObservedCallSite;
    for (index, patched, require) in [(2, false, true), (4, true, true), (4, false, false)] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "extent-access.w".into(), "r1".into());
        let authored = format!(r#"%%start
            bool(u64) probe = fn(count) {{
                if (count == 3) {{
                    u8[count] observed;
                    observed[{index}] == observed[{index}]
                }} else {{ true }}
            }};
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let policy_source = SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into());
        let policy = include_str!("../../../stdlib/src/checked_access.w");
        let legacy = r#"%%start
            unit(*?u8) check_non_null_address = fn(address) { if (address == null) { core.system_panic(); }; };
            unit(u64, u64) check_index_in_extent = fn(index, count) { if (index >= count) { core.system_panic(); }; };
        %%end"#;
        let text = if require && patched { policy.replace("checked index outside its extent", "patched extent obligation") }
            else if require { policy.into() } else { legacy.into() };
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: policy_source.clone(), text, comment_categories: Vec::new(), used: Default::default(),
        }).expect("real selected policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
            else { panic!("prepared ordinary body"); };
        let work = roots.additional.iter().find(|root| root.template.function.name == "probe").unwrap();
        let [context] = work.contexts.as_slice() else { panic!("one root entry context"); };
        let SemanticLookup::Found(run) = &context.execution else { panic!("real entered context"); };
        let observed = run.calls.iter().find_map(|call| match call.site {
            ObservedCallSite::CheckedAccess { occurrence } => Some((call, occurrence)), _ => None,
        }).expect("ordinary observation of the selected policy call");
        let site = prepared.semantic_queries().read(SemanticQuery::CheckedAccessSite {
            root: observed.0.caller.clone(), occurrence: observed.1, type_arguments: Vec::new(),
        });
        assert!(matches!(site, SemanticLookup::Found(SemanticFact::CheckedAccessSite(
            wosy_compiler::SemanticCheckedAccessSite::RuntimeExtent { .. }))));
        if index == 2 {
            assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "pending={:?}, failures={:?}",
                run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>(),
                run.contract_failures.iter().map(|row| (&row.root, row.occurrence)).collect::<Vec<_>>());
            assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(value)]
                if row.path.fact(value) == ConditionFact::AlwaysTrue)));
        } else if require {
            let [failure] = run.contract_failures.as_slice() else { panic!("real authored policy failure"); };
            assert!(matches!(&failure.root, Root::Callable(template) if template.function.module.path == policy_source.path));
            let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
                else { panic!("failure from the selected source"); };
            assert_eq!(output.stderr, "patched extent obligation");
        } else {
            assert!(!run.pending.is_empty() && run.contract_failures.is_empty());
            assert!(engine.finish_closed_contracts(&roots).unwrap().is_none());
        }
    }
}

#[test]
fn checked_dereference_runs_the_selected_non_null_requirement_before_loading() {
    use wosy_compiler::StdlibPolicySource;
    use wosy_compiler::symbolic::ObservedCallSite;
    for (initial, missing) in [("&real", false), ("null", true)] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "pointer-access.w".into(), "r1".into());
        let authored = format!(r#"%%start
            bool() probe = fn {{
                u8 real = 7;
                real;
                *u8 pointer = {initial};
                *pointer == 7
            }};
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let policy_source = SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "patched".into());
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: policy_source.clone(),
            text: include_str!("../../../stdlib/src/checked_access.w")
                .replace("checked access through null", "patched null obligation"),
            comment_categories: Vec::new(), used: Default::default(),
        }).expect("effective checked accessor");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
            else { panic!("typed root"); };
        let work = roots.additional.iter().find(|root| root.template.function.name == "probe").unwrap();
        let [context] = work.contexts.as_slice() else { panic!("one entered root"); };
        let SemanticLookup::Found(run) = &context.execution else { panic!("real execution"); };
        assert!(run.calls.iter().any(|call| matches!(call.site, ObservedCallSite::CheckedAccess { .. })
            && call.activation.target.nominal().is_some_and(|instance| instance.template.function.name == "check_non_null_address")));
        if missing {
            assert!(run.returns.is_empty() && run.pending.is_empty());
            let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
                else { panic!("the actual null passed through the selected rule"); };
            assert_eq!(output.stderr, "patched null obligation");
        } else {
            assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "pending={:?}, failures={:?}",
                run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>(),
                run.contract_failures.iter().map(|row| (&row.root, row.occurrence)).collect::<Vec<_>>());
            assert!(matches!(&run.returns[..], [row] if matches!(&row.outputs[..], [Value::Bool(condition)]
                if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
        }
    }
}

#[test]
fn patched_foreign_access_policy_is_not_hidden_behind_a_readonly_cycle_receipt() {
    use wosy_compiler::StdlibPolicySource;
    struct MechanicalOnly;
    impl RegionInputs for MechanicalOnly {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_proven_nonreturn(&self, _: &[wosy_compiler::SemanticTemplateId]) -> bool { true }
    }
    for external in [false, true] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "access-cycle.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u8(bool) repeat = fn(looping) {
                if (looping) {
                    u8[] buffer = [7];
                    u8 observed = buffer[0];
                    if (observed == 7) { repeat(looping) } else { observed }
                } else { 0 }
            };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let stock = include_str!("../../../stdlib/src/checked_access.w");
        let text = if external {
            stock.replacen("%%start", r#"%%start
env = extern wasm "env" { unit() tick; };"#, 1)
                .replacen("= fn(index, count) {", "= fn(index, count) {
env.tick();", 1)
        } else { stock.into() };
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "fixture".into()),
            text, comment_categories: Vec::new(), used: Default::default(),
        }).expect("actual selected std policy");
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: "repeat".into(),
        }).result else { panic!("typed recursive caller"); };
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = engine.partition_symbolic_callable_with_inputs(body.template_id().unwrap(), &mut MechanicalOnly)
            else { panic!("real access and recursive edges"); };
        assert!(run.returns.iter().any(|row| matches!(&row.outputs[..], [Value::Integer(value)]
            if value == &Term::constant(0))));
        let compressed = run.terminal_paths.iter().any(|(_, trace)| trace.steps().iter().any(|step|
            matches!(step, TraceStep::ProvenNonReturn { .. })));
        assert_eq!(compressed, !external, "external={external}, pending={:?}",
            run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        assert_eq!(!run.pending.is_empty(), external);
    }
}

#[test]
fn fixed_aggregate_assignment_uses_its_declared_extent_and_the_selected_std_body() {
    use wosy_compiler::{SemanticCheckedAccessSite, StdlibPolicySource};
    use wosy_compiler::symbolic::ObservedCallSite;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "fixed-assignment-access.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Packet { u8 value; }
        bool(u64) replace = fn(index) {
            Packet[2] values = [{.value = 1;}, {.value = 2;}];
            Packet replacement = {.value = 7;};
            values[index] = replacement;
            core.array_len(&values) == 2
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
        identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
        text: include_str!("../../../stdlib/src/checked_access.w")
            .replace("checked index outside its extent", "patched fixed aggregate extent"),
        comment_categories: Vec::new(), used: Default::default(),
    }).expect("selected checked access source");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("prepared assignment root"); };
    let additional = roots.additional.iter().find(|root| root.template.function.name == "replace").unwrap();
    let [context] = additional.contexts.as_slice() else { panic!("one reached assignment root"); };
    let SemanticLookup::Found(run) = &context.execution else { panic!("selected assignment execution"); };
    let (call, occurrence) = run.calls.iter().find_map(|call| match call.site {
        ObservedCallSite::CheckedAccess { occurrence } => Some((call, occurrence)), _ => None,
    }).expect("real fixed destination guard invocation");
    assert!(matches!(prepared.semantic_queries().read(SemanticQuery::CheckedAccessSite {
        root: call.caller.clone(), occurrence, type_arguments: Vec::new(),
    }), SemanticLookup::Found(SemanticFact::CheckedAccessSite(SemanticCheckedAccessSite::FixedAuthoredExtent {
        length: 2, author: wosy_compiler::SemanticAuthoredIndexedPlace {
            origin: wosy_compiler::SemanticAuthoredIndexUse::BlockAssignment { .. }, ..
        }, ..
    }))));
    assert!(run.pending.is_empty() && !run.returns.is_empty());
    let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
        else { panic!("out-of-extent state reaches the actual patched rule"); };
    assert_eq!(output.stderr, "patched fixed aggregate extent");
}

fn assert_fixed_authored_index_policy(label: &str, body: &str) {
    use wosy_compiler::{SemanticAuthoredIndexUse as Origin, SemanticCheckedAccessSite, StdlibPolicySource};
    use wosy_compiler::symbolic::ObservedCallSite;
    for patched in [false, true] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), format!("fixed-{label}-access.w"), "r1".into());
        let authored = format!("%%start bool() probe = fn {{ u64 coordinate = 1; {body} }}; probe(); %%end");
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{label}: {:?}", error.diagnostics));
        let mut policy = include_str!("../../../stdlib/src/checked_access.w").to_owned();
        if patched {
            policy = policy.replace("core.require(index < count,", "core.require(index < count && index != 1,")
                .replace("checked index outside its extent", "selected fixed policy rejected one");
        }
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: policy, comment_categories: Vec::new(), used: Default::default(),
        }).expect("actual std policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.pending.is_empty(), "{label}/{patched}: {:?}", run.pending.iter().map(|row| {
            let operation = match row.point {
                wosy_compiler::SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal)) =>
                    Some(engine.operation(&row.root, ordinal)), _ => None,
            };
            (&row.root, row.point, operation)
        }).collect::<Vec<_>>());
        let [call] = run.calls.iter().filter(|call| matches!(call.site, ObservedCallSite::CheckedAccess { .. })).collect::<Vec<_>>()[..]
            else { panic!("one selected policy visit: {label}/{patched}"); };
        let ObservedCallSite::CheckedAccess { occurrence } = call.site else { unreachable!() };
        let SemanticLookup::Found(SemanticFact::CheckedAccessSite(SemanticCheckedAccessSite::FixedAuthoredExtent {
            length: 2, author, ..
        })) = prepared.semantic_queries().read(SemanticQuery::CheckedAccessSite {
            root: call.caller.clone(), occurrence, type_arguments: Vec::new(),
        }) else { panic!("selected fixed offset"); };
        assert!(matches!((label, author.origin),
            ("read", Origin::IndexedRead { .. }) | ("write", Origin::BlockAssignment { .. }) |
            ("address", Origin::CheckedAddress { .. }) | ("call", Origin::IndexedCall { .. })));
        if patched {
            let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
                else { panic!("actual patched guard rejected the index"); };
            assert_eq!(output.stderr, "selected fixed policy rejected one");
        } else {
            assert!(run.contract_failures.is_empty());
            let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
                target.template.function.name == "probe")).expect("actual call");
            assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
                && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
        }
    }
}

#[test]
fn an_indexed_call_freezes_the_callable_before_its_argument_mutates_the_slot() {
    use wosy_compiler::StdlibPolicySource;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "indexed-call-before-argument.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool() probe = fn {
            u8(u8)[2] handlers = [fn(input) { input }, fn(input) { core.add_wrapping<u8>(input, 10) }];
            u8() argument = fn {
                handlers[0] = handlers[1];
                7
            };
            u8 first = handlers[0](argument());
            u8 second = handlers[0](7);
            first == 7 && second == 17
        };
        probe();
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
        identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
        text: include_str!("../../../stdlib/src/checked_access.w").into(),
        comment_categories: Vec::new(), used: Default::default(),
    }).expect("actual std policy");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("selected main flow"); };
    let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
    assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "{:?}",
        run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [first, second] = run.calls.iter().filter(|call| call.selector == SemanticInvocationTarget::Indirect)
        .collect::<Vec<_>>()[..] else { panic!("two real indexed dispatches"); };
    assert_ne!(first.activation.target.root(), second.activation.target.root());
    for (call, expected) in [(first, 7), (second, 17)] {
        assert!(run.call_returns.iter().any(|row| &row.activation == call.activation.id()
            && matches!(&row.outputs[..], [Value::Integer(value)] if *value == Term::constant(expected))));
    }
}

#[test]
fn fixed_indexed_read_uses_the_selected_policy() {
    assert_fixed_authored_index_policy("read", "u8[2] values = [3, 7]; values[coordinate] == 7");
}

#[test]
fn fixed_scalar_assignment_uses_the_selected_policy() {
    assert_fixed_authored_index_policy("write", "u8[2] values = [3, 7]; values[coordinate] = 9; core.array_len(&values) == 2");
}

#[test]
fn returning_from_an_authored_guard_does_not_invent_an_indexed_address() {
    use wosy_compiler::StdlibPolicySource;
    use wosy_compiler::symbolic::ObservedCallSite;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "unproved-index-address.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) probe = fn(coordinate) { u8[2] values = [3, 7]; &values[coordinate] != null };
        probe(7);
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
        identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
        text: include_str!("../../../stdlib/src/checked_access.w")
            .replace("core.require(index < count,", "core.require(true,")
            .replace("if (index >= count) { core.system_panic(); };", "index; count;"),
        comment_categories: Vec::new(), used: Default::default(),
    }).expect("actual patched std policy");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("selected main flow"); };
    let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
    let guard = run.calls.iter().find(|call| matches!(call.site, ObservedCallSite::CheckedAccess { .. }))
        .expect("the independently selected guard did execute");
    assert!(run.call_returns.iter().any(|row| &row.activation == guard.activation.id()));
    let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
        target.template.function.name == "probe")).expect("actual call");
    assert!(!run.pending.is_empty() && run.contract_failures.is_empty());
    assert!(!run.call_returns.iter().any(|row| &row.activation == probe.activation.id()),
        "the guard happened to return; it did not establish a valid indexed address");
}

#[test]
fn fixed_indexed_address_uses_the_selected_policy() {
    assert_fixed_authored_index_policy("address", "u8[2] values = [3, 7]; &values[coordinate] != null");
}

#[test]
fn fixed_indexed_call_uses_the_selected_policy() {
    assert_fixed_authored_index_policy("call", "u8()[2] handlers = [fn() { 3 }, fn() { 7 }]; handlers[coordinate]() == 7");
}

#[test]
fn selected_access_uses_an_ordinary_delegated_gate_not_a_hypothetical_require() {
    use wosy_compiler::StdlibPolicySource;
    for ordinary in [true, false] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "checked-ordinary-gate.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool() probe = fn { u8[] values = [7, 9]; values[0] == 7 };
            probe();
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let stock = include_str!("../../../stdlib/src/checked_access.w");
        let policy = if ordinary {
            stock.replace("check_index_in_extent", "ordinary_extent")
                .replace("%%end", "unit(u64, u64) check_index_in_extent = fn(index, count) { ordinary_extent(index, count); };
%%end")
        } else {
            let initial = stock.find("core.require(index < count,").expect("ordinary selected gate");
            let tail = stock[initial..].find("if (index >= count)").expect("ordinary trap") + initial;
            format!("{}{}{}", &stock[..initial], r#"
                core.narrow(if (true) {
                    core.require(true, {.stdout = ""; .stderr = "hypothetical"; .code = 1; .files = [];});
                    true
                } else { false }, {.stdout = ""; .stderr = "outer"; .code = 1; .files = [];});
            "#, &stock[tail..])
        };
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: policy, comment_categories: Vec::new(), used: Default::default(),
        }).expect("actual std policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.contract_failures.is_empty());
        assert_eq!(run.pending.is_empty(), ordinary, "{ordinary}: {:?}",
            run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    }
}

#[test]
fn a_qualified_fixed_call_result_runs_its_contract_before_allocating_the_field() {
    use wosy_compiler::symbolic::ObservedCallSite;
    for fails in [false, true] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-call-order.w".into(), "r1".into());
        let authored = format!(r#"%%start
            struct Allocator {{ *?u8(u64, u64) alloc; unit() free_all; }}
            struct Packet {{ u8[] body; }}
            bool(bool) probe = fn(stop) {{
                Allocator heap = {{
                    .alloc = fn(size, alignment) {{ unsafe {{ core.alloc(size, alignment, core.global_region()) }} }};
                    .free_all = fn {{}};
                }};
                u8[2]() supply = fn {{
                    core.require(!stop, {{.stdout = ""; .stderr = "source failed before widening"; .code = 11; .files = [];}});
                    [7, 9]
                }};
                Packet packet = {{$heap .body = supply();}};
                packet.body[1] == 9
            }};
            probe({fails});
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.pending.is_empty(), "{fails}: {:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        assert_eq!(run.calls.iter().any(|call| matches!(call.site, ObservedCallSite::FieldAllocation { .. })), !fails);
        if fails {
            let Some(ClosedContracts::FirstViolation(report)) = engine.finish_closed_contracts(&roots).unwrap()
                else { panic!("author's real source failure"); };
            assert_eq!(report.stderr, "source failed before widening");
        } else {
            assert!(run.contract_failures.is_empty());
            let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
                target.template.function.name == "probe")).expect("actual call");
            assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
                && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
        }
    }
}

#[test]
fn a_qualified_existing_runtime_value_does_not_invent_a_second_acquisition() {
    use wosy_compiler::symbolic::ObservedCallSite;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-existing-array.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        struct Packet { u64[] body; }
        bool() probe = fn {
            Allocator heap = {
                .alloc = fn(size, alignment) {
                    size; alignment;
                    core.require(false, {.stdout = ""; .stderr = "unexpected second allocation"; .code = 11; .files = [];});
                    null
                };
                .free_all = fn {};
            };
            u64(u64) factory = fn(index) { index };
            u64[] existing = [factory; 3];
            Packet packet = {$heap .body = existing;};
            packet.body[2] == 2
        };
        probe();
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("selected main flow"); };
    let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
    assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "{:?}",
        run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.calls.iter().all(|call| !matches!(call.site, ObservedCallSite::FieldAllocation { .. })));
    let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
        target.template.function.name == "probe")).expect("actual call");
    assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
        && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_qualified_match_acquires_backing_only_for_its_selected_output() {
    use wosy_compiler::symbolic::ObservedCallSite;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-match-array.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        enum Choice { left(u8); right(u8); }
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        struct Packet { u8[] body; }
        bool() probe = fn {
            Choice picked = Choice::right(9);
            Allocator heap = {
                .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } };
                .free_all = fn {};
            };
            Packet packet = {$heap .body = match (picked) {
                left(payload) {
                    core.require(false, {.stdout = ""; .stderr = "unselected output"; .code = 11; .files = [];});
                    [payload, 1]
                }
                right(payload) { [7, payload] }
            };};
            packet.body[0] == 7 && packet.body[1] == 9
        };
        probe();
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("selected main flow"); };
    let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
    assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "{:?}",
        run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [(call, producer)] = run.calls.iter().filter_map(|call| match call.site {
        ObservedCallSite::FieldAllocation { value, .. } => Some((call, value)), _ => None,
    }).collect::<Vec<_>>()[..] else { panic!("one selected acquisition"); };
    let SemanticLookup::Found(SemanticFact::QualifiedArrayContext { authored_initializer }) =
        prepared.semantic_queries().read(SemanticQuery::QualifiedArrayContext { root: call.caller.clone(), producer })
        else { panic!("case lane bound to its field initializer"); };
    assert_ne!(authored_initializer, producer);
    let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
        target.template.function.name == "probe")).expect("actual call");
    assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
        && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn runtime_edge_evidence_executes_the_selected_fixed_guard_and_keeps_unknown_effects_open() {
    use wosy_compiler::{SemanticFlowGuard, StdlibPolicySource};
    for (variant, expected) in [("stock", [false, true]), ("trap", [true, true]), ("foreign", [false, false]), ("missing", [false, false])] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "runtime-selected-fixed-guard.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
            bool() probe = fn {
                u8[2] values = [3, 7];
                u8 picked = values[1];
                if (picked == 7) { true } else { false }
            };
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let stock = include_str!("../../../stdlib/src/checked_access.w");
        let text = match variant {
            "trap" => stock.replace("if (index >= count)", "if (index >= count || index == 1)"),
            "foreign" => stock.replacen("%%start", r#"%%start
                env = extern wasm "env" { unit(*?u8) observe; };
            "#, 1).replacen("fn(index, count) {", r#"fn(index, count) {
                unsafe {
                    *?u8 observed = core.alloc(1, 1, core.global_region());
                    if (observed != null) { env.observe(observed); };
                };
            "#, 1),
            _ => stock.to_owned(),
        };
        let prepared = if variant == "missing" { prepared } else { prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text, comment_categories: Vec::new(), used: Default::default(),
        }).expect("exact selected std policy") };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: "probe".into(),
        }).result else { panic!("typed caller"); };
        let root = Root::Callable(body.template_id().unwrap().clone());
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("exact flow"); };
        let edge = |value| flow.edges.iter().find(|edge|
            matches!(edge.guard, SemanticFlowGuard::Boolean { value: actual, .. } if actual == value)).copied().unwrap();
        assert_eq!(engine.prove_runtime_edges_dead_at(&root, None, &[edge(true), edge(false)]), expected,
            "{variant}: Build evidence must not borrow a Check contract or ignore an unclassified selected helper");
    }
}

#[test]
fn runtime_corridor_crosses_a_returning_implicit_access_once() {
    use wosy_compiler::{SemanticCheckedAccessSite, StdlibPolicySource};
    use wosy_compiler::symbolic::RuntimeCorridorEvidence as Evidence;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "access-corridor.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), "%%start u8() probe = fn { u8[2] values = [3, 7]; values[1] }; %%end".into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for (variant, expected) in [("stock", Evidence::Observed), ("stop", Evidence::Impossible), ("missing", Evidence::Unknown)] {
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let stock = include_str!("../../../stdlib/src/checked_access.w");
        let prepared = if variant == "missing" { prepared } else {
            prepared.with_effective_checked_access_policy(&StdlibPolicySource {
                identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), variant.into()),
                text: if variant == "stop" { stock.replace("if (index >= count)", "if (index >= count || index == 1)") }
                      else { stock.into() },
                comment_categories: Vec::new(), used: Default::default(),
            }).expect("prepared helper")
        };
        let id = SemanticBodyId { module: (&source).into(), name: "probe".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("probe body"); };
        let root = Root::Callable(body.template_id().unwrap().clone());
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("probe flow"); };
        let entries: Vec<_> = flow.edges.iter().filter(|edge| {
            let SemanticFlowPoint::Leave(SemanticNode::Place(occurrence)) = edge.to else { return false; };
            matches!(prepared.semantic_queries().read(SemanticQuery::CheckedAccessSite {
                root: root.clone(), occurrence, type_arguments: Vec::new(),
            }), SemanticLookup::Found(SemanticFact::CheckedAccessSite(SemanticCheckedAccessSite::FixedAuthoredExtent { .. })))
        }).copied().collect();
        let [enter] = entries.as_slice() else { panic!("one incoming edge of the checked read"); };
        let exits: Vec<_> = flow.edges.iter().filter(|edge| edge.from == enter.to).copied().collect();
        let [leave] = exits.as_slice() else { panic!("one continuation of the checked read"); };
        assert_eq!(engine.observe_runtime_corridor(&root, None, enter.from, &[*enter, *leave]), expected, "{variant}");
    }
}

#[test]
fn runtime_evidence_keeps_the_actual_caller_cone_of_an_open_child() {
    use wosy_compiler::{SemanticFlowGuard, StdlibPolicySource};
    for implicit in [false, true] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "open-child-caller-cone.w".into(), "r1".into());
        let text = r#"%%start
            bool() opens = fn { u8[2] values = [3, 7]; values[1] == 7 };
            bool() probe = fn {
                if (true) {
                    if (opens()) { true } else { false }
                } else { false }
            };
        %%end"#;
        let text = if implicit {
            text.replace("        bool() opens = fn { u8[2] values = [3, 7]; values[1] == 7 };", "")
                .replace("if (opens())", "u8[2] values = [3, 7]; if (values[1] == 7)")
        } else { text.to_owned() };
        let parsed = parse_source(source.clone(), text, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let prepared = if implicit {
            let stock = include_str!("../../../stdlib/src/checked_access.w");
            let patch = stock.replacen("%%start", r#"%%start
                env = extern wasm "env" { unit(*?u8) observe; };
            "#, 1).replacen("fn(index, count) {", r#"fn(index, count) {
                unsafe {
                    *?u8 observed = core.alloc(1, 1, core.global_region());
                    if (observed != null) { env.observe(observed); };
                };
            "#, 1);
            prepared.with_effective_checked_access_policy(&StdlibPolicySource {
                identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
                text: patch, comment_categories: Vec::new(), used: Default::default(),
            }).expect("selected explicit policy")
        } else { prepared };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: "probe".into(),
        }).result else { panic!("typed caller"); };
        let root = Root::Callable(body.template_id().unwrap().clone());
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("exact flow"); };
        let mut branches: Vec<_> = flow.edges.iter().filter_map(|edge| match edge.guard {
            SemanticFlowGuard::Boolean { condition, value: false } => Some((condition, *edge)),
            _ => None,
        }).collect();
        branches.sort_by_key(|(condition, _)| *condition);
        assert_eq!(branches.len(), 2);
        assert_eq!(engine.prove_runtime_edges_dead_at(&root, None, &[branches[0].1, branches[1].1]), [true, false],
            "the earlier untaken arm is impossible, but the later caller arm depends on the open child");
    }
}

#[test]
fn an_open_allocator_limits_uncertainty_to_the_real_caller_continuation() {
    use wosy_compiler::{SemanticFlowGuard, symbolic::{ObservedCallSite, RuntimeCorridorEvidence}};
    let source = SourceIdentity::new("project".into(), "fixture".into(), "open-allocator.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        env = extern wasm "env" { *?u8() address; u8(*?u8) examine; };
        struct Boxed { u8 value; }
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        bool() probe = fn {
            Allocator heap = {
                .alloc = fn(bytes, alignment) {
                    bytes; alignment;
                    *?u8 pointer = env.address();
                    if (pointer == null) { core.system_panic(); } else { env.examine(pointer); };
                    null
                };
                .free_all = fn {};
            };
            if (true) {
                $heap Boxed item =? {.value = 42;};
                if (&item == null) { true } else { false }
            } else { false }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "probe".into(),
    }).result else { panic!("typed allocation caller"); };
    let root = Root::Callable(body.template_id().unwrap().clone());
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("caller partition"); };
    let mut allocators = run.calls.iter().enumerate().filter(|(_, call)| matches!(call.site, ObservedCallSite::Allocation { .. }));
    let (index, call) = allocators.next().expect("real allocation callback");
    assert!(allocators.next().is_none());
    let summary = run.completed_call(index, call.activation.id()).expect("observed allocation outcome");
    assert!(summary.open && summary.returning == 0, "{summary:?}");
    assert!(!run.pending.is_empty() && run.returns.is_empty());

    let mut runtime = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(flow) = runtime.flow(&root) else { panic!("caller flow"); };
    let mut alternatives: Vec<_> = flow.edges.iter().filter_map(|edge| match edge.guard {
        SemanticFlowGuard::Boolean { condition, value: false } => Some((condition, *edge)),
        _ => None,
    }).collect();
    alternatives.sort_by_key(|(condition, _)| *condition);
    let [(_, before), (_, after)] = alternatives.as_slice() else { panic!("two caller branches"); };
    assert_eq!(runtime.observe_runtime_corridor(&root, None, after.from, &[*after]), RuntimeCorridorEvidence::Unknown);
    assert_eq!(runtime.observe_runtime_corridor(&root, None, before.from, &[*before]), RuntimeCorridorEvidence::Impossible);
    assert_eq!(runtime.prove_runtime_edges_dead_at(&root, None, &[*before, *after]), [true, false]);
}

#[test]
fn a_nested_checked_write_and_address_share_the_same_observed_parent_lane() {
    use wosy_compiler::StdlibPolicySource;
    for variant in ["dense", "written", "observed"] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "nested-live-index-address.w".into(), "r1".into());
        let text = r#"%%start
            bool() probe = fn {
                u8[2][2] grid = [[1, 2], [3, 4]];
                grid[0][1] = 19;
                *u8 address = &grid[0][1];
                address != null && *address == 19 && grid[1][1] == 4
            };
            probe();
        %%end"#;
        let text = match variant {
            "written" => text.replace("u8[2][2] grid = [[1, 2], [3, 4]];",
                "u8[2][2] grid; grid[0] = [1, 2]; grid[1] = [3, 4];"),
            "observed" => text.replace("u8[2][2] grid = [[1, 2], [3, 4]];",
                "u8[2][2] grid; u8[2] sampled = grid[0]; u8 prior = sampled[0];")
                .replace("grid[1][1] == 4", "grid[0][0] == prior"),
            _ => text.to_owned(),
        };
        let parsed = parse_source(source.clone(), text, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: include_str!("../../../stdlib/src/checked_access.w").into(),
            comment_categories: Vec::new(), used: Default::default(),
        }).expect("actual std policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "{variant}: {:?}",
            run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
            target.template.function.name == "probe")).expect("actual call");
        assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
            && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
    }
}

#[test]
fn an_authored_report_observes_the_actual_qualified_field_and_its_last_write() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-field-witness.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        struct Packet { u8[] body; }
        unit() probe = fn {
            Allocator heap = {
                .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } };
                .free_all = fn {};
            };
            Packet packet = {$heap .body = [7, 9];};
            packet.body[1] = 19;
            core.require(false, {.stdout = ""; .stderr = "qualified field bytes"; .code = 11;
                .files = [{.path = "field.json"; .state = {.selected = packet.body;};}];});
        };
        probe();
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("selected main flow"); };
    let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let Some(ClosedContracts::FirstViolation(report)) = engine.finish_closed_contracts(&roots).unwrap()
        else { panic!("actual qualified-field witness"); };
    assert_eq!(report.stderr, "qualified field bytes");
    let [file] = report.files.as_slice() else { panic!("one authored file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed field snapshot"); };
    let lanes = state["value"]["selected"]["value"].as_array().expect("complete typed payload")
        .iter().map(|lane| lane["value"].as_u64().unwrap()).collect::<Vec<_>>();
    assert_eq!(lanes, [7, 19]);
}

#[test]
fn a_qualified_copy_keeps_its_evaluated_index_but_reads_after_allocation() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-frozen-copy-index.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        struct Packet { u8[] body; }
        bool() probe = fn {
            u8[2][2] grid = [[7, 9], [2, 3]];
            u64 chosen = 0;
            Allocator heap = {
                .alloc = fn(size, alignment) {
                    chosen = 1;
                    grid[0][0] = 19;
                    unsafe { core.alloc(size, alignment, core.global_region()) }
                };
                .free_all = fn {};
            };
            Packet packet = {$heap .body = grid[chosen];};
            packet.body[0] == 19 && packet.body[1] == 9 && chosen == 1
        };
        probe();
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("selected main flow"); };
    let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
    assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "{:?}",
        run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
        target.template.function.name == "probe")).expect("actual call");
    assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
        && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_qualified_widening_copies_an_exact_projected_fixed_field_after_mutation() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-member-copy.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Shelf { u8[2] fixed; }
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        struct Packet { u8[] body; }
        bool() probe = fn {
            Shelf rack = {.fixed = [7, 9];};
            Allocator heap = {
                .alloc = fn(size, alignment) {
                    rack = {.fixed = [19, 9];};
                    unsafe { core.alloc(size, alignment, core.global_region()) }
                };
                .free_all = fn {};
            };
            Packet packet = {$heap .body = rack.fixed;};
            packet.body[0] == 19 && packet.body[1] == 9
        };
        probe();
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("selected main flow"); };
    let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
    assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "{:?}",
        run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
        target.template.function.name == "probe")).expect("actual call");
    assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
        && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_qualified_widening_copies_the_live_named_source_after_the_allocator_returns() {
    use wosy_compiler::symbolic::ObservedCallSite;
    for changed in [false, true] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-copy-after-alloc.w".into(), "r1".into());
        let mutation = if changed { "carried[0] = 19;" } else { "" };
        let authored = format!(r#"%%start
            struct Allocator {{ *?u8(u64, u64) alloc; unit() free_all; }}
            struct Packet {{ u8[] body; }}
            bool() probe = fn {{
                u8[2] carried = [7, 9];
                Allocator heap = {{
                    .alloc = fn(size, alignment) {{
                        {mutation}
                        unsafe {{ core.alloc(size, alignment, core.global_region()) }}
                    }};
                    .free_all = fn {{}};
                }};
                Packet packet = {{$heap .body = carried;}};
                packet.body[0] == 7 && packet.body[1] == 9
            }};
            probe();
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.contract_failures.is_empty());
        assert!(run.calls.iter().any(|call| matches!(call.site, ObservedCallSite::FieldAllocation { .. })));
        let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
            target.template.function.name == "probe")).expect("actual call");
        let returned = run.call_returns.iter().find(|row| &row.activation == probe.activation.id());
        assert!(run.pending.is_empty(), "{changed}: {:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        assert!(matches!(returned, Some(row) if matches!(&row.outputs[..],
            [Value::Bool(result)] if row.path.fact(result) ==
                if changed { ConditionFact::AlwaysFalse } else { ConditionFact::AlwaysTrue })));
    }
}

#[test]
fn a_qualified_generator_observes_replaced_owned_allocator_callbacks_after_count() {
    use wosy_compiler::symbolic::ObservedCallSite;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-slot-after-count.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        struct Packet { u64[] body; }
        bool() probe = fn {
            u8 selected = 0;
            *?u8(u64, u64) updated = fn(size, alignment) {
                selected = 19;
                unsafe { core.alloc(size, alignment, core.global_region()) }
            };
            Allocator heap = {
                .alloc = fn(size, alignment) { size; alignment; selected = 7; null };
                .free_all = fn {};
            };
            u64() count = fn { heap.alloc = updated; 3 };
            u64(u64) factory = fn(index) { index };
            Packet packet = {$heap .body = [factory; count()];};
            packet.body[2] == 2 && selected == 19
        };
        probe();
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("selected main flow"); };
    let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
    assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "{:?}",
        run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [callback] = run.calls.iter().filter(|call| matches!(call.site, ObservedCallSite::FieldAllocation { .. }))
        .collect::<Vec<_>>()[..] else { panic!("actual one field callback"); };
    assert!(run.call_returns.iter().any(|row| &row.activation == callback.activation.id()
        && matches!(&row.outputs[..], [Value::Place(_)])));
    let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
        target.template.function.name == "probe")).expect("actual call");
    assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
        && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn qualified_literal_fields_evaluate_elements_only_after_actual_backing_acquisition() {
    use wosy_compiler::symbolic::ObservedCallSite;
    for always_null in [false, true] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-literal-field.w".into(), "r1".into());
        let allocation = if always_null { "size; alignment; null" } else {
            "unsafe { core.alloc(size, alignment, core.global_region()) }"
        };
        let read = if always_null {
            r#"core.require(false, {.stdout = ""; .stderr = "literal element ran after null"; .code = 11; .files = [];}); marker"#
        } else { "marker" };
        let authored = format!(r#"%%start
            struct Allocator {{ *?u8(u64, u64) alloc; unit() free_all; }}
            struct Packet {{ u8[] body; }}
            bool() probe = fn {{
                u8 marker = 0;
                Allocator heap = {{
                    .alloc = fn(size, alignment) {{ marker = 7; {allocation} }};
                    .free_all = fn {{}};
                }};
                u8() element = fn {{ {read} }};
                Packet packet = {{$heap .body = [element()];}};
                packet.body[0] == 7
            }};
            probe();
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.pending.is_empty() && run.contract_failures.is_empty(), "{always_null}: {:?}",
            run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        let [callback] = run.calls.iter().filter(|call| matches!(call.site, ObservedCallSite::FieldAllocation { .. }))
            .collect::<Vec<_>>()[..] else { panic!("real typed field acquisition"); };
        let completion = run.call_completions.iter().find(|row| &row.activation == callback.activation.id())
            .expect("complete allocator activation");
        assert!(completion.returning >= 1 && !completion.open);
        let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
            target.template.function.name == "probe")).expect("actual call");
        let returned = run.call_returns.iter().find(|row| &row.activation == probe.activation.id());
        if always_null {
            assert!(returned.is_none());
            assert!(run.terminal_paths.iter().any(|(_, trace)| trace.steps().iter().any(|step|
                matches!(step, TraceStep::Branch { edge, .. }
                    if matches!(edge.from, wosy_compiler::SemanticFlowPoint::MaterializeQualifiedArray { .. })
                        && edge.to == wosy_compiler::SemanticFlowPoint::Terminal))));
            assert_eq!(run.calls.len(), 2, "no initializer invocation after allocation failed");
        } else {
            assert!(matches!(returned, Some(row) if matches!(&row.outputs[..],
                [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
        }
    }
}

#[test]
fn qualified_generated_record_fields_use_callback_backing_before_the_factory() {
    use wosy_compiler::StdlibPolicySource;
    use wosy_compiler::symbolic::ObservedCallSite;
    for rejected in [false, true] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-generated-field.w".into(), "r1".into());
        let allocator = if rejected { "*Allocator selected = null;" } else {
            r#"Allocator heap = {
                .alloc = fn(size, alignment) {
                    allocator_calls = core.add_wrapping<u8>(allocator_calls, 1);
                    unsafe { core.alloc(size, alignment, core.global_region()) }
                };
                .free_all = fn {};
            };
            *Allocator selected = &heap;"#
        };
        let authored = format!(r#"%%start
            struct Allocator {{ *?u8(u64, u64) alloc; unit() free_all; }}
            struct Packet {{ u64[] body; }}
            bool() probe = fn {{
                u8 allocator_calls = 0;
                u8 factory_calls = 0;
                {allocator}
                u64(u64) factory = fn(index) {{
                    factory_calls = core.add_wrapping<u8>(factory_calls, 1);
                    index
                }};
                Packet packet = {{$selected .body = [factory; 3];}};
                packet.body[2] == 2 && allocator_calls == 1 && factory_calls == 3
            }};
            probe();
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: include_str!("../../../stdlib/src/checked_access.w")
                .replace("checked access through null", "selected field allocator rejected null"),
            comment_categories: Vec::new(), used: Default::default(),
        }).expect("actual std policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.pending.is_empty(), "{rejected}: {:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        let allocations = run.calls.iter().filter_map(|call| match call.site {
            ObservedCallSite::FieldAllocation { value, .. } => Some((value, call)),
            _ => None,
        }).collect::<Vec<_>>();
        if rejected {
            assert!(allocations.is_empty());
            let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
                else { panic!("selected std rejects null before invoking a callback"); };
            assert_eq!(output.stderr, "selected field allocator rejected null");
        } else {
            assert!(run.contract_failures.is_empty());
            let [(value, callback)] = allocations.as_slice() else { panic!("one real field allocation callback"); };
            assert!(run.call_returns.iter().any(|row| &row.activation == callback.activation.id()
                && matches!(&row.outputs[..], [Value::Place(_)])));
            assert!(run.terminal_paths.iter().any(|(_, trace)| trace.steps().iter().any(|step|
                matches!(step, TraceStep::Branch { edge, .. } if edge.from ==
                    (wosy_compiler::SemanticFlowPoint::MaterializeQualifiedArray { value: *value })
                    && edge.to == wosy_compiler::SemanticFlowPoint::Terminal))
                && !trace.steps().iter().any(|step| matches!(step, TraceStep::LexicalCall { occurrence, .. } if occurrence == value))));
            let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
                target.template.function.name == "probe")).expect("actual call");
            assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
                && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
        }
    }
}

#[test]
fn a_contextual_field_does_not_evaluate_the_selected_literal_after_allocation_fails() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-field-order.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        struct Packet { u8[] body; }
        u8() late = fn {
            core.require(false, {.stdout = ""; .stderr = "initializer cannot be assumed to execute"; .code = 11; .files = [];});
            7
        };
        bool() probe = fn {
            Allocator heap = {.alloc = fn(size, alignment) { size; alignment; null }; .free_all = fn {};};
            Packet packet = {$heap .body = if (true) { [late()] } else { [7] };};
            packet.body[0] == 7
        };
        probe();
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("selected main flow"); };
    let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
    assert!(run.contract_failures.is_empty());
    assert!(!run.calls.iter().any(|call| call.activation.target.nominal().is_some_and(|target|
        target.template.function.name == "late")));
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.terminal_paths.iter().any(|(_, trace)| trace.steps().iter().any(|step|
        matches!(step, TraceStep::Branch { edge, .. }
            if matches!(edge.from, wosy_compiler::SemanticFlowPoint::MaterializeQualifiedArray { .. })
                && edge.to == wosy_compiler::SemanticFlowPoint::Terminal))));
}

#[test]
fn qualified_array_fields_use_their_exact_allocator_operand_and_nominal_field() {
    use wosy_compiler::SemanticFlowPoint;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "qualified-field-inputs.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        struct Packet { u8[] low; u8[] high; u8[] ordinary; }
        bool(Allocator, *Allocator) probe = fn(first, second) {
            Packet packet = { $first .low = [7, 9]; $second .high = [2, 3]; .ordinary = [1, 5]; };
            packet.low[0] == 7 && packet.high[0] == 2 && packet.ordinary[0] == 1
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "probe".into(),
    }).result else { panic!("typed probe"); };
    let root = Root::Callable(body.template_id().unwrap().clone());
    let mut queries = prepared.semantic_queries();
    let SemanticLookup::Found(SemanticFact::Flow(flow)) = queries.read(SemanticQuery::Flow(root.clone()))
        else { panic!("exact flow"); };
    let points = flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).filter_map(|point| match point {
        SemanticFlowPoint::Enter(SemanticNode::Expression(value)) => Some(value),
        _ => None,
    }).collect::<std::collections::BTreeSet<_>>();
    let mut seen = Vec::new();
    for value in points {
        let outcome = queries.read(SemanticQuery::QualifiedArrayField {
            root: root.clone(), value, type_arguments: Vec::new(),
        });
        let SemanticLookup::Found(SemanticFact::QualifiedArrayField(row)) = outcome else {
            assert!(matches!(outcome, SemanticLookup::Absent), "unexpected field lookup: {outcome:?}");
            continue;
        };
        let wosy_compiler::SemanticProjection::Field { owner, name, .. } = row.projection
            else { panic!("nominal field"); };
        assert_eq!(owner.name, "Packet");
        assert_eq!(row.element, SemanticType::Primitive(SemanticPrimitive::U8));
        seen.push((row.literal, name, row.allocator,
            matches!(row.allocator_type, SemanticType::CheckedReference { .. })));
    }
    assert_eq!(seen.len(), 2);
    assert_eq!(seen[0].0, seen[1].0);
    assert_ne!(seen[0].2, seen[1].2);
    assert_eq!((&*seen[0].1, seen[0].3), ("low", false));
    assert_eq!((&*seen[1].1, seen[1].3), ("high", true));
}

#[test]
fn nested_index_paths_retain_their_exact_author_even_when_place_shapes_match() {
    use wosy_compiler::{SemanticAuthoredIndexUse as Origin, SemanticFlowPoint};
    let source = SourceIdentity::new("project".into(), "fixture".into(), "authored-index-paths.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8() probe = fn {
            u8[2][2] values = [[1, 2], [3, 4]];
            values[0][1] = 6;
            *u8 ptr = &values[1][0];
            if (ptr != null) { values[0][1] } else { 0 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "probe".into(),
    }).result else { panic!("typed probe"); };
    let root = Root::Callable(body.template_id().unwrap().clone());
    let mut queries = prepared.semantic_queries();
    let SemanticLookup::Found(SemanticFact::Flow(flow)) = queries.read(SemanticQuery::Flow(root.clone()))
        else { panic!("exact flow"); };
    let points = flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).filter_map(|point| match point {
        SemanticFlowPoint::Leave(SemanticNode::Place(ordinal)) => Some(ordinal),
        _ => None,
    }).collect::<std::collections::BTreeSet<_>>();
    let mut roles = std::collections::BTreeMap::<_, (usize, Vec<usize>)>::new();
    for ordinal in points {
        let SemanticLookup::Found(SemanticFact::AuthoredIndexedPlace(row)) =
            queries.read(SemanticQuery::AuthoredIndexedPlace { root: root.clone(), ordinal }) else { continue; };
        let group = match row.origin {
            Origin::BlockAssignment { .. } => "assignment",
            Origin::CheckedAddress { .. } => "address",
            Origin::IndexedRead { .. } => "read",
            _ => panic!("unrelated origin: {:?}", row.origin),
        };
        let entry = roles.entry(group).or_insert_with(|| (row.outer_place, Vec::new()));
        assert_eq!(row.outer_place, entry.0);
        entry.1.push(ordinal);
    }
    assert_eq!(roles.len(), 3);
    assert!(roles.values().all(|(outer, path)| path.len() == 2 && path.contains(outer)));
    assert_eq!(roles.values().map(|(outer, _)| *outer).collect::<std::collections::BTreeSet<_>>().len(), 3);
}

#[test]
fn borrowed_allocators_are_guarded_at_the_actual_acquisition_not_before_overflow() {
    use wosy_compiler::{SemanticCheckedAccessSite, SemanticFlowPoint, StdlibPolicySource};
    use wosy_compiler::symbolic::ObservedCallSite;
    for (generated, qualifier, extent, invalid, guard) in [
        (false, "&heap", 3, false, true),
        (false, "null", 3, true, true),
        (true, "&heap", 3, false, true),
        (true, "null", 3, true, true),
        (true, "null", u64::MAX, false, false),
    ] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-null-guard.w".into(), "r1".into());
        let allocation = if generated {
            format!("u64 count = {extent}; u64(u64) factory = fn(index) {{ index }}; $selected u64[] item =? [factory; count];")
        } else { "$selected Boxed item =? {.value = 7;};".into() };
        let authored = format!(r#"%%start
            struct Allocator {{ *?u8(u64, u64) alloc; unit() free_all; }}
            struct Boxed {{ u8 value; }}
            bool() probe = fn {{
                Allocator heap = {{.alloc = fn(size, align) {{ size; align; null }}; .free_all = fn {{}};}};
                heap;
                *Allocator selected = {qualifier};
                {allocation}
                &item == null
            }};
            probe();
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: include_str!("../../../stdlib/src/checked_access.w")
                .replace("checked access through null", "selected borrowed allocator null obligation"),
            comment_categories: Vec::new(), used: Default::default(),
        }).expect("actual std policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.pending.is_empty(), "generated={generated}, qualifier={qualifier}, extent={extent}: {:?}",
            run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        let call_sites = run.calls.iter().filter_map(|call| match call.site {
            ObservedCallSite::CheckedAccess { occurrence } => {
                match prepared.semantic_queries().read(SemanticQuery::CheckedAccessSite {
                    root: call.caller.clone(), occurrence, type_arguments: Vec::new(),
                }) {
                    SemanticLookup::Found(SemanticFact::CheckedAccessSite(SemanticCheckedAccessSite::AllocatorNonNull {
                        acquisition, ..
                    })) => Some(acquisition),
                    _ => None,
                }
            }
            _ => None,
        }).collect::<Vec<_>>();
        if guard {
            assert!(matches!(call_sites.as_slice(),
                [SemanticFlowPoint::MaterializeGenerator { .. }] if generated)
                || matches!(call_sites.as_slice(), [SemanticFlowPoint::MaterializeBinding { .. }] if !generated));
        } else {
            assert!(call_sites.is_empty());
        }
        assert_eq!(run.calls.iter().any(|call| matches!(call.site, ObservedCallSite::Allocation { .. })), guard && !invalid);
        if invalid {
            let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
                else { panic!("selected checked allocator obligation"); };
            assert_eq!(output.stderr, "selected borrowed allocator null obligation");
        } else {
            assert!(run.contract_failures.is_empty());
            let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
                target.template.function.name == "probe")).expect("actual call");
            assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
                && matches!(&row.outputs[..], [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
        }
    }
}

#[test]
fn borrowed_match_invokes_the_selected_null_guard_before_dispatch() {
    use wosy_compiler::{SemanticCheckedAccessSite, StdlibPolicySource};
    use wosy_compiler::symbolic::ObservedCallSite;
    for (setup, scrutinee, payload, guard, invalid) in [
        ("", "item", "payload", false, false),
        ("", "&item", "*payload", true, false),
        ("*Mark ptr = null; item;", "ptr", "*payload", true, true),
    ] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "match-null-guard.w".into(), "r1".into());
        let authored = format!(r#"%%start
            enum Mark {{ low(u8); high(u8); }}
            u8() probe = fn {{
                Mark item = Mark::high(7);
                {setup}
                match ({scrutinee}) {{
                    low(payload) {{ {payload} }}
                    high(payload) {{ {payload} }}
                }}
            }};
            probe();
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: include_str!("../../../stdlib/src/checked_access.w")
                .replace("checked access through null", "selected match null obligation"),
            comment_categories: Vec::new(), used: Default::default(),
        }).expect("actual std policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        let count = run.calls.iter().filter(|call| {
            let ObservedCallSite::CheckedAccess { occurrence } = call.site else { return false; };
            matches!(prepared.semantic_queries().read(SemanticQuery::CheckedAccessSite {
                root: call.caller.clone(), occurrence, type_arguments: Vec::new(),
            }), SemanticLookup::Found(SemanticFact::CheckedAccessSite(SemanticCheckedAccessSite::MatchNonNull { .. })))
        }).count();
        assert_eq!(count, usize::from(guard));
        if invalid {
            let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
                else { panic!("selected null obligation"); };
            assert_eq!(output.stderr, "selected match null obligation");
        } else {
            assert!(run.contract_failures.is_empty());
            let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
                target.template.function.name == "probe")).expect("actual call");
            assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
                && matches!(&row.outputs[..], [Value::Integer(value)] if *value == Term::constant(7))));
        }
    }
}

#[test]
fn runtime_corridor_preserves_borrowed_match_dispatch_after_reading_its_tag() {
    use wosy_compiler::{SemanticFlowGuard, StdlibPolicySource, symbolic::RuntimeCorridorEvidence};
    for (setup, scrutinee, payload, invalid) in [
        ("", "item", "payload", false),
        ("", "&item", "*payload", false),
        ("*Mark ptr = null; item;", "ptr", "*payload", true),
    ] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "runtime-match.w".into(), "r1".into());
        let input = format!(r#"%%start
            enum Mark {{ low(u8); high(u8); }}
            Mark item = Mark::high(7);
            {setup}
            match ({scrutinee}) {{
                low(payload) {{ {payload} }}
                high(payload) {{ {payload} }}
            }};
        %%end"#);
        let parsed = parse_source(source.clone(), input.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "r1".into()),
            text: include_str!("../../../stdlib/src/checked_access.w").into(), comment_categories: Vec::new(), used: Default::default(),
        }).expect("real std guard");
        let root = Root::ModuleInitialization((&source).into());
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("module flow"); };
        let arms: Vec<_> = flow.edges.iter().filter_map(|edge| match edge.guard {
            SemanticFlowGuard::Match { index, .. } => Some((index, *edge)), _ => None,
        }).collect();
        assert_eq!(arms.len(), 2);
        for (index, arm) in arms {
            let incoming: Vec<_> = flow.edges.iter().filter(|edge| edge.to == arm.from).copied().collect();
            let [enter] = incoming.as_slice() else { panic!("one incoming scrutinee edge"); };
            let expected = if !invalid && index == 1 { RuntimeCorridorEvidence::Observed }
                else { RuntimeCorridorEvidence::Impossible };
            assert_eq!(engine.observe_runtime_corridor(&root, None, arm.from, &[arm]), expected, "arm {index}, {scrutinee}");
            assert_eq!(engine.observe_runtime_corridor(&root, None, enter.from, &[*enter, arm]), expected,
                "incoming and arm {index}, {scrutinee}");
        }
    }
}

#[test]
fn array_length_uses_the_evaluated_checked_reference_before_loading_extent() {
    use wosy_compiler::{SemanticCheckedAccessSite, StdlibPolicySource};
    use wosy_compiler::symbolic::ObservedCallSite;
    for (body, guard, rejected) in [
        ("core.array_len(&values)", false, false),
        ("*(u8[3]) ref_value = &values; core.array_len(ref_value)", true, false),
        ("*(u8[3]) ref_value = null; values; core.array_len(ref_value)", true, true),
    ] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "array-length-access.w".into(), "r1".into());
        let authored = format!("%%start u64() probe = fn {{ u8[3] values = [1, 2, 3]; {body} }}; probe(); %%end");
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: include_str!("../../../stdlib/src/checked_access.w").into(),
            comment_categories: Vec::new(), used: Default::default(),
        }).expect("typed std policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        let checked = run.calls.iter().filter_map(|call| {
            let ObservedCallSite::CheckedAccess { occurrence } = call.site else { return None; };
            Some((call, occurrence))
        }).collect::<Vec<_>>();
        assert_eq!(checked.len(), usize::from(guard));
        if let Some((call, occurrence)) = checked.first() {
            assert!(matches!(prepared.semantic_queries().read(SemanticQuery::CheckedAccessSite {
                root: call.caller.clone(), occurrence: *occurrence, type_arguments: Vec::new(),
            }), SemanticLookup::Found(SemanticFact::CheckedAccessSite(SemanticCheckedAccessSite::ArrayLengthNonNull { .. }))));
        }
        if rejected {
            assert!(matches!(engine.finish_closed_contracts(&roots).unwrap(),
                Some(ClosedContracts::FirstViolation(_))));
        } else {
            assert!(run.contract_failures.is_empty());
            let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
                target.template.function.name == "probe")).expect("actual call");
            assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
                && matches!(&row.outputs[..], [Value::Integer(value)] if *value == Term::constant(3))));
        }
    }
}

#[test]
fn a_fixed_value_field_guard_precedes_the_next_real_index_call() {
    use wosy_compiler::{SemanticCheckedAccessSite, StdlibPolicySource};
    use wosy_compiler::symbolic::ObservedCallSite;
    for (first, outside) in [(0, false), (5, true)] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "field-index-access.w".into(), "r1".into());
        let authored = format!(r#"%%start
            struct copy Matrix {{ u8[2][2] cells; }}
            Matrix() make = fn {{ {{.cells = [[2, 3], [5, 7]];}} }};
            u64() next_index = fn {{ 1 }};
            u8() probe = fn {{ make().cells[{first}][next_index()] }};
            probe();
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: include_str!("../../../stdlib/src/checked_access.w")
                .replace("checked index outside its extent", "selected field extent obligation"),
            comment_categories: Vec::new(), used: Default::default(),
        }).expect("typed std policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("selected main flow"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("actual main body"); };
        assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        let mut queries = prepared.semantic_queries();
        let observed = run.calls.iter().filter_map(|call| {
            let ObservedCallSite::CheckedAccess { occurrence } = call.site else { return None; };
            match queries.read(SemanticQuery::CheckedAccessSite {
                root: call.caller.clone(), occurrence, type_arguments: Vec::new(),
            }) {
                SemanticLookup::Found(SemanticFact::CheckedAccessSite(SemanticCheckedAccessSite::FixedValueFieldExtent {
                    position, length: 2, ..
                })) => Some(position),
                other => panic!("actual author index guard: {other:?}"),
            }
        }).collect::<Vec<_>>();
        assert_eq!(observed, if outside { vec![0] } else { vec![0, 1] });
        assert_eq!(run.calls.iter().any(|call| call.activation.target.nominal().is_some_and(|target|
            target.template.function.name == "next_index")), !outside);
        if outside {
            let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
                else { panic!("the selected first index failed"); };
            assert_eq!(output.stderr, "selected field extent obligation");
        } else {
            assert!(run.contract_failures.is_empty());
            let probe = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
                target.template.function.name == "probe")).unwrap();
            assert!(run.call_returns.iter().any(|row| &row.activation == probe.activation.id()
                && matches!(&row.outputs[..], [Value::Integer(value)] if value == &Term::constant(3))));
        }
    }
}

#[test]
fn build_freezes_a_value_field_index_once_across_its_real_guard() {
    use wosy_compiler::{SemanticCheckedAccessSite, StdlibPolicySource};
    use wosy_compiler::symbolic::RuntimeIndexRelation;
    for (first, outside) in [(0, false), (5, true)] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "initialized-indices.w".into(), "r1".into());
        let text = format!(r#"%%start
            struct copy Matrix {{ u8[2][2] cells; }}
            Matrix() make = fn {{ {{.cells = [[2, 3], [5, 7]];}} }};
            u64() next_index = fn {{ 1 }};
            make().cells[{first}][next_index()];
        %%end"#);
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        ).unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "r1".into()),
            text: include_str!("../../../stdlib/src/checked_access.w").into(),
            comment_categories: Vec::new(), used: Default::default(),
        }).expect("real std guard");
        // This root initializes both function-valued bindings before the read;
        // there is no synthetic module or previously populated store.
        let root = Root::ModuleInitialization((&source).into());
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("module flow"); };
        let mut queries = prepared.semantic_queries();
        let mut indices = [None; 2];
        for edge in &flow.edges {
            let SemanticFlowPoint::Leave(node @ SemanticNode::Expression(occurrence)) = edge.to else { continue; };
            if let SemanticLookup::Found(SemanticFact::CheckedAccessSite(SemanticCheckedAccessSite::FixedValueFieldExtent {
                position, index, ..
            })) = queries.read(SemanticQuery::CheckedAccessSite { root: root.clone(), occurrence, type_arguments: Vec::new() }) {
                assert_eq!(index, node);
                indices[position] = Some((edge.to, node));
            }
        }
        let capture = indices[0].expect("first field index");
        let at = indices[1].expect("second field index").0;
        let exact = engine.runtime_exact_index(&root, None, at, capture);
        let compared = engine.compare_runtime_index_with_literal(&root, None, at, capture, &first.into());
        assert_eq!((exact, compared), if outside { (None, RuntimeIndexRelation::Unknown) }
            else { (Some(first.into()), RuntimeIndexRelation::Same) });
    }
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
        bool(u64) scaled = fn(input) {
            if (input < 1000) {
                u64 at = core.mul_wrapping<u64>(input, 2);
                u64 count = core.add_wrapping<u64>(at, 1);
                u64[] generated = [factory; count];
                core.array_len(&generated) == count && generated[at] == at
            } else { true }
        };
        unit(u64) report_array = fn(count) {
            u64[] sequence = [factory; count];
            if (count > 3) {
                sequence[3] = 19;
                core.require(false, {.stdout = ""; .stderr = ""; .code = 1;
                    .files = [{.path = "array.json"; .state = {.selected = sequence;};}];});
            };
        };
        unit(u64) report_empty = fn(count) {
            u64[] sequence = [factory; count];
            core.require(false, {.stdout = ""; .stderr = ""; .code = 1;
                .files = [{.path = "empty.json"; .state = {.selected = sequence;};}];});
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
    let SemanticLookup::Found(large) = execution.partition_callable_with_inputs(&root, PathCondition::default(),
        Arc::from([RegionInput::Ready(Value::Integer(Term::constant(1_000_000_000_000_000_u64)))]), &mut FactoryGate)
    else { panic!("exact extent still symbolic storage"); };
    assert!(large.pending.is_empty() && large.calls.is_empty());
    assert!(matches!(large.returns[0].outputs.as_slice(), [Value::Integer(value)] if value == &Term::constant(1)));

    let scaled_id = SemanticBodyId { module: (&source).into(), name: "scaled".into() };
    let SemanticLookup::Found(scaled) = prepared.semantic_ordinary_body(&scaled_id).result else { panic!("typed scaled generator"); };
    let (path, arg) = ty.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
    let SemanticLookup::Found(scaled) = execution.partition_callable_with_inputs(&scaled.template_id().unwrap().clone().into(), path,
        Arc::from([RegionInput::Ready(Value::Integer(arg))]), &mut FactoryGate)
    else { panic!("ready affine generator"); };
    assert!(scaled.pending.is_empty() && scaled.calls.is_empty() && scaled.contract_failures.is_empty());
    assert!(!scaled.returns.is_empty() && scaled.returns.iter().all(|row|
        matches!(row.outputs.as_slice(), [Value::Bool(prop)] if row.path.fact(prop) == ConditionFact::AlwaysTrue)));

    let body = SemanticBodyId { module: (&source).into(), name: "report".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body).result else { panic!("typed reporter"); };
    let root: Root = body.template_id().unwrap().clone().into();
    let (path, extent) = ty.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
    let main = execution.partition_callable_with_inputs(&root, path,
        Arc::from([RegionInput::Ready(Value::Integer(extent))]), &mut FactoryGate);
    let roots = CheckRoots { main, target_main: None, additional: vec![], additional_bindings: vec![], missing_templates: vec![] };
    let Some(ClosedContracts::FirstViolation(witness)) = execution.finish_closed_contracts(&roots).unwrap()
        else { panic!("one selected structural call count"); };
    let AuthoredFileContent::State(state) = &witness.files[0].content else { panic!("typed witness"); };
    assert_eq!(state["value"]["selected_count"]["value"], 1);

    let body = SemanticBodyId { module: (&source).into(), name: "report_array".into() };
    let SemanticLookup::Found(array_reporter) = prepared.semantic_ordinary_body(&body).result
        else { panic!("typed generated-array reporter"); };
    let huge = 1_000_000_000_000_000_u64;
    let main = execution.partition_callable_with_inputs(&array_reporter.template_id().unwrap().clone().into(),
        PathCondition::default(), Arc::from([RegionInput::Ready(Value::Integer(Term::constant(huge)))]), &mut FactoryGate);
    let roots = CheckRoots { main, target_main: None, additional: vec![], additional_bindings: vec![], missing_templates: vec![] };
    let Some(ClosedContracts::FirstViolation(witness)) = execution.finish_closed_contracts(&roots).unwrap()
        else { panic!("the author explicitly selected the generated array"); };
    let AuthoredFileContent::State(state) = &witness.files[0].content else { panic!("typed array value"); };
    let selected = &state["value"]["selected"]["value"];
    assert_eq!(selected["kind"], "generated_array");
    assert_eq!(selected["length"], huge);
    assert_eq!(selected["elements"]["kind"], "index");
    assert_eq!(selected["overrides"][0]["index"], 3);
    assert_eq!(selected["overrides"][0]["value"]["value"], 19);
    assert!(selected.to_string().len() < 1024, "preserve the exact shape without allocating all elements");

    let body = SemanticBodyId { module: (&source).into(), name: "report_empty".into() };
    let SemanticLookup::Found(empty) = prepared.semantic_ordinary_body(&body).result
        else { panic!("typed empty reporter"); };
    let main = execution.partition_callable_with_inputs(&empty.template_id().unwrap().clone().into(),
        PathCondition::default(), Arc::from([RegionInput::Ready(Value::Integer(Term::constant(0)))]), &mut FactoryGate);
    let roots = CheckRoots { main, target_main: None, additional: vec![], additional_bindings: vec![], missing_templates: vec![] };
    let Some(ClosedContracts::FirstViolation(witness)) = execution.finish_closed_contracts(&roots).unwrap()
        else { panic!("actual empty selected array"); };
    let AuthoredFileContent::State(state) = &witness.files[0].content else { panic!("typed empty array"); };
    assert!(state["value"]["selected"]["value"].as_array().is_some_and(Vec::is_empty),
        "an empty output cannot disclose the unexecuted generator");


}

#[test]
fn prepared_parameter_is_snapshot_bound_and_does_not_observe_unused_default() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        i32 limit = core.comp_param("limit", 7);
        i32 mandatory = core.comp_param("mandatory");
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepare = || prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let first = prepare();
    let second = prepare();
    let root = Root::ModuleInitialization((&source).into());
    let mut execution = PreparedExecution::new(&first);
    let SemanticLookup::Found(flow) = execution.flow(&root) else { panic!("typed startup"); };
    let mut candidates = flow.edges.iter().filter_map(|edge| match edge.from {
        SemanticFlowPoint::SelectInvocation { occurrence } => Some(occurrence), _ => None,
    }).filter_map(|occurrence| {
        Some((occurrence, execution.prepared_compile_parameter(&root, occurrence, &[])?))
    }).collect::<Vec<_>>();
    let position = candidates.iter().position(|(_, site)| site.name == "limit").unwrap();
    let (occurrence, prepared) = candidates.swap_remove(position);
    let SemanticLookup::Found(operands) = execution.operands(&root, SemanticNode::Expression(occurrence))
        else { panic!("prepared argument roles"); };
    let Some(SemanticNode::Expression(default)) = operands.iter()
        .find(|row| row.role == SemanticOperandRole::CallArgument(1)).map(|row| row.child)
        else { panic!("typed default occurrence"); };
    let configured = CompileParameterValue::contextual_input(&prepared.expected, CompileParameterInput::Integer(9)).unwrap();
    assert_eq!(prepared.resolve(&mut execution, CompileParameterSelection::Configured(configured.clone())),
        SelectedCompileParameter::Constant(configured.clone()));
    let mut wrong = PreparedExecution::new(&second);
    assert_eq!(prepared.resolve(&mut wrong, CompileParameterSelection::Configured(configured)),
        SelectedCompileParameter::MismatchedSnapshot);
    let (_, mandatory) = candidates.iter().find(|(_, site)| site.name == "mandatory").unwrap();
    let missing = mandatory.resolve(&mut execution, CompileParameterSelection::Absent);
    assert_eq!(missing, SelectedCompileParameter::Missing);
    assert!(mandatory.diagnostic(&missing).unwrap().message.contains("mandatory"));
    assert!(!execution.finish().receipts().any(|row| row.query == SemanticQuery::Operation {
        root: root.clone(), ordinal: default,
    }));
}

#[test]
fn comptime_singleton_tuple_preserves_the_actual_path_correlation() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), "%%start\nu8 seed = 0;\n%%end".into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut execution = PreparedExecution::new(&prepared);
    let x = Term::variable(Variable(0));
    let y = Term::variable(Variable(1));
    let path = PathCondition::default().constrain_integer(&x, 1, 10).unwrap();
    let relation = Condition::Compare(Difference::new(x.clone(), y.translate(1)), Relation::Eq);
    let path = path.refine(&relation, true).pop().unwrap();
    let ty = SemanticType::Primitive(SemanticPrimitive::U8);
    let lanes = || [(ty.clone(), Value::Integer(x.clone())), (ty.clone(), Value::Integer(y.clone()))];
    assert!(execution.concrete_compile_tuple(&path, lanes()).is_none());
    for value in [4, 8] {
        let row = path.constrain_integer(&x, value, value).unwrap();
        let actual = execution.concrete_compile_tuple(&row, lanes()).unwrap();
        assert_eq!(actual.len(), 2);
        for (lane, expected) in actual.iter().zip([value, value - 1]) {
            assert!(matches!(&lane.value, ConcreteCompileLiteral::Scalar(wosy_compiler::SemanticConstant::Integer(n))
                if n == &expected.into()));
        }
    }
}

#[test]
fn a_checked_pointer_write_updates_the_original_cell_across_actual_calls() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(*!u8) update = fn(ptr) {
            u8 prior = *ptr;
            *ptr = core.add_wrapping<u8>(prior, 1);
            prior
        };
        u8 cell = 7;
        u8 first = update(&!cell);
        u8 second = update(&!cell);
        core.require(first == 7 && second == 8 && cell == 9,
            {.stdout = ""; .stderr = "original cell lost"; .code = 1; .files = [];});
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("typed target"); };
    let SemanticLookup::Found(main) = &roots.main else { panic!("typed initialization"); };
    let observed = main.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>();
    assert!(observed.is_empty(), "pending {observed:?}");
    assert_eq!(engine.finish_closed_contracts(&roots).unwrap(), Some(ClosedContracts::NoViolation));
}

#[test]
fn nested_assignment_expressions_return_saved_values_not_the_replacements() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8 cell = 1;
        u8 old = (cell = (cell = 2));
        core.require(old == 2 && cell == 1,
            {.stdout = ""; .stderr = "nested previous lane lost"; .code = 1; .files = [];});
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("typed target"); };
    let SemanticLookup::Found(main) = &roots.main else { panic!("typed initialization"); };
    let observed = main.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>();
    assert!(observed.is_empty(), "pending {observed:?}");
    assert_eq!(engine.finish_closed_contracts(&roots).unwrap(), Some(ClosedContracts::NoViolation));
}

#[test]
fn an_opaque_raw_pointer_proves_null_tests_but_does_not_create_an_address() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(*?u8) is_null = fn(ptr) { if (ptr == null) { true } else { false } };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let body = SemanticBodyId { module: (&source).into(), name: "is_null".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body).result else { panic!("typed raw-pointer domain"); };
    let template = body.template_id().unwrap().clone();
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(&template) else { panic!("typed symbolic call"); };
    assert!(run.pending.is_empty());
    let Some(root) = &run.root_call else { panic!("one invocation observation"); };
    let [Value::OpaqueRawPointer(_) ] = root.activation.arguments.as_slice() else { panic!("no fabricated address"); };
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().any(|row| row.path.fact(row.outputs[0].as_bool().unwrap()) == ConditionFact::AlwaysTrue));
    assert!(run.returns.iter().any(|row| row.path.fact(row.outputs[0].as_bool().unwrap()) == ConditionFact::AlwaysFalse));
}

#[test]
fn a_certified_repeat_keeps_nonreturn_separate_from_possible_return() {
    struct NoReturningSummary;
    impl RegionInputs for NoReturningSummary {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_proven_nonreturn(&self, _: &[wosy_compiler::SemanticTemplateId]) -> bool { true }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(bool) sometimes = fn(looping) {
            if (looping) { sometimes(looping) } else { 7 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "sometimes".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let template = body.template_id().expect("template");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(result) = engine.partition_symbolic_callable_with_inputs(template, &mut NoReturningSummary)
        else { panic!("typed input domain"); };
    assert!(result.pending.is_empty() && result.deferred_cycles.is_empty());
    assert!(matches!(&result.returns[..], [row]
        if matches!(&row.outputs[..], [Value::Integer(value)] if *value == Term::constant(7))));
    let [(_, trace)] = result.terminal_paths.as_slice() else { panic!("one nonreturn path"); };
    assert!(trace.steps().iter().any(|step| matches!(step, TraceStep::ProvenNonReturn { .. })));
}

#[test]
fn same_width_signed_bitcasts_roundtrip_the_entire_i128_domain() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i128) same_bits = fn(value) {
            u128 opaque = core.bitcast<u128>(value);
            core.bitcast<i128>(opaque) == value
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "same_bits".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let template = body.template_id().expect("template");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(result) = engine.partition_symbolic_callable(template) else { panic!("typed input domain"); };
    assert!(result.pending.is_empty() && result.terminal_paths.is_empty());
    assert_eq!(result.returns.len(), 2, "one exact path band for each sign");
    assert!(result.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(prop)] if row.path.fact(prop) == ConditionFact::AlwaysTrue)));
}

#[test]
fn exact_division_identities_require_the_original_numeric_guards() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::I64).unwrap();
    let (all, term) = ty.constrain_input(&PathCondition::default(), Variable(99)).unwrap();
    let input = Value::Integer(term.clone());
    let negative_one = Value::Integer(Term::constant(-1));
    let div = PureOp::DivTrunc(ty.clone());
    let rem = PureOp::Remainder(ty);
    assert!(div.transfer(&all, &[input.clone(), input.clone()]).is_none());
    assert!(div.transfer(&all, &[input.clone(), negative_one.clone()]).is_none());

    let positive = all.constrain_integer(&term, 1, i64::MAX).unwrap();
    let same = div.transfer(&positive, &[input.clone(), input.clone()]).unwrap();
    assert!(matches!(&same.values[..], [(_, Value::Integer(quotient))] if *quotient == Term::constant(1)));
    let remainder = rem.transfer(&positive, &[input.clone(), negative_one.clone()]).unwrap();
    assert!(matches!(&remainder.values[..], [(_, Value::Integer(zero))] if *zero == Term::constant(0)));
    let quotient = div.transfer(&positive, &[input.clone(), negative_one]).unwrap();
    let [(_, negated)] = quotient.values.as_slice() else { panic!("one exact negated difference"); };
    let total = PureOp::AddWrapping(IntegerType::from_primitive(SemanticPrimitive::I64).unwrap())
        .transfer(&positive, &[input, negated.clone()]).unwrap();
    assert!(matches!(&total.values[..], [(_, Value::Integer(zero))] if *zero == Term::constant(0)));

    let band = all.constrain_integer(&term, -39, -30).unwrap();
    let args = [Value::Integer(term.clone()), Value::Integer(Term::constant(10))];
    let quotient = div.transfer(&band, &args).unwrap();
    assert!(matches!(&quotient.values[..], [(_, Value::Integer(q))] if *q == Term::constant(-3)));
    let remainder = rem.transfer(&band, &args).unwrap();
    assert!(matches!(&remainder.values[..], [(_, Value::Integer(r))] if *r == term.translate(30)));
}

#[test]
fn a_known_bit_prefix_preserves_unknown_low_bits_without_enumeration() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U128).unwrap();
    let (all, term) = ty.constrain_input(&PathCondition::default(), Variable(42)).unwrap();
    let base = 1_u128 << 100;
    let path = all.constrain_integer(&term, base, base + 255).unwrap();
    let input = Value::Integer(term.clone());
    let n = |x: u128| Value::Integer(Term::constant(x));
    let op = |operation, fixed| PureOp::Bitwise(operation, ty.clone())
        .transfer(&path, &[input.clone(), n(fixed)]);
    for operation in [BinaryOperator::BitAnd, BinaryOperator::BitXor] {
        let mask = if operation == BinaryOperator::BitAnd { 255 } else { base };
        let output = op(operation, mask).unwrap();
        let [(_, result)] = output.values.as_slice() else { panic!("one exact band"); };
        let compared = PureOp::CompareIntegers(Relation::Eq)
            .transfer(&path, &[result.clone(), Value::Integer(term.translate(-num_bigint::BigInt::from(base)))])
            .unwrap();
        assert!(matches!(&compared.values[..], [(_, Value::Bool(prop))]
            if path.fact(prop) == ConditionFact::AlwaysTrue));
    }
    let shifted = op(BinaryOperator::ShiftRight, 8).unwrap();
    assert!(matches!(&shifted.values[..], [(_, Value::Integer(result))] if *result == Term::constant(base >> 8)));
    let masked = op(BinaryOperator::BitAnd, 1).expect("contiguous low bit has an exact periodic value");
    let [(masked_path, bit)] = masked.values.as_slice() else { panic!("one periodic value"); };
    let bounded = PureOp::CompareIntegers(Relation::Le)
        .transfer(masked_path, &[bit.clone(), n(1)]).expect("exact mask range");
    assert!(matches!(bounded.values.as_slice(), [(_, Value::Bool(test))]
        if masked_path.fact(test) == ConditionFact::AlwaysTrue));
    for offset in [0_u128, 1, 254, 255] {
        let exact = masked_path.constrain_integer(&term, base + offset, base + offset).unwrap();
        let parity = PureOp::CompareIntegers(Relation::Eq)
            .transfer(&exact, &[bit.clone(), n(1)]).expect("point parity remains observable");
        let [(_, Value::Bool(is_odd))] = parity.values.as_slice() else { panic!("one parity predicate"); };
        assert_eq!(exact.fact(is_odd), if offset % 2 == 0 {
            ConditionFact::AlwaysFalse
        } else {
            ConditionFact::AlwaysTrue
        });
    }
}

#[test]
fn a_mechanical_shift_partitions_legal_counts_without_inventing_the_invalid_result() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::I8).unwrap();
    let (path, count) = ty.constrain_input(&PathCondition::default(), Variable(47)).unwrap();
    let result = PureOp::Bitwise(BinaryOperator::ShiftRight, ty).transfer(&path, &[
        Value::Integer(Term::constant(-4)), Value::Integer(count.clone()),
    ]).unwrap();
    assert_eq!(result.values.len(), 8);
    assert_eq!(result.arithmetic_violation.len(), 2);
    assert!(path.uncovered_by(result.values.iter().map(|(row, _)| row)
        .chain(&result.arithmetic_violation)).is_empty());
    for (index, (row, outcome)) in result.values.iter().enumerate() {
        assert!(matches!(outcome, Value::Integer(term) if *term == Term::constant(-4_i8 >> index)));
        let exact = Condition::Compare(Difference::new(count.clone(), Term::constant(index)), Relation::Eq);
        assert_eq!(row.fact(&exact), ConditionFact::AlwaysTrue);
        assert!(result.arithmetic_violation.iter().all(|outside| outside.intersection(row).is_none()));
    }
}

#[test]
fn wrapping_translation_does_not_create_a_different_low_bit_origin() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::I64).unwrap();
    let (path, input) = ty.constrain_input(&PathCondition::default(), Variable(44)).unwrap();
    let exact = |value| Value::Integer(Term::constant(value));
    let source = Value::Integer(input);
    let mask = |row: &PathCondition, value: Value| {
        let result = PureOp::Bitwise(BinaryOperator::BitAnd, ty.clone())
            .transfer(row, &[value, exact(1)]).unwrap();
        let [(_, outcome)] = result.values.as_slice() else { panic!("one rank view"); };
        outcome.clone()
    };
    let before = mask(&path, source.clone());
    let translated = PureOp::AddWrapping(ty.clone()).transfer(&path, &[source, exact(2)]).unwrap();
    assert!(!translated.values.is_empty());
    for (row, value) in translated.values {
        let after = mask(&row, value);
        let equal = PureOp::CompareIntegers(Relation::Eq).transfer(&row, &[before.clone(), after]).unwrap();
        assert!(matches!(equal.values.as_slice(), [(_, Value::Bool(test))]
            if row.fact(test) == ConditionFact::AlwaysTrue));
    }
}

#[test]
fn wrapped_views_share_only_a_displacement_proved_on_the_current_path() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U128).unwrap();
    let (path, left) = ty.constrain_input(&PathCondition::default(), Variable(45)).unwrap();
    let (path, right) = ty.constrain_input(&path, Variable(46)).unwrap();
    let mask = |value: wosy_compiler::symbolic::Term| {
        let result = PureOp::Bitwise(BinaryOperator::BitAnd, ty.clone())
            .transfer(&path, &[Value::Integer(value), Value::Integer(Term::constant(255))]).unwrap();
        let [(_, outcome)] = result.values.as_slice() else { panic!("one modular observation"); };
        outcome.clone()
    };
    let inputs = [mask(left.clone()), mask(right.clone())];
    for (offset, expected) in [(256, ConditionFact::AlwaysTrue), (255, ConditionFact::AlwaysFalse)] {
        let relation = Condition::Compare(Difference::new(left.clone(), right.translate(offset)), Relation::Eq);
        let [row] = path.refine(&relation, true).try_into().expect("one observed displacement");
        let compared = PureOp::CompareIntegers(Relation::Eq).transfer(&row, &inputs).unwrap();
        assert!(matches!(compared.values.as_slice(), [(_, Value::Bool(test))] if row.fact(test) == expected));
    }
}

#[test]
fn an_interior_machine_bit_run_keeps_its_original_signed_coordinate() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::I128).unwrap();
    let (path, input) = ty.constrain_input(&PathCondition::default(), Variable(43)).unwrap();
    let number = |value| Value::Integer(Term::constant(value));
    let partition = PureOp::Bitwise(BinaryOperator::BitAnd, ty).transfer(
        &path, &[Value::Integer(input.clone()), number(112_i128)],
    ).expect("compact middle-bit observation");
    let [(row, masked)] = partition.values.as_slice() else { panic!("one compact view"); };
    let check = |row: &PathCondition, relation, value| {
        let tested = PureOp::CompareIntegers(relation).transfer(row, &[masked.clone(), number(value)]).unwrap();
        let [(_, Value::Bool(test))] = tested.values.as_slice() else { panic!("one predicate"); };
        row.fact(test)
    };
    assert_eq!(check(row, Relation::Le, 112), ConditionFact::AlwaysTrue);
    assert_eq!(check(row, Relation::Ge, 0), ConditionFact::AlwaysTrue);
    for value in [i128::MIN, -129, -1, 0, 64, i128::MAX] {
        let concrete = row.constrain_integer(&input, value, value).unwrap();
        assert_eq!(check(&concrete, Relation::Eq, value & 112), ConditionFact::AlwaysTrue, "{value}");
    }
}

#[test]
fn truncation_normalizes_a_distant_wide_band_before_splitting() {
    let wide = IntegerType::from_primitive(SemanticPrimitive::U128).unwrap();
    let narrow = IntegerType::from_primitive(SemanticPrimitive::U8).unwrap();
    let (all, term) = wide.constrain_input(&PathCondition::default(), Variable(1)).unwrap();
    let base = 1_u128 << 100;
    let band = all.constrain_integer(&term, base + 255, base + 256).unwrap();
    let output = PureOp::IntTrunc(narrow).transfer(&band, &[Value::Integer(term.clone())]).unwrap();
    assert!(output.arithmetic_violation.is_empty());
    assert_eq!(output.values.len(), 2);
    for (branch, value) in &output.values {
        let first = branch.integers().bounds(&term).low.unwrap();
        let expected = if first == (base + 255).into() { 255 } else {
            assert_eq!(first, (base + 256).into());
            0
        };
        assert!(matches!(value, Value::Integer(term) if *term == Term::constant(expected)));
    }
}

#[test]
fn float_bitcasts_keep_exact_finite_bits_including_both_zeros() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f64) exact_bits = fn(value) {
            i64 bits = core.bitcast<i64>(value);
            f64 restored = core.bitcast<f64>(bits);
            core.bitcast<i64>(restored) == bits
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "exact_bits".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let template = body.template_id().expect("template");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(result) = engine.partition_symbolic_callable(template) else { panic!("typed input domain"); };
    assert!(result.pending.is_empty() && result.terminal_paths.is_empty());
    assert_eq!(result.returns.len(), 2, "preserve separate negative and positive IEEE bit bands");
    assert!(result.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(prop)] if row.path.fact(prop) == ConditionFact::AlwaysTrue)));
}

#[test]
fn unicode_bitcasts_preserve_actual_scalar_values_on_each_side_of_the_surrogate_gap() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(char) exact_scalar = fn(value) {
            u32 codepoint = core.bitcast<u32>(value);
            core.bitcast<char>(codepoint) == value
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "exact_scalar".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let template = body.template_id().expect("template");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(result) = engine.partition_symbolic_callable(template) else { panic!("typed input domain"); };
    assert!(result.pending.is_empty() && result.terminal_paths.is_empty());
    assert_eq!(result.returns.len(), 2);
    assert!(result.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(prop)] if row.path.fact(prop) == ConditionFact::AlwaysTrue)));
}

#[test]
fn raw_scalar_overlays_follow_the_selected_target_byte_order() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u32() overlay = fn {
            unsafe {
                *?u8 raw = core.alloc(16, 4, core.global_region());
                if (raw == null) { 0 } else {
                    *?u32 word = core.pointer_cast<*?u32>(raw);
                    core.store<u32>(word, 0x11223344);
                    core.store<u8>(core.offset<u8>(raw, 1), 0xaa);
                    u32 answer = core.load<u32>(word);
                    core.free(raw, core.global_region());
                    answer
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for (byte_order, expected) in [
        (wosy_compiler::ScalarByteOrder::Little, 0x1122aa44_u32),
        (wosy_compiler::ScalarByteOrder::Big, 0x11aa3344_u32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs {
                target_layout: ScalarTargetLayout { byte_order, ..ScalarTargetLayout::NATIVE64 },
            },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "overlay".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
        let template = body.template_id().expect("template");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(result) = engine.partition_symbolic_callable(template) else { panic!("typed root"); };
        assert!(result.pending.is_empty() && result.terminal_paths.is_empty());
        assert_eq!(result.returns.len(), 2);
        assert!(result.returns.iter().any(|row|
            matches!(&row.outputs[..], [Value::Integer(value)] if *value == Term::constant(0))));
        assert!(result.returns.iter().any(|row|
            matches!(&row.outputs[..], [Value::Integer(value)] if *value == Term::constant(expected))));
    }
}

#[test]
fn build_edge_query_distinguishes_call_nonreturn_from_a_reachable_continuation() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8() forever = fn { forever() };
        u8() value = fn { 7 };
        u8() no_resume = fn { forever() };
        u8() does_resume = fn { value() };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    for (name, impossible) in [("no_resume", true), ("does_resume", false)] {
        let id = SemanticBodyId { module: (&source).into(), name: name.into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
        let root = body.template_id().expect("template").clone().into();
        let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("prepared flow"); };
        let mut edges = flow.edges.into_iter().filter(|edge| match (edge.from, edge.to) {
            (SemanticFlowPoint::Execute(SemanticNode::Expression(a)), SemanticFlowPoint::Leave(SemanticNode::Expression(b))) => a == b,
            _ => false,
        });
        let edge = edges.next().expect("call continuation");
        assert!(edges.next().is_none(), "fixture contains one ordinary call");
        assert_eq!(engine.prove_runtime_edge_dead_at(&root, None, edge), impossible, "{name}");
        let absent = wosy_compiler::SemanticFlowEdge { from: SemanticFlowPoint::Terminal, ..edge };
        assert_eq!(engine.prove_runtime_edges_dead_at(&root, None, &[absent, edge, edge]),
            [false, impossible, impossible], "same activation and duplicate requests: {name}");
    }
}

#[test]
fn symbolic_raw_element_address_retains_typed_stride_and_alignment() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) store_then_load = fn(index) {
            if (index < 0 || index >= 4) { true } else {
                unsafe {
                    *?u8 raw = core.alloc(16, 4, core.global_region());
                    if (raw == null) { true } else {
                        *?u32 first = core.pointer_cast<*?u32>(raw);
                        *?u32 word = core.offset<u32>(first, index);
                        core.store<u32>(word, 7);
                        u32 actual = core.load<u32>(word);
                        core.free(raw, core.global_region());
                        actual == 7
                    }
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "store_then_load".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let template = body.template_id().expect("template");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(result) = engine.partition_symbolic_callable(template) else { panic!("typed root"); };
    let pending = result.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>();
    assert!(pending.is_empty(), "{pending:?}");
    assert!(result.terminal_paths.is_empty());
    assert_eq!(result.returns.len(), 4);
    assert!(result.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(prop)] if row.path.fact(prop) == ConditionFact::AlwaysTrue)));
}

#[test]
fn prepare_keeps_the_selected_prefix_and_discarded_lanes_of_one_call() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        (u8, bool, u8)(bool) triple = fn(flag) {
            u8 first = 3;
            u8 last = 5;
            first, flag, last
        };
        bool(bool) prefix = fn(flag) {
            u8 first = 0;
            bool saved = false;
            first, saved = triple(flag);
            first == 3 && saved == flag
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "prefix".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let template = body.template_id().expect("template");
    let root = template.clone().into();
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("prepared flow"); };
    let receipts = flow.edges.iter().filter_map(|edge| match edge.from {
        SemanticFlowPoint::Install { block, item } => match engine.assignment_group(&root, block, item) {
            SemanticLookup::Found(row) => Some(row), _ => None,
        },
        _ => None,
    }).collect::<Vec<_>>();
    let [row] = receipts.as_slice() else { panic!("one canonical assignment"); };
    let [producer] = row.evaluations.as_slice() else { panic!("one call producer"); };
    assert_eq!(row.outputs, [(*producer, 0), (*producer, 1)]);
    assert_eq!(row.discarded_outputs, [(*producer, 2)]);
    assert!(row.unresolved_producer_arities.is_empty());
    let SemanticLookup::Found(result) = engine.partition_symbolic_callable(template) else { panic!("typed root"); };
    assert!(result.pending.is_empty() && result.terminal_paths.is_empty());
    assert_eq!(result.returns.len(), 1);
    assert!(result.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(prop)] if row.path.fact(prop) == ConditionFact::AlwaysTrue)));
}

#[test]
fn related_branch_histories_still_close_exact_intersection_and_difference() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (path, a) = ty.constrain_input(&PathCondition::default(), Variable(1001)).unwrap();
    let (path, b) = ty.constrain_input(&path, Variable(1002)).unwrap();
    let ordered = |relation| Condition::Compare(Difference::new(a.clone(), b.clone()), relation);
    let left = path.refine(&ordered(Relation::Lt), true).remove(0);
    let right = path.refine(&ordered(Relation::Gt), true).remove(0);
    assert!(left.intersection(&right).is_none());
    let rest = path.uncovered_by([&left, &right]);
    assert_eq!(rest.len(), 1);
    assert_eq!(rest[0].fact(&ordered(Relation::Eq)), ConditionFact::AlwaysTrue);
    assert!(path.covers(&left));
}

#[test]
fn unused_callable_binding_uses_its_live_closure_and_not_an_alias_calls_selector() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8 captured = 7;
        u8(u8) selected = (fn(_) { captured });
        u8(u8) other = selected;
        u8 observed = other(2);
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("typed package roots"); };
    let SemanticLookup::Found(main) = &roots.main else { panic!("returning initialization"); };
    assert!(main.pending.is_empty());
    assert!(main.calls.iter().any(|row| matches!(&row.selector,
        SemanticInvocationTarget::Symbol(symbol) if symbol.name == "other")));
    let [binding] = roots.additional_bindings.as_slice() else { panic!("only the unused binding needs a root"); };
    assert_eq!(binding.symbol.name, "selected");
    let [ctx] = binding.contexts.as_slice() else { panic!("one returning startup"); };
    let SemanticLookup::Found(run) = &ctx.execution else { panic!("actual loaded closure"); };
    let root = run.root_call.as_ref().expect("observed root activation");
    assert!(matches!(&root.activation.target, wosy_compiler::symbolic::ActivationTarget::Lexical { .. }));
    assert_eq!(root.selector, Some(SemanticInvocationTarget::Symbol(binding.symbol.clone())));
    assert!(run.pending.is_empty());
    assert!(matches!(&run.returns[..], [row]
        if matches!(&row.outputs[..], [Value::Integer(result)] if *result == Term::constant(7))));
}

#[test]
fn package_schedule_observes_nominal_callers_before_their_stored_callable_roots() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(u8) selected = (fn(n) { n });
        u8() wrapper = fn { selected(7) };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("typed package roots"); };
    assert!(roots.additional_bindings.is_empty());
    let [wrapper] = roots.additional.as_slice() else { panic!("only one additional upstream root"); };
    assert_eq!(wrapper.template.function.name, "wrapper");
    let [context] = wrapper.contexts.as_slice() else { panic!("one initialized context"); };
    let SemanticLookup::Found(result) = &context.execution else { panic!("actual wrapper execution"); };
    assert!(result.pending.is_empty());
    assert!(result.calls.iter().any(|row| matches!(&row.selector,
        SemanticInvocationTarget::Symbol(symbol) if symbol.name == "selected")));
}

#[test]
fn raw_field_addresses_use_the_resolved_nominal_layout() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Record { u8 tag; u32 value; }
        bool() fields = fn {
            unsafe {
                *?u8 raw = core.alloc(core.size_of<Record>(), core.align_of<Record>(), core.global_region());
                if (raw == null) { true } else {
                    *?Record view = core.pointer_cast<*?Record>(raw);
                    *?u8 tag = core.pointer_cast<*?u8>(&?(*view).tag);
                    *?u32 value = core.pointer_cast<*?u32>(&?(*view).value);
                    core.store<u8>(tag, 17);
                    core.store<u32>(value, 0x11223344);
                    u8 found_tag = core.load<u8>(tag);
                    u32 found_value = core.load<u32>(value);
                    core.free(raw, core.global_region());
                    found_tag == 17 && found_value == 0x11223344
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "fields".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let template = body.template_id().expect("template");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(result) = engine.partition_symbolic_callable(template) else { panic!("typed root"); };
    let pending = result.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>();
    assert!(pending.is_empty(), "{pending:?}");
    assert_eq!(result.returns.len(), 2);
    assert!(result.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(prop)] if row.path.fact(prop) == ConditionFact::AlwaysTrue)));
}

#[test]
fn package_coverage_includes_private_and_inferred_callable_storage() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(u8) _private = (fn(n) { n });
        inferred = _private;
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("typed package roots"); };
    let names = roots.additional_bindings.iter().map(|entry| entry.symbol.name.as_str())
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(names, ["_private", "inferred"].into_iter().collect());
    for entry in &roots.additional_bindings {
        let [context] = entry.contexts.as_slice() else { panic!("one typed startup context"); };
        let SemanticLookup::Found(run) = &context.execution else { panic!("actual callable storage"); };
        assert!(run.pending.is_empty());
        assert_eq!(run.root_call.as_ref().and_then(|root| root.selector.as_ref()),
            Some(&SemanticInvocationTarget::Symbol(entry.symbol.clone())));
    }
}

#[test]
fn rebind_updates_the_length_and_shares_the_observed_raw_backing() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) relocated = fn(count) {
            u8[count] bytes;
            u64 before = core.array_len(&bytes);
            unsafe {
                *?u8 raw = core.alloc(3, 1, core.global_region());
                if (raw == null) { before == count } else {
                    core.rebind(&bytes, raw, 3);
                    bytes[1] = 42;
                    u8 via_array = bytes[1];
                    u8 via_raw = core.load<u8>(core.offset<u8>(raw, 1));
                    u64 after = core.array_len(&bytes);
                    core.free(raw, core.global_region());
                    core.invalidate(&bytes);
                    before == count && after == 3 && via_array == 42 && via_raw == 42
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "relocated".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let template = body.template_id().expect("template");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(result) = engine.partition_symbolic_callable(template) else { panic!("typed root"); };
    let pending = result.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>();
    assert!(pending.is_empty(), "{pending:?}");
    assert_eq!(result.returns.len(), 2);
    assert!(result.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(prop)] if row.path.fact(prop) == ConditionFact::AlwaysTrue)));
}

#[test]
fn monotone_conversion_keeps_the_same_output_across_a_nonconstant_input_band() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f64) converted = fn(value) {
            if (value > -1.0 && value < 1.0) {
                i32 integer = core.float_to_sint_trunc<i32>(value);
                integer == 0
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "converted".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!run.returns.is_empty());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn fallible_binding_skips_the_prepared_initializer_on_null() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Boxed { u8 value; }
        u8 calls = 0;
        Boxed() make = fn {
            calls = core.add_wrapping<u8>(calls, 1);
            {.value = 12}
        };
        bool() trial = fn {
            Boxed item =? make();
            if (&item == null) { calls == 0 } else { calls == 1 && item.value == 12 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("prepared package"); };
    let entry = roots.additional.iter().find(|entry| entry.template.function.name == "trial").expect("exact trial root");
    let [context] = entry.contexts.as_slice() else { panic!("one startup state"); };
    let SemanticLookup::Found(run) = &context.execution else { panic!("prepared trial execution"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn generated_fallible_storage_invokes_the_factory_only_on_a_live_allocation() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8 calls = 0;
        u8(u64) factory = fn(index) {
            calls = core.add_wrapping<u8>(calls, 1);
            core.int_trunc<u8>(index)
        };
        bool() trial = fn {
            u8[] generated =? [factory; 3];
            if (&generated == null) { calls == 0 } else {
                calls == 3 && core.array_len(&generated) == 3 && generated[2] == 2
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("prepared package"); };
    let entry = roots.additional.iter().find(|entry| entry.template.function.name == "trial").expect("exact trial root");
    let [context] = entry.contexts.as_slice() else { panic!("one startup state"); };
    let SemanticLookup::Found(run) = &context.execution else { panic!("prepared trial execution"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn raw_offsets_preserve_the_same_symbol_across_consecutive_typed_positions() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) by_offset = fn(index) {
            if (index < 0 || index >= 4) { true } else {
                unsafe {
                    *?u8 base = core.alloc(8, 1, core.global_region());
                    if (base == null) { true } else {
                        *?u8 first = core.offset<u8>(base, index);
                        *?u8 twice = core.offset<u8>(first, index);
                        core.store<u8>(twice, 29);
                        u8 loaded = core.load<u8>(twice);
                        core.free(base, core.global_region());
                        loaded == 29
                    }
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "by_offset".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(run.returns.len() >= 3);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn packed_field_reads_follow_declared_signed_width_and_writes_preserve_other_fields() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bit_field u8 Flags { bool active: 1; i8 margin: 3; u8 kind: 4; }
        bool(Flags) inspect = fn(flags) {
            i8 margin = flags.margin;
            bool active = flags.active;
            if (flags.kind > 15 || margin < -4 || margin > 3) { false } else {
                Flags updated = flags;
                updated.kind = 12;
                updated.kind == 12 && updated.active == active && updated.margin == margin
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("prepared package"); };
    let root = roots.additional.iter().find(|entry| entry.template.function.name == "inspect").expect("package root");
    let [context] = root.contexts.as_slice() else { panic!("one packed shape"); };
    let SemanticLookup::Found(run) = &context.execution else { panic!("typed aggregate root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| {
        let operation = match row.point {
            SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal) | SemanticNode::Place(ordinal)) =>
                engine.operation(&row.root, ordinal),
            _ => SemanticLookup::Absent,
        };
        (row.point, operation)
    }).collect::<Vec<_>>());
    assert!(!run.returns.is_empty());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn independently_bounded_raw_positions_cancel_across_matching_typed_addresses() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64, i64) by_offsets = fn(i, j) {
            if (i < 0 || i >= 3 || j < 0 || j >= 3) { true } else {
                unsafe {
                    *?u8 base = core.alloc(8, 1, core.global_region());
                    if (base == null) { true } else {
                        *?u8 a = core.offset<u8>(core.offset<u8>(base, i), j);
                        *?u8 b = core.offset<u8>(core.offset<u8>(base, j), i);
                        core.store<u8>(a, 31);
                        u8 observed = core.load<u8>(b);
                        bool equal = a == b;
                        core.free(base, core.global_region());
                        equal && observed == 31
                    }
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "by_offsets".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(run.returns.len() >= 3);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn typed_record_store_publishes_its_actual_subfield_in_raw_memory() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Header { u8 code; u32 count; }
        bool() layout_read = fn {
            unsafe {
                *?u8 raw = core.alloc(8, 4, core.global_region());
                if (raw == null) { true } else {
                    *?Header view = core.pointer_cast<*?Header>(raw);
                    Header initial = {.code = 19; .count = 305419896;};
                    core.store<Header>(view, initial);
                    u32 count = core.load<u32>(&?(*view).count);
                    u8 code = core.load<u8>(&?(*view).code);
                    core.free(raw, core.global_region());
                    count == 305419896 && code == 19
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "layout_read".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_proved_recursive_return_can_preserve_a_symbolic_argument() {
    use wosy_compiler::symbolic::{DeferredCycle, ExactCycleCertificate, ExecutionPartition};
    struct NoAttachmentsInFixture;
    impl RegionInputs for NoAttachmentsInFixture {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_proved_cycle(&mut self, _: &mut PreparedExecution<'_>, _: &ExecutionPartition,
            _: &DeferredCycle, model: &ExactCycleCertificate, _: &mut EvaluationIds) -> bool
        {
            assert_eq!(model.invariant_arguments(), &[1]); // counter and flag both change
            assert!(model.covered_templates().iter().all(|template| template.function.name == "keep"));
            true
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(u64, u8, bool) keep = fn(remaining, payload, flips) {
            if (remaining == 0) { payload } else {
                keep(core.sub_wrapping<u64>(remaining, 1), payload, !flips)
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "keep".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable_with_inputs(
        body.template_id().expect("template"), &mut NoAttachmentsInFixture) else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    let root = run.root_call.as_ref().expect("actual root");
    assert!(run.returns.iter().any(|row| row.trace.steps().into_iter().any(|step| matches!(step, TraceStep::ExactInduction { .. }))));
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [output] if row.path.same_observed_value(output, &root.activation.arguments[1]))));
}

#[test]
fn prepared_signed_literal_preserves_the_exact_minimum() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), "%%start\ni8() smallest = fn { -128 };\n%%end".into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "smallest".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed signed literal"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    let [result] = run.returns.as_slice() else { panic!("one return"); };
    assert!(matches!(&result.outputs[..], [Value::Integer(value)] if value == &Term::constant(-128)));
}

#[test]
fn typed_raw_record_load_combines_the_new_field_with_other_existing_fields() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Header { u8 code; u32 count; }
        bool() overlay_read = fn {
            unsafe {
                *?u8 raw = core.alloc(8, 4, core.global_region());
                if (raw == null) { true } else {
                    *?Header view = core.pointer_cast<*?Header>(raw);
                    Header initial = {.code = 19; .count = 305419896;};
                    core.store<Header>(view, initial);
                    core.store<u32>(&?(*view).count, 19);
                    Header updated = core.load<Header>(view);
                    core.free(raw, core.global_region());
                    updated.code == 19 && updated.count == 19
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "overlay_read".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn runtime_corridors_ignore_check_only_narrowing_but_keep_ordinary_type_facts() {
    use wosy_compiler::SemanticFlowGuard as Guard;
    use wosy_compiler::symbolic::RuntimeCorridorEvidence as Evidence;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u8) narrowed = fn(input) {
            core.narrow(input == 0, {.stdout = ""; .stderr = ""; .code = 1; .files = [];});
            if (input == 0) { true } else { false }
        };
        bool(u8) bounded = fn(input) {
            if (input <= 255) { true } else { false }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    for (name, expected) in [("narrowed", Evidence::Observed), ("bounded", Evidence::Impossible)] {
        let id = SemanticBodyId { module: (&source).into(), name: name.into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
        let template = body.template_id().expect("template");
        let root = Root::from(template.clone());
        let mut check = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(partition) = check.partition_symbolic_callable(template) else { panic!("Check partition"); };
        assert!(partition.pending.is_empty(), "{name}: {} pending", partition.pending.len());
        assert!(!partition.returns.is_empty(), "{name}");
        assert!(partition.returns.iter().all(|row|
            matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)
        ), "{name}");

        let mut runtime = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = runtime.flow(&root) else { panic!("ordinary flow"); };
        let false_edges = flow.edges.iter().filter(|edge| matches!(edge.guard, Guard::Boolean { value: false, .. })).copied().collect::<Vec<_>>();
        let [alternate] = false_edges.as_slice() else { panic!("{name}: expected one ordinary alternate"); };
        assert_eq!(runtime.observe_runtime_corridor(&root, None, alternate.from, &[*alternate]), expected, "{name}");
    }
}

#[test]
fn runtime_corridor_preserves_correlation_between_two_reachable_branches() {
    use std::collections::{HashSet, VecDeque};
    use wosy_compiler::SemanticFlowGuard as Guard;
    use wosy_compiler::symbolic::RuntimeCorridorEvidence as Evidence;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(bool) two_branches = fn(flag) {
            u8 first = if (flag) { 7 } else { 8 };
            if (flag) { first } else { 9 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let body = SemanticBodyId { module: (&source).into(), name: "two_branches".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body).result else { panic!("typed body"); };
    let root = Root::from(body.template_id().expect("template").clone());
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("native flow"); };
    let mut guards = flow.edges.iter().filter_map(|edge| match edge.guard {
        Guard::Boolean { condition, value: true } => Some((condition, *edge)), _ => None,
    }).collect::<Vec<_>>();
    guards.sort_by_key(|(condition, _)| *condition);
    let [(_, first), (second_condition, second)] = guards.as_slice() else { panic!("two independent occurrences"); };
    let second_no = *flow.edges.iter().find(|edge| edge.guard == Guard::Boolean {
        condition: *second_condition, value: false,
    }).expect("ordinary alternate edge");
    let mut search = VecDeque::from([(first.to, vec![*first])]);
    let mut visited = HashSet::new();
    let mut sequence = loop {
        let (node, prefix) = search.pop_front().expect("condition is reachable after the first branch");
        if node == second.from { break prefix; }
        if !visited.insert(node) { continue; }
        for edge in flow.edges.iter().filter(|edge| edge.from == node && edge.guard == Guard::Next) {
            let mut path = prefix.clone();
            path.push(*edge);
            search.push_back((edge.to, path));
        }
    };
    sequence.push(*second);
    assert_eq!(engine.observe_runtime_corridor(&root, None, first.from, &sequence), Evidence::Observed);
    *sequence.last_mut().unwrap() = second_no;
    assert_eq!(engine.observe_runtime_corridor(&root, None, first.from, &sequence), Evidence::Impossible);
    assert_eq!(engine.observe_runtime_corridor(&root, None, second_no.from, &[second_no]), Evidence::Observed);
}

#[test]
fn a_rebound_array_of_records_observes_a_raw_field_update_without_a_second_store() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Header { u8 code; u32 count; }
        bool(u64) rebound_records = fn(original_count) {
            Header[original_count] headers;
            unsafe {
                *?u8 raw = core.alloc(8, 4, core.global_region());
                if (raw == null) { true } else {
                    core.rebind(&headers, raw, 1);
                    headers[0] = {.code = 19; .count = 305419896;};
                    *?Header view = core.pointer_cast<*?Header>(raw);
                    core.store<u8>(&?(*view).code, 25);
                    Header updated = headers[0];
                    u64 extent = core.array_len(&headers);
                    core.free(raw, core.global_region());
                    core.invalidate(&headers);
                    updated.code == 25 && updated.count == 305419896 && extent == 1
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "rebound_records".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn packed_cast_roundtrip_preserves_observed_padding_and_sign_through_a_write() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bit_field u8 Flags { bool active: 1; i8 margin: 3; padding: 4; }
        bool() packed_roundtrip = fn {
            u8 word = 191;
            Flags decoded = core.bitcast<Flags>(word);
            decoded.active = false;
            u8 backing = core.bitcast<u8>(decoded);
            backing == 190 && decoded.margin == -1
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "packed_roundtrip".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    let [returned] = run.returns.as_slice() else { panic!("one concrete active state"); };
    assert!(matches!(&returned.outputs[..], [Value::Bool(condition)]
        if returned.path.fact(condition) == ConditionFact::AlwaysTrue));
}

#[test]
fn signed_symbolic_displacement_keeps_word_alignment_and_the_same_value() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64, i64) shifted_word = fn(i, j) {
            if (i < 0 || i >= 4 || j < 0 || j > i) { true } else {
                unsafe {
                    *?u8 raw = core.alloc(16, 4, core.global_region());
                    if (raw == null) { true } else {
                        *?u32 base = core.pointer_cast<*?u32>(raw);
                        i64 index = core.sub_wrapping<i64>(i, j);
                        *?u32 cursor = core.offset<u32>(base, index);
                        core.store<u32>(cursor, 42);
                        u32 result = core.load<u32>(cursor);
                        core.free(raw, core.global_region());
                        result == 42
                    }
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "shifted_word".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

fn prepare_utf8_fixture(source: &SourceIdentity, cst: &wosy_syntax::CanonicalCstRoot)
    -> wosy_compiler::PreparedScalarProject
{
    prepare_utf8_fixture_for(source, cst, ScalarTargetLayout::NATIVE64)
}

fn prepare_utf8_fixture_for(
    source: &SourceIdentity, cst: &wosy_syntax::CanonicalCstRoot, target_layout: ScalarTargetLayout,
) -> wosy_compiler::PreparedScalarProject {
    let std_source = SourceIdentity::new("project".into(), "std".into(), "bootstrap.w".into(), "r1".into());
    let std = parse_source(std_source.clone(),
        "%%start\nstruct utf8 { *?u8 data; u64 length; }\n%%end".into(), &[]);
    let declarations = derive_scalar_declarations_from_cst(cst);
    let namespace = declarations.namespaces().next().expect("explicit std namespace");
    let binding = wosy_compiler::ScalarNamespaceBinding {
        binding: namespace.binding.clone(), target: std_source.clone(), span: namespace.binding_span,
    };
    prepare_scalar_project(
        vec![(declarations, vec![binding]),
            (derive_scalar_declarations_from_cst(std.result.canonical_cst()), vec![])],
        vec![std_source, source.clone()], ScalarPreparationInputs { target_layout },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
}

#[test]
fn artifact_names_are_logical_and_declarations_must_be_uniform_over_arrivals() {
    struct MainArtifact;
    impl RegionInputs for MainArtifact {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn current_artifact(&mut self, site: PreparedSourceSite<'_>) -> Option<Arc<str>> {
            assert_eq!(site.canonical.source.package, "fixture");
            Some("Main".into())
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "app.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        bool() selected = fn {
            artifact_id declared = core.declare_artifact("Main");
            declared == core.this_artifact_id()
        };
        artifact_id(bool) varying = fn(flag) {
            core.declare_artifact(if (flag) { "First" } else { "Second" })
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    let mut engine = PreparedExecution::new(&prepared);
    for (name, uniform) in [("selected", true), ("varying", false)] {
        let id = SemanticBodyId { module: (&source).into(), name: name.into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
        let template = body.template_id().expect("template");
        let root = Root::from(template.clone());
        let SemanticLookup::Found(run) = engine.partition_symbolic_callable_with_inputs(template, &mut MainArtifact)
            else { panic!("typed root"); };
        assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("flow"); };
        let declaration = flow.edges.iter().find_map(|edge| {
            let SemanticFlowPoint::SelectInvocation { occurrence } = edge.from else { return None; };
            run.artifact_declaration_is_uniform(&root, occurrence).is_some().then_some(occurrence)
        }).expect("real prepared declaration");
        assert_eq!(run.artifact_declaration_is_uniform(&root, declaration), Some(uniform));
        if uniform {
            let [row] = run.returns.as_slice() else { panic!("one observed variant"); };
            assert!(matches!(&row.outputs[..], [Value::Bool(answer)] if row.path.fact(answer) == ConditionFact::AlwaysTrue));
        } else {
            assert_eq!(run.returns.len(), 2);
        }
    }
}

#[test]
fn a_declaration_name_conflict_can_be_between_two_independent_package_roots() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "app.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        artifact_id(std.utf8) identify = fn(name) { core.declare_artifact(name) };
        artifact_id() first = fn { identify("First") };
        artifact_id() second = fn { identify("Second") };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("prepared package"); };
    let Some((Root::Callable(target), occurrence)) = roots.artifact_declaration_conflict()
        else { panic!("the declaration must have a single name across roots"); };
    assert_eq!(target.function.name, "identify");
    for root in &roots.additional {
        assert!(matches!(root.template.function.name.as_str(), "first" | "second"));
        let [context] = root.contexts.as_slice() else { panic!("single startup revision"); };
        let SemanticLookup::Found(run) = &context.execution else { panic!("typed invocation"); };
        assert!(run.pending.is_empty());
        assert_eq!(run.artifact_declaration_is_uniform(&Root::Callable(target.clone()), occurrence), Some(true));
    }
}

#[test]
fn symbolic_shift_count_rows_retain_the_exact_count_and_signed_result() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "shifts.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i8) shifted = fn(count) {
            if (count >= 0 && count < 4) {
                i8 value = -8;
                i8 answer = value >> count;
                (count == 0 && answer == -8) ||
                (count == 1 && answer == -4) ||
                (count == 2 && answer == -2) ||
                (count == 3 && answer == -1)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "shifted".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 6); // Four legal exact counts and both outside bands handled by the authored if.
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn free_all_invokes_the_actual_allocator_field_without_an_implicit_receiver() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "release.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct RegionAllocator {
            *?u8(u64, u64) alloc;
            unit() free_all;
        }
        u8(bool) observed = fn(use_active) {
            u8 effect = 0;
            RegionAllocator ignored = {
                .alloc = fn(_, _) { null },
                .free_all = fn { effect = 19; },
            };
            RegionAllocator active = {
                .alloc = fn(_, _) { null },
                .free_all = fn { effect = 7; },
            };
            core.free_all(if (use_active) { active } else { ignored });
            effect
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [selector] = run.root_call.as_ref().expect("actual selector").activation.arguments.as_slice()
        else { panic!("one caller input"); };
    assert_eq!(run.returns.len(), 2);
    for row in &run.returns {
        let effect = match row.path.fact(selector.as_bool().expect("Boolean selector")) {
            ConditionFact::AlwaysTrue => 7,
            ConditionFact::AlwaysFalse => 19,
            ConditionFact::BothPossible => panic!("each selected callback has its own path"),
        };
        assert!(matches!(&row.outputs[..], [Value::Integer(value)] if value == &Term::constant(effect)));
    }
    assert_eq!(run.calls.len(), 2);
    assert!(run.calls.iter().all(|call| call.activation.arguments.is_empty()));
}

#[test]
fn a_selected_sparse_value_keeps_its_variable_length_instead_of_choosing_one() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "variable-sparse-report.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        unit(u64) report = fn(length) {
            if (length >= 3 && length <= 1000000000000) {
                u8[length] slots;
                slots[0] = 19;
                core.require(false, {.stdout = ""; .stderr = "a variable length"; .code = 1;
                    .files = [{.path = "selected.json"; .state = {.selected = slots;};}];});
            };
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = evaluator.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("actual package report"); };
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("an authored state may retain a variable shape"); };
    let [file] = output.files.as_slice() else { panic!("one explicitly chosen file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed variable array"); };
    let selected = &state["value"]["selected"]["value"];
    assert_eq!(selected["kind"], "sparse_array");
    assert_eq!(selected["length"]["type"]["kind"], "u64");
    assert_eq!(selected["length"]["value"]["minimum"], 3);
    assert_eq!(selected["length"]["value"]["maximum"], 1_000_000_000_000_u64);
    let [cell] = selected["overrides"].as_array().unwrap().as_slice() else { panic!("an actual written lane"); };
    assert_eq!(cell["index"], 0);
    assert_eq!(cell["value"]["value"], 19);
}

#[test]
fn an_observed_typed_backing_and_its_final_overlay_form_the_selected_array() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "whole-rebound-report.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        unit(*?u8, T) store_array = fn(raw, values) {
            unsafe {
                *?T target = core.pointer_cast<*?T>(raw);
                core.store<T>(target, values);
            }
        };
        unit(u64) report = fn(count) {
            u8[count] bytes;
            unsafe {
                *?u8 raw = core.alloc(4, 1, core.global_region());
                if (raw != null) {
                    u8[4] stored = [4, 5, 6, 7];
                    store_array<u8[4]>(raw, stored);
                    core.rebind(&bytes, raw, 4);
                    bytes[2] = 19;
                    core.require(false, {.stdout = ""; .stderr = "selected entire typed view"; .code = 1;
                        .files = [{.path = "selected.json"; .state = {.selected = bytes;};}];});
                    core.free(raw, core.global_region());
                    core.invalidate(&bytes);
                };
            };
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = evaluator.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("actual report root"); };
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("the whole typed backing is a reportable matrix"); };
    let [file] = output.files.as_slice() else { panic!("one authored file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed selected rebound array"); };
    let selected = &state["value"]["selected"]["value"];
    let lanes: Vec<_> = selected.as_array().unwrap().iter().map(|lane| lane["value"].as_u64().unwrap()).collect();
    assert_eq!(lanes, [4, 5, 19, 7]);
}

#[test]
fn an_interior_rebound_view_keeps_its_constant_factory_and_rebased_override() {
    struct ExactFactory;
    impl RegionInputs for ExactFactory {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_generator(&self, target: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool {
            target.template.function.name == "factory"
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "constant-interior-report.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        u8(u64) factory = fn(_) { 7 };
        generic T;
        T(*?u8) load_array = fn(raw) { unsafe { core.load<T>(core.pointer_cast<*?T>(raw)) } };
        unit(u64) report = fn(count) {
            *?u8 backing = null;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe {
                    backing = core.alloc(size, align, core.global_region());
                    backing
                } },
                .free_all = fn { unsafe { core.free(backing, core.global_region()); }; },
            };
            u8[count] view;
            u64 extent = if (count < 2) { core.add_wrapping<u64>(count, 100000000) } else { 0 };
            $heap u8[] generated =? [factory; extent];
            if (&generated != null && extent != 0) { unsafe {
                *?u8 start = core.offset<u8>(backing, 2000);
                core.rebind(&view, start, 3);
                view[1] = 19;
                u8[3] loaded = load_array<u8[3]>(start);
                core.require(loaded[0] != 7 || loaded[1] != 19 || loaded[2] != 7,
                    {.stdout = ""; .stderr = "selected interior generator"; .code = 1;
                    .files = [{.path = "selected.json"; .state = {.selected = view;};}];});
                core.invalidate(&view);
                core.invalidate(&generated);
            }; };
            core.free_all(heap);
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = evaluator.check_roots(&(&source).into(), RootCoverage::Package, &mut ExactFactory)
        else { panic!("actual report root"); };
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("the selected view of the factory reaches its authorized report"); };
    let [file] = output.files.as_slice() else { panic!("one authored file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed selected rebound array"); };
    let selected = &state["value"]["selected"]["value"];
    assert_eq!(selected["kind"], "generated_array");
    assert_eq!(selected["length"].as_u64(), Some(3));
    assert_eq!(selected["elements"]["kind"], "constant");
    assert_eq!(selected["elements"]["element"]["value"].as_u64(), Some(7));
    let [lane] = selected["overrides"].as_array().unwrap().as_slice() else { panic!("one final overlay"); };
    assert_eq!(lane["index"].as_u64(), Some(1));
    assert_eq!(lane["value"]["value"].as_u64(), Some(19));
}

#[test]
fn an_authored_rebound_view_reports_only_its_own_frozen_final_bytes() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "rebound-report.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        unit(u64) report = fn(count) {
            u8[count] bytes;
            unsafe {
                *?u8 raw = core.alloc(6, 1, core.global_region());
                if (raw != null) {
                    core.store<u8>(raw, 99);
                    *?u8 first = core.offset<u8>(raw, 2);
                    core.rebind(&bytes, first, 3);
                    bytes[1] = 7;
                    core.store<u8>(core.offset<u8>(raw, 3), 19);
                    core.store<u8>(core.offset<u8>(raw, 5), 88);
                    core.require(false, {.stdout = ""; .stderr = "selected rebound view"; .code = 1;
                        .files = [{.path = "selected.json"; .state = {.selected = bytes;};}];});
                    core.free(raw, core.global_region());
                    core.invalidate(&bytes);
                };
            };
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = evaluator.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("actual report root"); };
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("the whole authored rebound value is a reportable state"); };
    let [file] = output.files.as_slice() else { panic!("one authored file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed selected rebound array"); };
    let selected = &state["value"]["selected"]["value"];
    assert_eq!(selected["kind"], "partially_observed_sparse_array");
    assert_eq!(selected["elements"]["kind"], "raw_backing");
    assert_eq!(selected["length"]["value"], 3);
    let [cell] = selected["observations"].as_array().unwrap().as_slice()
        else { panic!("the other raw bytes are outside the view: {selected:#}"); };
    assert_eq!(cell["coordinate"]["value"], 1);
    assert_eq!(cell["value"]["value"], 19);
    assert_eq!(cell["may_be_outside_view"], false);
}

#[test]
fn authored_sparse_observations_report_final_values_at_nonsingleton_coordinates() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "symbolic-sparse-report.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        unit(u64) report = fn(index) {
            if (index <= 3) {
                u8[1099511627776] slots;
                slots[index] = 7;
                slots[0] = 19;
                core.require(false, {.stdout = ""; .stderr = "selected final cells"; .code = 1;
                    .files = [{.path = "selected.json"; .state = {.selected = slots;};}];});
            };
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = evaluator.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("the real package root"); };
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("a symbolic coordinate does not erase an authored violation"); };
    let [file] = output.files.as_slice() else { panic!("one explicitly selected file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed selected array"); };
    let selected = &state["value"]["selected"]["value"];
    assert_eq!(selected["kind"], "partially_observed_sparse_array");
    assert_eq!(selected["length"]["value"], 1_099_511_627_776_u64);
    assert_eq!(selected["elements"]["kind"], "unwritten");
    assert!(selected.get("overrides").is_none());
    let cells = selected["observations"].as_array().unwrap();
    assert_eq!(cells.len(), 2, "{selected:#}");
    assert!(cells.iter().any(|cell| cell["coordinate"]["value"] == 0 && cell["value"]["value"] == 19));
    assert!(cells.iter().any(|cell| cell["coordinate"]["value"]["minimum"] == 1
        && cell["coordinate"]["value"]["maximum"] == 3 && cell["value"]["value"] == 7));
    assert!(cells.iter().all(|cell| cell["may_be_outside_view"] == false));
}

#[test]
fn an_authored_sparse_array_uses_only_the_frozen_report_memo_and_final_writes() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "sparse-report-memo.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        unit() report = fn {
            u8[1099511627776] slots;
            if (slots[0] == 7) {
                u8 before = slots[1];
                before;
                slots[1] = 19;
                core.require(false, {.stdout = ""; .stderr = "the chosen sparse value"; .code = 1;
                    .files = [{.path = "selected.json"; .state = {.selected = slots;};}];});
            };
        };
        report();
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = evaluator.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("actual prepared report"); };
    let SemanticLookup::Found(main) = &roots.main else { panic!("actual startup"); };
    assert!(main.pending.is_empty(), "{:?}", main.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("the author selected this sparse value"); };
    let [file] = output.files.as_slice() else { panic!("only the authored file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed sparse state"); };
    let selected = &state["value"]["selected"]["value"];
    assert_eq!(selected["kind"], "sparse_array");
    assert_eq!(selected["length"], 1099511627776_u64);
    assert_eq!(selected["elements"]["kind"], "unwritten");
    let cells = selected["overrides"].as_array().expect("exact published cells");
    assert_eq!(cells.len(), 2);
    for (cell, index, value) in [(&cells[0], 0, 7), (&cells[1], 1, 19)] {
        assert_eq!(cell["index"], index);
        assert_eq!(cell["value"]["value"], value);
    }
    assert!(selected.to_string().len() < 1024, "neither densify nor publish nonselected state");
}

#[test]
fn a_relational_repetition_count_is_certified_without_narrowing_the_payload() {
    struct FactoryGate;
    impl RegionInputs for FactoryGate {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_generator(&self, target: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool {
            target.template.function.name == "factory"
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "relational-count.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) factory = fn(index) { index };
        unit(u64, u64, u8) report = fn(divisor, adjustment, payload) {
            if (divisor >= 100 && divisor <= 140 && adjustment >= 1 && adjustment <= 2) {
                u64 reduced = core.sub_wrapping<u64>(divisor, adjustment);
                u64 dividend = core.mul_wrapping<u64>(reduced, 3);
                u64 count = core.div_trunc<u64>(dividend, divisor);
                u64[] sequence = [factory; count];
                core.require(core.array_len(&sequence) == 0, {.stdout = ""; .stderr = "two callbacks"; .code = 1;
                    .files = [{.path = "selected.json"; .state = {.payload = payload; .array = sequence;};}];});
            };
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "report".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed fixture"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let main = evaluator.partition_symbolic_callable_with_inputs(body.template_id().unwrap(), &mut FactoryGate);
    let SemanticLookup::Found(run) = &main else { panic!("prepared symbolic root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.contract_failures.iter().any(|failure| failure.trace.steps().into_iter()
        .any(|step| matches!(step, TraceStep::ExactGenerator { .. }))));
    let roots = CheckRoots { main, target_main: None, additional: vec![], additional_bindings: vec![], missing_templates: vec![] };
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("the exact relation certifies two callbacks without materializing the extent"); };
    assert_eq!(output.stderr, "two callbacks");
    let AuthoredFileContent::State(state) = &output.files[0].content else { panic!("typed witness"); };
    assert_eq!(state["value"]["array"]["value"]["kind"], "generated_array");
    assert_eq!(state["value"]["array"]["value"]["length"], 2);
    assert_eq!(state["value"]["payload"]["value"]["minimum"], 0);
    assert_eq!(state["value"]["payload"]["value"]["maximum"], 255);
}

#[test]
fn a_counted_recursive_witness_selects_the_path_without_unrolling_or_fixing_payload() {
    struct MechanicalOnly;
    impl RegionInputs for MechanicalOnly {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_cycle_summary(&self, templates: &[wosy_compiler::SemanticTemplateId]) -> bool {
            templates.iter().all(|template| template.function.name == "keep")
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "repeat.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(u64, u8, bool) keep = fn(remaining, payload, toggles) {
            if (remaining == 0) { payload } else {
                keep(core.sub_wrapping<u64>(remaining, 1), payload, !toggles)
            }
        };
        unit(u64, u8, bool) report = fn(rank, payload, toggles) {
            if (rank >= 1000000000000000) {
                u8 result = keep(rank, payload, toggles);
                core.require(result != payload, {.stdout = ""; .stderr = "kept payload"; .code = 1;
                    .files = [{.path = "recursive.json"; .state = {.rank = rank; .payload = payload;};}];});
            } else {};
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "report".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let main = engine.partition_symbolic_callable_with_inputs(body.template_id().expect("template"), &mut MechanicalOnly);
    let SemanticLookup::Found(run) = &main else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.contract_failures.iter().any(|row| row.trace.steps().into_iter()
        .any(|step| matches!(step, TraceStep::ExactInduction { repeat_count: Some(_), .. }))));
    let roots = CheckRoots { main, target_main: None, additional: vec![], additional_bindings: vec![], missing_templates: vec![] };
    let Some(ClosedContracts::FirstViolation(witness)) = engine.finish_closed_contracts(&roots).unwrap()
        else { panic!("a mechanically certified structural path"); };
    let AuthoredFileContent::State(state) = &witness.files[0].content else { panic!("typed witness"); };
    assert_eq!(state["value"]["rank"]["value"], 1_000_000_000_000_000_u64);
    assert_eq!(state["value"]["payload"]["value"]["minimum"], 0);
    assert_eq!(state["value"]["payload"]["value"]["maximum"], 255);
}

#[test]
fn square_relations_invert_real_signed_roots_and_a_retained_machine_band() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "integer-square-cuts.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) signed_square = fn(factor) {
            if (factor >= core.sub_wrapping<i64>(0,1000000000) && factor <= 1000000000) {
                i64 square = core.mul_wrapping<i64>(factor,factor);
                bool by_product = square <= 1000000000000;
                bool by_factor = factor >= core.sub_wrapping<i64>(0,1000000) && factor <= 1000000;
                (by_product == by_factor) && square != 1000000000001
            } else { true }
        };
        bool(u8) wrapped_square = fn(small) {
            if (small >= 16 && small <= 18) {
                u8 wrapped = core.mul_wrapping<u8>(small,small);
                (wrapped <= 33) == (small <= 17) && wrapped != 1
            } else { true }
        };
        bool(u64) wide_unsigned_square = fn(factor) {
            u64 square = core.mul_wrapping<u64>(factor,factor);
            if (factor == 4294967296) { square == 0 } else { square != 3 && square != 2 }
        };
        bool(i64) wide_signed_square = fn(factor) {
            i64 square = core.mul_wrapping<i64>(factor,factor);
            square != core.sub_wrapping<i64>(0,2)
        };
        bool(u64,u64) wide_product = fn(first,second) {
            u64 forward = core.mul_wrapping<u64>(first,second);
            u64 backwards = core.mul_wrapping<u64>(second,first);
            if (first == 2) {
                if (second == 9223372036854775808) { forward == 0 } else { forward != 3 }
            } else { forward == backwards }
        };
        bool(u64,u64) wide_product_residue = fn(first,second) {
            u64 lhs = core.add_wrapping<u64>(core.mul_wrapping<u64>(first,4),1);
            u64 rhs = core.add_wrapping<u64>(core.mul_wrapping<u64>(second,4),3);
            u64 product = core.mul_wrapping<u64>(lhs,rhs);
            product != 1 && product != 2 && product != 4
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    for name in ["signed_square", "wrapped_square", "wide_unsigned_square", "wide_signed_square", "wide_product", "wide_product_residue"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed square {name}"); };
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual square factors"); };
        assert!(run.pending.is_empty() && !run.returns.is_empty(), "{name}");
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)), "{name}");
    }
}

#[test]
fn bounded_signed_products_keep_the_original_factors_and_can_be_transported() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "signed-factors.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i16, i16) observed = fn(left, right) {
            if (left >= -4 && left <= -2 && right >= 2 && right <= 5) {
                i16 product = core.mul_wrapping<i16>(left, right);
                i16 nested = core.mul_wrapping<i16>(product, 2);
                i16 reverse = core.mul_wrapping<i16>(right, left);
                product == reverse && product >= -20 && product <= -4 && nested >= -40 && nested <= -8
                    && (if (left == -3) { (product == -9) == (right == 3) } else { true })
            } else { true }
        };
        bool(i16, i16) zero_guard = fn(left, right) {
            if (left >= -4 && left <= 4 && right >= 0 && right <= 5) {
                i16 product = core.mul_wrapping<i16>(left, right);
                (product == 0) == (left == 0 || right == 0)
            } else { true }
        };
        bool(i16, i16) square = fn(left, right) {
            if (left == right && left >= -100 && left <= 100) {
                i16 product = core.mul_wrapping<i16>(left, right);
                product >= 0 && product <= 10000
            } else { true }
        };
        bool(u8, u8) wrapped = fn(left, right) {
            if (left >= 4 && left <= 5 && right >= 64 && right <= 65) {
                u8 product = core.mul_wrapping<u8>(left, right);
                if (left == 4) {
                    product <= 69 && ((product == 0) == (right == 64))
                } else { product <= 69 }
            } else { true }
        };
        bool(i16, i16) square_order = fn(left, right) {
            if (left >= -100 && left <= 100 && right >= -100 && right <= 100) {
                i16 ll = core.mul_wrapping<i16>(left, left);
                i16 rr = core.mul_wrapping<i16>(right, right);
                if (left >= 0 && right >= 0) { (ll <= rr) == (left <= right) }
                else { if (left < 0 && right < 0) { (ll < rr) == (left > right) }
                else { true } }
            } else { true }
        };
        bool(u8, u8) same_wrap_square_order = fn(left, right) {
            if (left >= 16 && left <= 18 && right >= 16 && right <= 18) {
                u8 ll = core.mul_wrapping<u8>(left, left);
                u8 rr = core.mul_wrapping<u8>(right, right);
                (ll == rr) == (left == right) && (ll > rr) == (left > right)
            } else { true }
        };
        i16(i16, i16) retained = fn(left, right) {
            if (left >= -4 && left <= -2 && right >= 2 && right <= 5) {
                core.mul_wrapping<i16>(left, right)
            } else { 0 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut execution = PreparedExecution::new(&prepared);
    for name in ["observed", "zero_guard", "square", "wrapped", "square_order", "same_wrap_square_order"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed observed product"); };
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual product paths"); };
        assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!run.returns.is_empty());
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "retained".into(),
    }).result else { panic!("typed retained product"); };
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("product output"); };
    assert!(run.pending.is_empty());
    let observations = run.returns.into_iter().map(|row| {
        let [product]: [Value; 1] = row.outputs.try_into().unwrap();
        (row.path, product)
    }).collect::<Vec<_>>();
    let selected = execution.select_state(&SemanticType::Primitive(SemanticPrimitive::I16), &observations).unwrap();
    assert!(matches!(&selected.value, wosy_compiler::symbolic::SelectedValue::IntegerObservations {
        symbolic_bounds, strides, intervals, ..
    } if strides.is_empty() && matches!(&symbolic_bounds[..], [bound]
        if bound.low == (-20).into() && bound.high == (-4).into())
        && matches!(&intervals[..], [zero] if zero.low == 0.into() && zero.high == 0.into())));
}

#[test]
fn independent_wrapping_factors_keep_only_a_proved_invariant_residue() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "independent-factors.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64, u64) zero_product = fn(left, right) {
            u64 a = core.mul_wrapping<u64>(left, 4294967296);
            u64 b = core.mul_wrapping<u64>(right, 4294967296);
            core.mul_wrapping<u64>(a, b) == 0
        };
        bool(u8, u8) nonzero_product = fn(left, right) {
            u8 a = core.add_wrapping<u8>(core.mul_wrapping<u8>(left, 32), 8);
            u8 b = core.add_wrapping<u8>(core.mul_wrapping<u8>(right, 32), 8);
            core.mul_wrapping<u8>(a, b) == 64
        };
        bool(u8, u8) varying_product = fn(left, right) {
            u8 a = core.add_wrapping<u8>(core.mul_wrapping<u8>(left, 32), 4);
            u8 b = core.add_wrapping<u8>(core.mul_wrapping<u8>(right, 32), 4);
            core.mul_wrapping<u8>(a, b) == 16
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    for (name, fixed) in [("zero_product", true), ("nonzero_product", true), ("varying_product", false)] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed {name}"); };
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual {name} paths"); };
        assert_eq!(run.pending.is_empty(), fixed, "{name}");
        assert_eq!(!run.returns.is_empty(), fixed, "{name}");
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
}

#[test]
fn an_observed_remainder_keeps_its_actual_divisor_and_dividend_relations() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "two-rem-origins.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64, u64) positive = fn(numerator, divisor) {
            if (divisor > 0) {
                u64 remainder = core.rem<u64>(numerator, divisor);
                u64 quotient = core.div_trunc<u64>(numerator, divisor);
                u64 multiple = core.mul_wrapping<u64>(quotient, divisor);
                remainder < divisor && remainder <= numerator && ((remainder == numerator) == (numerator < divisor))
                    && multiple <= numerator && ((multiple < divisor) == (numerator < divisor))
                    && ((multiple == 0) == (numerator < divisor))
                    && core.add_wrapping<u64>(multiple, remainder) == numerator
                    && core.sub_wrapping<u64>(numerator, multiple) == remainder
            } else { true }
        };
        bool(i64, i64) negative = fn(numerator, divisor) {
            if (numerator >= -1024 && numerator < 0 && divisor < 0) {
                i64 remainder = core.rem<i64>(numerator, divisor);
                i64 quotient = core.div_trunc<i64>(numerator, divisor);
                i64 multiple = core.mul_wrapping<i64>(quotient, divisor);
                remainder > divisor && remainder >= numerator && ((remainder == numerator) == (numerator > divisor))
                    && multiple >= numerator
                    && core.add_wrapping<i64>(multiple, remainder) == numerator
                    && core.sub_wrapping<i64>(numerator, multiple) == remainder
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    for name in ["positive", "negative"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed remainder {name}"); };
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual remainder {name}"); };
        assert!(run.pending.is_empty(), "{name}: {:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!run.returns.is_empty());
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
}

#[test]
fn a_truncating_quotient_keeps_the_relation_of_two_independent_actual_inputs() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "two-dividend-origins.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64, u64) positive = fn(numerator, divisor) {
            if (divisor > 0) {
                u64 quotient = core.div_trunc<u64>(numerator, divisor);
                ((quotient == 0) == (numerator < divisor)) && ((quotient >= 1) == (numerator >= divisor))
            } else { true }
        };
        bool(i64, i64) negative = fn(numerator, divisor) {
            if (numerator > 0 && divisor < 0) {
                i64 quotient = core.div_trunc<i64>(numerator, divisor);
                quotient <= 0
            } else { true }
        };
        bool(i64, i64) mixed = fn(numerator, divisor) {
            if (divisor > 0) {
                i64 quotient = core.div_trunc<i64>(numerator, divisor);
                if (numerator < 0) { quotient <= 0 } else { quotient >= 0 }
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    for name in ["positive", "negative", "mixed"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed division {name}"); };
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual division {name}"); };
        assert!(run.pending.is_empty(), "{name}: {:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!run.returns.is_empty());
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
}

#[test]
fn an_undefined_core_division_row_cannot_erase_the_defined_rows() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "partial-division.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(u8) observe = fn(divisor) { core.div_trunc<u8>(12, divisor) };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("one typed root"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("ordinary division"); };
    let entry = run.root_call.as_ref().expect("a real arbitrary argument");
    let [Value::Integer(divisor)] = entry.activation.arguments.as_slice() else { panic!("u8 divisor"); };
    let [pending] = run.pending.as_slice() else { panic!("only the unresolved zero divisor"); };
    assert_eq!(pending.path.integers().bounds(divisor).low, Some(0.into()));
    assert_eq!(pending.path.integers().bounds(divisor).high, Some(0.into()));
    assert!(run.contract_failures.is_empty() && run.terminal_paths.is_empty());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
        row.path.integers().bounds(divisor).low == Some(1.into())
        && matches!(&row.outputs[..], [Value::ReciprocalQuotient(_)])));
}

#[test]
fn a_fixed_dividend_retains_exact_order_and_equality_cuts_of_the_varying_divisor() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "reciprocal.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u16) unsigned = fn(divisor) {
            if (divisor != 0) {
                u16 quotient = core.div_trunc<u16>(1000, divisor);
                (quotient <= 2) == (divisor >= 334)
            } else { true }
        };
        bool(i16) signed = fn(divisor) {
            if (divisor > 0) {
                i16 quotient = core.div_trunc<i16>(-1000, divisor);
                ((quotient <= -2) == (divisor <= 500))
                    && ((quotient == -3) == (divisor > 250 && divisor <= 333))
            } else { true }
        };
        bool(u8) unsigned_square = fn(divisor) {
            if (divisor != 0) {
                u8 limit = core.div_trunc<u8>(255, divisor);
                ((divisor <= limit) == (divisor <= 15))
                    && ((divisor >= limit) == (divisor >= 16))
            } else { true }
        };
        bool(i8) signed_square = fn(divisor) {
            if (divisor < 0) {
                i8 limit = core.div_trunc<i8>(127, divisor);
                (divisor >= limit) == (divisor >= -11)
            } else { true }
        };
        bool(i16, i16) monotone = fn(first, second) {
            if (first >= 2 && first <= second) {
                i16 a = core.div_trunc<i16>(-1000, first);
                i16 b = core.div_trunc<i16>(-1000, second);
                a <= b && !(a > b)
            } else { true }
        };
        bool(u64) scaled = fn(divisor) {
            if (divisor >= 334 && divisor <= 1000) {
                u64 quotient = core.div_trunc<u64>(1000, divisor);
                u64 twice = core.mul_wrapping<u64>(quotient, 2);
                twice > quotient && core.sub_wrapping<u64>(twice, quotient) == quotient
            } else { true }
        };
        bool(i8) bitcast_band = fn(divisor) {
            if (divisor > 0) {
                i8 quotient = core.div_trunc<i8>(-100, divisor);
                u8 bits = core.bitcast<u8>(quotient);
                core.bitcast<i8>(bits) == quotient
            } else { true }
        };
        bool(u64) selects = fn(divisor) {
            if (divisor >= 334) {
                u16[3] values = [17, 19, 23];
                u64 index = core.div_trunc<u64>(1000, divisor);
                u16 observed = values[index];
                if (divisor <= 500) { observed == 23 }
                else { if (divisor <= 1000) { observed == 19 } else { observed == 17 } }
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    for name in ["unsigned", "signed", "selects", "monotone", "unsigned_square", "signed_square", "scaled", "bitcast_band"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed {name}"); };
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual {name} paths"); };
        assert!(run.pending.is_empty(), "{name}: {:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!run.returns.is_empty());
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
}

#[test]
fn varying_division_partitions_the_original_zero_and_unit_quotient_corridors() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "varying-unit-quotients.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u128, u128) unsigned = fn(left, right) {
            if (right != 0 && left <= right) {
                u128 quotient = core.div_trunc<u128>(left, right);
                u128 remainder = core.rem<u128>(left, right);
                if (left == right) { quotient == 1 && remainder == 0 }
                else { quotient == 0 && remainder == left }
            } else { true }
        };
        bool(u64) affine = fn(divisor) {
            if (divisor >= 3 && divisor <= 1000000000000) {
                u64 numerator = core.add_wrapping<u64>(core.mul_wrapping<u64>(divisor, 5), 2);
                core.div_trunc<u64>(numerator, divisor) == 5 && core.rem<u64>(numerator, divisor) == 2
            } else { true }
        };
        bool(i64) affine_negative = fn(divisor) {
            if (divisor >= 3 && divisor <= 1000000000000) {
                i64 numerator = core.sub_wrapping<i64>(core.mul_wrapping<i64>(divisor, -4), 2);
                core.div_trunc<i64>(numerator, divisor) == -4 && core.rem<i64>(numerator, divisor) == -2
            } else { true }
        };
        bool(u8, u8) remainder_pair = fn(left, right) {
            if (left <= 15 && right >= 8) {
                u8 remainder = core.rem<u8>(left, right);
                if (left >= right) { remainder == core.sub_wrapping<u8>(left, right) }
                else { remainder == left }
            } else { true }
        };
        bool(i8, i8) negative_remainders = fn(left, right) {
            if (left >= -15 && left < 0 && right <= -8) {
                i8 remainder = core.rem<i8>(left, right);
                if (left <= right) { remainder == core.sub_wrapping<i8>(left, right) }
                else { remainder == left }
            } else { true }
        };
        bool(i128) negative_three = fn(right) {
            i128 left = -24;
            if (right >= 7 && right <= 8) {
                i128 quotient = core.div_trunc<i128>(left, right);
                i128 remainder = core.rem<i128>(left, right);
                quotient == -3 && (if (right == 8) { remainder == 0 } else { remainder == -3 })
            } else { true }
        };
        bool(i128) signed = fn(right) {
            i128 left = -20;
            if (right >= 20) {
                i128 quotient = core.div_trunc<i128>(left, right);
                i128 remainder = core.rem<i128>(left, right);
                if (right == 20) { quotient == -1 && remainder == 0 }
                else { quotient == 0 && remainder == left }
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    for name in ["unsigned", "signed", "negative_three", "affine", "affine_negative", "remainder_pair", "negative_remainders"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed {name}"); };
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual {name} paths"); };
        assert!(run.pending.is_empty(), "{name}: {:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!run.returns.is_empty());
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
}

#[test]
fn division_by_a_varying_larger_magnitude_keeps_the_original_remainder() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "division.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i32, i32) observed = fn(left, right) {
            if (left >= 0 && right > left) {
                core.div_trunc<i32>(left, right) == 0 && core.rem<i32>(left, right) == left
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(value)] if row.path.fact(value) == ConditionFact::AlwaysTrue)));
}

#[test]
fn equal_symbolic_indices_select_the_same_checked_address() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "alias.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64, u64) observed = fn(i, j) {
            u8[2] entries = [11, 13];
            if (i < 2 && i == j) {
                &entries[i] == &entries[j]
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(value)] if row.path.fact(value) == ConditionFact::AlwaysTrue)));
}

#[test]
fn cross_bounds_decide_comparison_between_two_unconcretized_differences() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "relations.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u16, u16, u16, u16) observed = fn(a,b,c,d) {
            if (a > c && c >= d && d >= b) {
                core.sub_wrapping<u16>(a,b) > core.sub_wrapping<u16>(c,d)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(value)] if row.path.fact(value) == ConditionFact::AlwaysTrue)));
}

fn invalidated_rebind_source(before_invalidation: &str, extent: u64, write: u64, read: u64, invoke: &str) -> String {
    format!(r#"%%start
        bool(u64) relocated = fn(count) {{
            u8[count] bytes;
            u64 before = core.array_len(&bytes);
            {before_invalidation}
            unsafe {{
                *?u8 raw = core.alloc(3, 1, core.global_region());
                if (raw == null) {{ before == count }} else {{
                    core.invalidate(&bytes);
                    core.rebind(&bytes, raw, {extent});
                    bytes[{write}] = 42;
                    bool observed = bytes[{read}] == 42 && core.array_len(&bytes) == {extent};
                    core.free(raw, core.global_region());
                    core.invalidate(&bytes);
                    observed && before == count
                }}
            }}
        }};
        {invoke}
    %%end"#)
}

#[test]
fn explicit_invalidation_keeps_only_the_binding_needed_for_fresh_rebind() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "rebind.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), invalidated_rebind_source("", 3, 0, 0, "").into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "relocated".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(value)] if row.path.fact(value) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_rebound_checked_read_uses_the_new_extent_not_the_backing_capacity() {
    use wosy_compiler::StdlibPolicySource;
    use wosy_compiler::symbolic::ObservedCallSite;
    for (extent, valid_write) in [(1_u64, 0), (3, 1)] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "rebind-policy.w".into(), extent.to_string());
        let text = invalidated_rebind_source("bytes[1] = 11;", extent, valid_write, 1, "relocated(3);");
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let prepared = prepared.with_effective_checked_access_policy(&StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: include_str!("../../../stdlib/src/checked_access.w").into(),
            comment_categories: Vec::new(), used: Default::default(),
        }).expect("actual selected std access policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
            else { panic!("real entry"); };
        let SemanticLookup::Found(run) = &roots.main else { panic!("main partition"); };
        assert!(run.pending.is_empty(), "extent {extent}: {:?}", run.pending.iter().map(|p| (&p.root, p.point)).collect::<Vec<_>>());
        let bounds: Vec<_> = run.calls.iter().filter(|call| matches!(call.site, ObservedCallSite::CheckedAccess { .. })
            && call.activation.target.nominal().is_some_and(|t| t.template.function.name == "check_index_in_extent"))
            .map(|call| call.activation.arguments.as_slice()).collect();
        assert_eq!(bounds.len(), 3, "initial valid write, rebound valid write, rebound read");
        for (args, (index, count)) in bounds.into_iter().zip([(1, 3), (valid_write, extent), (1, extent)]) {
            assert!(matches!(args, [Value::Integer(i), Value::Integer(n)]
                if i == &Term::constant(index) && n == &Term::constant(count)));
        }
        let call = run.calls.iter().find(|c| c.activation.target.nominal().is_some_and(|t|
            t.template.function.module == (&source).into() && t.template.function.name == "relocated")).unwrap();
        let returns: Vec<_> = run.call_returns.iter().filter(|row| &row.activation == call.activation.id()).collect();
        assert_eq!(returns.len(), if extent == 1 { 1 } else { 2 }, "null allocator path returns independently");
        assert!(returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(v)] if row.path.fact(v) == ConditionFact::AlwaysTrue)));
        match (extent, engine.finish_closed_contracts(&roots).unwrap()) {
            (1, Some(ClosedContracts::FirstViolation(output))) => assert_eq!(output.stderr, "checked index outside its extent"),
            (3, Some(ClosedContracts::NoViolation)) => (),
            (_, other) => panic!("extent {extent}: {other:?}"),
        }
    }
}

#[test]
fn literal_utf8_length_is_the_byte_count_of_the_selected_ordinary_struct() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "text.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        u64() measured = fn {
            std.utf8 text = "é😀";
            text.length
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    let id = SemanticBodyId { module: (&source).into(), name: "measured".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [row] = run.returns.as_slice() else { panic!("one byte length"); };
    assert!(matches!(&row.outputs[..], [Value::Integer(value)] if value == &Term::constant(6)));
}

#[test]
fn ordinary_utf8_data_observes_literal_bytes_without_a_runtime_allocation() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "text.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        bool() measured = fn {
            std.utf8 text = "é😀";
            unsafe {
                *?u8 data = text.data;
                *?u8 second = core.offset<u8>(data, 1);
                data == text.data && data != second && data != null &&
                core.load<u8>(data) == 195 && core.load<u8>(second) == 169 &&
                text.length == 6
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    let id = SemanticBodyId { module: (&source).into(), name: "measured".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [row] = run.returns.as_slice() else { panic!("one byte sequence"); };
    assert!(matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue));
}

#[test]
fn a_symbolic_offset_reads_only_its_corresponding_literal_byte() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "text.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        bool(i64) measured = fn(i) {
            std.utf8 text = "é";
            if (i >= 0 && i < 2) {
                unsafe {
                    *?u8 pointer = core.offset<u8>(text.data, i);
                    u8 actual = core.load<u8>(pointer);
                    (i == 0 && actual == 195) || (i == 1 && actual == 169)
                }
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    let id = SemanticBodyId { module: (&source).into(), name: "measured".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 4);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn runtime_index_observation_uses_the_frozen_relation_not_the_ratio_envelope() {
    use wosy_compiler::{SemanticBindingStep, SemanticConstant};
    let source = SourceIdentity::new("project".into(), "fixture".into(), "relational-runtime-index.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64,u64) choose = fn(divisor, adjustment) {
            if (divisor >= 100 && divisor <= 140 && adjustment >= 1 && adjustment <= 2) {
                u64 reduced = core.sub_wrapping<u64>(divisor, adjustment);
                u64 dividend = core.mul_wrapping<u64>(reduced, 3);
                u64 selected = core.div_trunc<u64>(dividend, divisor);
                selected;
                99
            } else { 11 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "choose".into(),
    }).result else { panic!("one typed body"); };
    let root = Root::from(body.template_id().unwrap().clone());
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(flow) = evaluator.flow(&root) else { panic!("actual prepared flow"); };
    let (mut at, mut capture) = (None, None);
    for point in flow.edges.iter().flat_map(|edge| [edge.from, edge.to]) {
        if let SemanticFlowPoint::Install { block, item: 2 } = point {
            if let SemanticLookup::Found(binding) = evaluator.binding_install(&root, block, 2) {
                if let SemanticBindingStep::Values { primary, .. } = binding.initialization {
                    let producer = SemanticNode::Expression(primary);
                    capture = Some((SemanticFlowPoint::Leave(producer), producer));
                }
            }
        }
        let SemanticFlowPoint::Leave(SemanticNode::Expression(ordinal)) = point else { continue; };
        if let SemanticLookup::Found(op) = evaluator.operation(&root, ordinal) {
            if matches!(op.constant, Some(SemanticConstant::Integer(value)) if value == 99.into()) {
                at = Some(point);
            }
        }
    }
    assert_eq!(evaluator.runtime_exact_index(&root, None, at.expect("true tail"), capture.expect("evaluated division")),
        Some(2.into()));
}

#[test]
fn runtime_exact_index_observes_only_the_frozen_operand_on_every_arrival() {
    use wosy_compiler::{SemanticConstant, SemanticOperation};
    let source = SourceIdentity::new("project".into(), "fixture".into(), "index.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) choose = fn(i) { if (i == 7) { 99 } else { 11 } };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "choose".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let root = Root::from(body.template_id().expect("template").clone());
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("typed flow"); };
    let mut captured = None;
    let mut exact = None;
    let mut broad = None;
    for point in flow.edges.iter().flat_map(|edge| [edge.from, edge.to]) {
        let SemanticFlowPoint::Leave(node @ SemanticNode::Expression(ordinal)) = point else { continue; };
        let SemanticLookup::Found(op) = engine.operation(&root, ordinal) else { continue; };
        match (op.operation, op.constant) {
            (SemanticOperation::ReadName, _) => captured = Some((point, node)),
            (_, Some(SemanticConstant::Integer(value))) if value == 99.into() => exact = Some(point),
            (_, Some(SemanticConstant::Integer(value))) if value == 11.into() => broad = Some(point),
            _ => (),
        }
    }
    let captured = captured.expect("evaluated read");
    assert_eq!(engine.runtime_exact_index(&root, None, exact.expect("true return"), captured), Some(7.into()));
    assert_eq!(engine.runtime_exact_index(&root, None, broad.expect("false return"), captured), None);
}

#[test]
fn an_artifact_name_can_be_an_ordinary_utf8_slice_with_a_proved_static_value() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "text.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        artifact_id() declared = fn {
            std.utf8 text = "preWorker";
            unsafe {
                std.utf8 name = {.data = core.offset<u8>(text.data, 3); .length = 6;};
                core.declare_artifact(name)
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    let id = SemanticBodyId { module: (&source).into(), name: "declared".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [row] = run.returns.as_slice() else { panic!("one static name"); };
    assert!(matches!(&row.outputs[..], [Value::ArtifactId(name)] if name.as_ref() == "Worker"));
}

#[test]
fn raw_load_of_one_element_projects_the_latest_typed_array_store() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "raw-array.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        unit(*?u8, T) store_array = fn(raw, values) {
            unsafe {
                *?T view = core.pointer_cast<*?T>(raw);
                core.store<T>(view, values);
            }
        };
        generic T;
        T(*?u8) load_array = fn(raw) {
            unsafe { core.load<T>(core.pointer_cast<*?T>(raw)) }
        };
        bool() observed = fn {
            unsafe {
                *?u8 raw = core.alloc(3, 2, core.global_region());
                if (raw == null) { true } else {
                    u8[3] values = [17, 21, 29];
                    values[1] = 23;
                    store_array<u8[3]>(raw, values);
                    u8 before = core.load<u8>(core.offset<u8>(raw, 1));
                    u16 previous = load_array<u16>(raw);
                    core.store<u8>(raw, 31);
                    u16 current = load_array<u16>(raw);
                    u8 latest = core.load<u8>(raw);
                    u8 untouched = core.load<u8>(core.offset<u8>(raw, 2));
                    u8[3] restored = load_array<u8[3]>(raw);
                    u8[2] tail = load_array<u8[2]>(core.offset<u8>(raw, 1));
                    core.free(raw, core.global_region());
                    before == 23 && latest == 31 && untouched == 29
                        && ((previous == 0x1711 && current == 0x171f)
                            || (previous == 0x1117 && current == 0x1f17))
                        && restored[0] == 31 && restored[1] == 23 && restored[2] == 29
                        && tail[0] == 23 && tail[1] == 29
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_symbolic_raw_index_reads_the_selected_lane_of_a_typed_array_store() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "raw-array.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        unit(*?u8, T) store_array = fn(raw, values) {
            unsafe {
                *?T view = core.pointer_cast<*?T>(raw);
                core.store<T>(view, values);
            }
        };
        generic T;
        T(*?u8) load_array = fn(raw) {
            unsafe { core.load<T>(core.pointer_cast<*?T>(raw)) }
        };
        bool(i64, bool) observed = fn(i, replace) {
            if (i >= 0 && i < 2) {
                unsafe {
                    *?u8 raw = core.alloc(16, 4, core.global_region());
                    if (raw == null) { true } else {
                        u32[2] values = [17, 23];
                        store_array<u32[2]>(raw, values);
                        *?u32 scalar = core.pointer_cast<*?u32>(raw);
                        *?u32 lane = core.offset<u32>(scalar, i);
                        bool original = if (replace) {
                            core.store<u32>(lane, 41);
                            u32[2] restored = load_array<u32[2]>(raw);
                            if (i == 0) { restored[0] == 41 && restored[1] == 23 }
                            else { restored[0] == 17 && restored[1] == 41 }
                        } else {
                            u32 value = core.load<u32>(lane);
                            (i == 0 && value == 17) || (i == 1 && value == 23)
                        };
                        u32[4] baseline = [17, 23, 29, 31];
                        store_array<u32[4]>(raw, baseline);
                        u32[4] before = load_array<u32[4]>(raw);
                        if (replace) {
                            u32[2] middle = [41, 43];
                            store_array<u32[2]>(core.offset<u8>(raw, 4), middle);
                        };
                        u32 first = core.load<u32>(scalar);
                        u32 second = core.load<u32>(core.offset<u32>(scalar, 1));
                        u32 third = core.load<u32>(core.offset<u32>(scalar, 2));
                        u32 last = core.load<u32>(core.offset<u32>(scalar, 3));
                        u32[4] after = load_array<u32[4]>(raw);
                        u32[2] prefix = [47, 53];
                        store_array<u32[2]>(raw, prefix);
                        u32[4] newest = load_array<u32[4]>(raw);
                        core.free(raw, core.global_region());
                        original && before[0] == 17 && before[1] == 23 && before[2] == 29 && before[3] == 31
                            && first == 17 && last == 31
                            && ((replace && second == 41 && third == 43) || (!replace && second == 23 && third == 29))
                            && after[0] == first && after[1] == second && after[2] == third && after[3] == last
                            && newest[0] == 47 && newest[1] == 53 && newest[2] == third && newest[3] == last
                    }
                }
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
    assert!(!run.returns.is_empty() && run.terminal_paths.is_empty());
}

#[test]
fn strided_integer_values_preserve_source_constraints_without_enumerating() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "scaled-integers.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) observed = fn(input) {
            if (input >= -1000000000000000 && input <= 1000000000000000) {
                i64 doubled = core.mul_wrapping<i64>(2, input);
                i64 flipped = core.mul_wrapping<i64>(-3, input);
                i64 shifted = core.add_wrapping<i64>(doubled, 1);
                i64 original = core.div_trunc<i64>(doubled, 2);
                i64 residual = core.rem<i64>(doubled, 2);
                original == input && residual == 0 && doubled != 1 && shifted != 8 && (doubled >= 0 || flipped >= 0)
                    && (doubled != 4 || input == 2) && (shifted > doubled)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}


#[test]
fn scaled_wrapping_crosses_one_boundary_without_losing_residue() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U8).unwrap();
    let input = Term::variable(Variable(601));
    let path = PathCondition::default().constrain_integer(&input, 0, 255).unwrap();
    let output = PureOp::MulWrapping(ty).transfer(&path, &[
        Value::Integer(Term::constant(2)), Value::Integer(input),
    ]).expect("complete two wrapping bands");
    assert_eq!(output.values.len(), 2);
    for (path, actual) in output.values {
        let condition = PureOp::CompareIntegers(Relation::Ne).transfer(&path,
            &[actual, Value::Integer(Term::constant(255))]).expect("known odd residue");
        assert!(matches!(&condition.values[..], [(path, Value::Bool(test))]
            if path.fact(test) == ConditionFact::AlwaysTrue));
    }
}

#[test]
fn addition_preserves_a_proved_affine_relationship_between_distinct_inputs() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U8).unwrap();
    let left = Term::variable(Variable(601));
    let right = Term::variable(Variable(602));
    let independent = PathCondition::default().constrain_integer(&left, 0, 253).unwrap()
        .constrain_integer(&right, 2, 255).unwrap();
    let relation = PureOp::CompareIntegers(Relation::Eq).transfer(&independent, &[
        Value::Integer(left.translate(2)), Value::Integer(right.clone()),
    ]).unwrap();
    let [(_, Value::Bool(relation))] = relation.values.as_slice() else { panic!("exact equality"); };
    let [related]: [PathCondition; 1] = independent.refine(relation, true).try_into().ok().expect("one correlated domain");
    let args = [Value::Integer(left), Value::Integer(right)];
    assert!(PureOp::AddWrapping(ty.clone()).transfer(&independent, &args).is_none());
    let output = PureOp::AddWrapping(ty.clone()).transfer(&related, &args).expect("typed correlation");
    assert_eq!(output.values.len(), 2);
    for (path, actual) in output.values {
        let residue = PureOp::Remainder(ty.clone()).transfer(&path, &[
            actual, Value::Integer(Term::constant(2)),
        ]).expect("even results across wrap");
        assert!(matches!(residue.values.as_slice(), [(_, Value::Integer(term))]
            if term.exact_constant().is_some_and(|n| n == &num_bigint::BigInt::ZERO)));
    }
}

#[test]
fn scaled_and_unscaled_comparison_uses_the_same_original_coordinate() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U8).unwrap();
    let term = Term::variable(Variable(604));
    let path = PathCondition::default().constrain_integer(&term, 1, 100).unwrap();
    let original = Value::Integer(term);
    let doubled = PureOp::MulWrapping(ty).transfer(&path, &[
        original.clone(), Value::Integer(Term::constant(2)),
    ]).unwrap();
    let [(path, doubled)] = doubled.values.as_slice() else { panic!("one exact band"); };
    let truth = PureOp::CompareIntegers(Relation::Gt).transfer(path, &[doubled.clone(), original]).unwrap();
    assert!(matches!(truth.values.as_slice(), [(path, Value::Bool(value))]
        if path.fact(value) == ConditionFact::AlwaysTrue));
}

#[test]
fn multiplication_normalizes_a_wide_modular_coefficient_before_refining() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U128).unwrap();
    let term = Term::variable(Variable(603));
    let path = PathCondition::default().constrain_integer(&term, 0, u128::MAX).unwrap();
    let original = Value::Integer(term);
    let product = PureOp::MulWrapping(ty.clone()).transfer(&path, &[
        original.clone(), Value::Integer(Term::constant(u128::MAX)),
    ]).expect("max unsigned coefficient is modular negation");
    assert_eq!(product.values.len(), 2);
    for (path, product) in product.values {
        let identity = PureOp::AddWrapping(ty.clone()).transfer(&path, &[original.clone(), product])
            .expect("modular additive inverse");
        assert!(matches!(identity.values.as_slice(), [(_, Value::Integer(value))]
            if value.exact_constant() == Some(&num_bigint::BigInt::ZERO)));
    }
}

#[test]
fn affine_division_truncates_toward_zero_on_both_sides_of_zero() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::I16).unwrap();
    let input = Term::variable(Variable(605));
    let path = PathCondition::default().constrain_integer(&input, -100, 100).unwrap();
    let number = |n| Value::Integer(Term::constant(n));
    let doubled = PureOp::MulWrapping(ty.clone()).transfer(&path, &[Value::Integer(input.clone()), number(2)]).unwrap();
    let [(path, doubled)] = doubled.values.as_slice() else { panic!("one exact band"); };
    let odd = PureOp::AddWrapping(ty.clone()).transfer(path, &[doubled.clone(), number(1)]).unwrap();
    let [(path, odd)] = odd.values.as_slice() else { panic!("one exact odd band"); };
    let quotients = PureOp::DivTrunc(ty.clone()).transfer(path, &[odd.clone(), number(-2)]).unwrap();
    assert_eq!(quotients.values.len(), 2);
    for (path, quotient) in quotients.values {
        let negative = path.integers().bounds(&input).high.is_some_and(|n| n < num_bigint::BigInt::ZERO);
        let expected = Value::IntegerDifference(Difference::new(
            Term::constant(if negative { -1 } else { 0 }), input.clone(),
        ));
        let equality = PureOp::CompareIntegers(Relation::Eq).transfer(&path, &[quotient, expected]).unwrap();
        assert!(matches!(equality.values.as_slice(), [(path, Value::Bool(condition))]
            if path.fact(condition) == ConditionFact::AlwaysTrue));
        let remainder = PureOp::Remainder(ty.clone()).transfer(&path, &[odd.clone(), number(-2)]).unwrap();
        assert!(matches!(remainder.values.as_slice(), [(_, Value::Integer(result))]
            if result.exact_constant() == Some(&num_bigint::BigInt::from(if negative { -1 } else { 1 }))));
    }
}

#[test]
fn authored_numeric_output_preserves_the_observed_stride() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "strided-witness.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        unit(u8) observed = fn(input) {
            u8 doubled = core.mul_wrapping<u8>(input, 2);
            core.require(doubled == 255, {
                .stdout = "";
                .stderr = "odd result is impossible";
                .code = 1;
                .files = [{.path = "selected.json"; .state = {.doubled = doubled;};}];
            });
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("typed roots"); };
    let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
        else { panic!("the authored requirement is false"); };
    let [file] = output.files.as_slice() else { panic!("one authored selection"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed state"); };
    let doubled = &state["value"]["doubled"]["value"];
    assert_eq!(doubled["minimum"], 0);
    assert_eq!(doubled["maximum"], 254);
    assert_eq!(doubled["stride"], 2);
    assert!(state.get("trace").is_none());
}

#[test]
fn completion_lookup_does_not_match_a_different_activation_with_equal_arguments() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "completion-index.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(u8) identity = fn(input) { input };
        u8() observed = fn {
            u8 earlier = identity(7);
            u8 later = identity(7);
            core.add_wrapping<u8>(earlier, later)
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty());
    let [earlier, later] = run.calls.as_slice() else { panic!("two actual calls"); };
    assert_ne!(earlier.activation.id(), later.activation.id());
    assert_eq!(run.observed_call(earlier.activation.id()).map(|(index, _)| index), Some(0));
    assert_eq!(run.observed_call(later.activation.id()).map(|(index, _)| index), Some(1));
    assert!(run.observed_call(run.root_call.as_ref().unwrap().activation.id()).is_none());
    assert!(run.completed_call(0, later.activation.id()).is_none());
    assert!(run.completed_call(1, earlier.activation.id()).is_none());
    for (site, call) in [(0, earlier), (1, later)] {
        let completion = run.completed_call(site, call.activation.id()).expect("exact real completion");
        assert!(!completion.open);
        let [row] = completion.return_rows.as_slice() else { panic!("one returning lane for this activation"); };
        assert_eq!(&run.call_returns[*row].activation, call.activation.id());
    }
}

#[test]
fn place_identity_refines_the_original_symbolic_indices_not_pointer_bits() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "conditional-place.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8[2] entries = [11, 23];
        (*u8, *u8)(u64, u64) observed = fn(i, j) {
            if (i < 2 && j < 2) { &entries[i], &entries[j] }
            else { null, null }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("typed roots"); };
    assert!(roots.is_closed());
    let root = roots.additional.iter().find(|root| root.template.function.name == "observed").expect("unreached callable observed");
    let candidates = root.contexts.iter().filter_map(|context| match &context.execution {
        SemanticLookup::Found(execution) => Some(&execution.returns),
        _ => None,
    }).flatten();
    assert!(candidates.into_iter().any(|row| {
        let [left @ Value::Place(_), right @ Value::Place(_)] = row.outputs.as_slice() else { return false; };
        let Some(condition) = row.path.observed_equality_condition(left, right) else { return false; };
        row.path.fact(&condition) == ConditionFact::BothPossible
            && row.path.refine(&condition, true).iter().all(|path| path.same_observed_value(left, right))
            && row.path.refine(&condition, false).iter().all(|path| !path.same_observed_value(left, right))
    }));
}

#[test]
fn selected_std_integer_mode_runs_on_the_original_symbolic_call_stack() {
    use std::sync::atomic::AtomicBool;
    use wosy_compiler::{IntegerArithmeticKind, IntegerArithmeticMode, IntegerModeRequest,
        StdlibPolicySource, prepare_scalar_project_with_integer_policies};
    let source = SourceIdentity::new("project".into(), "fixture".into(), "mode-caller.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u16() observed = fn {
            u16 left = 2;
            u16 right = 3;
            left +@ right
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let declarations = || derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
    let policy = StdlibPolicySource {
        identity: SourceIdentity::new("project".into(), "std".into(), "integer_modes.w".into(), "selected-patch".into()),
        text: "%%start\nu8(u8, u8) wrap_add = fn(left, right) { left; right; 19 };\n%%end".into(),
        comment_categories: vec![],
        used: AtomicBool::new(false),
    };
    let missing = prepare_scalar_project(
        vec![(declarations(), vec![])], vec![source.clone()],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let effective = prepare_scalar_project_with_integer_policies(
        vec![(declarations(), vec![])], vec![source.clone()],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        &policy, &[IntegerModeRequest {
            operand: SemanticPrimitive::U16, kind: IntegerArithmeticKind::Add, mode: IntegerArithmeticMode::Wrapping,
        }],
    ).unwrap();
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    for prepared in [&missing, &effective] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
        let mut engine = PreparedExecution::new(prepared);
        let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
            else { panic!("typed root"); };
        if std::ptr::eq(prepared, &missing) {
            assert!(!run.pending.is_empty());
            assert!(run.returns.is_empty());
            continue;
        }
        assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        let [row] = run.returns.as_slice() else { panic!("one caller return"); };
        assert!(matches!(row.outputs.as_slice(), [Value::Integer(term)] if term.exact_constant() == Some(&num_bigint::BigInt::from(19))));
        assert_eq!(run.calls.len(), 2);
        let call = &run.calls[0];
        assert_eq!(&call.caller, &Root::Callable(body.template_id().unwrap().clone()));
        let target = call.activation.target.nominal().expect("prepared std target");
        assert_ne!(target.template.function.module, (&policy.identity).into());
        assert_eq!(target.template.function.module.package, policy.identity.package);
        let implementation = run.calls[1].activation.target.nominal().expect("authored policy implementation");
        let root = Root::Callable(implementation.template.clone());
        let mut reader = prepared.semantic_queries();
        let literal = policy.text.find("19").unwrap() as u32;
        let mut ordinal = 0;
        let mut anchored = false;
        while let SemanticLookup::Found(SemanticFact::OccurrenceLocation(site)) =
            reader.read(SemanticQuery::OccurrenceLocation { root: root.clone(), ordinal })
        {
            assert_eq!(site.source, policy.identity);
            anchored |= site.range == wosy_syntax::ByteSpan::new(literal, literal + 2);
            ordinal += 1;
        }
        assert!(anchored, "the remapped literal must point to the selected policy's original bytes");
        assert!(run.completed_call(0, call.activation.id()).is_some_and(|row| !row.open));
    }
}

#[test]
fn prepared_compound_modes_use_the_same_policy_and_yield_the_previous_value() {
    use std::sync::atomic::AtomicBool;
    use wosy_compiler::{SemanticAssignmentSite, StdlibPolicySource};
    use wosy_compiler::symbolic::ObservedCallSite;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "modes.w".into(), "r1".into());
    let program = parse_source(source.clone(), r#"%%start
        u16() observed = fn {
            u16 left = 2;
            left +@= 3;
            u16 previous = (left +@= 7);
            if (previous == 5) { left } else { 0 }
        };
    %%end"#.into(), &[]);
    assert!(program.diagnostics.is_empty(), "{:?}", program.diagnostics);
    let fresh = || prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(program.result.canonical_cst()), vec![])], vec![source.clone()],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let policy = StdlibPolicySource {
        identity: SourceIdentity::new("project".into(), "std".into(), "integer_modes.w".into(), "patch".into()),
        text: "%%start\nu8(u8, u8) wrap_add = fn(left, right) { core.add_wrapping<u8>(left, right) };\n%%end".into(),
        comment_categories: vec![],
        used: AtomicBool::new(false),
    };
    let prepared = fresh().with_effective_integer_policy(&policy).expect("select mode for both assignment sites");
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("typed callable"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [row] = run.returns.as_slice() else { panic!("one caller return"); };
    let exact = |value: &Value| match value {
        Value::Integer(term) => term.exact_constant().and_then(|v| u16::try_from(v).ok()),
        _ => None,
    };
    assert_eq!(row.outputs.iter().map(|value| exact(value)).collect::<Vec<_>>(), [Some(12)]);
    assert!(matches!(run.calls[0].site, ObservedCallSite::Compound { site: SemanticAssignmentSite::Block { .. }, lane: 0, .. }));
    assert!(matches!(run.calls[2].site, ObservedCallSite::Compound { site: SemanticAssignmentSite::Expression { .. }, lane: 0, .. }));
    assert!(run.completed_call(2, run.calls[2].activation.id()).is_some_and(|row| !row.open));

    // Observe both assignment forms from an ordinary fresh Build lens.
    // Before the install the previous value is frozen, and after the real
    // policy returns there is one caller edge to the continuation.
    use wosy_compiler::symbolic::RuntimeCorridorEvidence;
    let root = Root::Callable(body.template_id().unwrap().clone());
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("assignment flow"); };
    let installs: Vec<_> = flow.edges.iter().filter(|edge|
        matches!(edge.from, SemanticFlowPoint::PreviousValues(_))).copied().collect();
    assert_eq!(installs.len(), 2);
    for install in installs {
        let after: Vec<_> = flow.edges.iter().filter(|edge| edge.from == install.to).copied().collect();
        let [after] = after.as_slice() else { panic!("one assignment continuation: {after:?}"); };
        for path in [&[install][..], &[*after][..], &[install, *after][..]] {
            assert_eq!(engine.observe_runtime_corridor(&root, None, path[0].from, path),
                RuntimeCorridorEvidence::Observed, "{path:?}");
        }
    }

    let stop_on_seven = StdlibPolicySource {
        text: policy.text.replace("core.add_wrapping<u8>(left, right)",
            "if (right == 7) { core.system_panic(); }; core.add_wrapping<u8>(left, right)"),
        ..policy
    };
    let stopped = fresh().with_effective_integer_policy(&stop_on_seven).expect("selected nonreturn policy");
    let SemanticLookup::Found(body) = stopped.semantic_ordinary_body(&id).result else { panic!("stopped body"); };
    let root = Root::Callable(body.template_id().unwrap().clone());
    let mut engine = PreparedExecution::new(&stopped);
    let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("stopped flow"); };
    let mut tested = 0;
    for install in &flow.edges {
        let SemanticFlowPoint::PreviousValues(site) = install.from else { continue; };
        let after: Vec<_> = flow.edges.iter().filter(|edge| edge.from == install.to).copied().collect();
        let [after] = after.as_slice() else { panic!("one continuation"); };
        let expected = match site {
            SemanticAssignmentSite::Block { .. } => RuntimeCorridorEvidence::Observed,
            SemanticAssignmentSite::Expression { .. } => RuntimeCorridorEvidence::Impossible,
        };
        assert_eq!(engine.observe_runtime_corridor(&root, None, install.from, &[*install]), RuntimeCorridorEvidence::Observed);
        assert_eq!(engine.observe_runtime_corridor(&root, None, install.from, &[*install, *after]), expected);
        tested += 1;
    }
    assert_eq!(tested, 2);
}

#[test]
fn unfinished_main_cannot_make_a_real_callee_a_fallback_symbolic_root() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "unfinished-main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        env = extern wasm "env" { u8() read; };
        unit(u8) later = fn(value) {
            core.require(value == 7, {.stdout = ""; .stderr = "dynamic call only"; .code = 1; .files = [];});
        };
        u8 left = env.read();
        u8 right = env.read();
        u8 candidate_result = core.mul_wrapping<u8>(left, right);
        later(candidate_result);
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("typed package startup"); };
    let SemanticLookup::Found(main) = &roots.main else { panic!("actual startup"); };
    assert!(!main.pending.is_empty(), "unresolved nonlinear transfer precedes the real call");
    assert!(roots.additional.is_empty() && roots.additional_bindings.is_empty(),
        "do not replace a still-possible real call with arbitrary fallback inputs");
    assert!(engine.finish_closed_contracts(&roots).unwrap().is_none());
}

#[test]
fn a_custom_allocation_failure_uses_the_selected_closure_and_skips_initializer() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Boxed { u8 value; }
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        bool() trial = fn {
            u64 bytes_seen = 0;
            u64 alignment_seen = 0;
            u8 initializer_calls = 0;
            Allocator heap = {
                .alloc = fn(bytes, alignment) { bytes_seen = bytes; alignment_seen = alignment; null },
                .free_all = fn {},
            };
            Boxed() make = fn {
                initializer_calls = core.add_wrapping<u8>(initializer_calls, 1);
                {.value = 42}
            };
            $heap Boxed item =? make();
            &item == null && bytes_seen == 1 && alignment_seen == 1 && initializer_calls == 0
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [callback] = run.calls.as_slice() else { panic!("only the real allocator callback should run"); };
    assert!(matches!(callback.site, wosy_compiler::symbolic::ObservedCallSite::Allocation { .. }));
    assert!(run.completed_call(0, callback.activation.id()).is_some_and(|row| !row.open && row.returning == 1));
    assert!(matches!(run.returns.as_slice(), [row] if matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));

    // A real null return enters the failure continuation, not the initializer.
    // Keep the edge into materialization attached to that same observation.
    use wosy_compiler::{SemanticFlowGuard, symbolic::RuntimeCorridorEvidence};
    let root = Root::Callable(body.template_id().unwrap().clone());
    let mut runtime = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(flow) = runtime.flow(&root) else { panic!("allocator flow"); };
    let mut outcomes = Vec::new();
    for edge in &flow.edges {
        let SemanticFlowGuard::Materialized { success } = edge.guard else { continue; };
        let SemanticFlowPoint::MaterializeBinding { .. } = edge.from else { continue; };
        let inputs: Vec<_> = flow.edges.iter().filter(|before| before.to == edge.from).copied().collect();
        let [before] = inputs.as_slice() else { panic!("one entrance to the selected allocation: {inputs:?}"); };
        let expected = if success { RuntimeCorridorEvidence::Impossible } else { RuntimeCorridorEvidence::Observed };
        assert_eq!(runtime.observe_runtime_corridor(&root, None, edge.from, &[*edge]), expected);
        assert_eq!(runtime.observe_runtime_corridor(&root, None, before.from, &[*before, *edge]), expected);
        outcomes.push(success);
    }
    outcomes.sort();
    assert_eq!(outcomes, [false, true]);
}

#[test]
fn freeing_an_allocated_field_does_not_release_its_independent_parent_fields() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "owned-array-subplace-release.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit(*?u8) free; }
        struct Packet { u8[] body; u8 independent; }
        bool() trial = fn {
            bool released = false;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
                .free = fn(pointer) {
                    released = true;
                    unsafe { core.free(pointer, core.global_region()); };
                },
            };
            Packet item = {$heap .body = [7, 19]; .independent = 11;};
            bool before = item.body[1] == 19 && !released;
            unit completion = core.free(&item.body);
            completion;
            before && released && item.independent == 11
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 1);
    assert_eq!(run.terminal_paths.len(), 1);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(known)] if row.path.fact(known) == ConditionFact::AlwaysTrue)));
    assert_eq!(run.calls.iter().filter(|call| matches!(call.selector,
        wosy_compiler::SemanticInvocationTarget::Core(wosy_compiler::CoreOperationId::Free))).count(), 1);
}

#[test]
fn invalidation_and_rebind_preserve_the_actual_field_release_owner() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "owned-array-subplace-rebind.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit(*?u8) free; }
        struct Packet { u8[] body; u8 independent; }
        bool() trial = fn {
            u8 released = 0;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
                .free = fn(pointer) {
                    unsafe {
                        released = core.load<u8>(pointer);
                        core.free(pointer, core.global_region());
                    };
                },
            };
            Packet item = {$heap .body = [7, 19]; .independent = 11;};
            bool before = item.body[1] == 19 && released == 0;
            unsafe {
                *?u8 replacement = core.alloc(1, 1, core.global_region());
                if (replacement == null) {
                    core.free(&item.body);
                    before && released == 7 && item.independent == 11
                } else {
                    *?u8 previous = core.pointer_cast<*?u8>(&?item.body);
                    core.free(previous, core.global_region());
                    core.invalidate(&item.body);
                    core.store<u8>(replacement, 23);
                    core.rebind(&item.body, replacement, 1);
                    bool changed = core.array_len(&item.body) == 1 && item.body[0] == 23;
                    core.free(&item.body);
                    before && changed && released == 23 && item.independent == 11
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert_eq!(run.terminal_paths.len(), 1);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(known)] if row.path.fact(known) == ConditionFact::AlwaysTrue)));
    assert_eq!(run.calls.iter().filter(|call| matches!(call.selector,
        wosy_compiler::SemanticInvocationTarget::Core(wosy_compiler::CoreOperationId::Free))).count(), 2);
}

#[test]
fn freeing_the_direct_field_of_an_already_backed_parent_keeps_that_parent_live() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "owned-field-in-backed-parent-release.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit(*?u8) free; }
        struct Packet { u8[] body; u8 independent; }
        bool() trial = fn {
            u8 released = 0;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
                .free = fn(pointer) {
                    released = core.add_wrapping<u8>(released, 1);
                    unsafe { core.free(pointer, core.global_region()); };
                },
            };
            $heap Packet item =? {$heap .body = [7, 19]; .independent = 11;};
            if (&item == null) { released == 0 } else {
                bool before = item.body[1] == 19 && released == 0;
                core.free(&item.body);
                bool independent = released == 1 && item.independent == 11;
                core.free(&item);
                before && independent && released == 2
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert_eq!(run.terminal_paths.len(), 1);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(known)] if row.path.fact(known) == ConditionFact::AlwaysTrue)));
    assert_eq!(run.calls.iter().filter(|call| matches!(call.selector,
        wosy_compiler::SemanticInvocationTarget::Core(wosy_compiler::CoreOperationId::Free))).count(), 2);
}

#[test]
fn named_callable_fields_load_from_the_live_backing_version() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "callable-raw-record-field.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Owner { *?u8(u64, u64) alloc; unit(*?u8) free; }
        struct Boxed { u8(u8) apply; }
        u8(u8) first = fn(n) { core.add_wrapping<u8>(n, 1) };
        u8(u8) second = fn(n) { core.add_wrapping<u8>(n, 2) };
        bool() trial = fn {
            Owner heap = {
                .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
                .free = fn(pointer) { unsafe { core.free(pointer, core.global_region()); }; },
            };
            $heap Boxed item =? {.apply = first;};
            if (&item == null) { true } else {
                u8 original = item.apply(7);
                item.apply = second;
                u8 changed = item.apply(7);
                core.free(&item);
                original == 8 && changed == 9
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed callable fixture"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("real trial"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(known)] if row.path.fact(known) == ConditionFact::AlwaysTrue)));
    let calls = run.calls.iter().filter(|call| matches!(call.selector,
        wosy_compiler::SemanticInvocationTarget::Field { .. })).filter_map(|call|
            call.activation.target.nominal().map(|target| target.template.function.name.as_str()))
        .collect::<Vec<_>>();
    assert_eq!(calls, ["first", "second"], "freeze the actual selected ABI/callback before each argument list");
}

#[test]
fn a_backed_allocator_uses_its_actual_typed_record_and_byte_version() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-backed-record-owner.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Owner { *?u8(u64, u64) alloc; unit(*?u8) free; }
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        bool() trial = fn {
            *?u8 region_bytes = null;
            Owner outer = {
                .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
                .free = fn(pointer) { unsafe { core.free(pointer, core.global_region()); }; },
            };
            $outer Allocator heap =? {
                .alloc = fn(size, align) { unsafe {
                    region_bytes = core.alloc(size, align, core.global_region());
                    region_bytes
                } };
                .free_all = fn { unsafe { core.free(region_bytes, core.global_region()); }; },
            };
            if (&heap == null) { true } else {
                $heap u8[] bytes =? [7, 19];
                bool result = if (&bytes == null) { region_bytes == null } else { bytes[1] == 19 };
                core.free_all(heap);
                core.free(&heap);
                result
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("real trial"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 3);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(known)] if row.path.fact(known) == ConditionFact::AlwaysTrue)));
    let backed = run.calls.iter().filter_map(|call| {
        let owner = run.observed_allocator_slot(call.activation.id())?;
        owner.backing_version.as_ref().map(|_| (call, owner))
    }).collect::<Vec<_>>();
    let allocation = backed.iter().find(|(call, _)| matches!(call.site,
        wosy_compiler::symbolic::ObservedCallSite::Allocation { .. })).expect("actual raw-backed allocator callback").1;
    let mut retires = 0;
    for (actual, receiver) in backed {
        if matches!(actual.selector, wosy_compiler::SemanticInvocationTarget::Core(wosy_compiler::CoreOperationId::FreeAll)) {
            assert_eq!((&receiver.cell, &receiver.version, &receiver.backing_version),
                (&allocation.cell, &allocation.version, &allocation.backing_version));
            retires += 1;
        }
    }
    assert_eq!(retires, 2, "real callback on both inner allocation outcomes");
}

#[test]
fn free_all_retires_the_live_region_even_when_its_callback_does_not_release_raw_bytes() {
    for field_member in [false, true] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "region-retirement-receipts.w".into(), "r1".into());
        let text = r#"%%start
            struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
            unit() marker = fn {};
            bool() trial = fn {
                Allocator heap = {
                    .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
                    .free_all = fn {};
                };
                $heap u8[] bytes =? [4, 19];
                bool result = if (&bytes == null) { true } else { bytes[1] == 19 };
                marker();
                core.free_all(heap);
                marker();
                result
            };
        %%end"#;
        let text = if field_member {
            text.replace("unit() marker = fn {};", "struct Packet { u8[] body; } unit() marker = fn {};")
                .replace("$heap u8[] bytes =? [4, 19];", "Packet item = {$heap .body = [4, 19];};")
                .replace("if (&bytes == null) { true } else { bytes[1] == 19 }", "item.body[1] == 19")
        } else { text.to_owned() };
        let parsed = parse_source(source.clone(), text, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: "trial".into(),
        }).result else { panic!("typed allocator fixture"); };
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("real trial"); };
        assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        let returns = if field_member { 1 } else { 2 };
        assert_eq!(run.returns.len(), returns);
        assert_eq!(run.terminal_paths.len(), usize::from(field_member));
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
            [Value::Bool(known)] if row.path.fact(known) == ConditionFact::AlwaysTrue)));
        let markers = run.calls.iter().filter(|call| call.activation.target.nominal().is_some_and(|target|
            target.template.function.name == "marker")).collect::<Vec<_>>();
        let first_ordinal = markers.iter().map(|call| call.site.source_ordinal()).min().unwrap();
        let before = markers.iter().copied().filter(|call| call.site.source_ordinal() == first_ordinal).collect::<Vec<_>>();
        let after = markers.iter().copied().filter(|call| call.site.source_ordinal() != first_ordinal).collect::<Vec<_>>();
        assert_eq!((before.len(), after.len()), (returns, returns));
        let mut retired = 0;
        for after in after {
            let after = after.activation.entry_memory();
            let mut matching = before.iter().map(|call| call.activation.entry_memory())
                .filter(|before| after.changes_since(before).is_some());
            let before = matching.next().expect("same actual caller memory lineage");
            assert!(matching.next().is_none());
            assert_eq!(after.changes_since(before).unwrap().count(), 0, "do not fabricate a raw free");
            retired += usize::from(!after.preserves_entry_cells(before));
        }
        assert_eq!(retired, 1, "only the branch with a real successful region member lost typed authority");
    }
}

#[test]
fn successful_custom_array_initialization_uses_returned_backing_bytes() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-array.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        bool() trial = fn {
            *?u8 backing = null;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe {
                    backing = core.alloc(size, align, core.global_region());
                    backing
                } },
                .free_all = fn { unsafe { core.free(backing, core.global_region()); }; },
            };
            $heap u8[] bytes =? [4, 9];
            bool ok = if (&bytes == null) { backing == null } else { unsafe {
                core.store<u8>(backing, 23);
                bool result = bytes[0] == 23 && bytes[1] == 9 && core.array_len(&bytes) == 2;
                core.invalidate(&bytes);
                result
            } };
            core.free_all(if (true) { heap } else { heap });
            ok
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2, "classify the actual raw allocator's null and non-null outcomes");
    let allocation = run.calls.iter().find(|call| matches!(call.site,
        wosy_compiler::symbolic::ObservedCallSite::Allocation { .. })).expect("actual allocation");
    let slot = run.observed_allocator_slot(allocation.activation.id()).expect("owned allocator storage");
    let cleanups = run.calls.iter().filter(|call| call.selector == wosy_compiler::SemanticInvocationTarget::Core(
        wosy_compiler::CoreOperationId::FreeAll)).collect::<Vec<_>>();
    assert!(!cleanups.is_empty());
    for actual in cleanups {
        let receiver = run.observed_allocator_slot(actual.activation.id()).expect("actual FreeAll source");
        assert_eq!((&slot.cell, &slot.version), (&receiver.cell, &receiver.version));
        assert_ne!(slot.operand, receiver.operand, "keep two separately evaluated occurrences");
        assert_eq!(slot.source, slot.operand);
        assert_ne!(receiver.source, receiver.operand, "record the actual selected leaf of the conditional");
    }
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_checked_free_uses_the_allocator_owner_frozen_at_materialization() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-rebind.w".into(), "r1".into());
    let direct = r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit(*?u8) free; }
        bool() trial = fn {
            u8 released_by = 0;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
                .free = fn(pointer) {
                    released_by = 7;
                    unsafe { core.free(pointer, core.global_region()); };
                },
            };
            $heap u8[] bytes =? [4, 9];
            if (&bytes == null) { released_by == 0 } else {
                heap = {
                    .alloc = fn(_, _) { null },
                    .free = fn(pointer) { pointer; released_by = 19; },
                };
                unsafe { core.free(&bytes); };
                released_by == 7
            }
        };
    %%end"#;
    let raw_free = "unsafe { core.free(pointer, core.global_region()); };";
    assert_eq!(direct.matches(raw_free).count(), 1);
    for nested in [false, true] {
        let text = if nested {
            direct.replace(raw_free, "release_backing(pointer);").replace(
                "        bool() trial = fn {",
                &format!("        unit(*?u8) release_backing = fn(pointer) {{ {raw_free} }};\n        bool() trial = fn {{"),
            )
        } else { direct.to_owned() };
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: "trial".into(),
        }).result else { panic!("typed allocator fixture"); };
        let mut eval = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual trial flow"); };
        assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        assert_eq!(run.returns.len(), 2);
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
            [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));

        use wosy_compiler::symbolic::{CellState, MemoryChangeKind, ObservedCallSite, SymbolicPlace};

        let allocation = run.calls.iter().find(|call| matches!(call.site, ObservedCallSite::Allocation { .. }))
            .expect("actual allocator callback");
        let mut allocated = run.call_returns.iter()
            .filter(|row| &row.activation == allocation.activation.id())
            .filter_map(|row| match row.outputs.as_slice() {
                [Value::Place(SymbolicPlace::Raw { allocation, .. })] => Some((row, allocation)),
                _ => None,
            });
        let (successful_return, backing) = allocated.next().expect("actual non-null allocator return");
        assert!(allocated.next().is_none());
        let [declined_return] = run.call_returns.iter()
            .filter(|row| &row.activation == allocation.activation.id()
                && matches!(row.outputs.as_slice(), [Value::Null]))
            .collect::<Vec<_>>()[..]
        else { panic!("the same allocator activation has one explicit null return"); };
        assert!(declined_return.memory.observe(backing).is_none(),
            "a null callback result does not create the successful return's backing cell");
        assert!(matches!(successful_return.memory.observe(backing).unwrap().state,
            CellState::Initialized(Value::RawAllocation(_))));

        let free = run.calls.iter().find(|call| {
            matches!(&call.activation.arguments[..],
                [Value::Place(SymbolicPlace::Raw { allocation, .. })] if allocation == backing)
                && call.selector == wosy_compiler::SemanticInvocationTarget::Core(wosy_compiler::CoreOperationId::Free)
        }).expect("the retained callback frees the very allocation returned earlier");
        if nested {
            let relay = run.calls.iter().find(|call| call.activation.target.nominal().is_some_and(|target|
                target.template.function.name == "release_backing")).expect("actual nested release relay");
            // The checked free dispatch invokes the frozen callback; the raw
            // free inside the relay is an immediate operation in its memory.
            assert_eq!(relay.parent_activation.as_ref(), Some(free.activation.id()));
            assert!(matches!(&relay.activation.arguments[..],
                [Value::Place(SymbolicPlace::Raw { allocation, .. })] if allocation == backing));
            let relay_return = run.call_returns.iter().find(|row| &row.activation == relay.activation.id())
                .expect("nested release relay returned");
            let relay_releases = relay_return.memory.changes_since(relay.activation.entry_memory())
                .expect("relay's memory lineage")
                .filter(|change| &change.cell == backing && change.kind == MemoryChangeKind::Release)
                .count();
            assert_eq!(relay_releases, 1);
        }
        let release_return = run.call_returns.iter().find(|row| &row.activation == free.activation.id())
            .expect("physical free returned");
        let releases = release_return.memory.changes_since(free.activation.entry_memory())
            .expect("same activation's memory lineage")
            .filter(|change| &change.cell == backing && change.kind == MemoryChangeKind::Release)
            .count();
        assert_eq!(releases, 1);
        assert_eq!(run.returns.iter().filter(|row| row.memory.observe(backing)
            .is_some_and(|cell| matches!(&cell.state, CellState::Released))).count(), 1,
            "only the successful allocation's caller exit has the actual released cell");
    }
}

#[test]
fn a_symbolically_sized_raw_allocation_covers_its_last_correlated_element() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "scaled-allocation.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) checked = fn(count) {
            if (count == 0 || count > 1000000000) { true } else { unsafe {
                u64 size = core.mul_wrapping<u64>(count, 4);
                *?u8 base = core.alloc(size, 4, core.global_region());
                if (base == null) { true } else {
                    *?u32 typed = core.pointer_cast<*?u32>(base);
                    *?u32 tail = core.offset<u32>(typed, core.bitcast<i64>(core.sub_wrapping<u64>(count, 1)));
                    core.store<u32>(tail, 181);
                    bool observed = core.load<u32>(tail) == 181;
                    core.free(base, core.global_region());
                    observed
                }
            } }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "checked".into(),
    }).result else { panic!("typed raw extent fixture"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual checked flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.len() >= 3, "include the bypass, explicit null and successful allocation");
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn custom_generated_array_keeps_symbolic_extent_and_aliases_its_raw_backing() {
    struct FactoryGate;
    impl RegionInputs for FactoryGate {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_generator(&self, target: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool {
            target.template.function.name == "factory"
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "generated-allocator.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        u64(u64) factory = fn(index) { index };
        bool(u64) checked = fn(count) {
            if (count == 0 || count > 100000000) { true } else {
                *?u8 backing = null;
                Allocator heap = {
                    .alloc = fn(size, align) { unsafe {
                        backing = core.alloc(size, align, core.global_region());
                        backing
                    } },
                    .free_all = fn { unsafe { core.free(backing, core.global_region()); }; },
                };
                $heap u64[] generated =? [factory; count];
                bool ok = if (&generated == null) { backing == null } else { unsafe {
                    u64 tail = core.sub_wrapping<u64>(count, 1);
                    *?u64 raw = core.offset<u64>(core.pointer_cast<*?u64>(backing), core.bitcast<i64>(tail));
                    bool same = core.load<u64>(raw) == tail && generated[tail] == tail;
                    core.store<u64>(raw, 181);
                    bool reflected = generated[tail] == 181 && core.array_len(&generated) == count;
                    core.invalidate(&generated);
                    same && reflected
                } };
                core.free_all(heap);
                ok
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "checked".into(),
    }).result else { panic!("typed generated allocator fixture"); };
    let mut eval = PreparedExecution::new(&prepared);
    let ty = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (input_path, count) = ty.constrain_input(&PathCondition::default(), Variable(606)).unwrap();
    let SemanticLookup::Found(run) = eval.partition_callable_with_inputs(
        &Root::Callable(body.template_id().unwrap().clone()), input_path,
        Arc::from([RegionInput::Ready(Value::Integer(count))]), &mut FactoryGate,
    ) else { panic!("actual checked flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.iter().any(|row| row.trace.steps().iter().any(|event| matches!(event, TraceStep::ExactGenerator { .. }))));
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_custom_record_keeps_its_actual_backing_across_checked_and_raw_observations() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-record.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Boxed { u8 flag; u32 count; }
        struct Allocator { *?u8(u64, u64) alloc; unit(*?u8) free; }
        bool() trial = fn {
            *?u8 backing = null;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe {
                    backing = core.alloc(size, align, core.global_region());
                    backing
                } },
                .free = fn(pointer) { unsafe { core.free(pointer, core.global_region()); }; },
            };
            $heap Boxed item =? {.flag = 4; .count = 9;};
            if (&item == null) { backing == null } else { unsafe {
                core.store<u8>(backing, 23);
                bool first = item.flag == 23 && item.count == 9;
                item = {.flag = 24; .count = 42;};
                item.flag = 25;
                *?u8 raw_field = &?item.flag;
                bool second = raw_field == backing && core.load<u8>(raw_field) == 25 && item.count == 42;
                core.free(&item);
                first && second
            } }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_checked_address_of_a_fixed_field_uses_the_actual_record_backing() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-fixed-field-address.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Boxed { u8 flag; u8[2] bytes; }
        struct Allocator { *?u8(u64, u64) alloc; unit(*?u8) free; }
        bool() trial = fn {
            *?u8 backing = null;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe {
                    backing = core.alloc(size, align, core.global_region());
                    backing
                } },
                .free = fn(pointer) { unsafe { core.free(pointer, core.global_region()); }; },
            };
            $heap Boxed item =? {.flag = 4; .bytes = [7, 19];};
            if (&item == null) { backing == null } else {
                *u8 lane = &item.bytes[1];
                u64 extent = core.array_len(&item.bytes);
                bool correct = extent == 2 && lane != null && *lane == 19 && item.bytes[0] == 7;
                core.free(&item);
                correct
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| {
        let selected = match row.point {
            wosy_compiler::SemanticFlowPoint::Execute(wosy_compiler::SemanticNode::Expression(ordinal)) =>
                Some((eval.operation(&row.root, ordinal), eval.location(&row.root, ordinal))),
            _ => None,
        };
        (&row.root, row.point, selected)
    }).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_symbolic_checked_field_coordinate_uses_the_same_typed_backing_lane() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-symbolic-fixed-field-address.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Boxed { u8 flag; u8[2] bytes; }
        struct Allocator { *?u8(u64, u64) alloc; unit(*?u8) free; }
        bool(u64) trial = fn(index) {
            *?u8 backing = null;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe {
                    backing = core.alloc(size, align, core.global_region());
                    backing
                } },
                .free = fn(pointer) { unsafe { core.free(pointer, core.global_region()); }; },
            };
            $heap Boxed item =? {.flag = 4; .bytes = [19, 19];};
            if (&item == null) { backing == null } else {
                bool correct = if (index < 2) {
                    *u8 lane = &item.bytes[index];
                    lane != null && *lane == 19
                } else { true };
                core.free(&item);
                correct
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| {
        let selected = match row.point {
            wosy_compiler::SemanticFlowPoint::Execute(wosy_compiler::SemanticNode::Expression(ordinal)) =>
                Some((eval.operation(&row.root, ordinal), eval.location(&row.root, ordinal))),
            _ => None,
        };
        (&row.root, row.point, selected)
    }).collect::<Vec<_>>());
    assert!(run.returns.len() >= 3);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_custom_fixed_array_reads_and_writes_the_frozen_backing_lane() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-fixed-array.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit(*?u8) free; }
        bool() trial = fn {
            *?u8 backing = null;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe {
                    backing = core.alloc(size, align, core.global_region());
                    backing
                } },
                .free = fn(pointer) { unsafe { core.free(pointer, core.global_region()); }; },
            };
            $heap u8[2] item =? [4, 9];
            if (&item == null) { backing == null } else { unsafe {
                core.store<u8>(backing, 23);
                bool first = item[0] == 23 && item[1] == 9;
                item[0] = 25;
                bool second = core.load<u8>(backing) == 25 && item[1] == 9;
                core.free(&item);
                first && second
            } }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn rank_refinement_enables_exact_negation_and_preserves_signed_zero() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "float-negate.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f64) checked = fn(value) {
            if (value == 2.0) {
                -value < 0.0
            } else {
                if (core.bitcast<u64>(value) == 0) {
                    core.bitcast<u64>(-value) == 9223372036854775808
                } else {
                    true
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "checked".into(),
    }).result else { panic!("typed float test"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual float flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.len() >= 3);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn rebinding_replaces_the_address_without_discarding_the_allocator_owner() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocator-rebind-owner.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit(*?u8) free; }
        bool(bool) trial = fn(manually_invalidated) {
            u8 released_by = 0;
            Allocator heap = {
                .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } },
                .free = fn(pointer) {
                    unsafe {
                        released_by = core.load<u8>(pointer);
                        core.free(pointer, core.global_region());
                    };

                },
            };
            $heap u8[] bytes =? [4, 9];
            if (&bytes == null) { released_by == 0 } else {
                heap = {
                    .alloc = fn(_, _) { null },
                    .free = fn(pointer) { pointer; released_by = 19; },
                };
                unsafe {
                    *?u8 previous = core.pointer_cast<*?u8>(&?bytes);
                    *?u8 replacement = core.alloc(3, 1, core.global_region());
                    if (replacement == null) {
                        core.free(&bytes);
                        released_by == 4
                    } else {
                        core.free(previous, core.global_region());
                        if (manually_invalidated) { core.invalidate(&bytes); };
                        core.store<u8>(replacement, 11);
                        core.rebind(&bytes, replacement, 3);
                        core.free(&bytes);
                        released_by == 11
                    }
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "trial".into(),
    }).result else { panic!("typed allocator fixture"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual trial flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 4);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn selected_match_receipts_keep_the_installed_borrowed_payload_in_the_same_row() {
    use wosy_compiler::symbolic::{CellState, OperandObservationId, RegionMatchObservation, SymbolicPlace};
    #[derive(Default)]
    struct CaseObserver(Vec<(OperandObservationId, u32)>);
    impl RegionInputs for CaseObserver {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn wants_match_observation(&self, _: &Root, _: usize) -> bool { true }
        fn observe_match(&mut self, matched: RegionMatchObservation<'_>) {
            assert_eq!(matched.owner.name, "Mark");
            let [(_, cell)] = matched.bindings else { panic!("one typed payload"); };
            let Some(CellState::Initialized(Value::Place(SymbolicPlace::Payload {
                source, owner, tag, position,
            }))) = matched.memory.observe(cell).map(|cell| cell.state) else { panic!("borrowed payload location"); };
            assert_eq!(owner, matched.owner);
            assert_eq!(*tag, matched.tag);
            assert_eq!(*position, 0);
            assert!(matches!((source.as_ref(), matched.source),
                (SymbolicPlace::Cell(actual), Some(SymbolicPlace::Cell(original))) if actual == original));
            assert!(matched.observations.has_operand_observation(matched.id));
            self.0.push((matched.id.clone(), matched.tag));
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "match-receipt.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        enum Mark { low(u8); high(u8); }
        u8(u8) inspected = fn(value) {
            Mark item = if (value < 10) { Mark::low(value) } else { Mark::high(value) };
            match (&item) {
                low(payload) { *payload }
                high(payload) { *payload }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "inspected".into(),
    }).result else { panic!("typed match root"); };
    let mut eval = PreparedExecution::new(&prepared);
    let mut observer = CaseObserver::default();
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable_with_inputs(body.template_id().unwrap(), &mut observer)
        else { panic!("actual inspected flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(observer.0.len(), 2);
    assert_ne!(observer.0[0].1, observer.0[1].1);
    assert_eq!(run.returns.len(), 2);
    for row in &run.returns {
        assert_eq!(observer.0.iter().filter(|(id, _)| row.observations.has_operand_observation(id)).count(), 1);
    }
}

#[test]
fn nested_record_reconstruction_preserves_the_real_raw_field_overlay() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "nested-raw-record.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Header { u8 code; u32 count; }
        struct Envelope { u8 version; Header info; u8 tail; }
        bool() overlay_read = fn {
            unsafe {
                *?u8 raw = core.alloc(core.size_of<Envelope>(), core.align_of<Envelope>(), core.global_region());
                if (raw == null) { true } else {
                    *?Envelope view = core.pointer_cast<*?Envelope>(raw);
                    Envelope initial = {.version = 9; .info = {.code = 19; .count = 305419896;}; .tail = 7;};
                    core.store<Envelope>(view, initial);
                    *?Header nested = &?(*view).info;
                    core.store<u32>(&?(*nested).count, 31);
                    Envelope updated = core.load<Envelope>(view);
                    core.free(raw, core.global_region());
                    updated.version == 9 && updated.info.code == 19 && updated.info.count == 31 && updated.tail == 7
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "overlay_read".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = engine.partition_symbolic_callable(body.template_id().expect("template"))
        else { panic!("typed root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(condition)] if row.path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn ieee_negation_and_signed_bits_use_one_origin_across_the_full_finite_domain() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "float-reflect.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f64) checked = fn(value) {
            f64 reflected = -value;
            u64 original = core.bitcast<u64>(value);
            u64 flipped = core.bitcast<u64>(reflected);
            u64 roundtrip = core.bitcast<u64>(-reflected);
            f64 restored = core.bitcast<f64>(flipped);
            roundtrip == original && flipped == (original ^ 9223372036854775808)
                && core.bitcast<u64>(restored) == flipped
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "checked".into(),
    }).result else { panic!("typed float root"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual float flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.len() >= 2);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn uncertain_pointer_aliasing_does_not_erase_the_concrete_null_paths() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "opaque-null-comparison.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(*?u8,*?u8) raw_equal = fn(a,b) { a == b };
        bool(*u8,*u8) checked_equal = fn(a,b) { a == b };
        bool(*?u8,*?u8,*?u8) raw_transitive = fn(first,second,third) {
            if (first == second && second == third) { first == third } else { true }
        };
        bool(*u8) compare_to_live_cell = fn(a) {
            u8 cell = 7;
            a != &cell
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    for (name, raw) in [("raw_equal", true), ("checked_equal", false)] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("real typed comparison {name}"); };
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual opaque operands"); };
        let entry = run.root_call.as_ref().expect("original typed call");
        let [left, right] = entry.activation.arguments.as_slice() else { panic!("two opaque values"); };
        let nullity = |path: &PathCondition, value: &Value| {
            let equals = path.observed_equality_condition(value, &Value::Null).expect("observed nullity");
            path.fact(&equals)
        };
        assert_eq!(run.returns.len(), if raw { 4 } else { 3 });
        for row in run.returns {
            let [Value::Bool(result)] = &row.outputs[..] else { panic!("one Bool"); };
            let left_null = nullity(&row.path, left);
            let right_null = nullity(&row.path, right);
            if left_null == ConditionFact::AlwaysFalse && right_null == ConditionFact::AlwaysFalse {
                assert!(raw, "no checked referent identity was supplied");
                assert_eq!(row.path.fact(result), ConditionFact::BothPossible);
                let [equal]: [PathCondition; 1] = row.path.refine(result, true).try_into().ok().expect("one equality slice");
                let projected = equal.project_input_out(left).expect("project both pieces of the same raw binder");
                assert_eq!(nullity(&projected, left), ConditionFact::BothPossible);
                assert_eq!(nullity(&projected, right), ConditionFact::AlwaysFalse);
                assert!(projected.observed_equality_condition(left, right).is_none());
            } else {
                assert!(left_null == ConditionFact::AlwaysTrue || right_null == ConditionFact::AlwaysTrue);
                assert_eq!(row.path.fact(result), if left_null == right_null { ConditionFact::AlwaysTrue } else { ConditionFact::AlwaysFalse });
            }
        }
        if raw {
            assert!(run.pending.is_empty());
        } else {
            let [unresolved] = run.pending.as_slice() else { panic!("only the unresolved nonnull checked aliases"); };
            assert_eq!(nullity(&unresolved.path, left), ConditionFact::AlwaysFalse);
            assert_eq!(nullity(&unresolved.path, right), ConditionFact::AlwaysFalse);
        }
    }
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "raw_transitive".into(),
    }).result else { panic!("typed transitivity"); };
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("real raw pointer operands"); };
    assert!(run.pending.is_empty() && run.returns.len() > 1);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)), "there is no fabricated independent alias Boolean");
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "compare_to_live_cell".into(),
    }).result else { panic!("comparison with an actual live address"); };
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual live address and an opaque pointer"); };
    let [row] = run.returns.as_slice() else { panic!("only the known null operand returns"); };
    assert!(matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue));
    let [unresolved] = run.pending.as_slice() else { panic!("the nonnull operand has unknown aliasing"); };
    let value = &run.root_call.as_ref().unwrap().activation.arguments[0];
    let nullity = unresolved.path.observed_equality_condition(value, &Value::Null).unwrap();
    assert_eq!(unresolved.path.fact(&nullity), ConditionFact::AlwaysFalse);

    let mut ids = EvaluationIds::default();
    let boundary = ids.input_boundary();
    let raw_type = SemanticType::RawPointer(Box::new(SemanticType::Primitive(SemanticPrimitive::U8)));
    let ambient = PathCondition::default();
    let [(path, input)]: [(PathCondition, Value); 1] = evaluator.typed_value_partitions(&raw_type, &ambient, &mut ids)
        .unwrap().try_into().ok().expect("one typed raw binder");
    let is_null = path.observed_equality_condition(&input, &Value::Null).unwrap();
    let [restricted]: [PathCondition; 1] = path.refine(&is_null, false).try_into().ok().unwrap();
    let (projected, _) = PlaceObservations::default().project_quantified_input_out(&restricted, &input, &boundary)
        .expect("forget the authorized raw binder");
    assert!(projected.covers(&ambient) && ambient.covers(&projected));
    assert!(PlaceObservations::default().project_quantified_input_out(&restricted, &input, &ids.input_boundary()).is_none());
}

#[test]
fn pointer_casts_preserve_null_without_inventing_an_opaque_referent() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "opaque-pointer-casts.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(*?u8) recover_shared = fn(pointer) {
            unsafe { *u8 checked = core.pointer_cast<*u8>(pointer); checked == null }
        };
        bool(*?u8) recover_exclusive = fn(pointer) {
            unsafe { *!u8 checked = core.pointer_cast<*!u8>(pointer); checked == null }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    for name in ["recover_shared", "recover_exclusive"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed pointer cast {name}"); };
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual opaque pointer input"); };
        let [argument] = &run.root_call.as_ref().unwrap().activation.arguments[..] else { panic!("typed opaque value"); };
        let [returned] = run.returns.as_slice() else { panic!("the exact null cast returns"); };
        assert!(returned.path.same_observed_value(argument, &Value::Null));
        assert!(matches!(&returned.outputs[..], [Value::Bool(test)] if returned.path.fact(test) == ConditionFact::AlwaysTrue));
        let [unresolved] = run.pending.as_slice() else { panic!("no authority about the nonnull cast"); };
        let is_null = unresolved.path.observed_equality_condition(argument, &Value::Null).unwrap();
        assert_eq!(unresolved.path.fact(&is_null), ConditionFact::AlwaysFalse);
    }
}

#[test]
fn raw_free_distinguishes_null_noop_from_an_unknown_owner() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "opaque-free.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(*?u8) release = fn(pointer) {
            unsafe { core.free(pointer,core.global_region()); 7 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "release".into(),
    }).result else { panic!("typed release"); };
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual raw pointer input"); };
    let [argument] = &run.root_call.as_ref().unwrap().activation.arguments[..] else { panic!("typed opaque value"); };
    let [returned] = run.returns.as_slice() else { panic!("null no-op returns"); };
    assert!(returned.path.same_observed_value(argument, &Value::Null));
    assert!(matches!(&returned.outputs[..], [Value::Integer(value)] if value == &Term::constant(7)));
    let [unresolved] = run.pending.as_slice() else { panic!("nonnull owner is unproved"); };
    let is_null = unresolved.path.observed_equality_condition(argument, &Value::Null).unwrap();
    assert_eq!(unresolved.path.fact(&is_null), ConditionFact::AlwaysFalse);
}

#[test]
fn an_ordinary_foreign_boundary_does_not_treat_opaque_raw_inputs_as_null() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "extern-null-input.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        env = extern wasm "env" { *?u8() address; u8(*?u8) examine; };
        u8() guarded = fn {
            *?u8 pointer = env.address();
            if (pointer == null) { env.examine(pointer) } else { 0 }
        };
        u8() unfiltered = fn {
            *?u8 pointer = env.address();
            env.examine(pointer)
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut eval = PreparedExecution::new(&prepared);
    for (name, classified) in [("guarded", true), ("unfiltered", false)] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed foreign boundary"); };
        let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual ordinary root"); };
        assert_eq!(run.pending.is_empty(), classified, "{name}");
        assert_eq!(run.calls.len(), 2, "{name}: preserve the reached external call");
        let examination = &run.calls[1];
        let completion = run.completed_call(1, examination.activation.id()).expect("observed boundary");
        assert_eq!(completion.open, !classified);
        if classified {
            let [argument] = &examination.activation.arguments[..] else { panic!("one real argument"); };
            assert!(examination.activation.entry_path.same_observed_value(argument, &Value::Null));
            assert_eq!(run.terminal_paths.len(), 2);
            assert!(run.returns.iter().any(|row| matches!(&row.outputs[..], [Value::Integer(value)]
                if row.path.integers().bounds(value).high == Some(255.into()))));
        } else {
            let [argument] = &examination.activation.arguments[..] else { panic!("one real argument"); };
            let [result] = completion.return_rows.as_slice() else { panic!("the exact null slice still returns"); };
            assert!(run.call_returns[*result].path.same_observed_value(argument, &Value::Null));
            let [unresolved] = run.pending.as_slice() else { panic!("the remaining non-null effects are open"); };
            let is_null = unresolved.path.observed_equality_condition(argument, &Value::Null).unwrap();
            assert_eq!(unresolved.path.fact(&is_null), ConditionFact::AlwaysFalse);
            assert_eq!(completion.terminating, 1, "the non-null slice is not called non-returning");
        }
    }
}

#[test]
fn an_ordinary_external_raw_result_keeps_null_and_nonnull_as_the_same_opaque_value() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "extern-raw-result.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        env = extern wasm "env" { *?u8() read; };
        bool() inspected = fn {
            *?u8 pointer = env.read();
            if (pointer == null) { pointer == null } else { pointer != null }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "inspected".into(),
    }).result else { panic!("typed ordinary extern root"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual ordinary foreign boundary"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.terminal_paths.len(), 1);
    assert_eq!(run.returns.len(), 2);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn distinct_live_raw_allocations_compare_distinct_at_their_interior_bytes() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "disjoint-live-raw.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        bool() inspected = fn { unsafe {
            std.utf8 text = "é";
            *?u8 first = core.alloc(3, 1, core.global_region());
            if (first == null) { true } else {
                *?u8 second = core.alloc(5, 1, core.global_region());
                if (second == null) {
                    core.free(first, core.global_region());
                    true
                } else {
                    *?u8 a = core.offset<u8>(first, 2);
                    *?u8 b = core.offset<u8>(second, 4);
                    bool distinct = a != b && a != text.data && text.data != b;
                    core.free(second, core.global_region());
                    core.free(first, core.global_region());
                    distinct
                }
            }
        } };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "inspected".into(),
    }).result else { panic!("typed allocation root"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual distinct allocation flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.returns.len(), 3);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn package_check_reads_unused_parametric_templates_without_guessing_concrete_types() {
    use wosy_compiler::symbolic::ActivationTarget;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "generic-root.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        T(T) identity = fn(value) {
            core.require(true, {.stdout = ""; .stderr = ""; .code = 1; .files = [];});
            value
        };
        generic T;
        T(T) forward = fn(value) { identity<T>(value) };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("authoritative package"); };
    let generic = |name| {
        let root = roots.additional.iter().find(|entry| entry.template.function.name == name)
            .unwrap_or_else(|| panic!("missing unused root {name}; scheduled {:?}",
                roots.additional.iter().map(|entry| &entry.template.function.name).collect::<Vec<_>>()));
        let [context] = root.contexts.as_slice() else { panic!("one startup context"); };
        let SemanticLookup::Found(partition) = &context.execution else { panic!("actual parametric execution"); };
        partition
    };
    let identity = generic("identity");
    let root = identity.root_call.as_ref().expect("root activation");
    assert!(matches!(&root.activation.target, ActivationTarget::ParametricRoot { template, type_arguments }
        if template.generic_arity == 1 && &type_arguments[..] == [SemanticType::TypeParameter(0)]));
    let [formal @ Value::Parametric { parameter: 0, .. }] = &root.activation.arguments[..]
        else { panic!("one opaque universally typed input"); };
    assert!(identity.pending.is_empty(), "{:?}", identity.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    let [row] = &identity.returns[..] else { panic!("identity returns once"); };
    assert!(matches!(&row.outputs[..], [output] if row.path.same_observed_value(formal, output)));
    assert!(identity.contract_failures.is_empty());
    let forwarding = generic("forward");
    assert!(forwarding.pending.is_empty(), "{:?}", forwarding.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    let parent = forwarding.root_call.as_ref().expect("forwarding root activation");
    let [call] = &forwarding.calls[..] else { panic!("one actual child activation"); };
    assert_eq!(call.parent_activation.as_ref(), Some(parent.activation.id()));
    assert!(matches!(&call.activation.target, ActivationTarget::ParametricCall { template, type_arguments }
        if template.function.name == "identity" && &type_arguments[..] == [SemanticType::TypeParameter(0)]));
    let [row] = &forwarding.returns[..] else { panic!("forwarding returns once"); };
    assert!(matches!(&row.outputs[..], [value] if row.path.same_observed_value(&parent.activation.arguments[0], value)));
    assert!(roots.is_closed(), "the independent contract analysis has no open executed path");
}

#[test]
fn an_exactly_repeated_parametric_frame_has_no_return_for_only_its_own_branch() {
    use wosy_compiler::SemanticTemplateId;
    struct NoAttachedProofsInFixture;
    impl RegionInputs for NoAttachedProofsInFixture {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_proven_nonreturn(&self, group: &[SemanticTemplateId]) -> bool {
            matches!(group, [template] if template.function.name == "sometimes" && template.generic_arity == 1)
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "generic-nonreturn.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        u8(T, bool) sometimes = fn(value, keeps_going) {
            if (keeps_going) { sometimes<T>(value, keeps_going) } else { 7 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "sometimes".into(),
    }).result else { panic!("typed generic root"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable_with_inputs(
        body.template_id().unwrap(), &mut NoAttachedProofsInFixture,
    ) else { panic!("actual generic flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.terminal_paths.len(), 1);
    assert!(run.terminal_paths[0].1.steps().iter().any(|step| matches!(step, TraceStep::ParametricNonReturn { .. })));
    assert!(matches!(run.returns.as_slice(), [row]
        if matches!(&row.outputs[..], [Value::Integer(result)] if result == &Term::constant(7))));
}

#[test]
fn a_sole_call_forwards_both_typed_return_lanes_from_one_activation() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "tail-call-lanes.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        (u8, u16)() make = fn { 7, 1000 };
        (u8, u16)() relay = fn { make() };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "relay".into(),
    }).result else { panic!("typed relay root"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual relay flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert_eq!(run.calls.len(), 1, "the two lanes are not two evaluations");
    assert!(matches!(&run.returns[..], [row] if matches!(&row.outputs[..],
        [Value::Integer(first), Value::Integer(second)] if first == &Term::constant(7) && second == &Term::constant(1000))));
}

#[test]
fn a_parametric_layout_query_does_not_guess_a_concrete_size() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "generic-layout.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        bool(T) needs_layout = fn(_) { core.size_of<T>() == 1 };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "needs_layout".into(),
    }).result else { panic!("typed generic layout root"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual layout query in a parametric execution"); };
    assert!(run.returns.is_empty());
    assert!(!run.pending.is_empty());
}

#[test]
fn a_prepared_open_layout_leaf_does_not_fabricate_elsewhere_reachability() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "open-leaf-root.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        bool(T) z_layout = fn(_) { core.size_of<T>() == 1 };
        u8() a_independent = fn { 7 };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("actual package"); };
    let [layout, independent] = &roots.additional[..] else { panic!("both independent authored roots scheduled"); };
    assert_eq!(layout.template.function.name, "z_layout");
    assert_eq!(independent.template.function.name, "a_independent");
    assert!(matches!(&layout.contexts[0].execution, SemanticLookup::Found(run) if !run.pending.is_empty()));
    assert!(matches!(&independent.contexts[0].execution, SemanticLookup::Found(run) if run.pending.is_empty()
        && matches!(&run.returns[..], [row] if matches!(&row.outputs[..], [Value::Integer(value)] if value == &Term::constant(7)))));
    assert!(!roots.is_closed(), "an open root remains open even after its neighbors run");
}

#[test]
fn parametric_stride_is_aligned_only_for_its_own_type_and_target() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "layout-stride-facts.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        bool(T) related = fn(_) {
            core.rem<u64>(core.size_of<T>(), core.align_of<T>()) == 0
        };
        generic T;
        bool(T) one_bit = fn(_) {
            u64 alignment = core.align_of<T>();
            u64 below = core.sub_wrapping<u64>(alignment, 1);
            alignment >= 1 && alignment <= 16 && (alignment & below) == 0
        };
        generic T;
        bool(T) unrelated = fn(_) {
            core.rem<u64>(core.size_of<T>(), core.align_of<u128>()) == 0
        };
        generic T;
        bool(T) shifted = fn(_) {
            u64 offset = core.add_wrapping<u64>(core.size_of<T>(), 1);
            core.rem<u64>(offset, core.align_of<T>()) == 0
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        for (name, known) in [("related", true), ("one_bit", true), ("unrelated", false), ("shifted", false)] {
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
                module: (&source).into(), name: name.into(),
            }).result else { panic!("typed {name}"); };
            let mut execution = PreparedExecution::new(&prepared);
            let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
                else { panic!("actual parametric region"); };
            assert_eq!(run.pending.is_empty(), known, "{name}");
            assert_eq!(matches!(run.returns.as_slice(), [row] if matches!(&row.outputs[..], [Value::Bool(test)]
                    if row.path.fact(test) == ConditionFact::AlwaysTrue)), known, "{name}");
        }
    }
}

#[test]
fn parametric_caller_and_callee_observe_the_same_layout_without_guessing_its_size() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "generic-layout-origin.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        u64(T) measure = fn(_) { core.size_of<T>() };
        generic T;
        bool(T) inspected = fn(value) {
            u64 observed = measure<T>(value);
            u64 same = core.add_wrapping<u64>(observed, 0);
            u64 advanced = core.add_wrapping<u64>(observed, 3);
            u64 cancelled = core.sub_wrapping<u64>(advanced, 3);
            core.align_of<T>() > 0 && core.align_of<T[5]>() == core.align_of<T>()
                && core.size_of<T[1]>() == same && core.size_of<T>() == same
                && advanced != observed && cancelled == observed
                && core.sub_wrapping<u64>(advanced, observed) == 3
                && advanced == core.add_wrapping<u64>(2, core.add_wrapping<u64>(observed, 1))
                && core.sub_wrapping<u64>(observed, same) == 0
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "inspected".into(),
    }).result else { panic!("typed parametric layout root"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual abstract layout flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(matches!(&run.call_returns[..], [row] if matches!(&row.outputs[..], [Value::DependentLayout(_)])));
    assert!(matches!(&run.returns[..], [row] if matches!(&row.outputs[..],
        [Value::Bool(result)] if row.path.fact(result) == ConditionFact::AlwaysTrue)));
}

#[test]
fn quantifier_projection_only_drops_the_local_opaque_type_origin() {
    let ty = SemanticType::TypeParameter(0);
    let mut ids = EvaluationIds::default();
    let mut foreign = EvaluationIds::default();
    let path = PathCondition::default();
    let observations = wosy_compiler::symbolic::PlaceObservations::default();
    let (_, prior) = ids.typed_input(&ty, &path).expect("prior opaque argument");
    let boundary = ids.input_boundary();
    let (_, local) = ids.typed_input(&ty, &path).expect("local opaque binder");
    let (_, foreign) = foreign.typed_input(&ty, &path).expect("another evaluator's opaque origin");
    assert!(observations.project_quantified_input_out(&path, &prior, &boundary).is_none());
    assert!(observations.project_quantified_input_out(&path, &foreign, &boundary).is_none());
    let (projected, _) = observations.project_quantified_input_out(&path, &local, &boundary)
        .expect("opaque token adds no numeric/boolean path coordinates");
    assert!(path.covers(&projected) && projected.covers(&path));
}

#[test]
fn a_callable_input_can_be_transported_without_supposing_its_body() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "opaque-callable.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        (u8())((u8())) transport = fn(code) { code };
        u8((u8())) invoke = fn(code) { code() };
        (u8())((u8())[1]) select_code = fn(codes) { codes[0] };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let extract = |name| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name,
        }).result else { panic!("canonical function declaration"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(transport) = evaluator.partition_symbolic_callable(&extract("transport".into()))
        else { panic!("supplied callable domain"); };
    let root = transport.root_call.as_ref().unwrap();
    let [incoming @ Value::OpaqueCallable(callable)] = &root.activation.arguments[..]
        else { panic!("ABI without a guessed target"); };
    assert_eq!(callable.signature(), &SemanticType::Callable {
        parameters: vec![], outputs: vec![SemanticType::Primitive(SemanticPrimitive::U8)],
    });
    assert!(transport.pending.is_empty() && transport.call_completions.is_empty());
    let [returned] = &transport.returns[..] else { panic!("return the same callable"); };
    assert!(matches!(&returned.outputs[..], [observed] if returned.path.same_observed_value(incoming, observed)));

    let SemanticLookup::Found(invoke) = evaluator.partition_symbolic_callable(&extract("invoke".into()))
        else { panic!("actual call occurrence is prepared"); };
    assert!(!invoke.pending.is_empty());
    assert!(invoke.returns.is_empty() && invoke.call_completions.is_empty() && invoke.contract_failures.is_empty());

    let SemanticLookup::Found(from_array) = evaluator.partition_symbolic_callable(&extract("select_code".into()))
        else { panic!("supplied array has a complete input domain"); };
    assert!(from_array.pending.is_empty(), "{:?}", from_array.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(matches!(&from_array.returns[..], [row] if matches!(&row.outputs[..],
        [Value::OpaqueCallable(observed)] if observed.signature() == callable.signature())));

    let mut ids = EvaluationIds::default();
    let path = PathCondition::default();
    assert!(ids.typed_input(callable.signature(), &path).is_none(),
        "an arbitrary uninitialized leaf must not supply a callable");
    let boundary = ids.input_boundary();
    let supplied = evaluator.typed_value_partitions(callable.signature(), &path, &mut ids)
        .expect("a complete arbitrary supplied callable");
    let [(_, value)] = &supplied[..] else { panic!("one opaque input domain"); };
    assert!(!path.same_observed_value(value, incoming), "different origins are not known equal");
    assert!(wosy_compiler::symbolic::PlaceObservations::default()
        .project_quantified_input_out(&path, value, &boundary).is_some());
}

#[test]
fn an_exact_integer_float_image_keeps_the_full_integer_domain_and_real_zero_bits() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "integer-float-image.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f32(u16) projected = fn(input) { core.uint_to_float<f32>(input) };
        f32(u16) reflected = fn(input) { -projected(input) };
        bool(u16) contract = fn(input) {
            f32 value = projected(input);
            f64 widened = core.float_extend<f64>(value);
            u16 recovered = core.float_to_uint_trunc<u16>(widened);
            (value < 127.5) == (input <= 127)
                && (127.5 < value) == (input >= 128)
                && recovered == input && core.float_to_uint_trunc<u16>(-(-value)) == input
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let extract = |name| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name,
        }).result else { panic!("typed float conversion function"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(contract) = evaluator.partition_symbolic_callable(&extract("contract".into()))
        else { panic!("prepare the authoritative typed symbols"); };
    assert!(contract.pending.is_empty(), "{:?}", contract.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!contract.returns.is_empty());
    assert!(contract.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));

    let SemanticLookup::Found(projection) = evaluator.partition_symbolic_callable(&extract("projected".into()))
        else { panic!("project the exact integer domain"); };
    let root = projection.root_call.as_ref().unwrap();
    let [Value::Integer(input)] = &root.activation.arguments[..] else { panic!("canonical u16 input"); };
    let [row] = &projection.returns[..] else { panic!("one injective finite image"); };
    let [value @ Value::IntegerFloat(_)] = &row.outputs[..] else { panic!("retain the real integer"); };
    let state = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F32),
        &[(row.path.clone(), value.clone())]).expect("exact selected progression");
    assert!(matches!(state.value, wosy_compiler::symbolic::SelectedValue::FloatProgressions {
        order: wosy_compiler::symbolic::FiniteOrder::F32, intervals, strides,
    } if intervals.is_empty() && matches!(&strides[..], [row]
        if row.low == num_bigint::BigInt::ZERO && row.high == num_bigint::BigInt::from(65535)
            && row.step == num_bigint::BigInt::from(1))));
    let zero = row.path.constrain_integer(input, 0, 0).expect("input zero is admissible");
    assert!(zero.same_observed_value(value, &Value::Float32(0.0f32.to_bits())));
    assert!(!zero.same_observed_value(value, &Value::Float32((-0.0f32).to_bits())));
    let mut independent = EvaluationIds::default();
    let (mixed, unknown) = independent.typed_input(&SemanticType::Primitive(SemanticPrimitive::F32), &zero).unwrap();
    let claimed = mixed.observed_equality_condition(value, &unknown).expect("exact-image vs symbolic IEEE rank");
    let literal = mixed.observed_equality_condition(&Value::Float32(0.0f32.to_bits()), &unknown).unwrap();
    assert!(mixed.refine(&claimed, true).iter().all(|path| path.fact(&literal) == ConditionFact::AlwaysTrue));
    assert!(mixed.refine(&literal, true).iter().all(|path| path.fact(&claimed) == ConditionFact::AlwaysTrue));
    let SemanticLookup::Found(reflection) = evaluator.partition_symbolic_callable(&extract("reflected".into()))
        else { panic!("exact reflected image"); };
    let Some(root) = reflection.root_call.as_ref() else { panic!("observed root"); };
    let [Value::Integer(input)] = &root.activation.arguments[..] else { panic!("observed input"); };
    let [row] = &reflection.returns[..] else { panic!("single reflected expression"); };
    let [value @ Value::IntegerFloat(_)] = &row.outputs[..] else { panic!("retain the reflected discrete image"); };
    let at_zero = row.path.constrain_integer(input, 0, 0).unwrap();
    assert!(at_zero.same_observed_value(value, &Value::Float32((-0.0f32).to_bits())));
    assert!(!at_zero.same_observed_value(value, &Value::Float32(0.0f32.to_bits())));
    let state = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F32),
        &[(row.path.clone(), value.clone())]).expect("finite selection retains negative zero separately");
    assert!(matches!(state.value, wosy_compiler::symbolic::SelectedValue::FloatProgressions { intervals, strides, .. }
        if matches!(&intervals[..], [zero] if zero.low == num_bigint::BigInt::from(0x7fff_ffff_u32) && zero.low == zero.high)
        && matches!(&strides[..], [nonzero] if nonzero.low == num_bigint::BigInt::from(-65535)
            && nonzero.high == num_bigint::BigInt::from(-1) && nonzero.step == num_bigint::BigInt::from(1))));
}

#[test]
fn only_pending_corridors_that_can_reach_the_same_narrow_gate_delay_its_failure() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "narrow-and-pending.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        unit() ran_before_branch = fn {};
        generic T;
        bool(T, bool) disjoint = fn(_, chose_gate) {
            ran_before_branch();
            if (chose_gate) {
                core.narrow(false, {.stdout = ""; .stderr = "empty reachable gate"; .code = 1; .files = [];});
                true
            } else { core.size_of<T>() == 1 }
        };
        generic T;
        bool(T, bool) alternative = fn(_, already_false) {
            core.narrow(if (already_false) { false } else { core.size_of<T>() == 1 },
                {.stdout = ""; .stderr = "arrival still open"; .code = 1; .files = [];});
            true
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let extract = |name| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name,
        }).result else { panic!("typed narrow root"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(disjoint) = evaluator.partition_symbolic_callable(&extract("disjoint".into()))
        else { panic!("root with the disjoint corridor"); };
    assert!(!disjoint.pending.is_empty());
    assert!(matches!(&disjoint.call_completions[..], [closed] if !closed.open));
    assert!(matches!(&disjoint.contract_failures[..], [failure] if failure.kind == wosy_compiler::symbolic::Contract::Narrow));
    let SemanticLookup::Found(alternative) = evaluator.partition_symbolic_callable(&extract("alternative".into()))
        else { panic!("root with the still-open input to the same gate"); };
    assert!(!alternative.pending.is_empty());
    assert!(alternative.contract_failures.is_empty());
}

#[test]
fn a_local_startup_narrow_can_report_without_distributed_or_namespace_assumptions() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "local-narrow.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        env = extern wasm "env" { bool() choose; u64() number; f32() sample; };
        bool use_gate = env.choose();
        u64 passed = env.number();
        f32 endpoint = env.sample();
        if (use_gate) {
            core.narrow(false, {.stdout = ""; .stderr = "local startup gate empty"; .code = 1; .files = [];});
        } else {
            if (core.uint_to_float<f32>(passed) == endpoint) {
                if (core.float_ceil(endpoint) + 1.0 == 0.0) {};
            };
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(partition) = evaluator.partition_target(&(&source).into())
        else { panic!("actual prepared startup"); };
    assert!(partition.root_call.is_none());
    assert!(!partition.pending.is_empty());
    assert_eq!(partition.calls.len(), 3);
    assert!(partition.call_completions.iter().all(|row| !row.open));
    assert!(matches!(&partition.contract_failures[..], [failure]
        if matches!(failure.root, Root::ModuleInitialization(_)) && failure.kind == wosy_compiler::symbolic::Contract::Narrow));
}

#[test]
fn rounded_float_cuts_keep_exact_ties_on_the_whole_intermediate_integer_domain() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "ieee-rounding-cuts.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f32(u32) widened = fn(input) { core.uint_to_float<f32>(input) };
        bool(u32) unsigned_cut = fn(input) {
            f32 observed = widened(input);
            (observed == 16777216.0) == (input >= 16777216 && input <= 16777217)
                && (observed < 16777216.0) == (input < 16777216)
                && (16777216.0 < observed) == (input > 16777217)
        };
        bool(u32, u32) monotone = fn(left, right) {
            if (left <= right) {
                widened(left) <= widened(right) && !(widened(left) > widened(right))
            } else { true }
        };
        bool(u32) strictly_separated = fn(input) {
            if (input >= 1024) {
                u32 smaller = core.sub_wrapping<u32>(input, 1024);
                widened(input) > widened(smaller) && widened(input) != widened(smaller)
            } else { true }
        };
        bool(u32) exact_tie = fn(input) {
            if (input >= 16777216 && input <= 16777217) {
                widened(input) == widened(16777216)
            } else { true }
        };
        f64(u32) extended_projection = fn(input) { core.float_extend<f64>(widened(input)) };
        bool(u32) extended_cut = fn(input) {
            f64 extended = extended_projection(input);
            (extended == 16777216.0) == (input >= 16777216 && input <= 16777217)
        };
        bool(u64) double_rounds = fn(input) {
            f32 direct = core.uint_to_float<f32>(input);
            f64 first = core.uint_to_float<f64>(input);
            f32 twice = core.float_trunc<f32>(first);
            if (input == 9223372586610589697) { direct > twice } else { true }
        };
        bool(i32) signed_cut = fn(input) {
            f32 observed = core.sint_to_float<f32>(input);
            (observed == -16777216.0) == (input >= -16777217 && input <= -16777216)
                && (observed < -16777216.0) == (input < -16777217)
                && (-16777216.0 < observed) == (input > -16777216)
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let extract = |name| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name,
        }).result else { panic!("typed conversion"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    for name in ["unsigned_cut", "signed_cut", "monotone", "strictly_separated", "exact_tie", "extended_cut", "double_rounds"] {
        let SemanticLookup::Found(checked) = evaluator.partition_symbolic_callable(&extract(name.into()))
            else { panic!("actual prepared root {name}"); };
        assert!(checked.pending.is_empty(), "{name}: {:?}", checked.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!checked.returns.is_empty());
        assert!(checked.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)), "{name}");
    }

    let SemanticLookup::Found(projected) = evaluator.partition_symbolic_callable(&extract("widened".into()))
        else { panic!("finite cast domain"); };
    let root = projected.root_call.as_ref().unwrap();
    let [Value::Integer(input)] = &root.activation.arguments[..] else { panic!("actual integer coordinate"); };
    let [row] = &projected.returns[..] else { panic!("one finite monotone image"); };
    let [image @ Value::RoundedIntegerFloat(_)] = &row.outputs[..] else { panic!("retain wide integer conversion"); };
    let complete = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F32),
        &[(row.path.clone(), image.clone())]).expect("exact dense rounded witness");
    assert!(matches!(complete.value, wosy_compiler::symbolic::SelectedValue::FloatProgressions { intervals, strides, .. }
        if matches!(&intervals[..], [ranks] if ranks.low == num_bigint::BigInt::from(0xcb80_0000_u32)
            && ranks.high == num_bigint::BigInt::from(0xcf80_0000_u32))
        && matches!(&strides[..], [exact] if exact.low == num_bigint::BigInt::ZERO
            && exact.high == num_bigint::BigInt::from(16_777_216) && exact.step == num_bigint::BigInt::from(1))));
    let collapsed = row.path.constrain_integer(input, 16777216, 16777217).unwrap();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F32),
        &[(collapsed, image.clone())]).unwrap();
    assert!(matches!(selected.value, wosy_compiler::symbolic::SelectedValue::Float32(bits)
        if bits == vec![16_777_216.0f32.to_bits()]));

    let SemanticLookup::Found(extended) = evaluator.partition_symbolic_callable(&extract("extended_projection".into()))
        else { panic!("widen the real F32 lattice"); };
    let [group] = extended.returns.as_slice() else { panic!("one widened image"); };
    let [value] = &group.outputs[..] else { panic!("selected widened output"); };
    let widened_state = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F64),
        &[(group.path.clone(), value.clone())]).expect("sparse exact F64 witness");
    assert!(matches!(widened_state.value, wosy_compiler::symbolic::SelectedValue::FloatProgressions {
        order: wosy_compiler::symbolic::FiniteOrder::F64, intervals, strides,
    } if intervals.is_empty() && strides.iter().any(|band|
        band.low == num_bigint::BigInt::from(16_777_216_u32)
        && band.high == num_bigint::BigInt::from(33_554_430_u32) && band.step == num_bigint::BigInt::from(2))));
}

#[test]
fn supplied_checked_references_transport_without_a_guessed_address_or_nullness() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "opaque-reference.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        *u8(*u8) relay = fn(input) { input };
        bool(*u8) tests_null = fn(input) { input == null };
        bool(*u8, *u8) maybe_alias = fn(left, right) {
            if (left != null && right != null) { left == right } else { false }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let extract = |name| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name,
        }).result else { panic!("typed checked-reference ABI"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(relay) = evaluator.partition_symbolic_callable(&extract("relay".into()))
        else { panic!("valid supplied checked-reference input"); };
    let root = relay.root_call.as_ref().unwrap();
    let [Value::OpaqueCheckedReference(incoming)] = &root.activation.arguments[..]
        else { panic!("typed carrier rather than an address"); };
    assert!(matches!(incoming.ty(), SemanticType::CheckedReference { inner, .. }
        if inner.as_ref() == &SemanticType::Primitive(SemanticPrimitive::U8)));
    assert!(relay.pending.is_empty());
    assert!(matches!(&relay.returns[..], [row] if matches!(&row.outputs[..],
        [Value::OpaqueCheckedReference(returned)] if Arc::ptr_eq(incoming, returned))));

    let SemanticLookup::Found(null_test) = evaluator.partition_symbolic_callable(&extract("tests_null".into()))
        else { panic!("typed comparison must be represented but not guessed"); };
    assert!(null_test.pending.is_empty() && null_test.contract_failures.is_empty());
    assert!(matches!(&null_test.returns[..], [row] if matches!(&row.outputs[..],
        [Value::Bool(test)] if row.path.fact(test) == ConditionFact::BothPossible)));
    let SemanticLookup::Found(alias) = evaluator.partition_symbolic_callable(&extract("maybe_alias".into()))
        else { panic!("distinct argument origins do not establish distinct addresses"); };
    assert!(!alias.pending.is_empty() && alias.contract_failures.is_empty());

    let mut ids = EvaluationIds::default();
    let path = PathCondition::default();
    assert!(ids.typed_input(incoming.ty(), &path).is_none());
    let boundary = ids.input_boundary();
    let supplied = evaluator.typed_value_partitions(incoming.ty(), &path, &mut ids).unwrap();
    let [(_, value)] = &supplied[..] else { panic!("one symbolic reference carrier"); };
    let rows = PureOp::ComparePointers(Relation::Eq).transfer(&path, &[value.clone(), Value::Null]).unwrap();
    let [(_, Value::Bool(test))] = rows.values.as_slice() else { panic!("nullable binder has an exact presence symbol"); };
    let present = path.refine(test, false).pop().unwrap();
    assert!(present.mentions_input_since(&boundary));
    let null = path.refine(test, true).pop().unwrap();
    use wosy_compiler::symbolic::SelectedValue;
    assert!(matches!(evaluator.select_state(incoming.ty(), &[(path.clone(), value.clone())]).unwrap().value,
        SelectedValue::Pointer { null: true, address: true }));
    assert!(matches!(evaluator.select_state(incoming.ty(), &[(present.clone(), value.clone())]).unwrap().value,
        SelectedValue::Pointer { null: false, address: true }));
    assert!(matches!(evaluator.select_state(incoming.ty(), &[(null, value.clone())]).unwrap().value,
        SelectedValue::Pointer { null: true, address: false }));
    let (without, _) = wosy_compiler::symbolic::PlaceObservations::default()
        .project_quantified_input_out(&present, value, &boundary).unwrap();
    assert!(!without.mentions_input_since(&boundary));
}

#[test]
fn finite_float_narrowing_refines_original_ranks_and_keeps_both_zero_bits() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "f64-f32-narrowing.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f32(f64) project = fn(input) {
            if (input >= -2.0 && input <= 2.0) { core.float_trunc<f32>(input) } else { 0.0 }
        };
        bool(f64) verify_midpoint = fn(input) {
            if (input >= -2.0 && input <= 2.0) {
                f32 narrowed = core.float_trunc<f32>(input);
                (narrowed <= 1.0) == (input <= 1.000000059604644775390625)
            } else { true }
        };
        bool(f64) verify_reembedded = fn(input) {
            if (input >= -2.0 && input <= 2.0) {
                f32 narrowed = core.float_trunc<f32>(input);
                f64 reembedded = core.float_extend<f64>(narrowed);
                (reembedded <= 1.0) == (input <= 1.000000059604644775390625)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed float root {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    for name in ["verify_midpoint", "verify_reembedded"] {
        let SemanticLookup::Found(verified) = eval.partition_symbolic_callable(&root(name))
            else { panic!("track authored midpoint"); };
        assert!(verified.pending.is_empty(), "{:?}", verified.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!verified.returns.is_empty());
        assert!(verified.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }

    let SemanticLookup::Found(projected) = eval.partition_symbolic_callable(&root("project"))
        else { panic!("project actual ranked image"); };
    assert!(projected.pending.is_empty());
    let values = projected.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = eval.select_state(&SemanticType::Primitive(SemanticPrimitive::F32), &values).unwrap();
    assert!(matches!(selected.value, wosy_compiler::symbolic::SelectedValue::FiniteScalar {
        order: wosy_compiler::symbolic::FiniteOrder::F32, intervals,
    } if matches!(&intervals[..], [interval] if interval.low == num_bigint::BigInt::from(0x3fff_ffff_u32)
        && interval.high == num_bigint::BigInt::from(0xc000_0000_u32))));
}

#[test]
fn float_rounding_projects_integral_values_without_losing_negative_zero() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "ieee-integral-rounding.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f64(f64) nearest = fn(input) {
            if (input >= -2.0 && input <= 2.0) { core.float_round_nearest(input) } else { 0.0 }
        };
        f64(f64) negative_only = fn(input) {
            if (input >= -2.0 && input < 0.0) { core.float_round_nearest(input) } else { -0.0 }
        };
        bool(f64) verify_brackets = fn(input) {
            f64 floor = core.float_floor(input);
            f64 near = core.float_round_nearest(input);
            f64 ceil = core.float_ceil(input);
            (floor <= input) && (input <= ceil)
                && (floor <= near) && (near <= ceil) && !(ceil < floor)
        };
        bool(f64, f64) verify_separated = fn(first, second) {
            if (first >= -100.0 && first <= -10.0 && second >= 10.0 && second <= 100.0) {
                f64 left = core.float_floor(first);
                f64 right = core.float_ceil(second);
                (left < right) && (left != right)
                    && (core.float_to_sint_trunc<i64>(left) < core.float_to_sint_trunc<i64>(right))
            } else { true }
        };
        bool(f64) verify_gates = fn(input) {
            bool floor_ok = (core.float_floor(input) <= 0.0) == (input < 1.0);
            bool nearest_ok = (core.float_floor(core.float_round_nearest(input)) > 1.0) == (input >= 1.5);
            bool zero_ok = if (input > -1.0 && input < 0.0) {
                core.bitcast<u64>(core.float_ceil(input)) == 9223372036854775808
                    && core.bitcast<u64>(-core.float_ceil(input)) == 0
            } else { true };
            bool reflected_ok = (-core.float_floor(input) <= 0.0) == (input >= 0.0);
            floor_ok && nearest_ok && zero_ok && reflected_ok
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed float root {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    for name in ["verify_gates", "verify_brackets", "verify_separated"] {
        let SemanticLookup::Found(verified) = eval.partition_symbolic_callable(&root(name))
            else { panic!("track the authored rounding conditions"); };
        assert!(verified.pending.is_empty(), "{:?}", verified.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!verified.returns.is_empty());
        assert!(verified.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }

    let SemanticLookup::Found(projected) = eval.partition_symbolic_callable(&root("nearest"))
        else { panic!("project actual values"); };
    assert!(projected.pending.is_empty());
    let values = projected.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = eval.select_state(&SemanticType::Primitive(SemanticPrimitive::F64), &values).unwrap();
    use num_bigint::BigInt;
    use wosy_compiler::symbolic::{FiniteOrder, SelectedValue};
    let SelectedValue::FloatProgressions { order: FiniteOrder::F64, ref intervals, ref strides } = selected.value
        else { panic!("exact integral witness: {:?}", selected.value); };
    // The exact six patterns may be encoded as overlapping sparse
    // pieces when separate incoming paths share an endpoint. Verify
    // both containment directions, without assuming a particular split.
    let numbers = [-2.0_f64, -1.0, -0.0, 0.0, 1.0, 2.0];
    let mut seen = [false; 6];
    for interval in intervals {
        let mut covered = 0_usize;
        for (i, number) in numbers.into_iter().enumerate() {
            let bits = number.to_bits();
            let rank = BigInt::from(if bits >> 63 == 0 { bits ^ (1 << 63) } else { !bits });
            if rank >= interval.low && rank <= interval.high { seen[i] = true; covered += 1; }
        }
        assert_eq!(&interval.high - &interval.low + 1_u8, BigInt::from(covered), "dense piece: {interval:?}");
    }
    for stride in strides {
        assert!(stride.step > BigInt::ZERO && stride.low <= stride.high);
        let mut covered = 0_usize;
        for (number, at) in [(-2, 0), (-1, 1), (0, 3), (1, 4), (2, 5)] {
            let n = BigInt::from(number);
            if n >= stride.low && n <= stride.high && (n - &stride.low) % &stride.step == BigInt::ZERO {
                seen[at] = true;
                covered += 1;
            }
        }
        assert_eq!((&stride.high - &stride.low) / &stride.step + 1_u8,
            BigInt::from(covered), "stride piece: {stride:?}");
    }
    assert!(seen.into_iter().all(|found| found), "missing exact bit patterns: {:?}", selected.value);

    let SemanticLookup::Found(negative) = eval.partition_symbolic_callable(&root("negative_only"))
        else { panic!("project the actual one-sided domain"); };
    assert!(negative.pending.is_empty());
    let states = negative.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = eval.select_state(&SemanticType::Primitive(SemanticPrimitive::F64), &states).unwrap();
    let SelectedValue::FloatProgressions { order: FiniteOrder::F64, ref intervals, ref strides } = selected.value
        else { panic!("exact negative witness: {:?}", selected.value); };
    let negative_zero = BigInt::from(0x7fff_ffff_ffff_ffff_u64);
    assert!(intervals.iter().all(|piece| piece.high <= negative_zero)
        && intervals.iter().any(|piece| piece.high == negative_zero)
        && !strides.is_empty() && strides.iter().all(|piece| piece.high < BigInt::ZERO),
        "input confined to the negative side cannot contribute positive zero: {:?}", selected.value);
}

#[test]
fn float_to_integer_truncation_refines_the_original_value_and_keeps_sparse_output() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "ieee-to-integer.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f64) signed = fn(input) {
            if (input >= -100.0 && input <= 100.0) {
                i64 integer = core.float_to_sint_trunc<i64>(input);
                i64 after_floor = core.float_to_sint_trunc<i64>(core.float_floor(input));
                (integer >= 2) == (input >= 2.0) && (integer < -2) == (input <= -3.0)
                    && (after_floor < 0) == (input < 0.0)
            } else { true }
        };
        bool(u32) after_rounding = fn(input) {
            f32 rounded = core.uint_to_float<f32>(input);
            u64 integer = core.float_to_uint_trunc<u64>(rounded);
            (integer == 16777216) == (input >= 16777216 && input <= 16777217)
        };
        u64(f64) sparse = fn(input) {
            if (input >= 9223372036854775808.0 && input <= 9223372036854779904.0) {
                core.float_to_uint_trunc<u64>(input)
            } else { 9223372036854775808 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed float root {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    for name in ["signed", "after_rounding"] {
        let SemanticLookup::Found(verified) = eval.partition_symbolic_callable(&root(name))
            else { panic!("actual typed root"); };
        assert!(verified.pending.is_empty(), "{name}: {:?}", verified.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!verified.returns.is_empty());
        assert!(verified.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
    let SemanticLookup::Found(projected) = eval.partition_symbolic_callable(&root("sparse"))
        else { panic!("project actual integers"); };
    assert!(projected.pending.is_empty());
    let values = projected.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = eval.select_state(&SemanticType::Primitive(SemanticPrimitive::U64), &values).unwrap();
    let lo = num_bigint::BigInt::from(1_u64 << 63);
    let hi = &lo + 4096_u64;
    assert!(matches!(selected.value, wosy_compiler::symbolic::SelectedValue::IntegerProgressions {
        strides, ..
    } if matches!(&strides[..], [sparse] if sparse.low == lo && sparse.high == hi && sparse.step == 2048.into())));
}

#[test]
fn finite_binary_float_operations_use_the_actual_width_and_zero_representation() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "ieee-binary.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u32() literal = fn() {
            f32 a = 1.5;
            f32 b = 2.0;
            core.bitcast<u32>((a + b) * b - a % b)
        };
        f64(f64) identity = fn(input) { input + -0.0 };
        bool(f64) checked = fn(input) {
            bool cancelled = core.bitcast<u64>(input - input) == 0;
            if (input < 0.0) {
                bool quotient = (input / input) == 1.0;
                bool signed = core.bitcast<u64>(input % input) == 9223372036854775808;
                cancelled && quotient && signed
            } else { cancelled }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed float root {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(literal) = eval.partition_symbolic_callable(&root("literal"))
        else { panic!("observe finite arithmetic"); };
    assert!(literal.pending.is_empty(), "{:?}", literal.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(matches!(&literal.returns[..], [row] if matches!(&row.outputs[..], [Value::Integer(bits)]
        if bits.exact_constant() == Some(&num_bigint::BigInt::from(5.5_f32.to_bits())))));
    let SemanticLookup::Found(identity) = eval.partition_symbolic_callable(&root("identity"))
        else { panic!("observe exact input identity"); };
    let [original] = identity.root_call.as_ref().unwrap().activation.arguments.as_slice()
        else { panic!("actual original rank"); };
    assert!(identity.pending.is_empty());
    assert!(matches!(&identity.returns[..], [row] if matches!(&row.outputs[..], [actual]
        if row.path.same_observed_value(original, actual))));
    let SemanticLookup::Found(checked) = eval.partition_symbolic_callable(&root("checked"))
        else { panic!("verify signed zeros and the nonzero division guard"); };
    assert!(checked.pending.is_empty(), "{:?}", checked.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!checked.returns.is_empty());
    assert!(checked.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn widened_binary32_witness_keeps_its_original_lattice_inside_f64() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "ieee-embedding.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        env = extern wasm "env" { f32() sample; };
        f64(f32) widen = fn(input) { core.float_extend<f64>(input) };
        f32(f32) restored = fn(input) { core.float_trunc<f32>(widen(input)) };
        bool(f32, f32) preserves_order = fn(left, right) {
            ((widen(left) < widen(right)) == (left < right))
                && ((widen(left) == widen(right)) == (left == right))
        };
        f64 sampled = widen(env.sample());
        core.require(false, {.stdout = ""; .stderr = ""; .code = 1;
            .files = [{.path = "selected.json"; .state = {.sampled = sampled;};}];});
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed float root {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roundtrip) = eval.partition_symbolic_callable(&root("restored"))
        else { panic!("actual declared original domain"); };
    let [original] = roundtrip.root_call.as_ref().unwrap().activation.arguments.as_slice()
        else { panic!("actual float rank"); };
    assert!(roundtrip.pending.is_empty());
    assert!(matches!(&roundtrip.returns[..], [row] if matches!(&row.outputs[..], [result]
        if row.path.same_observed_value(original, result))));

    let SemanticLookup::Found(order) = eval.partition_symbolic_callable(&root("preserves_order"))
        else { panic!("same inputs with exact order relation"); };
    assert!(order.pending.is_empty() && !order.returns.is_empty());
    assert!(order.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));

    let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("typed startup"); };
    let Some(ClosedContracts::FirstViolation(output)) = eval.finish_closed_contracts(&roots).unwrap()
        else { panic!("actual authored report"); };
    let AuthoredFileContent::State(state) = &output.files[0].content else { panic!("typed state"); };
    let selected = &state["value"]["sampled"];
    assert_eq!(selected["type"]["kind"], "f64");
    assert_eq!(selected["value"]["kind"], "float_embedding");
    assert_eq!(selected["value"]["source"], "f32");
    assert_eq!(selected["value"]["values"]["minimum"].as_f64(), Some(f64::from(f32::MIN)));
    assert_eq!(selected["value"]["values"]["maximum"].as_f64(), Some(f64::from(f32::MAX)));
}

#[test]
fn finite_float_arithmetic_preserves_exact_integer_images_and_strides() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "ieee-exact-arithmetic.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f32(u16) affine = fn(input) { core.uint_to_float<f32>(input) * 3.0 + 1.0 };
        bool(u16) unsigned_cut = fn(input) { (affine(input) >= 10.0) == (input >= 3) };
        bool(i32) signed_cut = fn(input) { (core.sint_to_float<f64>(input) - 1.0 <= 0.0) == (input <= 1) };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed float root {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    for name in ["unsigned_cut", "signed_cut"] {
        let SemanticLookup::Found(checked) = eval.partition_symbolic_callable(&root(name))
            else { panic!("typed exact image arithmetic"); };
        assert!(checked.pending.is_empty(), "{name}: {:?}", checked.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!checked.returns.is_empty());
        assert!(checked.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
    let SemanticLookup::Found(projected) = eval.partition_symbolic_callable(&root("affine"))
        else { panic!("project the original affine image"); };
    assert!(projected.pending.is_empty());
    let [row] = projected.returns.as_slice() else { panic!("keep one exact original axis"); };
    let state = eval.select_state(&SemanticType::Primitive(SemanticPrimitive::F32),
        &[(row.path.clone(), row.outputs[0].clone())]).unwrap();
    assert!(matches!(state.value, wosy_compiler::symbolic::SelectedValue::FloatProgressions { intervals, strides, .. }
        if intervals.is_empty() && matches!(&strides[..], [exact] if exact.low == 1.into()
            && exact.high == 196606.into() && exact.step == 3.into())));
}

#[test]
fn unwritten_checked_array_slots_have_a_nullable_value_without_a_referent() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "opaque-array-leaf.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) stable = fn(index) {
            *u8[2] slots;
            if (index < 2) {
                bool earlier = slots[index] == null;
                earlier == (slots[index] == null)
            } else { true }
        };
        bool() refined = fn() {
            *u8[2] slots;
            slots[0] = null;
            slots[0] == null
        };
        *u8(bool) same_leaf = fn(choose) {
            *u8[2] slots;
            if (choose) { slots[0] } else { slots[0] }
        };
        *?u8(bool) same_raw_leaf = fn(choose) {
            *?u8[2] slots;
            if (choose) { slots[0] } else { slots[0] }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed array root {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    for name in ["stable", "refined"] {
        let SemanticLookup::Found(checked) = eval.partition_symbolic_callable(&root(name))
            else { panic!("typed array root is available"); };
        assert!(checked.pending.is_empty(), "{name}: {:?}", checked.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!checked.returns.is_empty() && checked.contract_failures.is_empty());
        assert!(checked.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }

    let SemanticLookup::Found(leaf) = eval.partition_symbolic_callable(&root("same_leaf"))
        else { panic!("exact original slot of the actual array"); };
    assert!(leaf.pending.is_empty() && leaf.contract_failures.is_empty());
    let [first, second] = leaf.returns.as_slice() else { panic!("two branches keep their slot identity"); };
    let [a @ Value::OpaqueCheckedReference(_)] = first.outputs.as_slice() else { panic!("not a fabricated address"); };
    let [b @ Value::OpaqueCheckedReference(_)] = second.outputs.as_slice() else { panic!("same kind of typed value"); };
    assert!(first.path.same_observed_value(a, b));
    assert!(first.observations.merge_initial_observations(&second.observations).is_some(),
        "sibling reads agree on the initial memo without conflating a different slot");
    let ty = match a { Value::OpaqueCheckedReference(reference) => reference.ty(), _ => unreachable!() };
    let ambient = first.path.with_typed_observed_domain(ty, a).expect("same observed reference type");
    let nullability = PureOp::ComparePointers(Relation::Eq)
        .transfer(&ambient, &[a.clone(), Value::Null]).unwrap();
    assert!(matches!(&nullability.values[..], [(path, Value::Bool(test))]
        if path.fact(test) == ConditionFact::BothPossible));
    assert!(ambient.with_typed_observed_domain(&SemanticType::Primitive(SemanticPrimitive::U8), a).is_none());
    let witness = eval.select_state(ty, &[(first.path.clone(), a.clone()), (second.path.clone(), b.clone())]).unwrap();
    assert!(matches!(witness.value, wosy_compiler::symbolic::SelectedValue::Pointer { null: true, address: true }));

    struct CheckLiveRawMemo(usize);
    impl RegionInputs for CheckLiveRawMemo {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn root_completed(&mut self, _: &mut PreparedExecution<'_>, partition: &wosy_compiler::symbolic::ExecutionPartition,
            _: &wosy_compiler::symbolic::RootCall, ids: &mut EvaluationIds)
        {
            let boundary = ids.input_boundary();
            for row in &partition.returns {
                let observations = row.observations.independent_initial_reads(&boundary).collect::<Vec<_>>();
                let [receipt] = observations.as_slice() else { panic!("one actual raw array slot"); };
                let path = receipt.restore_domain(&row.path).expect("authentic typed observation");
                let selected = PureOp::ComparePointers(Relation::Eq).transfer(&path, &[receipt.value.clone(), Value::Null]).unwrap();
                assert!(matches!(&selected.values[..], [(path, Value::Bool(test))]
                    if path.fact(test) == ConditionFact::BothPossible));
                let different = SemanticType::Primitive(SemanticPrimitive::U8);
                let mut replaced = observations.into_iter().next().unwrap();
                replaced.element = &different;
                assert!(replaced.restore_domain(&row.path).is_none(),
                    "a different type does not inherit the original memo's authority");
                self.0 += 1;
            }
        }
    }
    let mut memo = CheckLiveRawMemo(0);
    let choose = Value::Bool(Condition::Input(wosy_compiler::symbolic::BooleanInput(0)));
    let SemanticLookup::Found(raw) = eval.partition_callable_with_inputs(&root("same_raw_leaf").into(), PathCondition::default(),
        Arc::from([RegionInput::Ready(choose)]), &mut memo)
        else { panic!("same typed raw slot on both arrivals"); };
    assert_eq!(memo.0, 2);
    assert!(raw.pending.is_empty());
    let [first, second] = raw.returns.as_slice() else { panic!("two raw observations"); };
    assert!(matches!((first.outputs.as_slice(), second.outputs.as_slice()), (
        [Value::OpaqueRawPointer(a)], [Value::OpaqueRawPointer(b)]) if a == b));
    assert!(first.observations.merge_initial_observations(&second.observations).is_some());
}

#[test]
fn typed_integer_negation_preserves_the_range_proof_without_selecting_overflow_policy() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "typed-negation.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i32) exact_negation = fn(input) {
            if (input != -2147483648) { (-input >= -3) == (input <= 3) } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "exact_negation".into(),
    }).result else { panic!("typed integer negation"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(execution) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual typed root"); };
    assert!(execution.pending.is_empty(), "{:?}", execution.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!execution.returns.is_empty());
    assert!(execution.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn reflected_rounded_unsigned_float_keeps_wide_source_and_negative_zero() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "negated-wide-image.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f64(u128) reflect_wide = fn(input) { -core.uint_to_float<f64>(input) };
        bool(u128) verify = fn(input) {
            f64 opposite = reflect_wide(input);
            bool cut = (opposite < 0.0) == (input != 0);
            bool zero_bits = if (input == 0) {
                core.bitcast<u64>(opposite) == 9223372036854775808
            } else { true };
            cut && zero_bits
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("canonical source {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(check) = eval.partition_symbolic_callable(&root("verify"))
        else { panic!("whole U128 source domain"); };
    assert!(check.pending.is_empty(), "{:?}", check.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!check.returns.is_empty() && check.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    let SemanticLookup::Found(projected) = eval.partition_symbolic_callable(&root("reflect_wide"))
        else { panic!("original unsigned relation is retained after sign reflection"); };
    assert!(projected.pending.is_empty());
    let values = projected.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = eval.select_state(&SemanticType::Primitive(SemanticPrimitive::F64), &values).unwrap();
    let negative_zero = num_bigint::BigInt::from(0x7fff_ffff_ffff_ffff_u64);
    assert!(matches!(selected.value, wosy_compiler::symbolic::SelectedValue::FloatProgressions { intervals, strides, .. }
        if intervals.iter().all(|range| range.high <= negative_zero)
        && intervals.iter().any(|range| range.high == negative_zero)
        && strides.iter().all(|range| range.high < num_bigint::BigInt::ZERO)));
}

#[test]
fn power_of_two_float_scale_down_preserves_rank_cuts_and_subnormal_zero_sign() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "float-scale-down.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f64(f64) half = fn(input) { input / 2.0 };
        bool(f32) quarter_cut = fn(input) { (0.25 * input <= 1.0) == (input <= 4.0) };
        bool(f64) half_cut = fn(input) {
            f64 result = half(input);
            u64 min_bits = 9223372036854775809;
            f64 smallest_negative = core.bitcast<f64>(min_bits);
            bool tiny_sign = if (input >= smallest_negative && input < 0.0) {
                core.bitcast<u64>(result) == 9223372036854775808
            } else { true };
            ((result < 1.0) == (input < 2.0)) && tiny_sign
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("author's root {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    for name in ["quarter_cut", "half_cut"] {
        let SemanticLookup::Found(checked) = eval.partition_symbolic_callable(&root(name))
            else { panic!("actual typed scale-down"); };
        assert!(checked.pending.is_empty(), "{name}: {:?}", checked.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!checked.returns.is_empty() && checked.returns.iter().all(|row| matches!(&row.outputs[..],
            [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
    let SemanticLookup::Found(projected) = eval.partition_symbolic_callable(&root("half"))
        else { panic!("real finite image"); };
    assert!(projected.pending.is_empty());
    let [row] = projected.returns.as_slice() else { panic!("one decreasing exponent map over the original rank"); };
    let state = eval.select_state(&SemanticType::Primitive(SemanticPrimitive::F64),
        &[(row.path.clone(), row.outputs[0].clone())]).unwrap();
    let low = num_bigint::BigInt::from(!(f64::MIN / 2.0).to_bits());
    let high = num_bigint::BigInt::from((f64::MAX / 2.0).to_bits() ^ (1_u64 << 63));
    assert!(matches!(state.value, wosy_compiler::symbolic::SelectedValue::FiniteScalar {
        order: wosy_compiler::symbolic::FiniteOrder::F64, intervals,
    } if matches!(&intervals[..], [range] if range.low == low && range.high == high)));
}

#[test]
fn bitcasting_a_dense_float_projection_keeps_original_sign_partition_and_exact_bits() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "projected-bitcast.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        i64(f64) signed_bits = fn(input) { core.bitcast<i64>(input / 2.0) };
        bool(f64) verify_sign = fn(input) {
            u64 original = core.bitcast<u64>(input);
            (signed_bits(input) < 0) == (original >= 9223372036854775808)
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("canonical type {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(verified) = eval.partition_symbolic_callable(&root("verify_sign"))
        else { panic!("comparison across actual scale and bits"); };
    assert!(verified.pending.is_empty(), "{:?}", verified.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!verified.returns.is_empty() && verified.returns.iter().all(|row| matches!(&row.outputs[..],
        [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    let SemanticLookup::Found(projected) = eval.partition_symbolic_callable(&root("signed_bits"))
        else { panic!("actual signed raw representations"); };
    assert!(projected.pending.is_empty());
    let values = projected.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = eval.select_state(&SemanticType::Primitive(SemanticPrimitive::I64), &values).unwrap();
    assert!(matches!(selected.value, wosy_compiler::symbolic::SelectedValue::Integer(intervals)
        if matches!(&intervals[..], [negative, positive]
            if negative.low == i64::MIN.into() && negative.high == ((f64::MIN / 2.0).to_bits() as i64).into()
                && positive.low == 0.into() && positive.high == ((f64::MAX / 2.0).to_bits() as i64).into())));
}

#[test]
fn refined_projected_integer_supplies_the_same_exact_index_and_runtime_extent() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "projected-index.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f64) check = fn(input) {
            if (input >= 0.0 && input <= 3.0) {
                u64 coordinate = core.float_to_uint_trunc<u64>(input);
                if (coordinate == 2) {
                    u8[4] values = [1, 2, 3, 4];
                    u8[coordinate] extent;
                    values[coordinate] == 3 && core.array_len(&extent) == 2
                } else { true }
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "check".into(),
    }).result else { panic!("typed array extent and checked index"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(execution) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual typed root in checked scope"); };
    assert!(execution.pending.is_empty(), "{:?}", execution.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!execution.returns.is_empty() && execution.contract_failures.is_empty());
    assert!(execution.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn affine_array_index_reads_and_writes_use_exact_stride_and_alias_relations() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "affine-index.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) observe = fn(i) {
            if (i < 2) {
                u64 at = core.mul_wrapping<u64>(i, 2);
                u64 next = core.add_wrapping<u64>(at, 1);
                u8[4] values = [1, 2, 3, 4];
                values[at] = 7;
                u8 observed = values[at];
                u8 neighbor = values[next];
                (if (i == 0) { neighbor == 2 } else { neighbor == 4 }) && observed == 7
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed source with fixed, initialized storage"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(execution) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("typed prepared flow"); };
    assert!(execution.pending.is_empty(), "{:?}", execution.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!execution.returns.is_empty() && execution.contract_failures.is_empty());
    assert!(execution.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}


#[test]
fn unrelated_strides_prove_only_incompatible_residues_disjoint() {
    let u64_ty = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let i = Term::variable(Variable(618));
    let j = Term::variable(Variable(619));
    let path = PathCondition::default().constrain_integer(&i, 0, 300).unwrap()
        .constrain_integer(&j, 0, 150).unwrap();
    let literal = |n| Value::Integer(Term::constant(n));
    let double = PureOp::MulWrapping(u64_ty.clone()).transfer(&path, &[Value::Integer(i), literal(2)]).unwrap();
    let quadruple = PureOp::MulWrapping(u64_ty.clone()).transfer(&path, &[Value::Integer(j), literal(4)]).unwrap();
    let [(path, left)] = double.values.as_slice() else { panic!("exact even coordinates"); };
    let [(_, right)] = quadruple.values.as_slice() else { panic!("exact stride of four"); };
    let shifted = PureOp::AddWrapping(u64_ty).transfer(path, &[right.clone(), literal(1)]).unwrap();
    let [(_, odd)] = shifted.values.as_slice() else { panic!("exact odd coordinates"); };
    let impossible = PureOp::CompareIntegers(Relation::Eq)
        .transfer(path, &[left.clone(), odd.clone()]).unwrap();
    assert!(matches!(&impossible.values[..], [(path, Value::Bool(test))]
        if path.fact(test) == ConditionFact::AlwaysFalse));
    assert!(PureOp::CompareIntegers(Relation::Eq)
        .transfer(path, &[left.clone(), right.clone()]).is_none(),
        "shared residue alone cannot determine actual alias");
}

#[test]
fn sparse_runtime_extent_retains_its_affine_relation_to_the_accessed_lane() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "affine-extent.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) observe = fn(i) {
            if (i < 100) {
                u64 at = core.mul_wrapping<u64>(i, 2);
                u64 extent = core.add_wrapping<u64>(at, 1);
                u8[extent] values;
                values[at] = 7;
                core.array_len(&values) == extent && values[at] == 7
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed runtime array and exact assigned lane"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(execution) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("typed prepared flow"); };
    assert!(execution.pending.is_empty(), "{:?}", execution.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!execution.returns.is_empty() && execution.contract_failures.is_empty());
    assert!(execution.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn exact_scaled_generator_lane_recovers_from_its_real_typed_backing() {
    struct ObserveExactFactory;
    impl RegionInputs for ObserveExactFactory {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_generator(&self, target: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool {
            target.template.function.name == "factory"
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "affine-backed-generator.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        u64(u64) factory = fn(index) { index };
        bool(u64) checked = fn(input) {
            if (input > 1000) { true } else {
                u64 at = core.mul_wrapping<u64>(input, 2);
                u64 extent = core.add_wrapping<u64>(at, 1);
                *?u8 backing = null;
                Allocator heap = {
                    .alloc = fn(size, align) { unsafe {
                        backing = core.alloc(size, align, core.global_region());
                        backing
                    } },
                    .free_all = fn { unsafe { core.free(backing, core.global_region()); }; },
                };
                $heap u64[] generated =? [factory; extent];
                bool ok = if (&generated == null) { backing == null } else { unsafe {
                    bool exact = core.array_len(&generated) == extent && generated[at] == at;
                    core.invalidate(&generated);
                    exact
                } };
                core.free_all(heap);
                ok
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "checked".into(),
    }).result else { panic!("typed safe generated array extent"); };
    let mut eval = PreparedExecution::new(&prepared);
    let ty = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (path, arg) = ty.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
    let SemanticLookup::Found(execution) = eval.partition_callable_with_inputs(
        &body.template_id().unwrap().clone().into(), path,
        Arc::from([RegionInput::Ready(Value::Integer(arg))]), &mut ObserveExactFactory)
        else { panic!("actual prepared evaluator"); };
    assert!(execution.pending.is_empty(), "{:?}", execution.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!execution.returns.is_empty() && execution.contract_failures.is_empty());
    assert!(execution.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}


#[test]
fn authored_runtime_array_state_keeps_initialized_lanes_and_separates_distinct_shapes() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "selected-runtime-array.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8[] selected = [1, 2];
        core.require(false, {.stdout = ""; .stderr = ""; .code = 1;
            .files = [{.path = "selected.json"; .state = {.payload = selected;};}];});
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut Host)
        else { panic!("typed package before authored array witness"); };
    let Some(ClosedContracts::FirstViolation(gate)) = eval.finish_closed_contracts(&roots).unwrap()
        else { panic!("selected, authored runtime-array state"); };
    let AuthoredFileContent::State(state) = &gate.files[0].content else { panic!("typed witness"); };
    let payload = &state["value"]["payload"];
    assert_eq!(payload["value"].as_array().unwrap().len(), 2);
    assert_eq!(payload["value"][0]["value"], 1);
    assert_eq!(payload["value"][1]["value"], 2);

    use wosy_compiler::symbolic::{InitializedArray, SelectedValue};
    let arr = |values: &[u8]| Value::Array(InitializedArray::from_values(values.iter()
        .map(|value| Value::Integer(Term::constant(*value))).collect()));
    let ty = SemanticType::RuntimeArray { element: Box::new(SemanticType::Primitive(SemanticPrimitive::U8)) };
    let path = PathCondition::default();
    let paths = [(path.clone(), arr(&[1, 2])), (path, arr(&[3]))];
    let states = eval.select_state(&ty, &paths).unwrap().value;
    assert!(matches!(states, SelectedValue::ArrayAlternatives(values)
        if values.len() == 2 && values[0].len() == 1 && values[1].len() == 2));
}

#[test]
fn finite_normal_dyadic_expansion_retains_exact_bits_and_original_cut() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "normal-expansion.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f64(f64) expand = fn(input) {
            if (input >= 1.0 && input <= 4.0) { input * 8.0 } else { 8.0 }
        };
        bool(f64) related = fn(input) {
            if (input >= 1.0 && input <= 4.0) {
                (expand(input) > 16.0) == (input > 2.0)
            } else {
                if (input >= -4.0 && input <= -1.0) {
                    f64 result = input / 0.125;
                    ((result < -16.0) == (input < -2.0)) &&
                        (((result * -1.0) > 16.0) == (input < -2.0))
                } else { true }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root("related"))
        else { panic!("prepared caller"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root("expand"))
        else { panic!("prepared expansion"); };
    let rows = run.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let export = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F64), &rows).unwrap();
    assert!(matches!(export.value, wosy_compiler::symbolic::SelectedValue::FiniteScalar {
        order: wosy_compiler::symbolic::FiniteOrder::F64, intervals,
    } if matches!(&intervals[..], [band]
        if band.low == (8.0_f64.to_bits() ^ (1_u64 << 63)).into()
        && band.high == (32.0_f64.to_bits() ^ (1_u64 << 63)).into())));
}

#[test]
fn finite_subnormal_expansion_retains_only_its_exact_ieee_rank_stride() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "subnormal-expansion.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f32(f32) expand = fn(input) {
            u32 four = 4;
            u32 seven = 7;
            u32 eight = 8;
            if (input >= core.bitcast<f32>(four) && input <= core.bitcast<f32>(seven)) {
                input * 2.0
            } else { core.bitcast<f32>(eight) }
        };
        bool(f32) gaps = fn(input) {
            u32 nine = 9;
            u32 eleven = 11;
            u32 thirteen = 13;
            f32 result = expand(input);
            u32 bits = core.bitcast<u32>(result);
            result != core.bitcast<f32>(nine) && result != core.bitcast<f32>(eleven)
                && result != core.bitcast<f32>(thirteen) && core.rem<u32>(bits, 2) == 0
        };
        u32(f32) truncated = fn(input) {
            u32 one = 1;
            u32 four = 4;
            u32 seven = 7;
            if (input >= core.bitcast<f32>(four) && input <= core.bitcast<f32>(seven)) {
                core.float_to_uint_trunc<u32>(input / core.bitcast<f32>(one))
            } else { 4 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root("gaps"))
        else { panic!("same prepared source coordinates"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root("expand"))
        else { panic!("typed subnormal expansion"); };
    let rows = run.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F32), &rows).unwrap();
    assert!(matches!(selected.value, wosy_compiler::symbolic::SelectedValue::FloatRankImage {
        order: wosy_compiler::symbolic::FiniteOrder::F32, representation_strides, ..
    } if matches!(&representation_strides[..], [band]
        if band.low == 0x8000_0008_u64.into() && band.high == 0x8000_000e_u64.into() && band.step == 2.into())));

    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root("truncated"))
        else { panic!("typed integer conversion after dyadic expansion"); };
    assert!(run.pending.is_empty());
    let rows = run.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let exact = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::U32), &rows).unwrap();
    assert!(matches!(exact.value, wosy_compiler::symbolic::SelectedValue::Integer(intervals)
        if matches!(&intervals[..], [i] if i.low == 4.into() && i.high == 7.into())));

}

#[test]
fn subtracting_a_finite_float_from_positive_zero_preserves_its_exact_result_bits() {
    // The f32 formatter widens its input before computing the f64
    // magnitude. Exercise that existing projected representation as well.
    for (arg, float, init, bits) in [
        ("f32", "f32", "arg", "u32"),
        ("f64", "f64", "arg", "u64"),
        ("f32", "f64", "core.float_extend<f64>(arg)", "u64"),
    ] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "positive-zero-difference.w".into(), "r1".into());
        let script = format!(r#"%%start
            bool({arg}) difference = fn(arg) {{
                {float} input = {init};
                {float} actual = 0.0 - input;
                {bits} repr = core.bitcast<{bits}>(actual);
                if (input == 0.0) {{ repr == 0 }} else {{ repr == core.bitcast<{bits}>(-input) }}
            }};
        %%end"#);
        let parsed = parse_source(source.clone(), script, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("Prepare: {:?}", error.diagnostics));
        let id = SemanticBodyId { module: (&source).into(), name: "difference".into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("ordinary body"); };
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("finite {float} domain"); };
        assert!(run.pending.is_empty(), "{arg} to {float}: {:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
            matches!(&row.outputs[..], [Value::Bool(value)] if row.path.fact(value) == ConditionFact::AlwaysTrue)),
            "both zero signs must yield +0, and all other finite operands must yield their exact reflection");
    }
}

#[test]
fn finite_zero_arithmetic_partitions_original_sign_bits_without_sampling() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "symbolic-zero-arithmetic.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f32) check = fn(input) {
            u32 sign = 2147483648;
            u32 original = core.bitcast<u32>(input);
            u32 added = core.bitcast<u32>(input + 0.0);
            u32 multiplied = core.bitcast<u32>(input * -0.0);
            u32 reflected = core.bitcast<u32>(-0.0 - input);
            bool exact_addition = if (original == sign) { added == 0 } else { added == original };
            bool exact_product = if (original >= sign) { multiplied == 0 } else { multiplied == sign };
            exact_addition && exact_product && reflected == core.bitcast<u32>(-input)
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "check".into(),
    }).result else { panic!("typed signed-zero contract"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared exact F32 domain"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn widening_a_projected_f32_round_trips_the_actual_f32_not_a_f64_interval() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "widened-projection.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f64(f32) widened = fn(input) { core.float_extend<f64>(input / 2.0) };
        u64(f32) bits = fn(input) {
            if (input >= 1.0 && input <= 4.0) {
                core.bitcast<u64>(widened(input))
            } else {
                f64 first = 0.5;
                core.bitcast<u64>(first)
            }
        };
        bool(f32) exact = fn(input) {
            f32 actual = input / 2.0;
            f32 restored = core.float_trunc<f32>(widened(input));
            core.bitcast<u32>(restored) == core.bitcast<u32>(actual)
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root("exact"))
        else { panic!("actual F32 result round-trip"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root("widened"))
        else { panic!("actual typed F64 embedding"); };
    let rows = run.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F64), &rows).unwrap();
    assert!(matches!(selected.value, wosy_compiler::symbolic::SelectedValue::WidenedF32 {
        f64_intervals, integer_strides, f32_intervals,
    } if f64_intervals.is_empty() && integer_strides.is_empty() &&
        matches!(&f32_intervals[..], [band] if band.low == (!(f32::MIN / 2.0).to_bits()).into()
            && band.high == ((f32::MAX / 2.0).to_bits() ^ (1_u32 << 31)).into())));

    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root("bits"))
        else { panic!("actual U64 bit pattern of the embedded image"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let rows = run.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::U64), &rows).unwrap();
    assert!(matches!(selected.value, wosy_compiler::symbolic::SelectedValue::IntegerProgressions { strides, .. }
        if matches!(&strides[..], [band] if band.low == 0.5_f64.to_bits().into()
            && band.high == 2.0_f64.to_bits().into() && band.step == (1_u64 << 29).into())));

}

#[test]
fn dyadic_float_relations_share_the_same_signed_source_and_rounding() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "related-dyadic.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f32) check = fn(input) {
            if (input >= -1.0 && input <= 1.0) {
                f32 half = input / 2.0;
                f32 expanded = input / 0.5;
                bool accepted = if (input >= 0.0) { half <= input && input <= expanded }
                    else { half >= input && input >= expanded };
                accepted && expanded == (input * 2.0)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "check".into(),
    }).result else { panic!("typed dyadic relation over the same input"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared finite F32 relation"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn exact_aligned_float_translation_keeps_original_positive_and_negative_ranks() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "aligned-float-translation.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f32) check = fn(input) {
            if (input >= 1.0 && input <= 1.25) {
                f32 shifted = input + 0.25;
                u32 raw = core.bitcast<u32>(input);
                core.bitcast<u32>(shifted) == core.add_wrapping<u32>(raw, 2097152)
                    && ((shifted < 1.375) == (input < 1.125))
            } else {
                if (input >= -1.5 && input <= -1.25) {
                    f32 shifted = input + 0.25;
                    u32 raw = core.bitcast<u32>(input);
                    core.bitcast<u32>(shifted) == core.sub_wrapping<u32>(raw, 2097152)
                        && ((shifted < -1.125) == (input < -1.375))
                } else { true }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "check".into(),
    }).result else { panic!("typed exact aligned float translation"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual typed finite F32 flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn recursive_summary_validates_an_input_relation_even_when_its_base_is_constant() {
    struct AllowPureCount;
    impl RegionInputs for AllowPureCount {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_cycle_summary(&self, templates: &[wosy_compiler::SemanticTemplateId]) -> bool {
            templates.iter().all(|template| matches!(template.function.name.as_str(), "restore_count" | "negative_zero"))
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "recursive-input-formula.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) restore_count = fn(count) {
            if (count == 0) { 0 }
            else {
                u64 smaller = core.sub_wrapping<u64>(count, 1);
                core.add_wrapping<u64>(restore_count(smaller), 1)
            }
        };
        f32(u64) negative_zero = fn(count) {
            if (count == 0) { -0.0 }
            else { negative_zero(core.sub_wrapping<u64>(count, 1)) }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "restore_count".into(),
    }).result else { panic!("typed ordinary recursive relation"); };
    let root = body.template_id().unwrap().clone().into();
    let mut evaluator = PreparedExecution::new(&prepared);
    let u64_type = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (path, arg) = u64_type.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
    let SemanticLookup::Found(run) = evaluator.partition_callable_with_inputs(&root, path,
        Arc::from([RegionInput::Ready(Value::Integer(arg))]), &mut AllowPureCount)
        else { panic!("actual prepared recursive root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let [input] = run.root_call.as_ref().unwrap().activation.arguments.as_slice() else { panic!("typed input"); };
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row| row.path.same_observed_value(&row.outputs[0], input)));
    assert!(run.returns.iter().any(|row| row.trace.steps().iter()
        .any(|step| matches!(step, TraceStep::ExactInduction { .. }))));

    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "negative_zero".into(),
    }).result else { panic!("typed recursive float constant"); };
    let root = body.template_id().unwrap().clone().into();
    let (path, arg) = u64_type.constrain_input(&PathCondition::default(), Variable(0)).unwrap();
    let SemanticLookup::Found(run) = evaluator.partition_callable_with_inputs(&root, path,
        Arc::from([RegionInput::Ready(Value::Integer(arg))]), &mut AllowPureCount)
        else { panic!("actual recursive F32 flow"); };
    assert!(run.pending.is_empty());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Float32(0x8000_0000)])));
    assert!(run.returns.iter().any(|row| row.trace.steps().iter()
        .any(|step| matches!(step, TraceStep::ExactInduction { .. }))));
}

#[test]
fn integer_division_uses_exact_inverse_cuts_and_never_enumerates_the_input_domain() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "integer-quotient.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) half = fn(input) { core.div_trunc<u64>(input, 2) };
        bool(u64) unsigned_cut = fn(input) {
            u64 quotient = half(input);
            u64 quarter = core.div_trunc<u64>(quotient, 2);
            u64 wrapped = core.add_wrapping<u64>(quotient, 18446744073709551613);
            ((quotient <= 4) == (input <= 9)) && ((quotient == 5) == (input >= 10 && input <= 11)) &&
                ((quarter >= 5) == (input >= 20)) &&
                ((wrapped <= 1) == (input >= 6 && input <= 9))
        };
        bool(i64) signed_cut = fn(input) {
            i64 quotient = core.div_trunc<i64>(input, 2);
            i64 reversed = core.div_trunc<i64>(input, -2);
            i64 shifted = core.sub_wrapping<i64>(1, quotient);
            ((shifted >= 0) == (input <= 3)) &&
                ((quotient >= -1) == (input >= -3)) &&
                ((quotient == 0) == (input > -2 && input < 2)) &&
                ((reversed >= 1) == (input <= -2))
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let root = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    for name in ["unsigned_cut", "signed_cut"] {
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root(name))
            else { panic!("typed quotient arrival"); };
        assert!(run.pending.is_empty(), "{name}: {:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
            matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&root("half"))
        else { panic!("typed quotient result"); };
    let rows = run.returns.iter().map(|row| (row.path.clone(), row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::U64), &rows).unwrap();
    assert!(matches!(&selected.value, wosy_compiler::symbolic::SelectedValue::Integer(intervals)
        if matches!(&intervals[..], [interval] if interval.low == 0.into() && interval.high == (u64::MAX / 2).into())));
}

#[test]
fn signed_shift_uses_floor_and_exact_quotient_counts_keep_their_original_path() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "integer-shift-floor.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) signed = fn(input) {
            i64 shifted = input >> 1;
            i64 again = shifted >> 1;
            i64 mask = ~shifted;
            ((shifted >= -1) == (input >= -2)) &&
                ((shifted == 0) == (input >= 0 && input <= 1)) &&
                (again == (input >> 2)) &&
                ((mask == 0) == (input >= -2 && input <= -1))
        };
        bool(u64) observed_count = fn(input) {
            if (input < 8) {
                u64 count = core.div_trunc<u64>(input, 2);
                u64 raw = 128;
                ((raw >> count) == 16) == (input >= 6)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    for name in ["signed", "observed_count"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed shifted observation {name}"); };
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("prepared shift flow {name}"); };
        assert!(run.pending.is_empty(), "{name}: {:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        assert!(!run.returns.is_empty() && run.returns.iter().all(|row|
            matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
}

#[test]
fn divided_index_and_shifted_extent_share_the_same_exact_sparse_coordinate() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "quotient-array-coordinate.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) observe = fn(input) {
            if (input < 8) {
                u64 lane = core.div_trunc<u64>(input, 2);
                u64 extent = core.add_wrapping<u64>(lane, 1);
                u8[extent] sparse;
                sparse[lane] = 7;
                u8[4] authored = [1, 2, 3, 4];
                bool zero_lane = (authored[lane] == 1) == (input < 2);
                zero_lane && core.array_len(&sparse) == extent && sparse[lane] == 7
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed divided index and extent"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(execution) = eval.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual prepared array writes and reads"); };
    assert!(execution.pending.is_empty(), "{:?}", execution.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!execution.returns.is_empty() && execution.contract_failures.is_empty());
    assert!(execution.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn quotient_order_uses_correlated_width_without_skipping_the_signed_zero_fibre() {
    use wosy_compiler::symbolic::{IntegerType, PureOp};
    let ty = IntegerType::from_primitive(SemanticPrimitive::I64).unwrap();
    let (all, x) = ty.constrain_input(&PathCondition::default(), Variable(120)).unwrap();
    let divisor = Value::Integer(Term::constant(8));
    let divide = |path: &PathCondition, term| {
        let result = PureOp::DivTrunc(ty.clone()).transfer(path, &[Value::Integer(term), divisor.clone()]).unwrap();
        result.values.into_iter().next().unwrap().1
    };
    let domain = all.constrain_integer(&x, 0, i64::MAX - 8).unwrap();
    let compare = |path: &PathCondition, left, right| {
        PureOp::CompareIntegers(Relation::Gt).transfer(path, &[left, right])
            .is_some_and(|rows| matches!(&rows.values[..], [(_, Value::Bool(test))] if path.fact(test) == ConditionFact::AlwaysTrue))
    };
    assert!(compare(&domain, divide(&domain, x.translate(8)), divide(&domain, x.clone())));
    let cross = all.constrain_integer(&x, -40, 40).unwrap();
    assert!(compare(&cross, divide(&cross, x.translate(15)), divide(&cross, x.clone())));
    let right = divide(&cross, x.clone());
    let left = divide(&cross, x.translate(8));
    assert!(!compare(&cross, left, right), "the narrowing must not erase x=-4: both quotients are zero");
    let zero = all.constrain_integer(&x, -4, -4).unwrap();
    assert!(!compare(&zero, divide(&zero, x.translate(8)), divide(&zero, x)));
}

#[test]
fn shifting_divided_signed_values_preserves_toward_zero_before_the_arithmetic_shift() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "signed-quotient-shift.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) observe = fn(input) {
            i64 quotient = core.div_trunc<i64>(input, 3);
            i64 shifted = quotient >> 1;
            ((shifted < 0) == (input <= -3)) &&
                ((shifted == -1) == (input >= -8 && input <= -3)) &&
                ((shifted >= 1) == (input >= 6))
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed signed quotient shift"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared signed shift"); };
    assert!(run.pending.is_empty() && !run.returns.is_empty());
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn scaled_divided_observations_keep_residues_in_witness_and_multibyte_arrays() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "scaled-quotient.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) observe = fn(input) {
            if (input < 40) {
                u64 quotient = core.div_trunc<u64>(input, 2);
                u64 stride = quotient << 2;
                u64 shifted = stride >> 1;
                u64 extent = core.add_wrapping<u64>(quotient, 1);
                u32[extent] values;
                values[quotient] = 101;
                if (values[quotient] == 101 && shifted != 3 && stride != 2) { stride } else { 1 }
            } else { 0 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed derived allocation extent"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared scaled quotient flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    let rows = run.returns.into_iter().map(|row| (row.path, row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::U64), &rows).unwrap();
    assert!(matches!(&selected.value, wosy_compiler::symbolic::SelectedValue::IntegerProgressions { intervals, strides }
        if matches!(&intervals[..], [zero] if zero.low == 0.into() && zero.high == 0.into())
        && matches!(&strides[..], [band] if band.low == 0.into() && band.high == 76.into() && band.step == 4.into())),
        "expected the exact stride without artificial subdivisions, got {:?}", selected.value);
}

#[test]
fn typed_byte_coordinates_distinguish_adjacent_divided_slots_in_one_backing() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "quotient-word-address.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) observe = fn(input) {
            if (input < 0 || input >= 6) { true } else { unsafe {
                *?u8 backing = core.alloc(16, 4, core.global_region());
                if (backing == null) { true } else {
                    i64 index = core.div_trunc<i64>(input, 2);
                    i64 successor = core.add_wrapping<i64>(index, 1);
                    *?u32 first = core.pointer_cast<*?u32>(backing);
                    *?u32 current = core.offset<u32>(first, index);
                    *?u32 next = core.offset<u32>(first, successor);
                    core.store<u32>(current, 73);
                    core.store<u32>(next, 19);
                    bool observed = core.load<u32>(current) == 73 && core.load<u32>(next) == 19;
                    core.free(backing, core.global_region());
                    observed
                }
            } }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed quotient byte projection"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared in-bounds typed observations only"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.terminal_paths.is_empty());
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn arithmetic_between_quotient_views_cancels_only_the_same_live_basis() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (path, input) = ty.constrain_input(&PathCondition::default(), Variable(121)).unwrap();
    let (path, independent) = ty.constrain_input(&path, Variable(122)).unwrap();
    let val = |v: u64| Value::Integer(Term::constant(v));
    let compute = |operation: PureOp, left, right| {
        let result = operation.transfer(&path, &[left, right]).expect("typed pure transfer");
        assert_eq!(result.values.len(), 1);
        assert!(result.arithmetic_violation.is_empty());
        result.values.into_iter().next().unwrap().1
    };
    let q = compute(PureOp::DivTrunc(ty.clone()), Value::Integer(input), val(8));
    let double = compute(PureOp::MulWrapping(ty.clone()), q.clone(), val(2));
    let quadruple = compute(PureOp::MulWrapping(ty.clone()), q.clone(), val(4));
    let q_zero = compute(PureOp::SubChecked(ty.clone()), q.clone(), q.clone());
    assert!(matches!(q_zero, Value::Integer(term) if term == Term::constant(0)));
    let remaining = compute(PureOp::SubChecked(ty.clone()), quadruple, double.clone());
    let compared = compute(PureOp::CompareIntegers(Relation::Eq), remaining, double);
    assert!(matches!(compared, Value::Bool(condition) if path.fact(&condition) == ConditionFact::AlwaysTrue));
    let unrelated = compute(PureOp::DivTrunc(ty), Value::Integer(independent), val(8));
    let equal = PureOp::CompareIntegers(Relation::Eq).transfer(&path, &[q, unrelated]);
    assert!(!equal.is_some_and(|rows| matches!(&rows.values[..],
        [(_, Value::Bool(condition))] if path.fact(condition) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_signed_quotient_keeps_identity_across_bitcast_and_modular_full_word_reflection() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "quotient-bitcast.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) observe = fn(input) {
            i64 quotient = core.div_trunc<i64>(input, 2);
            u64 bits = core.bitcast<u64>(quotient);
            i64 restored = core.bitcast<i64>(bits);
            u64 reflected = core.mul_wrapping<u64>(bits, 18446744073709551615);
            u64 canceled = core.add_wrapping<u64>(bits, reflected);
            (restored == quotient) && ((restored ^ quotient) == 0) && canceled == 0
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed integer representation roundtrip"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared quotient bitcast observation"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn decimal_normalization_preserves_both_rounded_divisions_on_the_original_input() {
    assert_decimal_normalization_cut("normalize");
}

#[test]
fn completed_decimal_normalizer_steps_keep_each_separately_rounded_result() {
    assert_decimal_normalization_cut("steps");
}

#[test]
fn widened_f32_decimal_normalizer_steps_divide_at_the_f64_width() {
    assert_decimal_normalization_cut("widened_steps");
}

#[test]
fn widened_decimal_digit_retains_the_fraction_after_its_integral_part() {
    // _format_f32 widens the source; _format_digits_f32 subtracts the
    // integral digit and multiplies the remaining fraction by ten.
    let source = SourceIdentity::new("project".into(), "fixture".into(), "next-decimal-digit.w".into(), "r1".into());
    let script = r#"%%start
        bool(f32) digit = fn(input) {
            if (input >= 3.0 && input < 4.0) {
                f64 scaled = core.float_extend<f64>(input);
                i32 digit_value = core.float_to_sint_trunc<i32>(scaled);
                f64 whole = core.sint_to_float<f64>(digit_value);
                f64 fraction = scaled - whole;
                f64 next = fraction * 10.0;
                digit_value == 3 && ((next >= 5.0) == (input >= 3.5))
                    && ((next > 5.0) == (input > 3.5))
            } else { true }
        };
    %%end"#;
    assert_decimal_root(source, script.into(), "digit");
}

fn assert_decimal_normalization_cut(root: &str) {
    let std = include_str!("../../../stdlib/src/bootstrap.w");
    let declaration = "(f64, i32)(f64, i32, u64) _format_normalize_float_down = ";
    let start = std.find(declaration).expect("standard decimal normalization");
    let end = std[start..].find("\n};").expect("complete ordinary declaration") + 3;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "decimal-normalization.w".into(), "r1".into());
    // At `first`, two rounded divisions yield `cut`. A single division
    // by 100 yields the immediately preceding double instead.
    let script = format!(r#"%%start
        {}
        bool(f64) normalize = fn(input) {{
            if (input >= 100.0 && input < 1000.0) {{
                u64 budget = 2;
                i32 start = 0;
                f64 scaled, i32 exponent = _format_normalize_float_down(input, start, budget);
                u64 first = 4641240890982006786;
                u64 cut = 4611686018427387906;
                exponent == 2 && ((scaled >= core.bitcast<f64>(cut)) == (input >= core.bitcast<f64>(first)))
            }} else {{ true }}
        }};
        bool(f64) steps = fn(input) {{
            if (input >= 100.0 && input < 1000.0) {{
                u64 one = 1;
                i32 start = 0;
                f64 left, i32 first_exponent = _format_normalize_float_down(input, start, one);
                f64 scaled, i32 exponent = _format_normalize_float_down(left, first_exponent, one);
                u64 first = 4641240890982006786;
                u64 cut = 4611686018427387906;
                exponent == 2 && ((scaled >= core.bitcast<f64>(cut)) == (input >= core.bitcast<f64>(first)))
            }} else {{ true }}
        }};
        bool(f32) widened_steps = fn(input) {{
            if (input >= 100.0 && input < 1000.0) {{
                u64 one = 1;
                i32 start = 0;
                f64 wide = core.float_extend<f64>(input);
                f64 left, i32 first_exponent = _format_normalize_float_down(wide, start, one);
                f64 scaled, i32 exponent = _format_normalize_float_down(left, first_exponent, one);
                u32 first = 1128792066;
                u64 cut = 4611686018770985288;
                exponent == 2 && ((scaled > core.bitcast<f64>(cut)) == (input >= core.bitcast<f32>(first)))
            }} else {{ true }}
        }};
    %%end"#, &std[start..start + end]);
    assert_decimal_root(source, script, root);
}

fn assert_decimal_root(source: SourceIdentity, script: String, root: &str) {
    let parsed = parse_source(source.clone(), script, &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("Prepare: {:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: root.into() };
    // The helper has ordinary integer arithmetic too: `budget / two`
    // and the exponent update use the project's real standard policy.
    let prepared = prepared.with_effective_integer_policy(&wosy_compiler::StdlibPolicySource {
        identity: SourceIdentity::new("project".into(), "std".into(), "src/integer_modes.w".into(), "r1".into()),
        text: include_str!("../../../stdlib/src/integer_modes.w").into(), comment_categories: vec![], used: Default::default(),
    }).expect("prepare the stock standard integer policy");
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("ordinary body"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared numeric body"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| {
        let operation = match row.point {
            wosy_compiler::SemanticFlowPoint::Execute(SemanticNode::Expression(id)) => Some(evaluator.operation(&row.root, id)),
            _ => None,
        };
        (&row.root, row.point, operation)
    }).collect::<Vec<_>>());
    assert!(run.terminal_paths.is_empty() && !run.returns.is_empty());
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(value)]
        if row.path.fact(value) == ConditionFact::AlwaysTrue)));
}

#[test]
fn decimal_parser_narrows_the_scaled_magnitude_then_reembeds_its_actual_f32() {
    let std = include_str!("../../../stdlib/src/bootstrap.w");
    let start = std.find("f64(f64, i32) _parse_scale_float_down = ").unwrap();
    let end = std[start..].find("\n};").unwrap() + 3;
    let script = format!(r#"%%start
        {}
        bool(f64) observe = fn(input) {{
            if (input >= 10.0 && input <= 11.0) {{
                i32 step = 1;
                f64 scaled = _parse_scale_float_down(input, step);
                f32 narrowed = core.float_trunc<f32>(scaled);
                f64 back = core.float_extend<f64>(narrowed);
                (back <= 1.0) == (input <= 10.00000059604644775390625)
            }} else {{ true }}
        }};
    %%end"#, &std[start..start + end]);
    // The exact midpoint rounds back to even 1.0f32; the next f64
    // mantissa above it (before division by 10) must not.
    let source = SourceIdentity::new("project".into(), "fixture".into(), "parsed-decimal-narrowing.w".into(), "r1".into());
    assert_decimal_root(source, script, "observe");
}

#[test]
fn narrowing_a_sparse_scaled_magnitude_does_not_publish_the_skipped_float() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "sparse-reembedded.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f64(f32) observe = fn(input) {
            u32 upper = 1065353217;
            if (input >= 1.0 && input <= core.bitcast<f32>(upper)) {
                f64 value = core.float_extend<f64>(input);
                f32 rounded = core.float_trunc<f32>(value * 3.0);
                core.float_extend<f64>(rounded)
            } else { 3.0 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("expected typed conversion"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("expected prepared scalar body"); };
    assert!(run.pending.is_empty() && run.terminal_paths.is_empty() && !run.returns.is_empty());
    let rows = run.returns.into_iter().map(|row| (row.path, row.outputs[0].clone())).collect::<Vec<_>>();
    let skipped = Value::Float64(f64::from(f32::from_bits(0x4040_0001)).to_bits());
    assert!(rows.iter().all(|(path, actual)| PureOp::CompareScalars(Relation::Ne)
        .transfer(path, &[actual.clone(), skipped.clone()]).is_some_and(|partition|
            matches!(&partition.values[..], [(_, Value::Bool(test))] if path.fact(test) == ConditionFact::AlwaysTrue))));
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F64), &rows).unwrap();
    assert!(matches!(&selected.value, wosy_compiler::symbolic::SelectedValue::FloatRankImage {
        symbolic_bounds, intervals, f32_intervals, ..
    } if symbolic_bounds.len() == 1 && f32_intervals.is_empty() && intervals.iter().all(|i| i.low == i.high)),
        "sparse input must not publish a dense F32 interval: {:?}", selected.value);
}

#[test]
fn widening_a_sparse_f32_expression_retains_its_real_rounded_value() {
    // _format_f32 widens the already evaluated caller operand. Here
    // the caller's multiply has an unattained intermediate rank.
    let source = SourceIdentity::new("project".into(), "fixture".into(), "format-sparse-operand.w".into(), "r1".into());
    let script = r#"%%start
        bool(f32) observe = fn(input) {
            u32 last = 1065353217;
            if (input >= 1.0 && input <= core.bitcast<f32>(last)) {
                f32 scaled = input * 3.0;
                f64 wide = core.float_extend<f64>(scaled);
                u32 skipped = 1077936129;
                f64 middle = core.float_extend<f64>(core.bitcast<f32>(skipped));
                f32 restored = core.float_trunc<f32>(wide);
                wide != middle && ((wide > middle) == (input > 1.0))
                    && restored == scaled
            } else { true }
        };
    %%end"#;
    assert_decimal_root(source, script.into(), "observe");
}

#[test]
fn widening_an_f32_difference_keeps_cancellation_holes() {
    // The two neighboring input floats translate to 0.25 and its
    // fourth successor. Widening the subtraction result must not
    // admit any of the three skipped binary32 values between them.
    let source = SourceIdentity::new("project".into(), "fixture".into(), "widen-f32-difference.w".into(), "r1".into());
    let script = r#"%%start
        bool(f32) observe = fn(input) {
            u32 last = 1065353217;
            if (input >= 1.0 && input <= core.bitcast<f32>(last)) {
                f32 translated = input - 0.75;
                f64 wide = core.float_extend<f64>(translated);
                u32 skipped = 1048576001;
                f64 middle = core.float_extend<f64>(core.bitcast<f32>(skipped));
                f32 restored = core.float_trunc<f32>(wide);
                wide != middle && ((wide > middle) == (input > 1.0))
                    && restored == translated
            } else { true }
        };
    %%end"#;
    assert_decimal_root(source, script.into(), "observe");
}

#[test]
fn widening_a_doubled_subnormal_preserves_the_binary32_spacing() {
    // The first normal value is far above this lane. Doubling mantissas
    // four through seven yields 8, 10, 12 and 14 subnormal units.
    // Neither binary32 nor binary64 widening can supply the ninth unit.
    let source = SourceIdentity::new("project".into(), "fixture".into(), "widen-f32-subnormal.w".into(), "r1".into());
    let script = r#"%%start
        bool(f32) observe = fn(input) {
            u32 first = 4;
            u32 last = 7;
            if (input >= core.bitcast<f32>(first) && input <= core.bitcast<f32>(last)) {
                f32 doubled = input * 2.0;
                f64 widened = core.float_extend<f64>(doubled);
                u32 skipped = 9;
                f64 middle = core.float_extend<f64>(core.bitcast<f32>(skipped));
                f32 restored = core.float_trunc<f32>(widened);
                widened != middle && ((widened > middle) == (input > core.bitcast<f32>(first)))
                    && restored == doubled
            } else { true }
        };
    %%end"#;
    assert_decimal_root(source, script.into(), "observe");
}

#[test]
fn a_constant_minus_a_binary32_input_keeps_cancellation_sign_and_spacing() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "float-constant-minus-input.w".into(), "r1".into());
    let script = r#"%%start
        bool(f32) observe = fn(input) {
            if (input >= 1.0 && input <= 1.5) {
                f32 delta = 1.25 - input;
                u32 just_below_quarter = 1048575999;
                bool sign = (delta < 0.0) == (input > 1.25);
                bool gap = delta != core.bitcast<f32>(just_below_quarter);
                bool zero = if (input == 1.25) { core.bitcast<u32>(delta) == 0 } else { true };
                sign && gap && zero
            } else { true }
        };
    %%end"#;
    assert_decimal_root(source, script.into(), "observe");
}

#[test]
fn a_widened_rounded_binary32_keeps_its_own_integral_lattice() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "widen-f32-nearest.w".into(), "r1".into());
    let script = r#"%%start
        f64(f32) rounded = fn(input) { core.float_extend<f64>(core.float_round_nearest(input)) };
        bool(f32) cuts = fn(input) {
            f64 actual = rounded(input);
            bool negative_zero = if (input == -0.5) {
                core.bitcast<u64>(actual) == 9223372036854775808
            } else { true };
            actual != 16777217.0 && ((actual > 16777216.0) == (input > 16777216.0)) && negative_zero
        };
    %%end"#;
    assert_decimal_root(source.clone(), script.into(), "cuts");
    let parsed = parse_source(source.clone(), script.into(), &[]);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "rounded".into(),
    }).result else { panic!("rounded binary32 result"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared ordinary body"); };
    assert!(run.pending.is_empty() && !run.returns.is_empty());
    let rows = run.returns.into_iter().map(|row| (row.path, row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F64), &rows).unwrap();
    assert!(matches!(selected.value, wosy_compiler::symbolic::SelectedValue::WidenedF32 {
        f64_intervals, f32_intervals, integer_strides,
    } if f64_intervals.is_empty() && f32_intervals.len() == 3
        && f32_intervals.iter().any(|range| range.low == 0x7fff_ffff_u32.into() && range.high == 0x8000_0000_u32.into())
        && integer_strides.len() == 2 && integer_strides.iter().any(|range|
            range.low == 1.into() && range.high == 16777216.into() && range.step == 1.into())));
}

#[test]
fn converted_integer_arithmetic_keeps_rounding_at_the_binary_precision_limit() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "integer-float-rounded-sum.w".into(), "r1".into());
    let script = r#"%%start
        bool(u32) binary32 = fn(input) {
            if (input >= 16777214 && input <= 16777216) {
                f32 value = core.uint_to_float<f32>(input) + 2.0;
                f64 wide = core.float_extend<f64>(value);
                (wide == 16777216.0) == (input < 16777216)
                    && wide != 16777217.0
                    && ((wide > 16777216.0) == (input == 16777216))
            } else { true }
        };
        bool(u64) binary64 = fn(input) {
            if (input >= 9007199254740990 && input <= 9007199254740992) {
                f64 value = core.uint_to_float<f64>(input) + 2.0;
                (value == 9007199254740992.0) == (input < 9007199254740992)
                    && ((value > 9007199254740992.0) == (input == 9007199254740992))
            } else { true }
        };
        bool(u64) decimal_scale = fn(input) {
            if (input >= 900719925474100 && input <= 900719925474102) {
                f64 value = core.uint_to_float<f64>(input) * 10.0;
                (value >= 9007199254741010.0) == (input >= 900719925474101)
                    && value != 9007199254741002.0
            } else { true }
        };
    %%end"#;
    for root in ["binary32", "binary64", "decimal_scale"] {
        assert_decimal_root(source.clone(), script.into(), root);
    }
}

#[test]
fn narrowing_an_exact_binary64_integer_preserves_binary32_rounding_and_signed_zero() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "narrow-f64-integer.w".into(), "r1".into());
    let script = r#"%%start
        bool(u32) observe = fn(input) {
            if (input <= 16777218) {
                f64 exact = core.uint_to_float<f64>(input);
                f32 narrowed = core.float_trunc<f32>(exact);
                f64 widened = core.float_extend<f64>(narrowed);
                f32 negative = core.float_trunc<f32>(-exact);
                f64 negative_widened = core.float_extend<f64>(negative);
                bool ties = ((widened > 16777216.0) == (input == 16777218))
                    && widened != 16777217.0 && negative_widened != -16777217.0;
                bool zero = if (input == 0) {
                    core.bitcast<u32>(negative) == 2147483648
                        && core.bitcast<u64>(negative_widened) == 9223372036854775808
                } else { true };
                ties && zero
            } else { true }
        };
    %%end"#;
    assert_decimal_root(source, script.into(), "observe");
}

#[test]
fn integer_derived_float_products_preserve_the_sign_of_an_exact_zero() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "integer-float-product-sign.w".into(), "r1".into());
    let script = r#"%%start
        bool(u16) exact_scale = fn(input) {
            f32 value = core.uint_to_float<f32>(input);
            f32 direct = value * -3.0;
            f32 reverse = -3.0 * value;
            f32 reflected = -value * 3.0;
            bool zero = if (input == 0) {
                core.bitcast<u32>(direct) == 2147483648
                    && core.bitcast<u32>(reverse) == 2147483648
                    && core.bitcast<u32>(reflected) == 2147483648
            } else { true };
            zero && direct == reverse && reverse == reflected && ((direct <= -9.0) == (input >= 3))
        };
        bool(u32) rounded_scale = fn(input) {
            if (input <= 16777216) {
                f32 value = core.uint_to_float<f32>(input);
                f32 product = -3.0 * value;
                f64 wide = core.float_extend<f64>(product);
                bool zero = if (input == 0) {
                    core.bitcast<u64>(wide) == 9223372036854775808
                } else { true };
                zero && ((wide < 0.0) == (input != 0)) && wide != -50331645.0
            } else { true }
        };
    %%end"#;
    for root in ["exact_scale", "rounded_scale"] {
        assert_decimal_root(source.clone(), script.into(), root);
    }
}

#[test]
fn finite_non_power_of_two_scaling_proves_exact_cuts_at_the_original_float_width() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "float-rounded-scale-cuts.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f32) observe = fn(input) {
            if (input >= -100.0 && input <= 100.0) {
                f32 tripled = input * 3.0;
                f32 third = input / 3.0;
                f32 negative_third = input / -3.0;
                f32 negative_tripled = -3.0 * input;
                ((tripled >= 6.0) == (input >= 2.0)) &&
                    ((third <= 4.0) == (input <= 12.0)) &&
                    ((negative_third <= -4.0) == (input >= 12.0)) &&
                    ((negative_tripled <= -6.0) == (input >= 2.0)) &&
                    (tripled == (3.0 * input))
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed finite mechanical operation"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared float comparison"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn rounded_float_translation_keeps_tie_cuts_and_negative_zero_on_reflection() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "float-rounded-translation.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f32) observe = fn(input) {
            if (input >= -100.0 && input <= 100.0) {
                u32 cut_bits = 1077936127;
                f32 cut = core.bitcast<f32>(cut_bits);
                f32 sum = input + 3.0;
                f32 negated = -sum;
                bool exact_boundary = (sum >= 6.0) == (input >= cut);
                bool reflected_boundary = (negated <= -6.0) == (input >= cut);
                bool zero_bits = if (input == -3.0) {
                    core.bitcast<u32>(sum) == 0 && core.bitcast<u32>(negated) == 2147483648
                } else { true };
                exact_boundary && reflected_boundary && zero_bits
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed finite rounded translation"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared floating translation"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_sparse_rounded_float_image_does_not_author_an_unattained_rank() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "float-scale-hole.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f32(f32) observe = fn(input) {
            u32 upper_bits = 1065353218;
            if (input >= 1.0 && input <= core.bitcast<f32>(upper_bits)) {
                input * 3.0
            } else { 3.0 }
        };
        bool(f32) inspect_bits = fn(input) {
            u32 upper_bits = 1065353218;
            if (input >= 1.0 && input <= core.bitcast<f32>(upper_bits)) {
                f32 projected = input * 3.0;
                u32 bits = core.bitcast<u32>(projected);
                bits != 1077936129 && core.bitcast<f32>(bits) == projected
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed sparse rounded result"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared rounded result"); };
    assert!(run.pending.is_empty() && !run.returns.is_empty());
    let rows = run.returns.into_iter().map(|row| (row.path, row.outputs[0].clone())).collect::<Vec<_>>();
    let unattained = Value::Float32(0x4040_0001);
    assert!(rows.iter().all(|(path, observed)|
        PureOp::CompareScalars(Relation::Ne).transfer(path, &[observed.clone(), unattained.clone()])
            .is_some_and(|rows| matches!(&rows.values[..], [(_, Value::Bool(test))]
                if path.fact(test) == ConditionFact::AlwaysTrue))));
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F32), &rows).unwrap();
    assert!(matches!(&selected.value, wosy_compiler::symbolic::SelectedValue::FloatRankImage {
        symbolic_bounds, intervals, integer_strides, representation_strides, ..
    } if symbolic_bounds.len() == 1 && integer_strides.is_empty() && representation_strides.is_empty()
        && intervals.iter().all(|point| point.low == point.high)),
        "a rounded image with holes must not author an exact dense range: {:?}", selected.value);
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "inspect_bits".into(),
    }).result else { panic!("typed bit projection"); };
    let SemanticLookup::Found(inspections) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("real bit observation"); };
    assert!(inspections.pending.is_empty() && !inspections.returns.is_empty());
    assert!(inspections.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn rounding_a_previously_rounded_float_uses_the_same_base_coordinate() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "composed-float-rounding.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(f32) observe = fn(input) {
            if (input >= -100.0 && input <= 100.0) {
                f32 scaled = input * 3.0;
                f32 floored = core.float_floor(scaled);
                f32 ceiled = core.float_ceil(scaled);
                f32 same = core.float_round_nearest(floored);
                ((floored >= 6.0) == (input >= 2.0)) &&
                    ((ceiled <= 6.0) == (input <= 2.0)) &&
                    (same == floored)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed composed float rounding"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared composed rounding"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn one_integer_from_a_sparse_rounded_float_image_is_authorable_without_float_density() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "float-sparse-singleton-integer.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u32(f32) observe = fn(input) {
            if (input >= 0.0 && input <= 0.1) {
                core.float_to_uint_trunc<u32>(input * 3.0)
            } else { 0 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed integer projection"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared integer projection"); };
    assert!(run.pending.is_empty() && !run.returns.is_empty());
    let rows = run.returns.into_iter().map(|row| (row.path, row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::U32), &rows).unwrap();
    assert!(matches!(&selected.value, wosy_compiler::symbolic::SelectedValue::Integer(intervals)
        if matches!(&intervals[..], [zero] if zero.low == 0.into() && zero.high == 0.into())));
}

#[test]
fn fixed_low_bits_of_a_scaled_quotient_preserve_the_original_integer() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (path, input) = ty.constrain_input(&PathCondition::default(), Variable(123)).unwrap();
    let val = |v: u64| Value::Integer(Term::constant(v));
    let apply = |operation: PureOp, a, b| {
        let transfer = operation.transfer(&path, &[a, b]).expect("typed residue composition");
        assert_eq!(transfer.values.len(), 1);
        assert!(transfer.arithmetic_violation.is_empty());
        transfer.values.into_iter().next().unwrap().1
    };
    let quarter = apply(PureOp::DivTrunc(ty.clone()), Value::Integer(input), val(4));
    let at_four = apply(PureOp::MulWrapping(ty.clone()), quarter, val(4));
    let with_two = apply(PureOp::AddWrapping(ty.clone()), at_four.clone(), val(2));
    let mask = |op| PureOp::Bitwise(op, ty.clone());
    assert!(matches!(apply(mask(BinaryOperator::BitAnd), with_two.clone(), val(3)),
        Value::Integer(bits) if bits == Term::constant(2)));
    let toggled = apply(mask(BinaryOperator::BitXor), with_two, val(3));
    let ored = apply(mask(BinaryOperator::BitOr), at_four, val(1));
    let same = apply(PureOp::CompareIntegers(Relation::Eq), toggled, ored);
    assert!(matches!(same, Value::Bool(test) if path.fact(&test) == ConditionFact::AlwaysTrue));
}

#[test]
fn exact_float_conversion_keeps_the_stride_of_a_scaled_integer_quotient() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "float-quotient-witness-stride.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f32(u64) observe = fn(input) {
            if (input < 40) {
                u64 index = core.div_trunc<u64>(input, 2);
                core.uint_to_float<f32>(index << 2)
            } else { 0.0 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed exact float conversion"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared stride-carrying float conversion"); };
    assert!(run.pending.is_empty() && !run.returns.is_empty());
    let rows = run.returns.into_iter().map(|row| (row.path, row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::F32), &rows).unwrap();
    assert!(matches!(&selected.value, wosy_compiler::symbolic::SelectedValue::FloatProgressions { strides, .. }
        if matches!(&strides[..], [band] if band.low == 0.into() && band.high == 76.into() && band.step == 4.into())),
        "not all intermediate floats are attainable: {:?}", selected.value);
}

#[test]
fn signed_remainder_of_a_divided_stride_follows_the_dividend_and_not_the_divisor() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "quotient-signed-residue.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) observe = fn(input) {
            if (input >= -100 && input <= 100) {
                i64 index = core.div_trunc<i64>(input, 3);
                i64 strided = core.add_wrapping<i64>(core.mul_wrapping<i64>(index, 4), 2);
                i64 positive_divisor = core.rem<i64>(strided, 4);
                i64 negative_divisor = core.rem<i64>(strided, -4);
                (positive_divisor == negative_divisor) &&
                    ((positive_divisor == 2) == (input >= -2)) &&
                    ((positive_divisor == -2) == (input <= -3))
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed signed residues"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared conditioned remainder"); };
    assert!(run.pending.is_empty() && !run.returns.is_empty());
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_divided_index_is_proved_below_its_original_sparse_extent() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "original-extent-quotient-index.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) observe = fn(input) {
            if (input > 0 && input <= 1000000000000000) {
                u64 index = core.div_trunc<u64>(input, 2);
                u8[input] sparse;
                sparse[index] = 17;
                index < input && sparse[index] == 17
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed original extent"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("prepared large sparse extent without enumeration"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_complementary_rounded_affine_index_keeps_the_original_signed_coordinate() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "complementary-affine-index.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) signed = fn(input) {
            if (input >= -1000000000 && input <= 1000000000) {
                i64 numerator = core.add_wrapping<i64>(core.mul_wrapping<i64>(input, 2), 1);
                i64 part = core.div_trunc<i64>(numerator, 3);
                i64 remaining = core.sub_wrapping<i64>(input, part);
                ((remaining >= 1) == (input >= 2)) &&
                    ((remaining <= -1) == (input <= -1))
            } else { true }
        };
        bool(u64) unsigned = fn(input) {
            u64 half = core.div_trunc<u64>(input, 2);
            u64 remaining = core.sub_wrapping<u64>(input, half);
            ((remaining > 0) == (input > 0)) &&
                ((remaining == 1) == (input == 1 || input == 2))
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    for name in ["signed", "unsigned"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed original extent"); };
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("prepared exact complementary index"); };
        assert!(run.pending.is_empty(), "{name}: {:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        assert!(!run.returns.is_empty() && run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
}

#[test]
fn real_contract_failure_authors_only_selected_sparse_numeric_placeholders() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "sparse-witness-placeholder.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        unit(f32) observe = fn(input) {
            u32 high_bits = 1065353218;
            if (input >= 1.0 && input <= core.bitcast<f32>(high_bits)) {
                f32 projected = input * 3.0;
                u32 observed_bits = core.bitcast<u32>(projected);
                core.require(observed_bits == 1077936129, {
                    .stdout = "";
                    .stderr = "unattainable representation";
                    .code = 1;
                    .files = [{.path = "selected.json"; .state = {.projected = projected; .bits = observed_bits;};}];
                });
            };
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = evaluator.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("typed contract roots"); };
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("the real contract failure retains a sparse witness"); };
    let [file] = output.files.as_slice() else { panic!("one authored file state"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed selected state"); };
    let projected = &state["value"]["projected"]["value"];
    assert_eq!(projected["kind"], "symbolic_float");
    assert_eq!(projected["minimum"].as_f64(), Some(3.0));
    assert_eq!(projected["maximum"].as_f64(), Some(f64::from(f32::from_bits(0x4040_0003))));
    let bits = &state["value"]["bits"]["value"];
    assert_eq!(bits["kind"], "symbolic_integer");
    assert_eq!(bits["minimum"].as_u64(), Some(0x4040_0000));
    assert_eq!(bits["maximum"].as_u64(), Some(0x4040_0003));
    assert!(projected.as_object().is_some_and(|fields| fields.len() == 3));
    assert!(bits.as_object().is_some_and(|fields| fields.len() == 3));
    assert!(state["value"].get("input").is_none() && state.get("trace").is_none());
}

#[test]
fn a_selected_wrapped_square_preserves_its_exact_nondense_image() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "square-state.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        unit(u8) observe = fn(input) {
            if (input >= 16 && input <= 18) {
                u8 square = core.mul_wrapping<u8>(input, input);
                core.require(square == 1, {
                    .stdout = ""; .stderr = "impossible square"; .code = 1;
                    .files = [{.path = "selected.json"; .state = {.square = square;};}];
                });
            };
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = evaluator.check_roots(&(&source).into(), RootCoverage::Package, &mut Host)
        else { panic!("typed contract roots"); };
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("the impossible square retains the authored report"); };
    let [file] = output.files.as_slice() else { panic!("one authored file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("selected square state"); };
    let square = &state["value"]["square"]["value"];
    assert_eq!(square["kind"], "square_progression");
    assert_eq!(square["minimum_magnitude"].as_u64(), Some(16));
    assert_eq!(square["maximum_magnitude"].as_u64(), Some(18));
    assert_eq!(square["magnitude_step"].as_u64(), Some(1));
    assert_eq!(square["subtract"].as_u64(), Some(256));
    assert_eq!(square.as_object().unwrap().len(), 5);
    assert!(state["value"].get("input").is_none());
}

#[test]
fn an_exact_divided_index_factory_is_projected_without_enumerating_generated_lanes() {
    struct FactoryGate;
    impl RegionInputs for FactoryGate {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_generator(&self, target: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool {
            target.template.function.name == "factory"
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "divided-factory.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) factory = fn(index) { core.div_trunc<u64>(index, 3) };
        bool(u64) observe = fn(count) {
            if (count > 4 && count <= 1000000000000000) {
                u64[] generated = [factory; count];
                u64 index = core.sub_wrapping<u64>(count, 1);
                generated[index] == core.div_trunc<u64>(index, 3)
            } else { true }
        };
        unit(u64) report = fn(count) {
            if (count == 1000000000000000) {
                u64[] generated = [factory; count];
                core.require(false, {
                    .stdout = "";
                    .stderr = "selected generated family";
                    .code = 1;
                    .files = [{.path = "array.json"; .state = {.selected = generated;};}];
                });
            };
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed generator factory result"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let root: Root = body.template_id().unwrap().clone().into();
    let u64_type = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (path, count) = u64_type.constrain_input(&PathCondition::default(), Variable(124)).unwrap();
    let SemanticLookup::Found(run) = evaluator.partition_callable_with_inputs(&root, path,
        Arc::from([RegionInput::Ready(Value::Integer(count))]), &mut FactoryGate)
        else { panic!("prepared generator"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.calls.is_empty() && !run.returns.is_empty());
    assert!(run.returns.iter().any(|row| row.trace.steps().iter()
        .any(|step| matches!(step, TraceStep::ExactGenerator { .. }))));
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));

    let SemanticLookup::Found(roots) = evaluator.check_roots(&(&source).into(), RootCoverage::Package, &mut FactoryGate)
        else { panic!("typed report roots"); };
    let Some(ClosedContracts::FirstViolation(output)) = evaluator.finish_closed_contracts(&roots).unwrap()
        else { panic!("authored generated-array failure"); };
    let [file] = output.files.as_slice() else { panic!("one authored state"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("typed state"); };
    let selected = &state["value"]["selected"]["value"];
    assert_eq!(selected["length"].as_u64(), Some(1_000_000_000_000_000));
    assert_eq!(selected["elements"]["kind"], "index_quotient");
    assert_eq!(selected["elements"]["divisor"].as_u64(), Some(3));
}

#[test]
fn an_index_factory_with_an_authored_gate_keeps_its_real_failure() {
    struct FactoryGate;
    impl RegionInputs for FactoryGate {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_generator(&self, target: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool {
            target.template.function.name == "factory"
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "authored-factory-gate.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) factory = fn(index) {
            core.require(index != 1, {.stdout = ""; .stderr = "actual index"; .code = 1; .files = [];});
            core.div_trunc<u64>(index, 3)
        };
        bool() observe = fn {
            u64[] generated = [factory; 3];
            core.array_len(&generated) == 3
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed guarded factory caller"); };
    let root: Root = body.template_id().unwrap().clone().into();
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_callable_with_inputs(&root, PathCondition::default(),
        Arc::from([]), &mut FactoryGate)
        else { panic!("real guarded factory"); };
    assert!(run.pending.is_empty() && !run.contract_failures.is_empty());
    assert!(run.calls.iter().any(|call| matches!(&call.activation.target,
        wosy_compiler::symbolic::ActivationTarget::Nominal(instance) if instance.template.function.name == "factory")));
    assert!(!run.returns.iter().any(|row| row.trace.steps().iter()
        .any(|step| matches!(step, TraceStep::ExactGenerator { .. }))));
}

#[test]
fn a_fixed_boundary_proves_a_truncated_multiple_in_one_divisor_band() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "multiple-threshold.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64,u64) observe = fn(width, adjust) {
            if (width >= 100000000 && width <= 106000000 && adjust >= 1 && adjust <= 2) {
                u64 reduced = core.sub_wrapping<u64>(width, adjust);
                u64 dividend = core.mul_wrapping<u64>(reduced, 6);
                u64 quotient = core.div_trunc<u64>(dividend, width);
                u64 multiple = core.mul_wrapping<u64>(quotient, width);
                multiple <= 530000000 && multiple >= 500000000
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("the typed divisor range"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual symbolic root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.len() >= 2 && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn correlated_dividend_and_divisor_prove_a_bound_across_quotient_bands() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "multiple-remainder-bound.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) observe = fn(width) {
            if (width >= 10 && width <= 100) {
                u64 dividend = core.add_wrapping<u64>(width, 10);
                u64 quotient = core.div_trunc<u64>(dividend, width);
                u64 multiple = core.mul_wrapping<u64>(quotient, width);
                multiple > 10
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("the typed divisor range"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual symbolic root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.len() >= 2 && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn common_scale_cancellation_does_not_rewrite_the_original_divisor() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "proportional-quotients.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64,u64) observe = fn(numerator, width) {
            if (numerator <= 1000000000000000 && width > 0 && width <= 1000000000000000) {
                u64 original = core.div_trunc<u64>(numerator, width);
                u64 scaled_numerator = core.mul_wrapping<u64>(numerator, 4);
                u64 scaled_width = core.mul_wrapping<u64>(width, 4);
                u64 scaled = core.div_trunc<u64>(scaled_numerator, scaled_width);
                u64 rest = core.rem<u64>(scaled_numerator, scaled_width);
                u64 multiple = core.mul_wrapping<u64>(scaled, scaled_width);
                original == scaled && core.sub_wrapping<u64>(original, scaled) == 0
                    && rest < scaled_width && core.add_wrapping<u64>(multiple, rest) == scaled_numerator
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("the original prepared function"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("symbolic root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.len() >= 2 && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn quotient_arithmetic_uses_operand_equality_and_sign_proved_in_this_row() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "related-signed-quotients.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64,i64,i64,i64) observe = fn(numerator,twin,width,peer) {
            if (numerator >= 0 && twin == numerator && width > 0 && peer == width) {
                i64 forward = core.div_trunc<i64>(numerator, width);
                i64 repeat = core.div_trunc<i64>(twin, peer);
                i64 negative_width = core.sub_wrapping<i64>(0, peer);
                i64 negative = core.div_trunc<i64>(twin, negative_width);
                i64 restore = core.mul_wrapping<i64>(negative, negative_width);
                i64 first_remainder = core.rem<i64>(numerator, width);
                i64 second_remainder = core.rem<i64>(twin, negative_width);
                forward == repeat && first_remainder == second_remainder
                    && core.add_wrapping<i64>(restore, first_remainder) == numerator && core.sub_wrapping<i64>(forward, repeat) == 0
                    && core.add_wrapping<i64>(forward, negative) == 0
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("the original prepared function"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("symbolic root"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.len() >= 2 && run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_proved_displacement_combines_multi_band_wrapping_images() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "displaced-residue.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64,u64) observe = fn(left,right) {
            if (right > left && core.sub_wrapping<u64>(right,left) == 1) {
                u64 first = core.mul_wrapping<u64>(left, 6);
                u64 second = core.mul_wrapping<u64>(right, 10);
                u64 combined = core.add_wrapping<u64>(first, second);
                u64 expected = core.add_wrapping<u64>(core.mul_wrapping<u64>(left, 16), 10);
                combined == expected && combined != core.add_wrapping<u64>(expected, 1)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("the original prepared function"); };
    let template = body.template_id().expect("single template");
    let mut evaluator = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(template)
        else { panic!("symbolic root"); };
    assert!(run.pending.is_empty());
    assert!(run.returns.len() >= 2, "both the relation and its complement execute");
    for row in run.returns {
        let [Value::Bool(truth)] = row.outputs.as_slice() else { panic!("a Bool return"); };
        assert_eq!(row.path.fact(truth), ConditionFact::AlwaysTrue);
    }
}

#[test]
fn multi_band_machine_wrapping_preserves_its_phase_and_original_coordinate() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "complete-machine-period.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) even = fn(input) { core.mul_wrapping<u64>(input, 6) };
        u64(u64) quartile = fn(input) {
            core.mul_wrapping<u64>(core.div_trunc<u64>(input, 4), 12)
        };
        bool(u64) check_quartile = fn(input) {
            u64 product = core.mul_wrapping<u64>(core.div_trunc<u64>(input, 4), 12);
            u64 reflected = core.sub_wrapping<u64>(0, product);
            product != 2 && (product & 3) == 0 && core.add_wrapping<u64>(product, reflected) == 0
        };
        bool(u64) check_phase = fn(input) {
            u64 product = core.mul_wrapping<u64>(input, 6);
            u64 reflected = core.sub_wrapping<u64>(0, product);
            u64 odd = core.add_wrapping<u64>(product, 1);
            product != 1 && (product & 1) == 0 && (odd & 1) == 1
                && core.add_wrapping<u64>(product, reflected) == 0
        };
        u64(u64) partial = fn(input) {
            if (input < 7) { core.mul_wrapping<u64>(input, 9223372036854775807) } else { 0 }
        };
        bool(u64) inverse = fn(input) {
            if (input < 7) {
                u64 result = core.mul_wrapping<u64>(input, 9223372036854775807);
                u64 related = core.mul_wrapping<u64>(input, 9223372036854775805);
                ((result == 9223372036854775805) == (input == 3)) && result != 1
                    && result < 18446744073709551615
                    && ((result == related) == (input == 0))
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let template = |name: &str| {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed machine integer {name}"); };
        body.template_id().unwrap().clone()
    };
    let mut evaluator = PreparedExecution::new(&prepared);
    for name in ["check_phase", "check_quartile", "inverse"] {
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&template(name))
            else { panic!("prepared machine-period operation {name}"); };
        assert!(run.pending.is_empty(), "{name}: {:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
        assert!(!run.returns.is_empty() && run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
            if row.path.fact(test) == ConditionFact::AlwaysTrue)));
    }
    for (name, step) in [("even", 2_u64), ("quartile", 4)] {
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&template(name))
            else { panic!("prepared full period observation {name}"); };
        let rows = run.returns.into_iter().map(|row| (row.path, row.outputs[0].clone())).collect::<Vec<_>>();
        let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::U64), &rows).unwrap();
        assert!(matches!(&selected.value, wosy_compiler::symbolic::SelectedValue::IntegerProgressions { intervals, strides }
            if intervals.is_empty() && matches!(&strides[..], [image] if image.low == 0.into()
                && image.high == (u64::MAX - step + 1).into() && image.step == step.into())));
    }
    let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable(&template("partial"))
        else { panic!("prepared partial machine period"); };
    let rows = run.returns.into_iter().map(|row| (row.path, row.outputs[0].clone())).collect::<Vec<_>>();
    let selected = evaluator.select_state(&SemanticType::Primitive(SemanticPrimitive::U64), &rows).unwrap();
    assert!(matches!(&selected.value, wosy_compiler::symbolic::SelectedValue::IntegerObservations {
        symbolic_bounds, strides, ..
    } if strides.is_empty() && matches!(&symbolic_bounds[..], [partial]
        if partial.low == 0.into() && partial.high == (u64::MAX - 1).into())));
}

#[test]
fn exact_recursive_translation_uses_the_wider_destination_abi() {
    struct AllowPureCount;
    impl RegionInputs for AllowPureCount {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_cycle_summary(&self, templates: &[wosy_compiler::SemanticTemplateId]) -> bool {
            templates.iter().all(|template| template.function.name == "count_plus_three")
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "wider-recursive-translation.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u128(u64) count_plus_three = fn(count) {
            if (count == 0) { 3 }
            else {
                u64 smaller = core.sub_wrapping<u64>(count, 1);
                core.add_wrapping<u128>(count_plus_three(smaller), 1)
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "count_plus_three".into(),
    }).result else { panic!("typed wider recurrence"); };
    let root: Root = body.template_id().unwrap().clone().into();
    let mut evaluator = PreparedExecution::new(&prepared);
    let source_type = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (path, count) = source_type.constrain_input(&PathCondition::default(), Variable(125)).unwrap();
    let SemanticLookup::Found(run) = evaluator.partition_callable_with_inputs(&root, path,
        Arc::from([RegionInput::Ready(Value::Integer(count.clone()))]), &mut AllowPureCount)
        else { panic!("prepared wider recurrence"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(!run.returns.is_empty() && run.returns.iter().all(|row| matches!(&row.outputs[..], [output]
        if row.path.same_observed_value(output, &Value::Integer(count.translate(3))))));
    assert!(run.returns.iter().any(|row| row.trace.steps().iter().any(|step| matches!(step, TraceStep::ExactInduction { .. }))));
}

#[test]
fn counted_recursion_can_transport_a_finite_float_without_using_it_as_a_rank() {
    struct AllowKeep;
    impl RegionInputs for AllowKeep {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_cycle_summary(&self, templates: &[wosy_compiler::SemanticTemplateId]) -> bool {
            templates.iter().all(|template| template.function.name == "keep")
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "recursive-finite-payload.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        f64(u64, f64) keep = fn(depth, payload) {
            if (depth == 0) { payload }
            else { keep(core.sub_wrapping<u64>(depth, 1), payload) }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "keep".into(),
    }).result else { panic!("typed finite recurrence"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let (path, depth) = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap()
        .constrain_input(&PathCondition::default(), Variable(39)).unwrap();
    let mut inputs = evaluator.typed_value_partitions(&SemanticType::Primitive(SemanticPrimitive::F64), &path,
        &mut EvaluationIds::default()).unwrap();
    let (path, payload) = inputs.pop().unwrap();
    let SemanticLookup::Found(run) = evaluator.partition_callable_with_inputs(
        &body.template_id().unwrap().clone().into(), path,
        Arc::from([RegionInput::Ready(Value::Integer(depth)), RegionInput::Ready(payload.clone())]), &mut AllowKeep)
        else { panic!("real finite payload recurrence"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(run.returns.iter().any(|row| row.trace.steps().iter().any(|step|
        matches!(step, TraceStep::ExactInduction { repeat_count: Some(_), .. }))));
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [output]
        if row.path.same_observed_value(output, &payload))));
}

#[test]
fn a_strict_counted_prefix_does_not_need_an_unrelated_wrapping_payload_rank() {
    struct AllowReach;
    impl RegionInputs for AllowReach {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_cycle_summary(&self, templates: &[wosy_compiler::SemanticTemplateId]) -> bool {
            templates.iter().all(|template| matches!(template.function.name.as_str(), "reaches" | "late_rank"))
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "recursive-sufficient-prefix.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64, i64, i64) reaches = fn(depth, left, right) {
            if (depth == 0) { true }
            else {
                i64 changed = core.sub_wrapping<i64>(left, right);
                reaches(core.sub_wrapping<u64>(depth, 1), changed, right)
            }
        };
        bool(u8, u64) late_rank = fn(unrelated, depth) {
            if (depth == 0) { true }
            else { late_rank(core.add_wrapping<u8>(unrelated, 1), core.sub_wrapping<u64>(depth, 1)) }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut evaluator = PreparedExecution::new(&prepared);
    for name in ["reaches", "late_rank"] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed recurring arithmetic {name}"); };
        let SemanticLookup::Found(run) = evaluator.partition_symbolic_callable_with_inputs(
            body.template_id().unwrap(), &mut AllowReach) else { panic!("actual recurrence"); };
        assert!(run.pending.is_empty(), "{name}: {:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
        assert!(run.returns.iter().any(|row| row.trace.steps().iter().any(|step| matches!(step, TraceStep::ExactInduction { .. }))));
        assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(value)]
            if row.path.fact(value) == ConditionFact::AlwaysTrue)));
    }
}

#[test]
fn repeated_or_complementary_boolean_facts_do_not_partition_the_same_observation() {
    let path = PathCondition::default();
    let present = Condition::Input(wosy_compiler::symbolic::BooleanInput(4));
    let absent = Condition::Not(Box::new(present.clone()));
    let all = Condition::Or(Box::new(present.clone()), Box::new(absent.clone()));
    let none = Condition::And(Box::new(present.clone()), Box::new(absent.clone()));
    assert_eq!(path.refine(&all, true).len(), 1);
    assert_eq!(path.refine(&none, false).len(), 1);
    assert_eq!(path.refine(&all, true)[0].fact(&present), ConditionFact::BothPossible);
    let unequal = PureOp::CompareBooleans(Relation::Ne)
        .transfer(&path, &[Value::Bool(present), Value::Bool(absent)]).unwrap();
    assert!(matches!(&unequal.values[..], [(_, Value::Bool(Condition::Constant(true)))]));
}

#[test]
fn a_later_guard_reduces_a_wrapped_value_to_its_actual_monotone_band() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "narrowed-wrap.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u8) check_band = fn(input) {
            u8 before_guard = core.mul_wrapping<u8>(input, 5);
            if (input >= 104 && input <= 110) {
                u8 after_guard = core.mul_wrapping<u8>(input, 5);
                before_guard == after_guard && before_guard < 40
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "check_band".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("symbolic body"); };
    assert!(run.pending.is_empty());
    assert!(!run.returns.is_empty());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn remainder_keeps_the_dividend_sign_across_unboundedly_many_quotients() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "wide-remainder.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i128) signed_residual = fn(input) {
            i128 by_positive = core.rem<i128>(input, 5);
            i128 by_negative = core.rem<i128>(input, -5);
            if (input < 0) {
                by_positive == by_negative && by_positive <= 0 && by_positive > -5
            } else {
                by_positive == by_negative && by_positive >= 0 && by_positive < 5
            }
        };
        bool(u128) unsigned_residual = fn(input) {
            u128 remainder = core.rem<u128>(input, 5);
            remainder < 5
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut execution = PreparedExecution::new(&prepared);
    for name in ["signed_residual", "unsigned_residual"] {
        let id = SemanticBodyId { module: (&source).into(), name: name.into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("{name}: typed body"); };
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("{name}: symbolic body"); };
        assert!(run.pending.is_empty(), "{name}: {} pending", run.pending.len());
        assert!(!run.returns.is_empty());
        assert!(run.returns.iter().all(|row|
            matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)), "{name}");
    }
}

#[test]
fn a_later_guard_across_one_wrap_uses_the_original_coordinate_on_both_sides() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "wrap-boundary.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u8) check_bands = fn(input) {
            u8 previously_observed = core.mul_wrapping<u8>(input, 5);
            if (input >= 100 && input <= 110) {
                (previously_observed < 20) == (input >= 103 && input <= 106)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "check_bands".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("symbolic body"); };
    assert!(run.pending.is_empty(), "{} pending", run.pending.len());
    assert!(!run.returns.is_empty());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn two_retained_wraps_follow_distinct_cuts_of_the_same_input() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "correlated-wrap-boundaries.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u8) check_two_bands = fn(input) {
            u8 five = core.mul_wrapping<u8>(input, 5);
            u8 seven = core.mul_wrapping<u8>(input, 7);
            if (input >= 100 && input <= 110) {
                (five < seven) == (input >= 103 && input <= 109)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "check_two_bands".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed body"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("symbolic body"); };
    assert!(run.pending.is_empty(), "{} pending", run.pending.len());
    assert!(!run.returns.is_empty());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn nested_word_masks_are_ordered_over_the_full_original_integer_domain() {
    let ty = IntegerType::from_primitive(SemanticPrimitive::U128).unwrap();
    let (path, input) = ty.constrain_input(&PathCondition::default(), Variable(98)).unwrap();
    let mask = |mask| {
        let partition = PureOp::Bitwise(BinaryOperator::BitAnd, ty.clone())
            .transfer(&path, &[Value::Integer(input.clone()), Value::Integer(Term::constant(mask))]).unwrap();
        let [(_, result)] = partition.values.as_slice() else { panic!("one compact wrapped rank"); };
        result.clone()
    };
    let args = [mask(255_u128), mask(65535_u128)];
    let decide = |row: &PathCondition, relation| {
        let comparison = PureOp::CompareIntegers(relation).transfer(row, &args).unwrap();
        let [(_, Value::Bool(test))] = comparison.values.as_slice() else { panic!("single actual comparison"); };
        row.fact(test)
    };
    assert_eq!(decide(&path, Relation::Le), ConditionFact::AlwaysTrue);
    assert_eq!(decide(&path, Relation::Gt), ConditionFact::AlwaysFalse);
    for (value, strict) in [(1_u128, ConditionFact::AlwaysFalse), (257, ConditionFact::AlwaysTrue)] {
        let point = path.constrain_integer(&input, value, value).unwrap();
        assert_eq!(decide(&point, Relation::Lt), strict);
    }
}

#[test]
fn a_runtime_edge_backed_by_the_same_cfg_is_not_blocked_by_a_later_open_point() {
    use wosy_compiler::SemanticFlowGuard as Guard;
    use wosy_compiler::symbolic::RuntimeCorridorEvidence as Evidence;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "runtime-open-suffix.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        enum Choice { skip; keep(u8); }
        u8() after_match = fn {
            Choice selected = Choice::keep(4);
            u8 result = match(selected) { skip { 9 } keep(value) { value } };
            core.this_artifact_id();
            result
        };
        u8() before_match = fn {
            core.this_artifact_id();
            Choice selected = Choice::keep(4);
            match(selected) { skip { 9 } keep(value) { value } }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    for (name, evidence) in [("after_match", Evidence::Impossible), ("before_match", Evidence::Unknown)] {
        let id = SemanticBodyId { module: (&source).into(), name: name.into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed {name}"); };
        let root = Root::from(body.template_id().unwrap().clone());
        let mut interpreter = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = interpreter.flow(&root) else { panic!("prepared Match"); };
        let skip = flow.edges.iter().find(|edge| matches!(edge.guard, Guard::Match { index: 0, tag: Some(_), .. })).unwrap();
        let keep = flow.edges.iter().find(|edge| matches!(edge.guard, Guard::Match { index: 1, tag: Some(_), .. })).unwrap();
        assert_eq!(interpreter.observe_runtime_corridor(&root, None, skip.from, &[*skip]), evidence, "{name}");
        assert_eq!(interpreter.prove_runtime_edges_dead_at(&root, None, &[*skip, *keep]),
            vec![evidence == Evidence::Impossible, false], "{name}");
    }
}

#[test]
fn ordinary_arithmetic_preserves_the_sign_and_source_of_a_periodic_result() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "shifted-remainder.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) move_residual = fn(input) {
            i64 residue = core.rem<i64>(input, 5);
            i64 shifted = core.add_wrapping<i64>(residue, 9);
            i64 reflected = core.sub_wrapping<i64>(0, residue);
            i64 doubled = core.mul_wrapping<i64>(residue, 2);
            shifted > residue && shifted >= 5 && shifted <= 13
                && reflected >= -4 && reflected <= 4 && doubled >= -8 && doubled <= 8
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "move_residual".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed residual"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("symbolic residual"); };
    assert!(run.pending.is_empty(), "{} pending", run.pending.len());
    assert!(!run.returns.is_empty());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn low_bit_masks_and_integer_truncation_share_original_machine_coordinates() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "wide-low-bits.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(i64) mask_signed = fn(input) {
            i64 lower = input & 255;
            u8 truncated = core.int_trunc<u8>(input);
            lower == core.int_extend<i64>(truncated)
        };
        bool(u128) mask_unsigned = fn(input) {
            u128 lower = input & 1023;
            lower == core.rem<u128>(input, 1024)
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut execution = PreparedExecution::new(&prepared);
    for name in ["mask_signed", "mask_unsigned"] {
        let id = SemanticBodyId { module: (&source).into(), name: name.into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed {name}"); };
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("symbolic {name}"); };
        assert!(run.pending.is_empty(), "{name}: {} pending", run.pending.len());
        assert!(!run.returns.is_empty());
        assert!(run.returns.iter().all(|row|
            matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)), "{name}");
    }
}

#[test]
fn right_shift_preserves_exact_aligned_carry_after_a_wide_wrap() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "residue-shift.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) unsigned_carry = fn(input) {
            u64 wrapped = core.mul_wrapping<u64>(input, 512);
            u64 low = core.mul_wrapping<u64>(input, 2) & 72057594037927935;
            (wrapped >> 8) == low
        };
        bool(i64) signed_carry = fn(input) {
            i64 wrapped = core.mul_wrapping<i64>(input, 512);
            i64 shifted = wrapped >> 8;
            shifted >= -36028797018963968 && shifted <= 36028797018963967
        };
        bool(u64) relocated_cut = fn(input) {
            u64 byte_lane = input & 255;
            (byte_lane >> 4) == ((input >> 4) & 15)
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut execution = PreparedExecution::new(&prepared);
    for name in ["unsigned_carry", "signed_carry", "relocated_cut"] {
        let id = SemanticBodyId { module: (&source).into(), name: name.into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed {name}"); };
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("symbolic {name}"); };
        assert!(run.pending.is_empty(), "{name}: {} pending", run.pending.len());
        assert!(!run.returns.is_empty());
        assert!(run.returns.iter().all(|row|
            matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)), "{name}");
    }
}

#[test]
fn a_periodic_array_index_preserves_the_place_and_evaluated_write_version() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "wrapped-index.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) masked_index = fn(input) {
            u8[1024] observed;
            u64 lane = input & 1023;
            observed[lane] = 17;
            observed[core.rem<u64>(input, 1024)] == 17
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "masked_index".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed masked index"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("symbolic masked index"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|open| open.point).collect::<Vec<_>>());
    assert!(!run.returns.is_empty());
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn an_authored_uniform_literal_does_not_need_to_name_an_individual_periodic_lane() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "uniform-periodic.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64) uniform = fn(input) {
            u16[2] values = [17, 17];
            values[input & 1] == 17
        };
        bool(u64) mixed = fn(input) {
            u16[2] values = [17, 9];
            values[input & 1] == 17
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    for (name, uniform) in [("uniform", true), ("mixed", false)] {
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: name.into(),
        }).result else { panic!("typed array {name}"); };
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("actual typed {name}"); };
        let proves_seventeen = run.pending.is_empty() && !run.returns.is_empty()
            && run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(value)]
                if row.path.fact(value) == ConditionFact::AlwaysTrue));
        assert_eq!(proves_seventeen, uniform, "{name}");
    }
}

#[test]
fn a_truncated_multiple_keeps_the_last_sparse_lane_and_its_neighbours() {
    struct FactoryGate;
    impl RegionInputs for FactoryGate {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_generator(&self, target: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool {
            target.template.function.name == "factory"
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "multiple-extent.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64(u64) factory = fn(index) { index };
        bool(u64,u64) observe = fn(numerator,width) {
            if (width >= 2 && numerator >= width && numerator <= 1000000000000000) {
                u64 quotient = core.div_trunc<u64>(numerator,width);
                u64 count = core.mul_wrapping<u64>(quotient,width);
                u64 last = core.sub_wrapping<u64>(count,1);
                u64[] generated = [factory; count];
                bool untouched = generated[last] == last;
                generated[last] = 19;
                untouched && generated[last] == 19 && generated[0] == 0 && core.array_len(&generated) == count
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("multiple extent function"); };
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = eval.partition_symbolic_callable_with_inputs(body.template_id().unwrap(), &mut FactoryGate)
        else { panic!("sparse symbolic array"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.iter().any(|row| row.trace.steps().iter().any(|step| matches!(step, TraceStep::ExactGenerator { .. }))));
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
        if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn a_custom_array_allocator_receives_the_real_scaled_reciprocal_extent() {
    struct FactoryGate;
    impl RegionInputs for FactoryGate {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_exact_generator(&self, target: &SemanticInstanceId, _: &SemanticInvocationTarget) -> bool {
            target.template.function.name == "factory"
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "reciprocal-allocator.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        struct Allocator { *?u8(u64, u64) alloc; unit() free_all; }
        u64(u64) factory = fn(index) { index };
        bool(u64) checked = fn(divisor) {
            if (divisor >= 334 && divisor <= 1000) {
                u64 count = core.div_trunc<u64>(1000, divisor);
                *?u8 backing = null;
                Allocator heap = {
                    .alloc = fn(size, align) { unsafe {
                        backing = core.alloc(size, align, core.global_region());
                        backing
                    } },
                    .free_all = fn { unsafe { core.free(backing, core.global_region()); }; },
                };
                $heap u64[] generated =? [factory; count];
                bool ok = if (&generated == null) { backing == null } else { unsafe {
                    u64 tail = core.sub_wrapping<u64>(count, 1);
                    bool known = core.array_len(&generated) == count && generated[0] == 0 && generated[tail] == tail;
                    bool second = if (divisor <= 500) { generated[1] == 1 } else { true };
                    core.invalidate(&generated);
                    known && second
                } };
                core.free_all(heap);
                ok
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "checked".into(),
    }).result else { panic!("typed reciprocal allocator"); };
    let mut evaluator = PreparedExecution::new(&prepared);
    let ty = IntegerType::from_primitive(SemanticPrimitive::U64).unwrap();
    let (path, divisor) = ty.constrain_input(&PathCondition::default(), Variable(607)).unwrap();
    let SemanticLookup::Found(run) = evaluator.partition_callable_with_inputs(
        &Root::Callable(body.template_id().unwrap().clone()), path,
        Arc::from([RegionInput::Ready(Value::Integer(divisor))]), &mut FactoryGate,
    ) else { panic!("actual allocator flow"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| (&row.root, row.point)).collect::<Vec<_>>());
    assert!(run.returns.iter().any(|row| row.trace.steps().iter().any(|event| matches!(event, TraceStep::ExactGenerator { .. }))));
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(value)]
        if row.path.fact(value) == ConditionFact::AlwaysTrue)));
}

#[test]
fn raw_byte_extent_and_tail_keep_their_common_truncated_multiple() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "multiple-raw-tail.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64,u64) observe = fn(numerator,width) {
            if (width >= 2 && numerator >= width && numerator <= 500000000) {
                u64 quotient = core.div_trunc<u64>(numerator,width);
                u64 count = core.mul_wrapping<u64>(quotient,width);
                u64 bytes = core.mul_wrapping<u64>(count,8);
                i64 last = core.bitcast<i64>(core.sub_wrapping<u64>(count,1));
                unsafe {
                    *?u8 raw = core.alloc(bytes,8,core.global_region());
                    if (raw == null) { true } else {
                        *?u64 base = core.pointer_cast<*?u64>(raw);
                        *?u64 tail = core.offset<u64>(base,last);
                        core.store<u64>(base,17);
                        core.store<u64>(tail,19);
                        u64 first_value = core.load<u64>(base);
                        u64 last_value = core.load<u64>(tail);
                        core.free(raw,core.global_region());
                        first_value == 17 && last_value == 19
                    }
                }
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed multiple extent"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual backing"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| {
        let operation = match row.point {
            SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal)) =>
                Some(execution.invocation(&row.root, ordinal)),
            _ => None,
        };
        (row.point, operation)
    }).collect::<Vec<_>>());
    assert!(run.returns.len() >= 2);
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(value)]
        if row.path.fact(value) == ConditionFact::AlwaysTrue)));
}

#[test]
fn an_inbounds_geometry_is_not_a_proof_of_target_index_encoding() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "raw-index-width.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8() wide_count = fn {
            unsafe {
                *?u8 raw = core.alloc(2147483650,8,core.global_region());
                if (raw == null) { 7 } else {
                    *?u8 derived = core.offset<u8>(raw,2147483648);
                    bool position = derived != null;
                    core.free(raw,core.global_region());
                    if (position) { 19 } else { 23 }
                }
            }
        };
        u8() wide_stride = fn {
            unsafe {
                *?u8 raw = core.alloc(2147483650,8,core.global_region());
                if (raw == null) { 7 } else {
                    *?u16 base = core.pointer_cast<*?u16>(raw);
                    *?u16 derived = core.offset<u16>(base,1073741824);
                    bool position = derived != null;
                    core.free(raw,core.global_region());
                    if (position) { 19 } else { 23 }
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for (target_layout, encoded) in [(ScalarTargetLayout::WASM32, false), (ScalarTargetLayout::NATIVE64, true)] {
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut execution = PreparedExecution::new(&prepared);
        for case in ["wide_count", "wide_stride"] {
            let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
                module: (&source).into(), name: case.into(),
            }).result else { panic!("typed offset {case}"); };
            let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
                else { panic!("actual allocation and offset {case}"); };
            assert_eq!(run.pending.is_empty(), encoded, "{case}");
            assert!(run.returns.iter().any(|row| matches!(&row.outputs[..],
                [Value::Integer(value)] if value == &Term::constant(7))));
            assert_eq!(run.returns.iter().any(|row| matches!(&row.outputs[..],
                [Value::Integer(value)] if value == &Term::constant(19))), encoded, "{case}");
            assert!(!run.returns.iter().any(|row| matches!(&row.outputs[..],
                [Value::Integer(value)] if value == &Term::constant(23))));
        }
    }
}

#[test]
fn an_aligned_nonnull_allocation_must_fit_the_selected_address_space() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "allocation-address-space.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8() observe = fn {
            unsafe {
                *?u8 raw = core.alloc(4294967295,8,core.global_region());
                if (raw == null) { 7 } else { core.free(raw,core.global_region()); 19 }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for (target_layout, success) in [(ScalarTargetLayout::WASM32, false), (ScalarTargetLayout::NATIVE64, true)] {
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])], vec![source.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: "observe".into(),
        }).result else { panic!("typed standard allocation"); };
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
            else { panic!("target-selected allocator invocation"); };
        assert!(run.pending.is_empty());
        assert!(run.returns.iter().any(|row| matches!(&row.outputs[..],
            [Value::Integer(value)] if value == &Term::constant(7))));
        assert_eq!(run.returns.iter().any(|row| matches!(&row.outputs[..],
            [Value::Integer(value)] if value == &Term::constant(19))), success);
    }
}

#[test]
fn an_unresolved_allocation_success_keeps_the_real_null_outcome() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "open-alloc-null.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(u64,u64,u64) available = fn(numerator,width,alignment) {
            if (width >= 2 && numerator >= width && numerator <= 1000000000000000) {
                u64 quotient = core.div_trunc<u64>(numerator,width);
                u64 count = core.mul_wrapping<u64>(quotient,width);
                u64 bytes = core.mul_wrapping<u64>(count,8);
                unsafe {
                    *?u8 raw = core.alloc(bytes,alignment,core.global_region());
                    if (raw == null) { 7 } else { core.free(raw,core.global_region()); 19 }
                }
            } else { 0 }
        };
        u8(u64,u64) observe = fn(dividend,divisor) { available(dividend,divisor,8) };
        u8(u64,u64) invalid = fn(dividend,divisor) { available(dividend,divisor,3) };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observe".into(),
    }).result else { panic!("typed open allocation"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual explicit allocation"); };
    assert!(!run.pending.is_empty(), "no fabricated success geometry");
    assert!(run.returns.iter().any(|row| matches!(&row.outputs[..],
        [Value::Integer(value)] if value == &Term::constant(7))));
    let [Value::Integer(dividend), _] = &run.root_call.as_ref().unwrap().activation.arguments[..]
        else { panic!("the original prepared input"); };
    assert!(run.returns.iter().any(|row| matches!(&row.outputs[..],
        [Value::Integer(value)] if value == &Term::constant(19))
        && row.path.integers().bounds(dividend).high.is_some_and(|high| high <= 536_870_911_u64.into())),
        "a proved legal slice has a real successful backing and clean free");
    assert!(run.pending.iter().all(|row|
        row.path.integers().bounds(dividend).low.is_some_and(|low| low > 536_870_911_u64.into())));


    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "invalid".into(),
    }).result else { panic!("typed invalid alignment"); };
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual invalid raw allocator call"); };
    assert!(run.pending.is_empty(), "an invalid alignment rules out success even with unresolved geometry");
    assert!(run.returns.iter().any(|row| matches!(&row.outputs[..],
        [Value::Integer(value)] if value == &Term::constant(7))));
    assert!(!run.returns.iter().any(|row| matches!(&row.outputs[..],
        [Value::Integer(value)] if value == &Term::constant(19))));
}

#[test]
fn a_raw_byte_address_preserves_the_actual_reciprocal_index() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "reciprocal-backing.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        unit(*?u8, T) initialize = fn(raw, value) {
            unsafe { core.store<T>(core.pointer_cast<*?T>(raw), value); }
        };
        bool(i64) observed = fn(divisor) {
            if (divisor >= 334) {
                unsafe {
                    *?u8 raw = core.alloc(12, 4, core.global_region());
                    if (raw == null) { true } else {
                        u32[3] values = [17, 19, 23];
                        initialize<u32[3]>(raw, values);
                        *?u32 base = core.pointer_cast<*?u32>(raw);
                        i64 index = core.div_trunc<i64>(1000, divisor);
                        *?u32 lane = core.offset<u32>(base, index);
                        u32 selected = core.load<u32>(lane);
                        core.free(raw, core.global_region());
                        if (divisor <= 500) { selected == 23 }
                        else { if (divisor <= 1000) { selected == 19 } else { selected == 17 } }
                    }
                }
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
        module: (&source).into(), name: "observed".into(),
    }).result else { panic!("typed raw reciprocal index"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("actual raw reciprocal index"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(!run.returns.is_empty());
    assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(value)]
        if row.path.fact(value) == ConditionFact::AlwaysTrue)));
}

#[test]
fn raw_byte_offsets_keep_the_actual_periodic_typed_array_lane() {
    let source = SourceIdentity::new("project".into(), "fixture".into(), "periodic-array-backing.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        unit(*?u8, T) store_array = fn(raw, values) {
            unsafe {
                *?T view = core.pointer_cast<*?T>(raw);
                core.store<T>(view, values);
            }
        };
        bool(i64) observed = fn(input) {
            unsafe {
                *?u8 raw = core.alloc(8, 4, core.global_region());
                if (raw == null) { true } else {
                    u32[2] values = [17, 17];
                    store_array<u32[2]>(raw, values);
                    *?u32 scalar = core.pointer_cast<*?u32>(raw);
                    *?u32 write_lane = core.offset<u32>(scalar, input & 1);
                    core.store<u32>(write_lane, 41);
                    *?u32 read_lane = core.offset<u32>(scalar, input & 1);
                    u32 observed_value = core.load<u32>(read_lane);
                    i64 shift = core.add_wrapping<i64>(input, 2);
                    *?u32 same_lane = core.offset<u32>(scalar, shift & 1);
                    u32 equivalent_value = core.load<u32>(same_lane);
                    i64 opposite = core.add_wrapping<i64>(input, 1);
                    *?u32 other_lane = core.offset<u32>(scalar, opposite & 1);
                    u32 other_value = core.load<u32>(other_lane);
                    core.free(raw, core.global_region());
                    observed_value == 41 && equivalent_value == 41 && other_value == 17
                }
            }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "observed".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed raw lane"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable(body.template_id().unwrap())
        else { panic!("symbolic body"); };
    let points = run.pending.iter().map(|row| {
        let location = match row.point {
            wosy_compiler::SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal)) =>
                format!("{:?}", execution.location(&row.root, ordinal)),
            _ => String::new(),
        };
        (row.point, location)
    }).collect::<Vec<_>>();
    assert!(run.pending.is_empty(), "{points:?}");
    let did_store_array = |row: &wosy_compiler::symbolic::ClosedReturn| {
        row.trace.steps().iter().any(|event| matches!(event, TraceStep::Call { target, .. }
            if target.template.function.name == "store_array"))
    };
    // Machine wrapping can add exact numeric subpartitions without
    // changing the authored branch. Require both original outcomes by
    // their real execution trace rather than an accidental row count.
    assert!(run.returns.iter().any(did_store_array));
    assert!(run.returns.iter().any(|row| !did_store_array(row)));
    assert!(run.returns.iter().all(|row|
        matches!(&row.outputs[..], [Value::Bool(test)] if row.path.fact(test) == ConditionFact::AlwaysTrue)));
}

#[test]
fn runtime_artifact_inventory_uses_selected_root_without_check_narrowing() {
    use wosy_compiler::symbolic::{
        RuntimeArtifactDiscovery, RuntimeArtifactInputs, RuntimeArtifactSelection, observe_runtime_base_artifacts,
    };
    struct StaticInputs;
    impl RuntimeArtifactInputs for StaticInputs {}
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        artifact_id declared = core.declare_artifact("Primary");
        artifact_id() worker = fn { core.declare_artifact("Worker") };
        artifact_id() unused = fn { core.declare_artifact("UnreachedCall") };
        core.narrow(false, {.stdout = ""; .stderr = "erased analysis gate"; .code = 1; .files = [];});
        if (core.this_artifact_id() == declared) {
            worker();
        };
        if (false) { core.declare_artifact("Ghost"); };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    for (artifact, names) in [("Primary", vec!["Primary", "Worker"]), ("Other", vec!["Primary"])] {
        let selection = RuntimeArtifactSelection { root: (&source).into(), target: "app".into(),
            profile: "dev".into(), artifact: artifact.into() };
        let SemanticLookup::Found(run) = observe_runtime_base_artifacts(&prepared, selection.clone(), &mut StaticInputs)
            else { panic!("actual prepared artifact root"); };
        assert_eq!(run.selection(), &selection);
        let RuntimeArtifactDiscovery::Complete(declarations) = &run.outcome
            else { panic!("reachable declarations for {artifact} should be completely classified"); };
        let mut actual = declarations.iter().map(|declaration| declaration.name.as_ref()).collect::<Vec<_>>();
        actual.sort_unstable();
        assert_eq!(actual, names);
        assert!(declarations.iter().all(|row| row.location.source == source));
    }
}

#[test]
fn ordinary_artifact_inventory_cannot_skip_a_producer_in_the_unresolved_suffix() {
    use wosy_compiler::symbolic::{
        RuntimeArtifactDiscovery, RuntimeArtifactInputs, RuntimeArtifactSelection, observe_runtime_base_artifacts,
    };
    struct StaticInputs;
    impl RuntimeArtifactInputs for StaticInputs {}
    let source = SourceIdentity::new("project".into(), "fixture".into(), "inventory-cone.w".into(), "r1".into());
    for (suffix, complete) in [
        ("", true),
        (r#"core.declare_artifact("Later");"#, false),
        (r#"u8 later = core.comp_param("later", 0); later;"#, false),
    ] {
        let authored = format!(r#"%%start
            std = namespace std "bootstrap.w";
            env = extern wasm "env" {{ u8() read; }};
            core.declare_artifact("Before");
            u8 left = env.read();
            u8 right = env.read();
            u8 result = left | right;
            result;
            {suffix}
        %%end"#);
        let parsed = parse_source(source.clone(), authored, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_utf8_fixture_for(&source, parsed.result.canonical_cst(), ScalarTargetLayout::WASM32);
        let mut baseline = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = baseline.partition_target(&(&source).into())
            else { panic!("actual startup"); };
        assert!(!flow.pending.is_empty(), "the execution itself really is open");
        let selection = RuntimeArtifactSelection { root: (&source).into(), target: "app".into(),
            profile: "dev".into(), artifact: "Primary".into() };
        let SemanticLookup::Found(run) = observe_runtime_base_artifacts(&prepared, selection, &mut StaticInputs)
            else { panic!("actual prepared artifact root"); };
        match (&run.outcome, complete) {
            (RuntimeArtifactDiscovery::Complete(declarations), true) =>
                assert!(matches!(declarations.as_slice(), [declaration] if declaration.name.as_ref() == "Before")),
            (RuntimeArtifactDiscovery::Open, false) => (),
            _ => panic!("incorrect projection closure over suffix {suffix:?}"),
        }
    }
}

#[test]
fn a_missing_compile_parameter_observes_its_default_in_the_actual_lexical_frame() {
    use wosy_compiler::symbolic::{
        RuntimeArtifactDiscovery, RuntimeArtifactInputs, RuntimeArtifactSelection, observe_runtime_base_artifacts,
    };
    struct Configuration(Option<u8>);
    impl RuntimeArtifactInputs for Configuration {
        fn compile_parameter(&mut self, site: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
            if site.name == "increment" {
                assert!(self.0.is_none(), "a configured parameter must not read its default's dependencies");
                return Some(CompileParameterSelection::Absent);
            }
            assert_eq!(site.name, "calculation");
            Some(self.0.map_or(CompileParameterSelection::Absent, |input|
                CompileParameterSelection::Configured(CompileParameterValue::Scalar(
                    wosy_compiler::SemanticConstant::Integer(input.into())))))
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        u8 offset = 9;
        u8 chosen = core.comp_param("calculation", core.add_wrapping<u8>(offset, core.comp_param("increment", core.add_wrapping<u8>(offset, 1))));
        core.declare_artifact(if (chosen == 19) { "Calculated" } else { "Configured" });
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    for (configured, expected) in [(None, "Calculated"), (Some(20), "Configured")] {
        let selection = RuntimeArtifactSelection { root: (&source).into(), target: "app".into(),
            profile: "dev".into(), artifact: "Primary".into() };
        let SemanticLookup::Found(run) = observe_runtime_base_artifacts(&prepared, selection, &mut Configuration(configured))
            else { panic!("prepared parameter observation"); };
        let RuntimeArtifactDiscovery::Complete(declarations) = &run.outcome
            else { panic!("compile default should close"); };
        let [actual] = declarations.as_slice() else { panic!("selected declaration only"); };
        assert_eq!(actual.name.as_ref(), expected);
        if configured.is_some() {
            assert!(run.parameter_defaults().is_empty(), "the configured path never opens a default");
        } else {
            let [default] = run.parameter_defaults() else { panic!("exact one default receipt"); };
            assert_eq!(default.name, "calculation");
            assert_eq!(default.location.source, source);
            assert!(matches!(&default.outcome, CompileParameterValue::Scalar(wosy_compiler::SemanticConstant::Integer(n)) if *n == 19.into()));
            struct CheckInputs<'a> {
                runtime: &'a wosy_compiler::symbolic::RuntimeArtifactObservation,
                current: &'static str,
            }
            impl RegionInputs for CheckInputs<'_> {
                fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
                    -> Option<Vec<RegionInputOutcome>> { None }
                fn compile_parameter(&mut self, _: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
                    Some(CompileParameterSelection::Absent)
                }
                fn current_artifact(&mut self, _: PreparedSourceSite<'_>) -> Option<Arc<str>> { Some(self.current.into()) }
                fn compiled_parameter_default(&mut self, site: wosy_compiler::symbolic::CompileParameterDefaultSite<'_>)
                    -> Option<wosy_compiler::symbolic::CompiledParameterDefaultReceipt>
                { self.runtime.parameter_default_at(site) }
            }
            for (current, available) in [("Primary", true), ("Other", false)] {
                let mut scope = PreparedExecution::new(&prepared);
                let SemanticLookup::Found(checked) = scope.partition_target_with_inputs(
                    &(&source).into(), &mut CheckInputs { runtime: &run, current },
                ) else { panic!("same selected prepare"); };
                assert_eq!(checked.pending.is_empty(), available, "{current}");
            }
        }
    }
}

#[test]
fn computed_parameter_cycles_cross_islands_only_at_an_exact_repeated_frame() {
    use wosy_compiler::symbolic::{
        RuntimeArtifactDiscovery, RuntimeArtifactInputs, RuntimeArtifactSelection, observe_runtime_base_artifacts,
    };
    #[derive(Default)]
    struct Missing(Vec<String>);
    impl RuntimeArtifactInputs for Missing {
        fn compile_parameter(&mut self, site: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
            assert!(self.0.len() < 3, "the test has re-entered the same default again");
            self.0.push(site.name.to_owned());
            Some(CompileParameterSelection::Absent)
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "parameter-corridor.w".into(), "r1".into());
    for (authored, requests, repeats) in [
        (r#"%%start
            u8() alpha = fn { core.comp_param("alpha", beta()) };
            u8() beta = fn { core.comp_param("beta", alpha()) };
            u8 observed = alpha();
            observed;
        %%end"#, &["alpha", "beta", "alpha"][..], true),
        (r#"%%start
            u8(u8) descend = fn(depth) {
                if (depth == 0) { 7 }
                else { core.comp_param("depth", descend(core.sub_wrapping<u8>(depth, 1))) }
            };
            u8 observed = descend(2);
            observed;
        %%end"#, &["depth", "depth"][..], false),
    ] {
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let selection = RuntimeArtifactSelection { root: (&source).into(), target: "app".into(),
            profile: "dev".into(), artifact: "Primary".into() };
        let mut missing = Missing::default();
        let SemanticLookup::Found(run) = observe_runtime_base_artifacts(&prepared, selection, &mut missing)
            else { panic!("selected runtime observation"); };
        assert_eq!(missing.0, requests);
        if repeats {
            assert!(matches!(run.outcome, RuntimeArtifactDiscovery::Open));
            assert!(run.parameter_defaults().is_empty(), "a repeated demand is not a constant");
        } else {
            assert!(matches!(run.outcome, RuntimeArtifactDiscovery::Complete(_)));
            let [observed] = run.parameter_defaults() else { panic!("only the ordinary outer site is published"); };
            assert!(matches!(&observed.outcome, CompileParameterValue::Scalar(wosy_compiler::SemanticConstant::Integer(n)) if n == &7.into()));
        }
    }
}

#[test]
fn an_open_artifact_declaration_does_not_erase_a_closed_parameter_default_observation() {
    use wosy_compiler::symbolic::{
        CompileParameterDefaultSite, RuntimeArtifactDiscovery, RuntimeArtifactInputs, RuntimeArtifactSelection,
        observe_runtime_base_artifacts,
    };
    struct Missing;
    impl RuntimeArtifactInputs for Missing {
        fn compile_parameter(&mut self, _: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
            Some(CompileParameterSelection::Absent)
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "default-frontier.w".into(), "r1".into());
    for (suffix, available) in [
        (r#"core.declare_artifact("Later");"#, true),
        (r#"u8 later = core.comp_param("later", 0); later;"#, false),
    ] {
        let authored = format!(r#"%%start
            std = namespace std "bootstrap.w";
            env = extern wasm "env" {{ u8() read; }};
            u8 seed = 9;
            u8 early = core.comp_param("early", core.add_wrapping<u8>(seed, 1));
            early;
            u8 a = env.read();
            u8 b = env.read();
            u8 combined = a | b;
            combined;
            {suffix}
        %%end"#);
        let parsed = parse_source(source.clone(), authored, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_utf8_fixture_for(&source, parsed.result.canonical_cst(), ScalarTargetLayout::WASM32);
        let selection = RuntimeArtifactSelection { root: (&source).into(), target: "app".into(),
            profile: "dev".into(), artifact: "Primary".into() };
        let SemanticLookup::Found(run) = observe_runtime_base_artifacts(&prepared, selection, &mut Missing)
            else { panic!("ordinary startup"); };
        assert!(matches!(&run.outcome, RuntimeArtifactDiscovery::Open), "{suffix}");
        assert!(run.parameter_defaults().is_empty(), "no partial Build input list");
        let root = Root::ModuleInitialization((&source).into());
        let mut evaluator = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = evaluator.flow(&root) else { panic!("prepared entry"); };
        let (occurrence, parameter) = flow.edges.iter().filter_map(|edge| match edge.from {
            SemanticFlowPoint::SelectInvocation { occurrence } =>
                evaluator.prepared_compile_parameter(&root, occurrence, &[]).map(|param| (occurrence, param)),
            _ => None,
        }).find(|(_, param)| param.name == "early").expect("the exact authored default");
        let receipt = run.parameter_default_at(CompileParameterDefaultSite {
            root: &root, occurrence, type_arguments: &[], expected: &parameter.expected, location: &parameter.location,
        });
        assert_eq!(receipt.is_some(), available, "{suffix}");
    }
}

#[test]
fn an_unused_package_root_reads_the_runtime_startup_default_without_check_assumptions() {
    use wosy_compiler::symbolic::{
        CompileParameterDefaultSite, CompiledParameterDefaultReceipt, RuntimeArtifactInputs,
        RuntimeArtifactObservation, RuntimeArtifactSelection, observe_runtime_base_artifacts_and_package_defaults,
    };
    struct Missing;
    impl RuntimeArtifactInputs for Missing {
        fn compile_parameter(&mut self, site: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
            assert_ne!(site.name, "only_check", "ordinary observation erased the requirement's condition");
            Some(CompileParameterSelection::Absent)
        }
    }
    struct CheckHost<'a> { runtime: &'a RuntimeArtifactObservation, offer: bool }
    impl RegionInputs for CheckHost<'_> {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn compile_parameter(&mut self, _: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
            Some(CompileParameterSelection::Absent)
        }
        fn compiled_parameter_default(&mut self, site: CompileParameterDefaultSite<'_>)
            -> Option<CompiledParameterDefaultReceipt> {
            if self.offer { self.runtime.package_parameter_default_at(site) } else { None }
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "package-default.w".into(), "r1".into());
    for (expression, abstract_helper, available) in [
        ("core.add_wrapping<u8>(initial, 10)", "", true),
        ("core.add_wrapping<u8>(input, initial)", "", false),
        ("core.add_wrapping<u8>(initial, 10)", r#"generic T; T(T) identity = fn(value) {
            core.require(core.comp_param("only_check", true), {.stdout = ""; .stderr = ""; .code = 1; .files = [];});
            value
        };"#, true),
    ] {
        let authored = format!(r#"%%start
            std = namespace std "bootstrap.w";
            u8 initial = 9;
            {abstract_helper}
            u8(u8) observe = fn(input) {{
                core.narrow(input == 10, {{.stdout = ""; .stderr = ""; .code = 0; .files = [];}});
                core.comp_param("value", {expression})
            }};
        %%end"#);
        let parsed = parse_source(source.clone(), authored.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
        let selection = RuntimeArtifactSelection { root: (&source).into(), target: "app".into(),
            profile: "dev".into(), artifact: "Primary".into() };
        let SemanticLookup::Found(runtime) = observe_runtime_base_artifacts_and_package_defaults(
            &prepared, selection, &mut Missing,
        ) else { panic!("the ordinary startup is available"); };
        assert!(runtime.parameter_defaults().is_empty(), "this is not an emitted startup default");
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&SemanticBodyId {
            module: (&source).into(), name: "observe".into(),
        }).result else { panic!("prepared unused ordinary callable"); };
        let root = Root::Callable(body.template_id().unwrap().clone());
        let mut inspection = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(flow) = inspection.flow(&root) else { panic!("prepared callable flow"); };
        let (ordinal, parameter) = flow.edges.iter().filter_map(|edge| match edge.from {
            SemanticFlowPoint::SelectInvocation { occurrence } => inspection.prepared_compile_parameter(&root,
                occurrence, &[]).map(|parameter| (occurrence, parameter)),
            _ => None,
        }).find(|(_, parameter)| parameter.name == "value").expect("authored default occurrence");
        let site = || CompileParameterDefaultSite { root: &root, occurrence: ordinal, type_arguments: &[],
            expected: &parameter.expected, location: &parameter.location };
        assert!(runtime.parameter_default_at(site()).is_none());
        assert_eq!(runtime.package_parameter_default_at(site()).is_some(), available);
        for offer in [false, true] {
            let mut check = PreparedExecution::new(&prepared);
            let SemanticLookup::Found(roots) = check.check_roots(&(&source).into(), RootCoverage::Package,
                &mut CheckHost { runtime: &runtime, offer }) else { panic!("typed Check root"); };
            let root = roots.additional.iter().find(|root| root.template.function.name == "observe").unwrap();
            let mut returns = 0;
            let mut pending = 0;
            for context in &root.contexts {
                let SemanticLookup::Found(run) = &context.execution else { panic!("actual selected domain"); };
                pending += run.pending.len();
                for row in &run.returns {
                    assert!(matches!(&row.outputs[..], [Value::Integer(value)] if value == &Term::constant(19)));
                    returns += 1;
                }
            }
            assert_eq!(returns != 0 && pending == 0, available && offer, "{expression}: {offer}");
        }
        if available {
            let mut snapshot = PreparedExecution::new(&prepared);
            let mut host = CheckHost { runtime: &runtime, offer: true };
            let SemanticLookup::Found(startup) = snapshot.partition_target_with_inputs(&(&source).into(), &mut host)
                else { panic!("actual same-Prepare snapshot authority"); };
            let instance = body.template_id().unwrap().instance(Vec::new()).unwrap();
            let SemanticLookup::Found(hypothetical) = snapshot.partition_snapshot_instance(&startup, &instance,
                PathCondition::default(), Arc::from([RegionInput::Ready(Value::Integer(Term::constant(10)))]),
                &Default::default(), &PlaceObservations::default(), &mut EvaluationIds::default(), &mut host)
                else { panic!("actual typed hypothetical invocation"); };
            assert!(hypothetical.returns.is_empty() && !hypothetical.pending.is_empty(),
                "a package receipt is not an ordinary-memory witness for a hypothetical call");
        }
    }
}

#[test]
fn a_check_narrow_is_not_a_compile_time_default_input() {
    struct Missing;
    impl RegionInputs for Missing {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn compile_parameter(&mut self, _: CompileParameterSite<'_>) -> Option<CompileParameterSelection> {
            Some(CompileParameterSelection::Absent)
        }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        u8() independent_default = fn {
            core.narrow(false, {.stdout = ""; .stderr = "ordinary default erases analysis gates"; .code = 31; .files = [];});
            core.add_wrapping<u8>(9, 10)
        };
        u8() default_user = fn { core.comp_param("independent", independent_default()) };
        bool(u8) analyze = fn(input) {
            core.narrow(input == 7, {.stdout = ""; .stderr = "runtime input is not a configuration"; .code = 1; .files = [];});
            u8 constrained = core.add_wrapping<u8>(input, 0);
            u8 selected = core.comp_param("choice", constrained);
            selected == 7
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    let id = SemanticBodyId { module: (&source).into(), name: "analyze".into() };
    let SemanticLookup::Found(typed) = prepared.semantic_ordinary_body(&id).result else { panic!("typed analyze"); };
    let mut interpreter = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = interpreter.partition_symbolic_callable_with_inputs(typed.template_id().unwrap(), &mut Missing)
        else { panic!("actual abstract caller"); };
    assert!(!run.pending.is_empty() && run.returns.is_empty(), "Narrow did not supply a compiled literal");

    let id = SemanticBodyId { module: (&source).into(), name: "default_user".into() };
    let SemanticLookup::Found(typed) = prepared.semantic_ordinary_body(&id).result else { panic!("typed default user"); };
    let SemanticLookup::Found(run) = interpreter.partition_symbolic_callable_with_inputs(typed.template_id().unwrap(), &mut Missing)
        else { panic!("actual package root, with no selected artifact"); };
    assert!(run.pending.is_empty() && run.contract_failures.is_empty());
    assert!(matches!(&run.returns[..], [row] if matches!(&row.outputs[..],
        [Value::Integer(value)] if value == &Term::constant(19))));
}

#[test]
fn multiple_actual_calls_do_not_turn_a_nonuniform_artifact_into_a_manifest_candidate() {
    use wosy_compiler::symbolic::{
        RuntimeArtifactDiscovery, RuntimeArtifactInputs, RuntimeArtifactSelection, observe_runtime_base_artifacts,
    };
    struct StaticInputs;
    impl RuntimeArtifactInputs for StaticInputs {}
    let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        std = namespace std "bootstrap.w";
        artifact_id(bool) make = fn(first) {
            core.declare_artifact(if (first) { "First" } else { "Second" })
        };
        make(true);
        make(false);
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_utf8_fixture(&source, parsed.result.canonical_cst());
    let selection = RuntimeArtifactSelection { root: (&source).into(), target: "app".into(),
        profile: "dev".into(), artifact: "Primary".into() };
    let SemanticLookup::Found(run) = observe_runtime_base_artifacts(&prepared, selection, &mut StaticInputs)
        else { panic!("prepared artifact root"); };
    assert!(matches!(run.outcome, RuntimeArtifactDiscovery::NonUniform { root: Root::Callable(template), .. }
        if template.function.name == "make"));
}

#[test]
fn an_allocation_literal_and_a_dynamic_length_both_have_prepared_runtime_operations() {
    use wosy_compiler::SemanticFlowPoint as Point;
    let source = SourceIdentity::new("project".into(), "fixture".into(), "extent-flow.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u64() literal = fn {
            u8[3] values;
            core.array_len(&values)
        };
        u64(u64) adjustable = fn(width) {
            u8[width] values;
            core.array_len(&values)
        };
        u64(u64) keep_width = fn(input) { input };
        u64(u64) through_call = fn(width) {
            u8[keep_width(width)] values;
            core.array_len(&values)
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let mut engine = PreparedExecution::new(&prepared);
    for (name, literal) in [("literal", true), ("adjustable", false), ("through_call", false)] {
        let body = SemanticBodyId { module: (&source).into(), name: name.into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body).result else { panic!("typed {name}"); };
        let root = Root::from(body.template_id().expect("template").clone());
        let SemanticLookup::Found(operands) = engine.operands(&root, SemanticNode::Block(0))
            else { panic!("binding source shape"); };
        let real_extent = operands.iter().find(|operand| matches!(operand.role, SemanticOperandRole::BindingAllocationLength { .. }))
            .expect("allocation length retains its authored source");
        let SemanticLookup::Found(flow) = engine.flow(&root) else { panic!("executable flow"); };
        assert!(flow.edges.iter().any(|edge| edge.from == Point::Execute(real_extent.child)
            || edge.to == Point::Execute(real_extent.child)), "{name}");
        let SemanticNode::Expression(length) = real_extent.child else { panic!("length expression"); };
        let SemanticLookup::Found(op) = engine.operation(&root, length) else { panic!("typed allocation operation {name}"); };
        assert_eq!(op.ty, SemanticType::Primitive(SemanticPrimitive::U64));
        if literal {
            assert!(matches!(op.constant, Some(wosy_compiler::SemanticConstant::Integer(n)) if n == 3.into()));
        } else {
            assert!(op.constant.is_none());
        }
        if name == "through_call" {
            assert!(matches!(engine.invocation(&root, length),
                SemanticLookup::Found(wosy_compiler::SemanticInvocation { target: SemanticInvocationTarget::Instance(ref callee), .. })
                    if callee.template.function.name == "keep_width"));
            let SemanticLookup::Found(run) = engine.partition_callable(
                &root, PathCondition::default(), &[Value::Integer(Term::constant(5))],
            ) else { panic!("actual length call"); };
            assert!(run.pending.is_empty());
            assert_eq!(run.calls.iter().filter(|call|
                call.activation.target.nominal().is_some_and(|target| target.template.function.name == "keep_width")).count(), 1);
            assert!(matches!(run.returns.as_slice(), [row] if matches!(&row.outputs[..], [Value::Integer(value)]
                if *value == Term::constant(5))));
        }
    }
}

#[test]
fn a_repeated_instantiated_body_uses_the_actual_generic_binding() {
    struct MechanicalOnly;
    impl RegionInputs for MechanicalOnly {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_proven_nonreturn(&self, _: &[wosy_compiler::SemanticTemplateId]) -> bool { true }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "generic-repeat-binding.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        generic T;
        u8(T, bool) sometimes = fn(input, looping) {
            if (looping) { sometimes<T>(input, looping) } else { 7 }
        };
        u8(bool) caller = fn(looping) { sometimes<u16>(42, looping) };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let id = SemanticBodyId { module: (&source).into(), name: "caller".into() };
    let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else { panic!("typed caller"); };
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(run) = execution.partition_symbolic_callable_with_inputs(
        body.template_id().unwrap(), &mut MechanicalOnly,
    ) else { panic!("actual caller"); };
    assert!(run.pending.is_empty(), "{:?}", run.pending.iter().map(|row| row.point).collect::<Vec<_>>());
    assert!(matches!(run.returns.as_slice(), [row] if matches!(&row.outputs[..],
        [Value::Integer(value)] if *value == Term::constant(7))));
    assert!(run.terminal_paths.iter().any(|(_, trace)| trace.steps().iter().any(|step|
        matches!(step, TraceStep::ProvenNonReturn { target, .. }
            if target.template.function.name == "sometimes"
                && target.type_arguments.as_slice() == [SemanticType::Primitive(SemanticPrimitive::U16)]))));
}

#[test]
fn repeated_readonly_calls_distinguish_dormant_storage_from_a_fresh_input() {
    struct MechanicalOnly;
    impl RegionInputs for MechanicalOnly {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
        fn permits_proven_nonreturn(&self, _: &[wosy_compiler::SemanticTemplateId]) -> bool { true }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "repeat-freshness.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u8(bool) dormant = fn(looping) {
            u8[1] scratch;
            scratch;
            if (looping) { dormant(looping) } else { 7 }
        };
        u8(bool) fresh = fn(looping) {
            u8[1] scratch;
            if (looping && scratch[0] == 0) { fresh(looping) } else { 7 }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    for (name, nonreturn) in [("dormant", true), ("fresh", false)] {
        let body = SemanticBodyId { module: (&source).into(), name: name.into() };
        let SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&body).result else { panic!("typed {name}"); };
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(run) = execution.partition_symbolic_callable_with_inputs(
            body.template_id().unwrap(), &mut MechanicalOnly,
        ) else { panic!("live {name}"); };
        assert!(!run.returns.is_empty(), "{name}: the false branch still returns");
        let reached = run.terminal_paths.iter().any(|(_, trace)|
            trace.steps().iter().any(|step| matches!(step, TraceStep::ProvenNonReturn { .. })));
        assert_eq!(reached, nonreturn, "{name}: pending={:?}", run.pending.iter()
            .map(|row| (row.root.clone(), row.point)).collect::<Vec<_>>());
        assert_eq!(run.pending.is_empty(), nonreturn, "{name}");
    }
}
