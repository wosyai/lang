//! End-to-end check of the stock LLVM bridge from the prepared, selected std policy.
use std::sync::atomic::{AtomicBool, Ordering};
use wosy_compiler::{
    analyze_scalar_build, derive_scalar_declarations_from_cst, emit_scalar_build_cli_artifact_llvm,
    parse_source, prepare_scalar_project, prepare_scalar_project_with_integer_policies,
    ResolvedStdlibPolicies, ScalarPreparationInputs, ScalarTargetLayout, StdlibPolicySource,
};
use wosy_syntax::SourceIdentity;

#[test]
fn checked_access_binds_selected_authored_bodies_without_joining_package_startup() {
    use wosy_compiler::{CoreOperationId, SemanticExecutionAddress, SemanticFact, SemanticFlowPoint,
        SemanticInvocationTarget, SemanticLookup, SemanticQuery};
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let user = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "user".into());
        let input = parse_source(user.clone(), "%%start
i32 value = 3; value;
%%end".into(), &[]);
        assert!(input.diagnostics.is_empty(), "{:?}", input.diagnostics);
        let caller = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(input.result.canonical_cst()), vec![])],
            vec![user], ScalarPreparationInputs { target_layout: target },
        ).unwrap();
        let selected = StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "selected".into()),
            text: include_str!("../../../stdlib/src/checked_access.w").into(),
            comment_categories: Vec::new(), used: AtomicBool::new(false),
        };
        let callers = caller.project().modules.len();
        let caller = caller.with_effective_checked_access_policy(&selected).expect("the effective checked-access ABI");
        assert!(selected.used.load(Ordering::Relaxed));
        assert_eq!(caller.project().modules.len(), callers, "no synthetic ordinary startup");
        let mut queries = caller.semantic_queries();
        let SemanticLookup::Found(SemanticFact::EffectiveCheckedAccessPolicy(actual)) =
            queries.read(SemanticQuery::EffectiveCheckedAccessPolicy) else { panic!("typed selected policy receipt"); };
        assert_eq!(actual.source, selected.identity);
        for instance in [actual.non_null, actual.in_extent] {
            let root = SemanticExecutionAddress::Callable(instance.template);
            let SemanticLookup::Found(SemanticFact::Flow(flow)) = queries.read(SemanticQuery::Flow(root.clone()))
                else { panic!("actual policy CFG"); };
            let gates = flow.edges.iter().filter_map(|edge| match edge.from {
                SemanticFlowPoint::AnalysisGate { occurrence, .. } => Some(occurrence), _ => None,
            }).collect::<std::collections::BTreeSet<_>>();
            assert!(gates.into_iter().any(|ordinal| matches!(queries.read(SemanticQuery::Invocation { root: root.clone(), ordinal }),
                SemanticLookup::Found(SemanticFact::Invocation(call)) if call.target == SemanticInvocationTarget::Core(CoreOperationId::Require))));
        }
    }
}

#[test]
fn ordinary_checked_access_traps_keep_the_same_llvm_after_authoring_requirements() {
    use wosy_compiler::{derive_scalar_program_with_layout, emit_scalar_llvm_text};
    let ordinary = r#"%%start
        unit(*?u8) check_non_null_address = fn(address) {
            if (address == null) { core.system_panic(); };
        };
        unit(u64, u64) check_index_in_extent = fn(index, count) {
            if (index >= count) { core.system_panic(); };
        };
    %%end"#;
    let source = SourceIdentity::new("project".into(), "std".into(), "src/checked_access.w".into(), "fixture".into());
    let selected = include_str!("../../../stdlib/src/checked_access.w");
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let lower = |text: &str| {
            let parsed = parse_source(source.clone(), text.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let resolved = derive_scalar_program_with_layout(&parsed.result, target);
            assert!(resolved.diagnostics.is_empty(), "{:?}", resolved.diagnostics);
            emit_scalar_llvm_text(&resolved).expect("ordinary std checked-access LLVM")
        };
        let reference = lower(ordinary);
        let actual = lower(selected);
        assert!(actual.contains("check_non_null_address") && actual.contains("check_index_in_extent"));
        assert!(actual.contains("system_panic"), "the ordinary traps remain");
        assert_eq!(actual, reference, "analysis requirements must have no ordinary instructions");
    }
}

#[test]
fn build_uses_the_prepared_effective_std_body_on_both_target_layouts() {
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "fixture".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u16(u16, u16) add = fn(left, right) { left +@ right };
            u16(u16, u16) update = fn(left, right) {
                u16 local = left;
                local +@= right;
                u16 before = (local +@= right);
                if (before == 19) { local } else { 0 }
            };
            u16 observed = add(2, 3);
            u16 compound = update(2, 3);
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let policy = StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/integer_modes.w".into(), "effective-patch".into()),
            text: "%%start\nu8(u8, u8) wrap_add = fn(left, right) { left; right; 19 };\n%%end".into(),
            comment_categories: vec![],
            used: AtomicBool::new(false),
        };
        let std = parse_source(policy.identity.clone(), policy.text.clone(), &[]);
        assert!(std.diagnostics.is_empty(), "{:?}", std.diagnostics);
        let prepared = prepare_scalar_project(
            vec![
                (derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![]),
                (derive_scalar_declarations_from_cst(std.result.canonical_cst()), vec![]),
            ],
            vec![policy.identity.clone(), source], ScalarPreparationInputs { target_layout: target },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let prepared = prepared.with_effective_integer_policy(&policy).expect("use concrete requests from Prepare");
        assert!(policy.used.swap(false, Ordering::Relaxed));
        let inventory = prepared.semantic_queries().read(wosy_compiler::SemanticQuery::PackageCallables {
            project: "project".into(), package: "std".into(),
        });
        assert!(matches!(inventory, wosy_compiler::SemanticLookup::Found(wosy_compiler::SemanticFact::PackageCallables(rows))
            if rows.len() == 1 && rows[0].name == "wrap_add"));
        let validation = analyze_scalar_build(&prepared);
        assert!(validation.diagnostics().is_empty(), "{:?}", validation.diagnostics());
        let ir = emit_scalar_build_cli_artifact_llvm(&validation, true, None, ResolvedStdlibPolicies::default())
            .expect("accepted prepared policy on the selected target without reloading std source").to_text();
        assert!(!policy.used.load(Ordering::Relaxed));
        let encoded = |name: &str| name.as_bytes().iter().map(|byte| format!("{byte:02x}")).collect::<String>();
        let adapter = encoded("__wosy_std_integer_mode_wrap_add_u16");
        let implementation = encoded("__wosy_std_integer_mode_wrap_add_u16_policy");
        let function = |suffix: &str| {
            let suffix = format!("__{suffix}(");
            let header = ir.lines().find(|line| line.starts_with("define") && line.contains(&suffix))
                .unwrap_or_else(|| panic!("no selected definition {suffix} in {ir}"));
            ir.split_once(header).and_then(|(_, tail)| tail.split_once('}')).expect("function body").0
        };
        assert!(function(&encoded("add")).contains(&format!("__{adapter}(")), "{ir}");
        assert_eq!(function(&encoded("update")).matches(&format!("__{adapter}(")).count(), 2);

        assert!(function(&adapter).contains(&format!("__{implementation}(")), "{ir}");
        assert!(function(&implementation).contains("ret i16 19"), "{ir}");
        assert!(function(&encoded("wrap_add")).contains("ret i8 19"), "{ir}");

        let unselected = prepare_scalar_project_with_integer_policies(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![parsed.result.source.clone()], ScalarPreparationInputs { target_layout: target }, &policy, &[],
        ).unwrap();
        let unselected = analyze_scalar_build(&unselected);
        let rejection = emit_scalar_build_cli_artifact_llvm(&unselected, true, None, ResolvedStdlibPolicies {
            checked_access: None, integer_modes: Some(&policy),
        }).expect_err("a missing prepared request must not trigger late source selection");
        assert!(rejection.contains("integer mode was not prepared"), "{rejection}");
        assert!(!policy.used.load(Ordering::Relaxed));
    }
}

#[test]
fn a_mode_used_only_in_a_contract_does_not_enter_build() {
    use wosy_compiler::{SemanticLookup, symbolic::{ClosedContracts, EvaluationIds, PreparedExecution, RegionDemand, RegionInputOutcome, RegionInputs, RootCoverage}};
    struct NoDemands;
    impl RegionInputs for NoDemands {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "erased.w".into(), "fixture".into());
    let parsed = parse_source(source.clone(), r#"%%start
        u16 left = 2;
        u16 right = 3;
        core.require((left +@ right) == 19, {.stdout = ""; .stderr = "wrong selected policy"; .code = 1; .files = [];});
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let policy = StdlibPolicySource {
        identity: SourceIdentity::new("project".into(), "std".into(), "integer_modes.w".into(), "check-patch".into()),
        text: "%%start
u8(u8, u8) wrap_add = fn(left, right) { left; right; 19 };
%%end".into(),
        comment_categories: vec![], used: AtomicBool::new(false),
    };
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
    let build = |prepared: &wosy_compiler::PreparedScalarProject| {
        let validation = analyze_scalar_build(prepared);
        assert!(validation.diagnostics().is_empty(), "{:?}", validation.diagnostics());
        emit_scalar_build_cli_artifact_llvm(&validation, false, None, ResolvedStdlibPolicies::default()).unwrap().to_text()
    };
    let baseline = build(&prepared);
    let prepared = prepared.with_effective_integer_policy(&policy).expect("install source authority");
    assert_eq!(prepared.project().modules.len(), 1);
    assert_eq!(build(&prepared), baseline);
    let mut eval = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = eval.check_roots(&(&source).into(), RootCoverage::MainFlowOnly, &mut NoDemands)
        else { panic!("accepted startup"); };
    assert_eq!(eval.finish_closed_contracts(&roots).unwrap(), Some(ClosedContracts::NoViolation));
    let receipt = eval.finish().receipts().any(|row| matches!(row.result,
        SemanticLookup::Found(wosy_compiler::SemanticFact::EffectiveIntegerPolicySource(source))
            if source == policy.identity));
    assert!(receipt, "the lazy selected mode must retain a read of the exact effective source");
    assert_eq!(prepared.project().modules.len(), 1);
    assert_eq!(build(&prepared), baseline);
}

#[test]
fn authored_regular_integer_policies_prove_contracts_without_runtime_guards() {
    use wosy_compiler::{SemanticLookup, symbolic::{ClosedContracts, EvaluationIds, PreparedExecution,
        RegionDemand, RegionInputOutcome, RegionInputs, RootCoverage}};

    struct NoDemands;
    impl RegionInputs for NoDemands {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
    }
    let policies = include_str!("../../../stdlib/src/integer_modes.w");
    let (definitions, _) = policies.rsplit_once("%%end").unwrap();
    for (statements, expected) in [
        ("u8 above = checked_add_unsigned(253, 2);\n\
          u8 below = checked_sub_unsigned(2, 2);\n\
          i8 higher = checked_add_signed(-127, 5);\n\
          i8 lower = checked_sub_signed(-120, 8);\n\
          i8 signed_div = checked_div_signed(-7, 3, -128);\n\
          u8 unsigned_div = checked_div_unsigned(12, 4);\n\
          i8 remainder_value = checked_rem_signed(-128, -1, -128);", None),
        ("i8 outside = checked_sub_signed(-120, 9);", Some("integer subtraction overflows")),
        ("u8 outside = checked_add_unsigned(255, 1);", Some("integer addition overflows")),
        ("u8 outside = checked_div_unsigned(9, 0);", Some("integer division by zero")),
        ("i8 outside = checked_div_signed(-128, -1, -128);", Some("integer division overflows")),
        ("u8 outside = checked_rem_unsigned(9, 0);", Some("integer remainder divisor is zero")),
    ] {
        let source = SourceIdentity::new("project".into(), "std".into(), "src/integer_modes.w".into(), "regular".into());
        let parsed = parse_source(source.clone(), format!("{definitions}{statements}\n%%end"), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(
            &(&source).into(), RootCoverage::MainFlowOnly, &mut NoDemands,
        ) else { panic!("typed std policy startup"); };
        let result = engine.finish_closed_contracts(&roots).unwrap();
        if let Some(expected) = expected {
            let Some(ClosedContracts::FirstViolation(output)) = result else { panic!("{result:?}"); };
            assert_eq!(output.stderr, expected);
        } else {
            assert_eq!(result, Some(ClosedContracts::NoViolation));
        }
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_cli_artifact_llvm(&build, false, None, ResolvedStdlibPolicies::default())
            .expect("actual LLVM emission independently of Check").to_text();
        assert!(!ir.contains("integer addition overflows"));
        assert!(!ir.contains("integer subtraction overflows"));
    }
}

#[test]
fn regular_binary_routes_use_the_prepared_authored_policy_in_check_and_build() {
    use wosy_compiler::{SemanticLookup, symbolic::{ClosedContracts, EvaluationIds, PreparedExecution,
        RegionDemand, RegionInputOutcome, RegionInputs, RootCoverage}};

    struct NoDemands;
    impl RegionInputs for NoDemands {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
    }
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let main = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "regular".into());
        let parsed = parse_source(main.clone(), r#"%%start
            u16(u16, u16) computed = fn(left, right) { left + right };
            i32(i32, i32) subtracted = fn(left, right) { left - right };
            i32(i32, i32) divided = fn(left, right) { left / right };
            i32(i32, i32) remainder = fn(left, right) { left % right };
            u16(u16, u16) adjusted = fn(left, right) {
                u16 accumulator = left;
                accumulator += right;
                u16 previous = (accumulator -= right);
                if (previous == 19) { accumulator } else { 0 }
            };
            u16 observed = computed(2, 3);
            i32 difference = subtracted(7, 2);
            u16 compound = adjusted(2, 3);
            i32 quotient = divided(-7, 3);
            i32 residue = remainder(-7, 3);
            i32 extreme_residue = remainder(-2147483648, -1);
            core.require(observed == 19 && difference == 5 && compound == 16 && quotient == -2
                && residue == -1 && extreme_residue == 0, {.stdout = ""; .stderr = "selected regular std"; .code = 1; .files = [];});
        %%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let source = include_str!("../../../stdlib/src/integer_modes.w")
            .replacen("    result\n};", "    19\n};", 1);
        let policy = StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/integer_modes.w".into(), "effective-regular-patch".into()),
            text: source, comment_categories: vec![], used: AtomicBool::new(false),
        };
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![main.clone()], ScalarPreparationInputs { target_layout: target },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
            .with_effective_integer_policy(&policy).expect("actual prepared regular policy");
        let mut engine = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = engine.check_roots(
            &(&main).into(), RootCoverage::MainFlowOnly, &mut NoDemands,
        ) else { panic!("typed std policy startup"); };
        assert_eq!(engine.finish_closed_contracts(&roots).unwrap(), Some(ClosedContracts::NoViolation));
        let emitted = analyze_scalar_build(&prepared);
        assert!(emitted.diagnostics().is_empty(), "{:?}", emitted.diagnostics());
        let ir = emit_scalar_build_cli_artifact_llvm(&emitted, false, None, ResolvedStdlibPolicies::default())
            .expect("stock LLVM uses real regular policies").to_text();
        let encoded = |name: &str| name.as_bytes().iter().map(|byte| format!("{byte:02x}")).collect::<String>();
        assert!(ir.contains(&format!("__{}(", encoded("__wosy_std_integer_mode_checked_add_u16"))), "{ir}");
        assert!(ir.contains(&format!("__{}(", encoded("__wosy_std_integer_mode_checked_sub_i32"))), "{ir}");
        assert!(ir.contains(&format!("__{}(", encoded("__wosy_std_integer_mode_checked_sub_u16"))), "{ir}");
        assert!(ir.contains(&format!("__{}(", encoded("__wosy_std_integer_mode_checked_rem_i32"))), "{ir}");
        assert!(!ir.contains("selected regular std"));
        for name in ["__wosy_std_integer_mode_checked_add_u16_policy",
                     "__wosy_std_integer_mode_checked_sub_i32_policy",
                     "__wosy_std_integer_mode_checked_sub_u16_policy",
                     "__wosy_std_integer_mode_checked_div_i32_policy"] {
            let suffix = format!("__{}(", encoded(name));
            let definition = ir.lines().find(|line| line.starts_with("define") && line.contains(&suffix))
                .unwrap_or_else(|| panic!("missing selected implementation {name}"));
            let body = ir.split_once(definition).and_then(|(_, tail)| tail.split_once('}')).unwrap().0;
            assert!(!body.contains("icmp") && !body.contains("br i1"), "{body}");
        }
    }
}

#[test]
fn a_patched_regular_requirement_keeps_its_std_source_and_stays_out_of_llvm() {
    use wosy_compiler::{SemanticLookup, symbolic::{ClosedContracts, EvaluationIds, PreparedExecution,
        RegionDemand, RegionInputOutcome, RegionInputs, RootCoverage}};

    struct NoDemands;
    impl RegionInputs for NoDemands {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
    }
    let program = SourceIdentity::new("project".into(), "fixture".into(), "patch-provenance.w".into(), "caller".into());
    let parsed = parse_source(program.clone(), "%%start\nu16 selected = 2 + 3;\n%%end".into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let policy_source = SourceIdentity::new("project".into(), "std".into(),
        "src/integer_modes.w".into(), "patch-with-contract".into());
    let policy_text = include_str!("../../../stdlib/src/integer_modes.w")
        .replacen("core.require(result >= left,", "core.require(false,", 1)
        .replacen("integer addition overflows", "this authored patch denies the add", 1);
    let policy = StdlibPolicySource {
        identity: policy_source.clone(), text: policy_text,
        comment_categories: vec![], used: AtomicBool::new(false),
    };
    let prepared = prepare_scalar_project(
        vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
        vec![program.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
    ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
        .with_effective_integer_policy(&policy).expect("accept this project's actual patch");
    let mut engine = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = engine.check_roots(
        &(&program).into(), RootCoverage::MainFlowOnly, &mut NoDemands,
    ) else { panic!("typed patched invocation"); };
    let SemanticLookup::Found(main) = &roots.main else { panic!("real caller flow"); };
    assert_eq!(main.contract_failures.len(), 1);
    let failure = &main.contract_failures[0];
    let SemanticLookup::Found(span) = engine.location(&failure.root, failure.occurrence)
        else { panic!("actual authored policy span"); };
    assert_eq!(span.source, policy_source);
    let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
        else { panic!("effective authored requirement must refute"); };
    assert_eq!(output.stderr, "this authored patch denies the add");

    let emitted = analyze_scalar_build(&prepared);
    assert!(emitted.diagnostics().is_empty(), "{:?}", emitted.diagnostics());
    let ir = emit_scalar_build_cli_artifact_llvm(&emitted, false, None, ResolvedStdlibPolicies::default())
        .expect("Build may not require Check success").to_text();
    assert!(!ir.contains("this authored patch denies the add"));
}

#[test]
fn regular_shifts_use_the_effective_authored_contract_and_emit_only_machine_shifts() {
    use wosy_compiler::{SemanticLookup, symbolic::{ClosedContracts, EvaluationIds, PreparedExecution,
        RegionDemand, RegionInputOutcome, RegionInputs, RootCoverage}};
    struct NoDemands;
    impl RegionInputs for NoDemands {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
    }
    let effective = include_str!("../../../stdlib/src/integer_modes.w");
    let patched = effective.replace("right >= 0 && right < width, {", "right >= 0 && right < width && right < 3, {");
    assert_ne!(effective, patched);
    let note = "integer shift count is outside the machine width";
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (count, std, fails) in [("3", effective, false), ("-1", effective, true),
            ("8", effective, true), ("3", patched.as_str(), true)]
        {
            let source = SourceIdentity::new("project".into(), "fixture".into(), "shift.w".into(), count.into());
            let authored = format!(r#"%%start
                i8(i8, i8) shift_right = fn(value, count) {{ value >> count }};
                u8(u8, u8) shift_left = fn(value, count) {{ value << count }};
                i8 output = shift_right(-8, {count});
                u8 doubled = shift_left(3, 1);
                core.require(output == -1 && doubled == 6, {{.stdout = ""; .stderr = "wrong shift result"; .code = 1; .files = [];}});
                %%end"#);
            let parsed = parse_source(source.clone(), authored, &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let policy = StdlibPolicySource {
                identity: SourceIdentity::new("project".into(), "std".into(), "src/integer_modes.w".into(), "shift-policy".into()),
                text: std.into(), comment_categories: Vec::new(), used: AtomicBool::new(false),
            };
            let prepared = prepare_scalar_project(vec![
                (derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])
            ], vec![source.clone()], ScalarPreparationInputs { target_layout: target })
                .unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
                .with_effective_integer_policy(&policy).expect("prepare the real authored shift bodies");
            let mut execution = PreparedExecution::new(&prepared);
            let SemanticLookup::Found(roots) = execution.check_roots(
                &(&source).into(), RootCoverage::MainFlowOnly, &mut NoDemands,
            ) else { panic!("real startup"); };
            let verdict = execution.finish_closed_contracts(&roots).unwrap();
            if fails {
                let Some(ClosedContracts::FirstViolation(output)) = verdict else { panic!("{verdict:?}"); };
                assert_eq!(output.stderr, note);
            } else {
                assert_eq!(verdict, Some(ClosedContracts::NoViolation));
            }
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            let ir = emit_scalar_build_cli_artifact_llvm(&build, false, None, ResolvedStdlibPolicies::default())
                .expect("ordinary Build still independent").to_text();
            for (helper, instruction) in [
                ("__wosy_std_integer_mode_checked_shr_i8_policy", " ashr i8"),
                ("__wosy_std_integer_mode_checked_shl_u8_policy", " shl i8"),
            ] {
                let encoded: String = helper.as_bytes().iter().map(|byte| format!("{byte:02x}")).collect();
                let suffix = format!("__{encoded}(");
                let header = ir.lines().find(|line| line.starts_with("define") && line.contains(&suffix))
                    .unwrap_or_else(|| panic!("no selected shift definition {helper} in {ir}"));
                let body = ir.split_once(header).and_then(|(_, body)| body.split_once('}'))
                    .expect("selected helper body").0;
                assert!(body.contains(instruction), "{body}");
                assert!(!body.contains("icmp ") && !body.contains("br i1"), "{body}");
            }
            assert!(!ir.contains(note) && !ir.contains("wrong shift result"));
        }
    }
}

#[test]
fn a_shift_used_only_in_a_contract_keeps_its_policy_out_of_build_and_requires_real_source() {
    use wosy_compiler::{SemanticLookup, symbolic::{ClosedContracts, EvaluationIds, PreparedExecution,
        RegionDemand, RegionInputOutcome, RegionInputs, RootCoverage}};
    struct NoDemands;
    impl RegionInputs for NoDemands {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "erased_shift.w".into(), "fixture".into());
    let parsed = parse_source(source.clone(), r#"%%start
      i8 value = -8;
      i8 count = 3;
      core.require((value >> count) == -1, {.stdout = ""; .stderr = "wrong shift"; .code = 1; .files = [];});
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for (effective, closed) in [
        (include_str!("../../../stdlib/src/integer_modes.w"), Some(ClosedContracts::NoViolation)),
        ("%%start
u8(u8, u8) wrap_add = fn(left, right) { core.add_wrapping<u8>(left, right) };
%%end", None),
    ] {
        let policy = StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "integer_modes.w".into(), "check-shift".into()),
            text: effective.into(), comment_categories: vec![], used: AtomicBool::new(false),
        };
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
            .with_effective_integer_policy(&policy).expect("erased shift does not require any runtime helpers");
        assert_eq!(prepared.project().modules.len(), 1);
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = execution.check_roots(
            &(&source).into(), RootCoverage::MainFlowOnly, &mut NoDemands,
        ) else { panic!("typed startup"); };
        assert_eq!(execution.finish_closed_contracts(&roots).unwrap(), closed);
        assert_eq!(prepared.project().modules.len(), 1);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_cli_artifact_llvm(&build, false, None, ResolvedStdlibPolicies::default())
            .expect("no shift from the erased argument").to_text();
        assert!(!ir.contains(" ashr ") && !ir.contains("wrong shift"));
    }
}

#[test]
fn regular_multiplication_uses_the_selected_std_only_as_a_check_contract() {
    use wosy_compiler::{SemanticLookup, symbolic::{ClosedContracts, EvaluationIds, PreparedExecution,
        RegionDemand, RegionInputOutcome, RegionInputs, RootCoverage}};
    struct NoDemands;
    impl RegionInputs for NoDemands {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
    }
    let effective = include_str!("../../../stdlib/src/integer_modes.w");
    let patched = effective.replace("right == 0 || left <= core.div_trunc<u8>(maximum, right), {",
        "right == 0 || (left < 2 && left <= core.div_trunc<u8>(maximum, right)), {");
    assert_ne!(effective, patched);
    let note = "integer multiplication overflows";
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (signed_left, signed_right, unsigned_left, std, fails) in [
            ("-12", "4", "7", effective, false),
            ("-128", "-1", "7", effective, true),
            ("-12", "4", "75", effective, true),
            ("-12", "4", "7", patched.as_str(), true),
        ] {
            let source = SourceIdentity::new("project".into(), "fixture".into(), "mul.w".into(), "r1".into());
            let authored = format!(r#"%%start
                i8(i8, i8) multiply_signed = fn(left, right) {{ left * right }};
                u8(u8, u8) multiply_unsigned = fn(left, right) {{ left * right }};
                i8 signed_value = multiply_signed({signed_left}, {signed_right});
                u8 unsigned_value = multiply_unsigned({unsigned_left}, 8);
                signed_value;
                unsigned_value;
                %%end"#);
            let parsed = parse_source(source.clone(), authored, &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let policy = StdlibPolicySource {
                identity: SourceIdentity::new("project".into(), "std".into(), "src/integer_modes.w".into(), "mul-policy".into()),
                text: std.into(), comment_categories: Vec::new(), used: AtomicBool::new(false),
            };
            let prepared = prepare_scalar_project(vec![
                (derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])
            ], vec![source.clone()], ScalarPreparationInputs { target_layout: target })
                .unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
                .with_effective_integer_policy(&policy).expect("prepare selected authored multiplication");
            let mut execution = PreparedExecution::new(&prepared);
            let SemanticLookup::Found(roots) = execution.check_roots(
                &(&source).into(), RootCoverage::MainFlowOnly, &mut NoDemands,
            ) else { panic!("real startup"); };
            let verdict = execution.finish_closed_contracts(&roots).unwrap();
            if fails {
                let Some(ClosedContracts::FirstViolation(output)) = verdict else { panic!("{verdict:?}"); };
                assert_eq!(output.stderr, note);
            } else {
                assert_eq!(verdict, Some(ClosedContracts::NoViolation));
            }
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            let ir = emit_scalar_build_cli_artifact_llvm(&build, false, None, ResolvedStdlibPolicies::default())
                .expect("ordinary Build independent of Check").to_text();
            for kind in ["i8", "u8"] {
                let helper = format!("__wosy_std_integer_mode_checked_mul_{kind}_policy");
                let encoded: String = helper.as_bytes().iter().map(|byte| format!("{byte:02x}")).collect();
                let suffix = format!("__{encoded}(");
                let header = ir.lines().find(|line| line.starts_with("define") && line.contains(&suffix))
                    .unwrap_or_else(|| panic!("no multiplication helper {helper} in {ir}"));
                let body = ir.split_once(header).and_then(|(_, body)| body.split_once('}'))
                    .expect("selected multiplication body").0;
                assert!(body.contains(" mul i8"), "{body}");
                assert!(!body.contains("icmp ") && !body.contains("br i1") && !body.contains("div "), "{body}");
            }
            assert!(!ir.contains(note));
        }
    }
}

#[test]
fn checked_multiply_closes_a_range_of_actual_varying_factors_via_the_authored_policy() {
    use wosy_compiler::{SemanticLookup, symbolic::{ClosedContracts, EvaluationIds, PreparedExecution,
        RegionDemand, RegionInputOutcome, RegionInputs, RootCoverage}};
    struct NoDemands;
    impl RegionInputs for NoDemands {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "mul-domain.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u8, u8) safe = fn(left, right) {
            if (left <= 7 && right >= 2 && right <= 8) {
                u8 result = left * right;
                result <= 56
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let policy = StdlibPolicySource {
        identity: SourceIdentity::new("project".into(), "std".into(), "src/integer_modes.w".into(), "mul-policy".into()),
        text: include_str!("../../../stdlib/src/integer_modes.w").into(), comment_categories: Vec::new(),
        used: AtomicBool::new(false),
    };
    let prepared = prepare_scalar_project(vec![
        (derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])
    ], vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 })
        .unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
        .with_effective_integer_policy(&policy).expect("exact selected authored multiplication");
    let mut execution = PreparedExecution::new(&prepared);
    let SemanticLookup::Found(roots) = execution.check_roots(
        &(&source).into(), RootCoverage::Package, &mut NoDemands,
    ) else { panic!("real root inventory"); };
    assert_eq!(execution.finish_closed_contracts(&roots).unwrap(), Some(ClosedContracts::NoViolation));
    assert!(roots.additional.iter().any(|entry| entry.template.function.name == "safe" && !entry.contexts.is_empty()));
}

#[test]
fn regular_division_retains_both_actual_symbolic_inputs_and_the_selected_guard() {
    use wosy_compiler::{SemanticLookup, symbolic::{ClosedContracts, ConditionFact, EvaluationIds, PreparedExecution,
        RegionDemand, RegionInputOutcome, RegionInputs, RootCoverage, Value}};
    struct NoDemands;
    impl RegionInputs for NoDemands {
        fn demand(&mut self, _: &mut PreparedExecution<'_>, _: RegionDemand<'_>, _: &mut EvaluationIds)
            -> Option<Vec<RegionInputOutcome>> { None }
    }
    let source = SourceIdentity::new("project".into(), "fixture".into(), "div-domain.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), r#"%%start
        bool(u64, u64) observed = fn(numerator, divisor) {
            if (divisor != 0) {
                u64 quotient = numerator / divisor;
                (quotient == 0) == (numerator < divisor)
            } else { true }
        };
    %%end"#.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let effective = include_str!("../../../stdlib/src/integer_modes.w");
    let original = "checked_div_unsigned = fn(left, right) {\n    core.require(right != 0, {";
    let patched = effective.replace(original, "checked_div_unsigned = fn(left, right) {\n    core.require(right > 1, {");
    assert_ne!(effective, patched);
    for (text, succeeds) in [(effective, true), (patched.as_str(), false)] {
        let policy = StdlibPolicySource {
            identity: SourceIdentity::new("project".into(), "std".into(), "src/integer_modes.w".into(), "div-domain".into()),
            text: text.into(), comment_categories: Vec::new(), used: AtomicBool::new(false),
        };
        let prepared = prepare_scalar_project(vec![
            (derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])
        ], vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 })
            .unwrap_or_else(|error| panic!("{:?}", error.diagnostics))
            .with_effective_integer_policy(&policy).expect("exact selected authored division");
        let mut execution = PreparedExecution::new(&prepared);
        let SemanticLookup::Found(roots) = execution.check_roots(
            &(&source).into(), RootCoverage::Package, &mut NoDemands,
        ) else { panic!("actual package-root coverage"); };
        if succeeds {
            assert_eq!(execution.finish_closed_contracts(&roots).unwrap(), Some(ClosedContracts::NoViolation));
            let entry = roots.additional.iter().find(|entry| entry.template.function.name == "observed")
                .expect("actual symbolic root");
            let [context] = entry.contexts.as_slice() else { panic!("one selected startup context"); };
            let SemanticLookup::Found(run) = &context.execution else { panic!("actual symbolic divisor inputs"); };
            assert!(!run.returns.is_empty());
            assert!(run.returns.iter().all(|row| matches!(&row.outputs[..], [Value::Bool(test)]
                if row.path.fact(test) == ConditionFact::AlwaysTrue)));
        } else {
            let verdict = execution.finish_closed_contracts(&roots).unwrap();
            let Some(ClosedContracts::FirstViolation(output)) = verdict else { panic!("{verdict:?}"); };
            assert_eq!(output.stderr, "integer division by zero");
        }
    }
}
