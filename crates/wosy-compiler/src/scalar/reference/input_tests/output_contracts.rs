use super::*;

#[test]
fn standalone_detached_convergence_propagates_checked_returns_without_integral_copies() {
    let text = "%%start\n*u8(*u8) forward = fn(input) { input };\n*u8(*u8) relay = fn(input) { forward(input) };\n*u8(*u8) third = fn(input) { relay(input) };\n%%end";
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let typed = typecheck_scalar_program(declarations, target);
        assert!(typed.diagnostics.is_empty(), "{:?}", typed.diagnostics);
        let mut program = typed.program;
        let call_sites = resolve_program_call_sites(&program).unwrap();
        let public = derive_scalar_program_with_layout(&parsed.result, target);
        assert!(public.diagnostics.is_empty(), "{:?}", public.diagnostics);
        let scope = layout::observations::Scope::new();
        let stages = stage_observations::Scope::new();
        let errors = record_program_reference_origins(&mut program, &call_sites);
        assert_eq!(scope.counts(), layout::observations::Counts::default());
        assert_eq!(
            stages.counts(),
            stage_observations::Counts {
                call_sites: 0,
                reference_origins: 1,
                output_contracts: 1,
                copy_specialization: 1
            }
        );
        drop(stages);
        drop(scope);
        assert!(errors.is_empty(), "{errors:?}");
        assert_eq!(program, public.program);
        for item in &program.items {
            let ScalarItem::Function(function) = item else {
                panic!("checked function")
            };
            let returns = function
                .reference_cfg
                .points
                .iter()
                .filter(|point| matches!(point.kind, CfgPointKind::ReturnOutput { output: 0, .. }))
                .collect::<Vec<_>>();
            assert_eq!(returns.len(), 1);
            let origins = returns[0]
                .possible_origins
                .as_ref()
                .expect("propagated checked return");
            assert_eq!(origins.len(), 1);
            let origin = &function.reference_cfg.facts[origins.first().unwrap().0];
            let ReferenceOrigin::BorrowedFrom { parameter, loan } = origin else {
                panic!("parameter origin: {origin:?}")
            };
            assert_eq!(*parameter, 0);
            assert_eq!(loan.origin_place.source, source());
            assert_eq!(loan.origin_place.function_span, function.span);
            assert_eq!(
                loan.origin_place.declaration_span,
                function.parameter_spans[0]
            );
            assert_eq!(
                loan.origin_place.binding.declaration_span,
                function.parameter_spans[0]
            );
        }
    }
}

#[test]
fn standalone_detached_failure_installs_exact_partial_cfg_and_ownership_error() {
    let text = "%%start\nstruct Payload { u8 value; }\nPayload(Payload) consume = fn(value) { next = value; next; next };\n%%end";
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let typed = typecheck_scalar_program(declarations, target);
        assert!(typed.diagnostics.is_empty(), "{:?}", typed.diagnostics);
        let mut program = typed.program;
        let call_sites = resolve_program_call_sites(&program).unwrap();
        let public = derive_scalar_program_with_layout(&parsed.result, target);
        let scope = layout::observations::Scope::new();
        let stages = stage_observations::Scope::new();
        let errors = record_program_reference_origins(&mut program, &call_sites);
        assert_eq!(scope.counts(), layout::observations::Counts::default());
        assert_eq!(
            stages.counts(),
            stage_observations::Counts {
                call_sites: 0,
                reference_origins: 1,
                output_contracts: 1,
                copy_specialization: 0
            }
        );
        drop(stages);
        drop(scope);
        let unavailable = text.rfind("next };").unwrap() as u32;
        let moved = text.find("next; next").unwrap() as u32;
        assert_eq!(
            errors,
            vec![ReferenceAnalysisError::ConflictingPlace {
                source_span: SourceSpan::new(source(), ByteSpan::new(unavailable, unavailable + 4)),
                origins: vec![SourceSpan::new(source(), ByteSpan::new(moved, moved + 4))],
            }]
        );
        assert_eq!(
            public.diagnostics,
            errors
                .iter()
                .map(ReferenceAnalysisError::diagnostic)
                .collect::<Vec<_>>()
        );
        assert_eq!(program, public.program);
        let ScalarItem::Function(function) = &program.items[0] else {
            panic!("consume")
        };
        assert!(!function.reference_cfg.points.is_empty());
        assert!(!function.reference_cfg.initial_points.is_empty());
    }
}

#[test]
fn independent_contract_replay_retains_first_cfg_and_ordered_errors_without_replay() {
    let text = "%%start\nstruct Payload { u8 value; }\nPayload(Payload) left = fn(value) { next = value; next; next };\nPayload(Payload) right = fn(value) { next = value; next; next };\n%%end";
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let typed = typecheck_scalar_program(declarations, target);
        assert!(typed.diagnostics.is_empty(), "{:?}", typed.diagnostics);
        let program = typed.program;
        let calls = resolve_program_call_sites(&program).unwrap();
        let (mut updates, errors) = derive_module_reference_origins(
            &program.source, &program.items, &calls, &program.structs, &program.enums, false,
        );
        assert!(errors.is_empty(), "{errors:?}");
        let mut replays = Vec::new();
        let contracts = ReferenceOutputContracts::default();
        for initial in [true, false] {
            let mut cursor = 0;
            let mut inputs = HashMap::new();
            let before = updates.iter().map(|(_, result)| result.cfg.points.as_ptr()).collect::<Vec<_>>();
            let before_errors = replays.iter().map(|replay: &ReferenceContractReplay| replay.errors.as_ptr()).collect::<Vec<_>>();
            for (_, result) in &mut updates {
                transfer_function_output_contracts(
                    result, &contracts, &contracts, &mut inputs, &mut replays, &mut cursor,
                    &ModuleRetirementEffects::default(),
                );
                assert!(inputs.is_empty());
            }
            assert_eq!(cursor, replays.len());
            assert_eq!(replays.len(), 2);
            assert!(replays.iter().all(|replay| replay.module_calls.is_empty() && replay.errors.len() == 1));
            if !initial {
                for ((_, result), pointer) in updates.iter().zip(before) {
                    assert_eq!(result.cfg.points.as_ptr(), pointer);
                }
                for (replay, pointer) in replays.iter().zip(before_errors) {
                    assert_eq!(replay.errors.as_ptr(), pointer);
                }
            }
        }
        let starts = replays.into_iter().flat_map(|replay| replay.errors).map(|error| {
            let ReferenceAnalysisError::ConflictingPlace { source_span, .. } = error else {
                panic!("expected unavailable place")
            };
            source_span.range.start
        }).collect::<Vec<_>>();
        assert!(starts[0] < starts[1], "{starts:?}");
    }
}

#[test]
fn replay_observes_only_consumed_first_output_contract_origins() {
    let text = "%%start\n*u8(*u8) left = fn(input) { input };\n*u8(*u8) right = fn(input) { input };\n*u8(*u8) left_relay = fn(input) { left(input) };\n*u8(*u8) right_relay = fn(input) { right(input) };\n%%end";
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let typed = typecheck_scalar_program(declarations, target);
        assert!(typed.diagnostics.is_empty(), "{:?}", typed.diagnostics);
        let program = typed.program;
        let calls = resolve_program_call_sites(&program).unwrap();
        let (mut updates, errors) = derive_module_reference_origins(
            &program.source, &program.items, &calls, &program.structs, &program.enums, false,
        );
        assert!(errors.is_empty(), "{errors:?}");
        let span = |index| match &program.items[index] {
            ScalarItem::Function(function) => function.name_span,
            _ => panic!("expected callable"),
        };
        let origins = vec![ReferenceOrigin::Null { span: ByteSpan::new(0, 1) }];
        let row = |declaration_span, output, origins| ReferenceOutputContract {
            source: &program.source,
            declaration_span,
            body: ReferenceCallableBody::Declaration,
            output,
            origins,
            independent_static: true,
        };
        let previous = ReferenceOutputContracts::new(vec![
            row(span(0), 0, Vec::new()),
            row(span(1), 0, origins.clone()),
        ]);
        let current = ReferenceOutputContracts::new(vec![
            row(span(0), 0, origins.clone()),
            row(span(0), 0, Vec::new()),
            row(span(1), 0, origins.clone()),
            row(span(1), 1, Vec::new()),
        ]);
        let (left, unique) = current.find(
            &program.source, span(0), &ConcreteCallSelection::Declaration, 0,
        ).unwrap();
        assert!(!unique);
        assert_eq!(left.origins, origins);
        let (right_other_output, unique) = current.find(
            &program.source, span(1), &ConcreteCallSelection::Declaration, 1,
        ).unwrap();
        assert!(unique);
        assert!(right_other_output.origins.is_empty());

        let mut replays = Vec::new();
        let mut pointers = Vec::new();
        let has_null_at_call = |cfg: &ScalarReferenceCfg, call: CfgPointId| {
            cfg.points[call.0].possible_origins.as_ref().is_some_and(|origins| {
                origins.iter().any(|id| matches!(cfg.facts[id.0], ReferenceOrigin::Null { .. }))
            })
        };
        for (from, to, transfers, has_null) in [
            (&previous, &previous, [1, 1, 1, 1], false),
            (&previous, &current, [1, 1, 2, 1], true),
            (&current, &current, [1, 1, 2, 1], true),
        ] {
            let mut cursor = 0;
            let mut inputs = HashMap::new();
            for (_, result) in &mut updates {
                transfer_function_output_contracts(
                    result, from, to, &mut inputs, &mut replays, &mut cursor,
                    &ModuleRetirementEffects::default(),
                );
            }
            assert_eq!(cursor, replays.len());
            assert!(replays.iter().map(|replay| replay.transfers).eq(transfers));
            assert_eq!(has_null_at_call(&updates[2].1.cfg, replays[2].module_calls[0]), has_null);
            pointers.push(updates.iter().map(|(_, result)| result.cfg.points.as_ptr()).collect::<Vec<_>>());
        }
        assert_eq!(pointers[0], pointers[1]);
        assert_eq!(pointers[1], pointers[2]);
        assert!(replays.iter().all(|replay| replay.errors.is_empty()));

        let right_call = replays[3].module_calls[0];
        updates[3].1.aggregate.checked_successor_candidate = Some(right_call);
        let metadata_only = ReferenceOutputContracts::new(vec![
            row(span(0), 0, origins.clone()),
            row(span(0), 0, Vec::new()),
            ReferenceOutputContract {
                independent_static: false,
                ..row(span(1), 0, origins.clone())
            },
            row(span(1), 1, Vec::new()),
        ]);
        let removed = ReferenceOutputContracts::new(vec![
            row(span(1), 0, origins.clone()),
            row(span(1), 1, Vec::new()),
        ]);
        for (from, to, successor, left_transfers, has_null) in [
            (&current, &current, true, 2, true),
            (&current, &metadata_only, false, 2, true),
            (&metadata_only, &removed, true, 3, false),
        ] {
            let mut cursor = 0;
            let mut inputs = HashMap::new();
            let left_before = updates[2].1.cfg.points.as_ptr();
            let right_before = updates[3].1.cfg.points.as_ptr();
            for (_, result) in &mut updates {
                transfer_function_output_contracts(
                    result, from, to, &mut inputs, &mut replays, &mut cursor,
                    &ModuleRetirementEffects::default(),
                );
            }
            assert_eq!(cursor, replays.len());
            assert_eq!(updates[3].1.cfg.points.as_ptr(), right_before);
            assert_eq!(updates[3].1.aggregate.checked_successor_contract, successor);
            assert_eq!(updates[2].1.cfg.points.as_ptr(), left_before);
            assert!(replays.iter().map(|replay| replay.transfers).eq([1, 1, left_transfers, 1]));
            assert_eq!(has_null_at_call(&updates[2].1.cfg, replays[2].module_calls[0]), has_null);
        }
    }
}

#[test]
fn conditional_module_borrow_keeps_each_real_owner_across_call() {
    let text = "%%start
i32 left = 1;
i32 right = 2;
*i32(bool) choose = fn(first) { if(first){&left}else{&right} };
*i32(bool) relay = fn(first) { choose(first) };
%%end";
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source(), text.into(), &[]);
        let result = derive_scalar_program_with_layout(&parsed.result, target);
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        let expected = [text.find("left =").unwrap(), text.find("right =").unwrap()];
        let mut owners = Vec::new();
        for item in &result.program.items {
            if let ScalarItem::Function(function) = item {
                let cfg = &function.reference_cfg;
                let mut bindings = BTreeSet::new();
                for point in &cfg.points {
                    if matches!(point.kind, CfgPointKind::ReturnOutput {checked: true, ..}) {
                        for id in point.possible_origins.iter().flatten() {
                            let ReferenceOrigin::ModuleStorage { loan } = &cfg.facts[id.0] else { panic!("not a module borrow: {:?}", cfg.facts[id.0]) };
                            let owner = &loan.origin_place.binding;
                            assert_eq!(owner.kind, ReferenceBindingKind::ModuleStorage);
                            bindings.insert(owner.clone());
                        }
                    }
                }
                assert_eq!(bindings.len(), expected.len());
                owners.push(bindings);
            }
        }
        assert_eq!(owners.len(), 2);
        assert_eq!(owners[0], owners[1]);
    }
}

#[test]
fn replacing_module_storage_conflicts_with_later_use_of_returned_loan() {
    let text = "%%start
i32 item = 1;
*i32() get = fn { &item };
i32() main = fn { *i32 view = get(); item = 3; *view };
%%end";
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source(), text.into(), &[]);
        let derived = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let (typed, occurrence_typing) = typecheck_scalar_program_with_occurrences(derived, target);
        assert!(typed.diagnostics.is_empty(), "{:?}", typed.diagnostics);
        let mut program = typed.program;
        let sites = resolve_program_call_sites_with_occurrences(&program, occurrence_typing).unwrap();
        let errors = record_program_reference_origins(&mut program, &sites);
        assert!(errors.iter().any(|e| matches!(e, ReferenceAnalysisError::ConflictingPlace { .. })), "{errors:?}");
    }
}

#[test]
fn nested_module_owner_choice_tracks_every_record_with_dynamic_field() {
    let text = "%%start
struct Memo { f64[] storage; i64 count; }
Memo first={.storage=[];.count=0;};
Memo second={.storage=[];.count=0;};
Memo third={.storage=[];.count=0;};
*Memo(i32) choose=fn(group){
 if(group==0){&first}else{if(group==1){&second}else{&third}}
};
%%end";
    for target in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source(), text.into(), &[]);
        let result = derive_scalar_program_with_layout(&parsed.result, target);
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        let function = result.program.items.iter().find_map(|item| match item {
            ScalarItem::Function(function) => Some(function), _ => None,
        }).unwrap();
        let cfg = &function.reference_cfg;
        let owners: BTreeSet<_> = cfg.points.iter()
            .filter(|point| matches!(point.kind, CfgPointKind::ReturnOutput { checked: true, .. }))
            .flat_map(|point| point.possible_origins.iter().flatten())
            .map(|id| match &cfg.facts[id.0] {
                ReferenceOrigin::ModuleStorage {loan} => &loan.origin_place.binding,
                other => panic!("not module storage: {other:?}")
            }).collect();
        assert_eq!(owners.len(), 3);
    }
}
