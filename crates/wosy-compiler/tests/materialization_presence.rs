use wosy_compiler::{analyze_scalar_build, derive_scalar_declarations_from_cst, parse_source,
    prepare_scalar_project, ScalarPreparationInputs, ScalarTargetLayout};
use wosy_compiler::{emit_scalar_build_project_llvm_text, emit_scalar_build_project_llvm_with_stdlib,
    ResolvedStdlibPolicies, StdlibPolicySource};
use wosy_syntax::SourceIdentity;

#[test]
fn fallible_named_storage_reuses_the_allocator_outcome_in_native_and_wasi_ir() {
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let source = SourceIdentity::new("fixture".into(), "app".into(), "app.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), r#"%%start
struct Packet { u8 value; }
unit() inspect = fn {
    Packet packet =? { .value = 7; };
    &packet;
};
unit(u64) inspect_array = fn(count) {
    u16(u64) factory = fn(index) { index; 7 };
    u16[] generated =? [factory; count];
    &generated;
};
%%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
            vec![source], ScalarPreparationInputs { target_layout: layout },
        ).unwrap_or_else(|err| panic!("{:?}", err.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm_text(&build).expect("compiled fixture LLVM");
        assert!(llvm.contains("allocation_failed") && llvm.contains("allocation_present"));
        assert!(!llvm.contains("object_materialized"));
        assert!(!llvm.contains("object_constructor_destination"));
        assert!(llvm.contains("allocation_size_overflow"));
        assert!(llvm.lines().any(|line| line.contains("allocation_present") && line.contains("phi i1")));
        assert!(!llvm.contains("generated_storage_present"));
        assert!(!llvm.contains("generated_live_extent"));
    }
}

#[test]
fn emitted_regions_use_the_same_receiving_paths_for_local_and_startup_bindings() {
    let fixtures = [
        include_str!("../../../tests/fixtures/build/generic_call_reservations/region-borrowed-startup.w"),
        include_str!("../../../tests/fixtures/build/generic_call_reservations/free-all-region-field-return.w"),
    ];
    let policy = |path: &str, text: &str| StdlibPolicySource {
        identity: SourceIdentity::new("fixture".into(), "std".into(), path.into(), "r1".into()),
        text: text.to_owned(),
        comment_categories: Vec::new(),
        used: std::sync::atomic::AtomicBool::new(false),
    };
    let checked_access = policy("src/checked_access.w", include_str!("../../../stdlib/src/checked_access.w"));
    let integer_modes = policy("src/integer_modes.w", include_str!("../../../stdlib/src/integer_modes.w"));
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for code in fixtures {
            let source = SourceIdentity::new("fixture".into(), "app".into(), "app.w".into(), "r1".into());
            let parsed = parse_source(source.clone(), code.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let prepared = prepare_scalar_project(
                vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), vec![])],
                vec![source], ScalarPreparationInputs { target_layout: layout },
            ).unwrap_or_else(|err| panic!("{:?}", err.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            emit_scalar_build_project_llvm_with_stdlib(&build, ResolvedStdlibPolicies {
                checked_access: Some(&checked_access), integer_modes: Some(&integer_modes),
            }).expect("compile the ordinary allocator handoff");
        }
    }
}
