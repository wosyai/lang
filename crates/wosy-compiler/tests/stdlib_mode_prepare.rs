//! End-to-end check of the stock LLVM bridge from the prepared, selected std policy.
use std::sync::atomic::{AtomicBool, Ordering};
use wosy_compiler::{
    analyze_scalar_build, derive_scalar_declarations_from_cst, emit_scalar_build_cli_artifact_llvm,
    parse_source, prepare_scalar_project, prepare_scalar_project_with_integer_policies,
    ResolvedStdlibPolicies, ScalarPreparationInputs, ScalarTargetLayout, StdlibPolicySource,
};
use wosy_syntax::SourceIdentity;

#[test]
fn build_uses_the_prepared_effective_std_body_on_both_target_layouts() {
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let source = SourceIdentity::new("project".into(), "fixture".into(), "main.w".into(), "fixture".into());
        let parsed = parse_source(source.clone(), r#"%%start
            u16(u16, u16) add = fn(left, right) { left +@ right };
            u16 observed = add(2, 3);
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
