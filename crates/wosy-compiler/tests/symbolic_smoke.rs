//! A small public-interface harness; no whole-compiler unit-test codegen.
use wosy_compiler::{
    derive_scalar_declarations_from_cst, parse_source, prepare_scalar_project, ScalarPreparationInputs,
    ScalarTargetLayout, SemanticLookup,
};
use wosy_compiler::symbolic::{
    AuthoredFileContent, ClosedContracts, CompileParameterInput, CompileParameterSelection, CompileParameterSite,
    CompileParameterValue, EvaluationIds, PreparedExecution, PreparedSourceSite, RegionDemand, RegionInputOutcome,
    RegionInputs, RootCoverage, StaticSourceMetadata,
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
    let Some(ClosedContracts::FirstViolation(output)) = engine.finish_closed_contracts(&roots).unwrap()
        else { panic!("configured value violated the authored requirement"); };
    assert_eq!(output.stderr, "configured value differs");
    let [file] = output.files.as_slice() else { panic!("exactly one authored file"); };
    let AuthoredFileContent::State(state) = &file.content else { panic!("author selected typed state"); };
    assert_eq!(state["value"]["actual"]["value"], 9);
    assert_eq!(state["value"]["source"]["value"]["pkg"]["value"], "fixture");
    assert!(state.get("trace").is_none());
}
