use std::collections::BTreeMap;

use inkwell::context::Context;
use inkwell::values::AnyValue;

use super::emit_scalar_llvm;
use super::emit_scalar_project_llvm;
use super::function_value_result;
use super::project_function_name;
use super::project_global_name;
use super::storage_type;
use super::{LlvmFunction, LlvmFunctionAttributes, LlvmPartition, LlvmValueType};
use crate::scalar::{CfgPointKind, CoreOperationId, ReleaseTarget, ScalarOverloadSelection};
use crate::{
    analyze_scalar_build, derive_scalar_declarations_from_cst, derive_scalar_program,
    derive_scalar_program_with_layout, emit_scalar_build_project_llvm,
    emit_scalar_build_single_module_llvm, parse_source, prepare_scalar_project,
    validate_scalar_project, ScalarBlockItem, ScalarExpression, ScalarItem, ScalarModule, ScalarNamespaceBinding, ScalarOutput,
    ScalarOutputSequence, ScalarPreparationInputs, ScalarProject, ScalarTargetLayout, ScalarType,
};
use wosy_syntax::{ByteSpan, SourceIdentity};

fn prepare_initializer_test(
    text: &str,
    target_layout: ScalarTargetLayout,
) -> crate::PreparedScalarProject {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let parsed = parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    prepare_scalar_project(
        vec![(
            derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),
            Vec::new(),
        )],
        vec![source],
        ScalarPreparationInputs { target_layout },
    )
    .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics))
}

fn render_prepared_projected_case(
    prepared: &crate::PreparedScalarProject, plan: &super::owner_receipt::ProjectedProducerDefinition<'_>,
) -> Result<String, String> {
    render_prepared_partition(prepared, &[plan])
}

fn render_prepared_partition(
    prepared: &crate::PreparedScalarProject, plans: &[&super::owner_receipt::ProjectedProducerDefinition<'_>],
) -> Result<String, String> {
    let build = analyze_scalar_build(prepared);
    let (checked_access, integer_modes) = super::test_stdlib_policies();
    let policies = super::ResolvedStdlibPolicies {
        checked_access: Some(checked_access), integer_modes: Some(integer_modes),
    };
    let partition = super::emit_project_llvm_inner(
        prepared.project(), &|module| prepared.initialization_region(module),
        super::GenericInitializerInput::PreparedRows(prepared, &build),
        &|reservations| build.aggregate(reservations),
        &|module, item, arm, _| build.reference_cfg(module, item, arm),
        Some(&build), super::PartitionMetadata::ResolvedFull(policies), &[], plans, None,
    )?;
    Ok(partition.into_text())
}

/// The release-slot harness opts into linking the verified partition
/// with the same runtime and scripts a stock project uses.
fn run_linked_ownership_fixture(name: &str, target: ScalarTargetLayout, ir: &str) {
    use std::{fs, path::PathBuf, process::Command};
    let Some(root) = std::env::var_os("WOSY_OWNERSHIP_LINKED_SMOKE_DIR") else { return; };
    let (suffix, runtime_kind, build) = if target == ScalarTargetLayout::NATIVE64 {
        ("native", "native", include_str!("../../../wosy-project/src/packages/init_templates/build-native"))
    } else {
        ("wasi", "wasm-wasip1", include_str!("../../../wosy-project/src/packages/init_templates/build-wasm"))
    };
    let root = PathBuf::from(root).join(format!("{name}-{suffix}"));
    let scripts = root.join("scripts");
    fs::create_dir_all(&scripts).unwrap();
    fs::write(root.join("partition.ll"), ir).unwrap();
    fs::write(root.join("runtime.ll"), crate::core_runtime("llvm", runtime_kind).unwrap()).unwrap();
    fs::write(scripts.join("build"), build).unwrap();
    fs::write(scripts.join("start.ll"), include_str!("../../../wosy-project/src/packages/init_templates/start.ll")).unwrap();
    let built = Command::new("sh").current_dir(&root)
        .args(["scripts/build", "partition.ll", ".", "manifest.json", "runtime.ll"]).output().unwrap();
    assert!(built.status.success(), "{name}/{suffix}: {}", String::from_utf8_lossy(&built.stderr));
    let run = if suffix == "native" {
        Command::new("./main").current_dir(&root).output().unwrap()
    } else {
        Command::new("wasmtime").current_dir(&root).args(["run", "main"]).output().unwrap()
    };
    assert!(run.status.success(), "{name}/{suffix}: {}\nstdout: {}\nstderr: {}\n{ir}",
        run.status, String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    println!("linked ownership fixture {name}: {suffix} ran successfully");
}

fn postjoin_host_source(write_current: bool) -> String {
    let mut source = String::from(r#"%%start
u8(bool) inspect = fn(choose) {
    u8 old = 4;
    u8 intermediate = 5;
    u8 current = 6;
    *!u8 parent = &!old;
    if (choose) { parent = &!intermediate; };
    parent = &!current;
    *u8 reader = &(*parent);
    old = 7;
"#);
    if write_current {
        source.push_str("    current = 8;\n");
    } else {
        source.push_str("    if (old != 7) { core.system_panic(); };\n");
    }
    source.push_str(r#"    *reader
};
if (inspect(true) != 6) { core.system_panic(); };
if (inspect(false) != 6) { core.system_panic(); };
%%end
"#);
    source
}

#[test]
fn prepared_host_emits_write_to_replaced_parent_after_join() {
    let target = ScalarTargetLayout::NATIVE64;
    let prepared = prepare_initializer_test(&postjoin_host_source(false), target);
    let admitted = crate::scalar::PreparedOwnerBuild::derive(&prepared)
        .unwrap_or_else(|failure| panic!("prepared host admission: {failure:?}"));
    let (checked_access, integer_modes) = super::test_stdlib_policies();
    let partition = super::emit_admitted_owner_build(admitted, super::ResolvedStdlibPolicies {
        checked_access: Some(checked_access), integer_modes: Some(integer_modes),
    }, None).unwrap_or_else(|failure| panic!("prepared host emission: {failure}"));
    run_linked_ownership_fixture("postjoin-replaced-parent", target, &partition.into_text());
}

#[test]
fn prepared_host_rejects_write_to_current_parent_after_join() {
    let source = postjoin_host_source(true);
    let prepared = prepare_initializer_test(&source, ScalarTargetLayout::NATIVE64);
    let diagnostics = match crate::scalar::PreparedOwnerBuild::derive(&prepared) {
        Err(crate::scalar::PreparedOwnerBuildFailure::OwnershipDiagnostics(rows)) => rows,
        Err(other) => panic!("expected an ownership finding, not a bridge failure: {other:?}"),
        Ok(_) => panic!("accepted the write to the borrowed current slot"),
    };
    eprintln!("prepared host ownership diagnostics: {diagnostics:?}");
    let file = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let primary_in = |row: &crate::Diagnostic, statement: &str| {
        let start = source.find(statement).unwrap();
        assert_eq!(source.matches(statement).count(), 1);
        row.labels.iter().any(|label| {
            let range = &label.span.range;
            label.kind == crate::DiagnosticLabelKind::Primary && label.span.source == file &&
                range.start < range.end && start <= range.start as usize && range.end as usize <= start + statement.len()
        })
    };
    assert!(diagnostics.iter().any(|row| row.code == "B0003" && row.message == "access conflicts with a live loan"
        && primary_in(row, "current = 8;")), "{diagnostics:?}");
    assert!(!diagnostics.iter().any(|row| primary_in(row, "old = 7;")), "{diagnostics:?}");
}

#[test]
fn prepared_multi_module_postjoin_matches_the_shared_native_corpus() {
    prepared_multi_module_postjoin_corpus(ScalarTargetLayout::NATIVE64);
}

#[test]
#[ignore = "requires stock WASI linker, Wasmtime, and WOSY_OWNERSHIP_LINKED_SMOKE_DIR"]
fn linked_wasi_multi_module_postjoin_matches_the_shared_corpus() {
    std::env::var_os("WOSY_OWNERSHIP_LINKED_SMOKE_DIR").expect("linked execution is mandatory here");
    prepared_multi_module_postjoin_corpus(ScalarTargetLayout::WASM32);
}

fn prepared_multi_module_postjoin_corpus(target: ScalarTargetLayout) {
    let main_text = include_str!("../../../../tests/ownership-postjoin-corpus/main.w");
    let root = SourceIdentity::new("project".into(), "app".into(), "src/main.w".into(), "r1".into());
    let file = SourceIdentity::new("project".into(), "app".into(), "src/helper.w".into(), "r1".into());
    for (text, rejects) in [
        (include_str!("../../../../tests/ownership-postjoin-corpus/replaced.w"), false),
        (include_str!("../../../../tests/ownership-postjoin-corpus/current.w"), true),
    ] {
        let main = parse_source(root.clone(), main_text.into(), &[]);
        let helper = parse_source(file.clone(), text.into(), &[]);
        assert!(main.diagnostics.is_empty(), "{:?}", main.diagnostics);
        assert!(helper.diagnostics.is_empty(), "{:?}", helper.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(main.result.canonical_cst());
        let bindings: Vec<_> = declarations.namespaces().map(|namespace| {
            assert_eq!(namespace.package, "app");
            assert_eq!(namespace.path, "\"helper.w\"");
            ScalarNamespaceBinding {
                binding: namespace.binding.clone(), target: file.clone(), span: namespace.binding_span,
            }
        }).collect();
        assert_eq!(bindings.len(), 1);
        let prepared = prepare_scalar_project(vec![
            (declarations, bindings),
            (derive_scalar_declarations_from_cst(helper.result.canonical_cst()), vec![]),
        // SourceGraph records the selected entry before following its namespace edges.
        ], vec![root.clone(), file.clone()], ScalarPreparationInputs { target_layout: target })
            .unwrap_or_else(|failure| panic!("multi-module Prepare: {:?}", failure.diagnostics));
        let result = crate::scalar::PreparedOwnerBuild::derive(&prepared);
        if rejects {
            let diagnostics = match result {
                Err(crate::scalar::PreparedOwnerBuildFailure::OwnershipDiagnostics(rows)) => rows,
                Err(other) => panic!("expected a current-slot conflict, not {other:?}"),
                Ok(_) => panic!("accepted current = 8 with a live reader"),
            };
            eprintln!("multi-module ownership diagnostics: {diagnostics:?}");
            let primary = |row: &crate::Diagnostic, statement: &str| {
                let start = text.find(statement).unwrap();
                assert_eq!(text.matches(statement).count(), 1);
                row.labels.iter().any(|label| {
                    let range = &label.span.range;
                    label.kind == crate::DiagnosticLabelKind::Primary && label.span.source == file &&
                        range.start < range.end && start <= range.start as usize &&
                        range.end as usize <= start + statement.len()
                })
            };
            assert!(diagnostics.iter().any(|row| row.code == "B0003" &&
                row.message == "access conflicts with a live loan" && primary(row, "current = 8;")));
            assert!(!diagnostics.iter().any(|row| primary(row, "old = 7;")));
        } else {
            let admitted = result.unwrap_or_else(|failure| panic!("multi-module admission: {failure:?}"));
            let (access, integers) = super::test_stdlib_policies();
            let ir = super::emit_admitted_owner_build(admitted, super::ResolvedStdlibPolicies {
                checked_access: Some(access), integer_modes: Some(integers),
            }, None).expect("emit admitted multi-module partition");
            let ir = ir.into_text();
            assert_postjoin_entry_checks(&ir, &root, &file);
            run_linked_ownership_fixture("multi-module-postjoin", target, &ir);
        }
    }
}

fn assert_postjoin_entry_checks(ir: &str, root: &SourceIdentity, helper: &SourceIdentity) {
    use inkwell::values::{CallSiteValue, InstructionOpcode, InstructionValue};
    use inkwell::IntPredicate;

    let context = Context::create();
    let buffer = inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "postjoin");
    let module = context.create_module_from_ir(buffer).expect("parse emitted partition");
    module.verify().expect("valid partition");
    assert_eq!(module.get_source_file_name().to_bytes(), root.path.as_bytes());
    let inspect = module.get_function(&project_function_name(helper, "inspect")).expect("helper implementation");
    let panic = module.get_function(super::CORE_SYSTEM_PANIC_SYMBOL).expect("panic implementation or declaration");
    // LLVM conditional br stores operands as (condition, false edge, true edge).
    let checked_continuation = |cmp: InstructionValue<'_>| {
        assert_eq!(cmp.get_icmp_predicate(), Some(IntPredicate::NE));
        let br = cmp.get_parent().unwrap().get_terminator().unwrap();
        assert_eq!(br.get_opcode(), InstructionOpcode::Br);
        assert_eq!(br.get_num_operands(), 3);
        assert_eq!(br.get_operand(0).unwrap().value().unwrap().into_int_value().as_instruction(), Some(cmp));
        let mismatch = br.get_operand(2).unwrap().block().unwrap();
        assert!(mismatch.get_instructions().any(|i| i.get_opcode() == InstructionOpcode::Call &&
            CallSiteValue::try_from(i).unwrap().get_called_fn_value() == Some(panic)));
    };
    assert!(inspect.get_basic_blocks().iter().flat_map(|block| block.get_instructions()).any(|cmp| {
        if cmp.get_opcode() != InstructionOpcode::ICmp ||
            cmp.get_operand(1).unwrap().value().unwrap().into_int_value().get_zero_extended_constant() != Some(7) {
            return false;
        }
        checked_continuation(cmp);
        true
    }), "helper no longer guards old == 7");
    let mut block = module.get_function("main").unwrap().get_first_basic_block().unwrap();
    for choose in [1, 0] {
        let call = block.get_instructions().find(|i| i.get_opcode() == InstructionOpcode::Call &&
            CallSiteValue::try_from(*i).unwrap().get_called_fn_value() == Some(inspect)).expect("reachable call to helper.inspect");
        assert_eq!(call.get_operand(0).unwrap().value().unwrap().into_int_value().get_zero_extended_constant(), Some(choose));
        let br = block.get_terminator().unwrap();
        let cmp = br.get_operand(0).unwrap().value().unwrap().into_int_value().as_instruction().unwrap();
        assert_eq!(cmp.get_operand(0).unwrap().value().unwrap().into_int_value().as_instruction(), Some(call));
        assert_eq!(cmp.get_operand(1).unwrap().value().unwrap().into_int_value().get_zero_extended_constant(), Some(6));
        checked_continuation(cmp);
        block = br.get_operand(1).unwrap().block().unwrap();
    }
    assert_eq!(block.get_terminator().unwrap().get_opcode(), InstructionOpcode::Return);
}

fn nominal_packet_module(value: u8, startup: &str) -> String {
    format!(r#"%%start
struct Packet {{ u8 pad; u8 value; }}
*u8() make = fn {{
    Packet packet = {{ .pad = 2; .value = {value}; }};
    &packet.value
}};
u8() inspect = fn {{
    *u8 value = make();
    if (value != null) {{ *value }} else {{ 0 }}
}};
{startup}%%end
"#)
}

#[test]
fn prepared_projected_inventory_drives_the_real_emitter_without_fixture_abi_rows() {
    let source = &nominal_packet_module(7, "if (inspect() != 7) { core.system_panic(); };\n");
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert!(transport.structural_diagnostics().is_empty(), "{target:?}: {:?}",
            transport.structural_diagnostics());
        assert!(transport.read_sets().any(|reads| reads.reads().next().is_some()), "{target:?}");
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        let policies = super::test_stdlib_policies();
        let policies = super::ResolvedStdlibPolicies { checked_access: Some(policies.0), integer_modes: Some(policies.1) };
        let other = prepare_initializer_test(source, target);
        assert!(matches!(crate::scalar::PreparedOwnerBuild::admit(&other, &transport),
            Err(crate::scalar::PreparedOwnerBuildFailure::Unavailable(_))),
            "even equal text does not authorize a receipt or produce a source diagnostic in another live snapshot");
        let admitted = crate::scalar::PreparedOwnerBuild::admit(&prepared, &transport)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let ir = super::emit_admitted_owner_build(admitted, policies, None)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}")).into_text();
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        assert!(!ir.contains("store i1 false, ptr %returned_owned_slot"),
            "a mandatory, exclusively lexical receipt must not be initialized as absent: {target:?}: {ir}");
        run_linked_ownership_fixture("inventory-driven-transport", target, &ir);
    }
}

#[test]
fn prepared_nominal_homonyms_call_and_retire_their_own_row() {
    prepared_nominal_homonyms(ScalarTargetLayout::NATIVE64);
}

#[test]
#[ignore = "requires stock WASI linker, Wasmtime, and WOSY_OWNERSHIP_LINKED_SMOKE_DIR"]
fn linked_wasi_nominal_homonyms_call_and_retire_their_own_row() {
    std::env::var_os("WOSY_OWNERSHIP_LINKED_SMOKE_DIR").expect("linked execution is mandatory here");
    prepared_nominal_homonyms(ScalarTargetLayout::WASM32);
}

fn prepared_nominal_homonyms(target: ScalarTargetLayout) {
    use crate::scalar::{PreparedProducerPosition, PreparedTransportCaller, PreparedTransportUse};
    use inkwell::values::{BasicValue, CallSiteValue, FunctionValue, InstructionOpcode as Op, InstructionValue};

    let id = |path: &str| SourceIdentity::new("project".into(), "app".into(), path.into(), "r1".into());
    let (root, left, right) = (id("src/main.w"), id("src/left.w"), id("src/right.w"));
    let decls = |file: &SourceIdentity, text: String| {
        let parsed = parse_source(file.clone(), text, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    let main = decls(&root, r#"%%start
left = namespace app "left.w";
right = namespace app "right.w";
if (left.inspect() != 7) { core.system_panic(); };
if (right.inspect() != 9) { core.system_panic(); };
%%end
"#.into());
    let bindings = main.namespaces().map(|ns| ScalarNamespaceBinding {
        binding: ns.binding.clone(), span: ns.binding_span,
        target: match (ns.package.as_str(), ns.path.as_str()) {
            ("app", "\"left.w\"") => left.clone(), ("app", "\"right.w\"") => right.clone(),
            other => panic!("unexpected namespace {other:?}"),
        },
    }).collect();
    let prepared = prepare_scalar_project(vec![(main, bindings),
        (decls(&left, nominal_packet_module(7, "")), vec![]),
        (decls(&right, nominal_packet_module(9, "")), vec![])],
        vec![root.clone(), left.clone(), right.clone()], ScalarPreparationInputs { target_layout: target })
        .unwrap_or_else(|e| panic!("Prepare: {:?}", e.diagnostics));
    let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared).unwrap();
    let admitted = crate::scalar::PreparedOwnerBuild::admit(&prepared, &transport).unwrap();
    let (access, ints) = super::test_stdlib_policies();
    let ir = super::emit_admitted_owner_build(admitted, super::ResolvedStdlibPolicies {
        checked_access: Some(access), integer_modes: Some(ints) }, None).unwrap().into_text();
    let context = Context::create();
    let buffer = inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "nominal");
    let module = context.create_module_from_ir(buffer).unwrap();
    module.verify().unwrap();
    assert_eq!(module.get_source_file_name().to_bytes(), root.path.as_bytes());
    fn calls(f: FunctionValue<'_>) -> Vec<InstructionValue<'_>> {
        f.get_basic_blocks().into_iter().flat_map(|b| b.get_instructions())
            .filter(|i| i.get_opcode() == Op::Call).collect()
    }
    fn operand(i: InstructionValue<'_>, n: u32) -> inkwell::values::BasicValueEnum<'_> {
        i.get_operand(n).unwrap().value().unwrap()
    }
    let rows = transport.rows().unwrap();
    assert_eq!(rows.len(), 2);
    for expected in [&left, &right] {
        let row = rows.iter().find(|row| matches!(row.scope, crate::SemanticExecutionAddress::Callable(t)
            if t.function.module == crate::SemanticModuleId::from(expected) && t.function.name == "make")).unwrap();
        let PreparedProducerPosition::Callable(m, i) = row.definition else { panic!("nominal producer") };
        let owner = &prepared.project().modules[m];
        assert_eq!(&owner.source, expected);
        let ScalarItem::Function(producer) = &owner.items[i] else { panic!("producer definition") };
        assert_eq!(producer.name, "make");
        let [(PreparedTransportCaller::Ordinary(c, j), PreparedTransportUse::Retain(_))] = row.calls.as_slice()
            else { panic!("one ordinary retained call per producer") };
        let caller = &prepared.project().modules[*c];
        assert_eq!(&caller.source, expected);
        let ScalarItem::Function(reader) = &caller.items[*j] else { panic!("caller definition") };
        assert_eq!(reader.name, "inspect");
        let inspect = module.get_function(&project_function_name(&caller.source, &reader.name)).unwrap();
        let make = module.get_function(&project_function_name(&owner.source, &producer.name)).unwrap();
        assert!(!make.get_basic_blocks().is_empty());
        let callee = |i| CallSiteValue::try_from(i).unwrap().get_called_fn_value();
        assert_eq!(calls(module.get_function("main").unwrap()).into_iter().filter(|i| callee(*i) == Some(inspect)).count(), 1);
        let invoked = calls(inspect);
        let [made] = invoked.iter().copied().filter(|i| callee(*i) == Some(make)).collect::<Vec<_>>()[..]
            else { panic!("expected call to this row's exact definition") };
        let packed = made.get_operand(0).unwrap().value().unwrap();
        assert_eq!(packed.as_instruction_value().unwrap().get_opcode(), Op::Alloca);
        let [drop] = invoked.iter().copied().filter(|i| callee(*i).is_none()).collect::<Vec<_>>()[..]
            else { panic!("expected one indirect retirement in this caller") };
        // The retirement routine must be loaded from the receipt passed to this call.
        let extract = operand(drop, drop.get_num_operands() - 1).as_instruction_value().unwrap();
        assert_eq!(extract.get_opcode(), Op::ExtractValue);
        assert_eq!(extract.get_indices(), [1]);
        let load = operand(extract, 0).as_instruction_value().unwrap();
        assert_eq!(load.get_opcode(), Op::Load);
        let view = operand(load, 0).as_instruction_value().unwrap();
        assert_eq!(view.get_opcode(), Op::GetElementPtr);
        assert_eq!(operand(view, 0), packed);
        assert_eq!(operand(view, 2).into_int_value().get_zero_extended_constant(), Some(1));
    }
    run_linked_ownership_fixture("nominal-homonym-receipts", target, &ir);
}

#[test]
fn prepared_projected_named_result_routes_to_each_exact_lexical_caller() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u8() inspect = fn {
    u8() first = fn {
        *u8 value = make();
        if (value != null) { *value } else { 0 }
    };
    u8() second = fn {
        u8() child = fn {
            *u8 value = make();
            if (value != null && *value == 7) { 1 } else { 0 }
        };
        child()
    };
    if (first() == 7 && second() == 1) { 1 } else { 0 }
};
if (inspect() != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].calls.len(), 2, "{target:?}");
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 2, "{target:?}: {ir}");
        run_linked_ownership_fixture("separate-lexical-transport", target, &ir);
    }
}

#[test]
fn prepared_projected_startup_cell_retires_at_the_authored_inner_scope() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u8 value = if (true) {
    *u8 item = make();
    if (item != null) { *item } else { 0 }
} else { 0 };
if (value != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].calls.len(), 1, "{target:?}");
        assert!(matches!(rows[0].calls[0], (crate::scalar::PreparedTransportCaller::Startup(_),
            crate::scalar::PreparedTransportUse::Retain(_))), "{target:?}");
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("local-startup-transport", target, &ir);
    }
}

#[test]
fn prepared_projected_startup_lexical_caller_retires_after_use() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u8 value = if (true) {
    u8() inspect = fn {
        *u8 item = make();
        if (item != null) { *item } else { 0 }
    };
    inspect()
} else { 0 };
if (value != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].calls.len(), 1, "{target:?}");
        assert!(matches!(rows[0].calls[0], (crate::scalar::PreparedTransportCaller::StartupLexical(_),
            crate::scalar::PreparedTransportUse::Retain(_))), "{target:?}");
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("startup-lexical-transport", target, &ir);
    }
}

#[test]
fn prepared_projected_startup_lexical_producer_retires_after_use() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
u8 value = if (true) {
    *u8() make = fn {
        Packet packet = { .pad = 2; .value = 7; };
        &packet.value
    };
    *u8 item = make();
    if (item != null) { *item } else { 0 }
} else { 0 };
if (value != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].calls.len(), 1, "{target:?}");
        assert!(matches!(rows[0].definition, crate::scalar::PreparedProducerPosition::StartupLexical(_)), "{target:?}");
        assert!(matches!(rows[0].calls[0], (crate::scalar::PreparedTransportCaller::Startup(_),
            crate::scalar::PreparedTransportUse::Retain(_))), "{target:?}");
        // Do not seed LLVM with constructed fixture rows. The startup path
        // must pass the same project admission as any authored function.
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &transport,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("startup-lexical-producer", target, &ir);
    }
}

#[test]
fn prepared_projected_startup_lexical_field_publishes_actual_backing() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8[] body; u8[] sibling; }
u8 retired = 0;
u8 value = if (true) {
    *u8() make = fn {
        Heap heap = {
            .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
            .free = fn(address) {
                retired = core.add_wrapping<u8>(retired, 1);
                unsafe { core.free(address, core.global_region()); };
            };
        };
        Packet packet = { $heap .body = [7, 9]; .sibling = [1, 2]; };
        &packet.body[0]
    };
    *u8 item = make();
    if (item != null) { *item } else { 0 }
} else { 0 };
if (value != 7 || retired != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let [row] = rows.as_slice() else { panic!("{target:?}: expected one allocated lexical producer"); };
        assert!(matches!(row.definition, crate::scalar::PreparedProducerPosition::StartupLexical(_)));
        assert_eq!(row.layout.projected_fields.len(), 1);
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &transport,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        assert!(ir.contains("exported_field_descriptor"), "{target:?}: {ir}");
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("startup-allocated-lexical-field", target, &ir);
    }
}

#[test]
fn prepared_projected_startup_replacement_retires_at_the_authored_inner_scope() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u8 value = if (true) {
    *u8 item = null;
    item = make();
    if (item != null) { *item } else { 0 }
} else { 0 };
if (value != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].calls.len(), 1, "{target:?}");
        assert!(matches!(rows[0].calls[0], (crate::scalar::PreparedTransportCaller::Startup(_),
            crate::scalar::PreparedTransportUse::Retain(_))), "{target:?}");
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("replacement-startup", target, &ir);
    }
}

#[test]
fn prepared_projected_generic_parent_selects_its_exact_lexical_caller_instance() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
generic Z;
u8(Z) inspect = fn(tag) {
    tag;
    u8() child = fn {
        *u8 item = make();
        if (item != null) { *item } else { 0 }
    };
    child()
};
if (inspect<u8>(0) != 7 || inspect<i8>(0) != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        let callers = rows[0].calls.iter().map(|(caller, case)| {
            let (crate::scalar::PreparedTransportCaller::Lexical(_, _, None),
                crate::scalar::PreparedTransportUse::Retain(case)) = (caller, case)
                else { panic!("expected typed lexical caller") };
            case.caller_instance().expect("specialization identity")
        }).collect::<std::collections::BTreeSet<_>>();
        assert_eq!(callers.len(), 2, "{target:?}");
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 2, "{target:?}: {ir}");
        run_linked_ownership_fixture("specialized-lexical-transport", target, &ir);
    }
}

#[test]
fn prepared_projected_generic_descriptor_is_reserved_per_exact_parent_instance() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
generic Z;
u8(Z) inspect = fn(tag) {
    tag;
    *u8() make = fn {
        Packet packet = { .pad = 2; .value = 7; };
        &packet.value
    };
    *u8 item = make();
    if (item != null) { *item } else { 0 }
};
if (inspect<u8>(0) != 7 || inspect<i8>(0) != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 2, "{target:?}");
        assert_eq!(rows.iter().filter_map(|row| row.instance).collect::<std::collections::BTreeSet<_>>().len(), 2);
        assert!(rows.iter().all(|row| matches!(row.scope, crate::SemanticExecutionAddress::Closure { .. })
            && row.calls.len() == 1 && matches!(row.calls[0].0, crate::scalar::PreparedTransportCaller::Specialized(..))));
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row))
            .collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 2, "{target:?}: {ir}");
        run_linked_ownership_fixture("specialized-lexical-provider", target, &ir);
    }
}

#[test]
fn prepared_projected_generic_lexical_field_keeps_allocations_per_instance() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8[] body; u8[] sibling; }
u8 retired = 0;
generic Z;
u8(Z) inspect = fn(tag) {
    tag;
    *u8() make = fn {
        Heap heap = {
            .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
            .free = fn(address) {
                retired = core.add_wrapping<u8>(retired, 1);
                unsafe { core.free(address, core.global_region()); };
            };
        };
        Packet packet = { $heap .body = [7, 9]; .sibling = [1, 2]; };
        &packet.body[0]
    };
    *u8 item = make();
    if (item != null) { *item } else { 0 }
};
if (inspect<u8>(0) != 7 || retired != 1) { core.system_panic(); };
if (inspect<i8>(0) != 7 || retired != 2) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let admitted = crate::scalar::PreparedOwnerBuild::derive(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let (_, _, rows) = admitted.inputs().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 2, "{target:?}");
        assert_eq!(rows.iter().filter_map(|row| row.instance).collect::<std::collections::BTreeSet<_>>().len(), 2);
        for row in &rows {
            assert!(matches!(row.scope, crate::SemanticExecutionAddress::Closure { .. }));
            assert_eq!(row.layout.projected_fields.len(), 1);
            assert!(matches!(row.calls.as_slice(), [(crate::scalar::PreparedTransportCaller::Specialized(..),
                crate::scalar::PreparedTransportUse::Retain(_))]));
        }
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        drop(rows);
        assert!(admitted.ownership_read_sets().any(|set|
            set.reads().any(|(query, _)| matches!(query, crate::SemanticQuery::BuildInventory))),
            "{target:?}: the same admitted Build retains the actual Prepare inventory receipt");
        let ir = super::emit_admitted_owner_build(admitted,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 2, "{target:?}: {ir}");
        run_linked_ownership_fixture("specialized-lexical-allocated-field", target, &ir);
    }
}

#[test]
fn prepared_projected_lexical_descriptor_stays_in_the_authored_overload_arm() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
inspect = overload {
    u8(u8) => fn(tag) {
        *u8() make = fn {
            Packet packet = { .pad = 2; .value = 7; };
            &packet.value
        };
        *u8 item = make();
        if (item != null) { *item } else { tag }
    };
    u8(i8) => fn(other) { 2 };
};
u8() main_unsigned = fn { u8 key = 1; inspect(key) };
u8() main_signed = fn { i8 key = 1; inspect(key) };
if (main_unsigned() != 7 || main_signed() != 2) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let [row] = rows.as_slice() else { panic!("{target:?}: one exact lexical producer"); };
        assert!(matches!(row.scope, crate::SemanticExecutionAddress::Closure { .. }));
        assert!(matches!(row.calls.as_slice(), [(crate::scalar::PreparedTransportCaller::Overload(_, _, 0), _)]));
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row))
            .collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("overload-lexical-provider", target, &ir);
    }
}

#[test]
fn prepared_projected_proven_live_named_owner_retires_without_repeating_its_guard() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8 value; }
u8 retired = 0;
u8() inspect = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) {
            retired = core.add_wrapping<u8>(retired, 1);
            unsafe { core.free(address, core.global_region()); };
        };
    };
    $heap Packet packet = { .value = 7; };
    packet.value
};
if (inspect() != 7 || retired != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let retirements = transport.named_scope_retirements().filter(|(scope, _, _)|
            matches!(scope, crate::SemanticExecutionAddress::Callable(template) if template.function.name == "inspect"))
            .map(|(_, _, row)| row).collect::<Vec<_>>();
        let [row] = retirements.as_slice() else { panic!("{target:?}: {retirements:?}"); };
        assert_eq!(row.guard, crate::scalar::NamedRetirementGuard::ProvenLive);
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &transport,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        assert!(!ir.contains("object_still_owned"), "{target:?}: {ir}");
        run_linked_ownership_fixture("proven-named-scope-retirement", target, &ir);
    }
}

#[test]
fn prepared_projected_named_scope_does_not_resample_a_replaced_allocator() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8 value; }
u8 retired = 0;
u8() inspect = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) {
            retired = core.add_wrapping<u8>(retired, 1);
            unsafe { core.free(address, core.global_region()); };
        };
    };
    $heap Packet packet = { .value = 7; };
    Heap later = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) {
            retired = core.add_wrapping<u8>(retired, 2);
            unsafe { core.free(address, core.global_region()); };
        };
    };
    heap = later;
    packet.value
};
if (inspect() != 7 || retired != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let row = transport.named_scope_retirements().find(|(scope, _, _)|
            matches!(scope, crate::SemanticExecutionAddress::Callable(template) if template.function.name == "inspect"))
            .map(|(_, _, row)| row).expect("proven named retirement for the original allocator");
        assert_eq!(row.guard, crate::scalar::NamedRetirementGuard::ProvenLive);
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &transport,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        assert!(!ir.contains("object_still_owned"), "{target:?}: {ir}");
        run_linked_ownership_fixture("named-retirement-keeps-original-allocator", target, &ir);
    }
}

#[test]
fn prepared_projected_named_owners_share_an_endpoint_not_an_allocation() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8 value; }
u8 retired = 0;
u8 before_exit = 99;
u8() inspect = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) {
            retired = core.add_wrapping<u8>(retired, 1);
            unsafe { core.free(address, core.global_region()); };
        };
    };
    $heap Packet first = { .value = 3; };
    $heap Packet second = { .value = 4; };
    u8 seen = core.add_wrapping<u8>(first.value, second.value);
    before_exit = retired;
    seen
};
u8 result = inspect();
if (result != 7 || before_exit != 0 || retired != 2) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let authored = transport.named_scope_retirements().filter(|(scope, _, _)|
            matches!(scope, crate::SemanticExecutionAddress::Callable(template) if template.function.name == "inspect"))
            .map(|(_, _, row)| row).collect::<Vec<_>>();
        let [first, second] = authored.as_slice() else {
            panic!("{target:?}: expected two separate owner retirements, got {authored:?}");
        };
        assert_ne!(first.installed, second.installed);
        assert_eq!(first.endpoint, second.endpoint);
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &transport,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        // Callback counts at the owner endpoint, not an invented ordering
        // promise for two independent scopes which end on the same edge.
        run_linked_ownership_fixture("named-separate-owners-one-endpoint", target, &ir);
    }
}

#[test]
fn prepared_projected_named_fallible_scope_reuses_the_actual_materialization_receipt() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8 value; }
u8 retired = 0;
unit(bool) inspect = fn(enabled) {
    Heap heap = {
        .alloc = fn(size, align) {
            if (enabled) { unsafe { core.alloc(size, align, core.global_region()) } } else { null }
        };
        .free = fn(address) {
            retired = core.add_wrapping<u8>(retired, 1);
            unsafe { core.free(address, core.global_region()); };
        };
    };
    $heap Packet packet =? { .value = 7; };
    &packet;
};
inspect(true);
if (retired != 1) { core.system_panic(); };
inspect(false);
if (retired != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let row = transport.named_scope_retirements().find(|(scope, _, _)|
            matches!(scope, crate::SemanticExecutionAddress::Callable(template) if template.function.name == "inspect"))
            .map(|(_, _, row)| row).expect("named fallible retirement");
        assert!(matches!(row.guard, crate::scalar::NamedRetirementGuard::ExistingMaterialized { birth }
            if matches!(birth.guard, crate::SemanticFlowGuard::Materialized { success: true })));
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &transport,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        assert!(ir.contains("object_still_owned"), "{target:?}: {ir}");
        run_linked_ownership_fixture("fallible-named-scope-retirement", target, &ir);
    }
}

#[test]
fn prepared_projected_named_fallible_scope_keeps_success_without_a_capture_requirement() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8 value; }
u8 retired = 0;
bool enabled = true;
unit() inspect = fn {
    Heap heap = {
        .alloc = fn(size, align) {
            if (enabled) { unsafe { core.alloc(size, align, core.global_region()) } } else { null }
        };
        .free = fn(address) {
            retired = core.add_wrapping<u8>(retired, 1);
            unsafe { core.free(address, core.global_region()); };
        };
    };
    $heap Packet packet =? { .value = 7; };
    &packet;
};
inspect();
if (retired != 1) { core.system_panic(); };
enabled = false;
inspect();
if (retired != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let row = transport.named_scope_retirements().find(|(scope, _, _)|
            matches!(scope, crate::SemanticExecutionAddress::Callable(template) if template.function.name == "inspect"))
            .map(|(_, _, row)| row).expect("named fallible retirement");
        assert!(matches!(row.guard, crate::scalar::NamedRetirementGuard::ExistingMaterialized { birth }
            if matches!(birth.guard, crate::SemanticFlowGuard::Materialized { success: true })));
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &transport,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        assert!(ir.contains("object_still_owned"), "{target:?}: {ir}");
        run_linked_ownership_fixture("fallible-named-scope-global-switch", target, &ir);
    }
}

#[test]
fn prepared_projected_lexical_descriptor_carries_the_original_allocated_field() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8[] body; u8[] sibling; }
u8() inspect = fn {
    *u8() make = fn {
        Heap heap = {
            .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
            .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
        };
        Packet packet = { $heap .body = [7, 9]; .sibling = [1, 2]; };
        &packet.body[0]
    };
    *u8 item = make();
    if (item != null) { *item } else { 0 }
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let [row] = rows.as_slice() else { panic!("{target:?}: one exact allocated lexical producer"); };
        assert!(matches!(row.scope, crate::SemanticExecutionAddress::Closure { .. }));
        assert_eq!(row.layout.projected_fields.len(), 1, "{target:?}");
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ordinary = analyze_scalar_build(&prepared);
        assert!(ordinary.diagnostics().iter().any(|row|
            row.code == "B0003" && row.message == "missing checked-reference origin"),
            "ordinary validation cannot assume the nonstandard transport: {target:?}");
        let ir = super::emit_prepared_owner_transport(&prepared, &transport,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        assert!(ir.contains("exported_field_descriptor"), "{target:?}: {ir}");
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("allocated-field-lexical-provider", target, &ir);
    }
}

#[test]
fn prepared_projected_structural_gate_accepts_disjoint_fixed_array_writes() {
    let source = r#"%%start
u8() inspect = fn {
    u8[3] cells = [1, 2, 3];
    *!u8 writer = &!cells[1];
    cells[0], cells[2] = 8, 6;
    *writer = 10;
    cells[0] + cells[1] + cells[2]
};
u8() through_grant = fn {
    u8[2] cells = [1, 2];
    *!u8 writer = &!cells[1];
    cells[0], *writer = 8, 10;
    cells[0] + cells[1]
};
if (inspect() != 24 || through_grant() != 18) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert!(transport.structural_diagnostics().is_empty(), "{target:?}: {:?}",
            transport.structural_diagnostics());
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &transport,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|failure| panic!("{target:?}: {failure}")).into_text();
        run_linked_ownership_fixture("structural-disjoint-fixed-array", target, &ir);
    }
}

#[test]
fn prepared_projected_authored_null_has_no_producer_or_backing_slot() {
    let source = r#"%%start
*u8(bool) missing = fn(flag) {
    if (flag) { null } else { null }
};
u8() inspect = fn {
    *u8 value = missing(true);
    if (value == null) { 7 } else { 0 }
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert!(transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}")).is_empty());
        let ir = render_prepared_partition(&prepared, &[])
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert!(!ir.contains("returned_backing_drop"), "{target:?}: {ir}");
        run_linked_ownership_fixture("no-backing-authored-null", target, &ir);
    }
}

#[test]
fn prepared_projected_empty_alias_adapter_still_cannot_enter_ordinary_emitters() {
    let prepared = prepare_initializer_test("%%start\nu8 value = 7;\n%%end", ScalarTargetLayout::NATIVE64);
    let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared).unwrap();
    let (rows, origins) = transport.artifact_rows().unwrap();
    assert!(rows.is_empty());
    let layout = crate::scalar::analyze_scalar_build_for_owner_transport(&prepared, &origins).unwrap();
    assert!(layout.diagnostics().is_empty(), "{:?}", layout.diagnostics());
    let single = super::emit_scalar_build_single_module_llvm(&layout).err().expect("projected layout only");
    let project = super::emit_scalar_build_project_llvm(&layout).err().expect("projected layout only");
    assert!(single.contains("requires its prepared ownership transport emitter"));
    assert!(project.contains("requires its prepared ownership transport emitter"));
}

#[test]
fn prepared_projected_module_scalar_borrow_has_no_result_backing() {
    let source = r#"%%start
u8 module_value = 7;
*u8() existing = fn { &module_value };
u8() inspect = fn {
    *u8 value = existing();
    if (value == null) { 0 } else { *value }
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert!(transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}")).is_empty());
        let ir = render_prepared_partition(&prepared, &[])
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert!(!ir.contains("returned_backing_drop"), "{target:?}: {ir}");
        run_linked_ownership_fixture("ordinary-module-borrow", target, &ir);
    }
}

#[test]
fn prepared_projected_replacement_into_empty_checked_slot_keeps_the_original_backing() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u8() inspect = fn {
    *u8 item = null;
    item = make();
    if (item != null) { *item } else { 0 }
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].calls.len(), 1, "{target:?}");
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        assert!(!ir.contains("forwarded_original_backing"), "{target:?}: {ir}");
        run_linked_ownership_fixture("replacement-empty-original", target, &ir);
    }
}

#[test]
fn prepared_projected_fixed_write_calls_the_selected_std_policy_before_addressing() {
    let source = r#"%%start
struct copy Entry { u8 value; }
Entry[2] entries = [{ .value = 1; }, { .value = 2; }];
u8 selectors = 0;
bool[2] ready = [false, false];
u64(u64) select_index = fn(index) {
    selectors = core.add_wrapping<u8>(selectors, 1);
    index
};
u8(u8) replacement = fn(value) { value };
unit(u64, u8) update = fn(index, value) {
    entries[select_index(index)] = { .value = replacement(value); };
};
unit(u64) set_ready = fn(index) { ready[select_index(index)] = true; };
update(1, 7);
set_ready(1);
u8[2] bytes = [3, 7];
*u8 selected = &bytes[1];
u8()[2] handlers = [fn() { 3 }, fn() { 7 }];
if (selectors != 2 || entries[1].value != 7 || !ready[1]) { core.system_panic(); };
if (selected == null || *selected != 7 || handlers[1]() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let (standard_access, integer_modes) = super::test_stdlib_policies();
        let checked_access = crate::StdlibPolicySource {
            identity: standard_access.identity.clone(),
            comment_categories: standard_access.comment_categories.clone(),
            used: std::sync::atomic::AtomicBool::new(false),
            text: standard_access.text.replace("if (index >= count)",
                "if (index == 0 || index >= count)"),
        };
        assert_ne!(checked_access.text, standard_access.text);
        let admitted = crate::scalar::PreparedOwnerBuild::derive(&prepared)
            .unwrap_or_else(|why| panic!("{target:?}: {why}"));
        let ir = super::emit_admitted_owner_build(admitted,
            super::ResolvedStdlibPolicies { checked_access: Some(&checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|why| panic!("{target:?}: {why}")).to_text();
        assert!(checked_access.used.load(std::sync::atomic::Ordering::Relaxed));
        let body = ir.split_once("define void @").expect("compiled functions").1;
        assert!(body.contains("call void @__wosy_std_check_index_in_extent(i64"), "{target:?}: {ir}");
        assert!(!ir.contains("assignment_index_panic"), "{target:?}: {ir}");
        run_linked_ownership_fixture("fixed-write-effective-stdlib", target, &ir);
    }
}

#[test]
fn prepared_projected_bypassed_assignment_starts_with_an_absent_receipt() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u8(bool) inspect = fn(assign) {
    *u8 item = null;
    if (assign) { item = make(); };
    if (item != null) { *item } else { 0 }
};
if (inspect(true) != 7 || inspect(false) != 0) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].calls.len(), 1, "{target:?}");
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        assert!(!ir.contains("forwarded_original_backing"), "{target:?}: {ir}");
        run_linked_ownership_fixture("replacement-bypassed-original", target, &ir);
    }
}

#[test]
fn prepared_projected_assignment_expression_separates_previous_null_from_new_owner() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u8() inspect = fn {
    *u8 item = null;
    *u8 before = (item = make());
    if (before != null) { core.system_panic(); };
    if (item != null) { *item } else { 0 }
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].calls.len(), 1, "{target:?}");
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        assert!(!ir.contains("forwarded_original_backing"), "{target:?}: {ir}");
        assert!(!ir.contains("return_result_release.live"), "{target:?}: {ir}");
        run_linked_ownership_fixture("replacement-expression-original", target, &ir);
    }
}

#[test]
fn prepared_projected_recursion_keeps_backings_in_their_own_activations() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
*u8() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u8(u8) inspect = fn(remaining) {
    *u8 item = make();
    u8 value = if (item != null) { *item } else { 0 };
    if (remaining == 0 || value != 7) { value } else { inspect(remaining - 1) }
};
if (inspect(3) != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let plan = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = plan.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].calls.len(), 1, "{target:?}");
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(plan.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans).unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("recursion-exact-backing-per-activation", target, &ir);
    }
}

#[test]
fn prepared_value_only_array_does_not_call_its_selected_allocator() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
u8() inspect = fn {
    Heap heap = {
        .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    $heap u8[2] values = [2, 7];
    values[1]
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let plan = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert!(plan.local_fixed_bindings().any(|(scope, instance, _, backing)|
            matches!(scope, crate::SemanticExecutionAddress::Callable(template) if template.function.name == "inspect")
                && instance.is_none() && backing == crate::scalar::PreparedLocalBacking::ValueOnly), "{target:?}");
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &plan,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|failure| panic!("{target:?}: {failure}")).into_text();
        assert!(!ir.contains("allocation_instance = call"), "{target:?}: {ir}");
        run_linked_ownership_fixture("value-only-custom-fixed-array", target, &ir);
    }
}

#[test]
fn prepared_projected_confined_loan_uses_the_local_fixed_array_slot() {
    let source = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
u8() inspect = fn {
    Heap heap = {
        .alloc = fn(size, alignment) { unsafe { core.alloc(size, alignment, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    $heap u8[2] values = [2, 7];
    *u8 selected = &values[1];
    if (selected != null) { *selected } else { 0 }
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let plan = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert!(plan.local_fixed_bindings().any(|(scope, instance, _, backing)|
            matches!(scope, crate::SemanticExecutionAddress::Callable(template) if template.function.name == "inspect")
                && instance.is_none() && backing == crate::scalar::PreparedLocalBacking::FrameSlot), "{target:?}");
        let (checked_access, integer_modes) = super::test_stdlib_policies();
        let ir = super::emit_prepared_owner_transport(&prepared, &plan,
            super::ResolvedStdlibPolicies { checked_access: Some(checked_access), integer_modes: Some(integer_modes) },
            None).unwrap_or_else(|failure| panic!("{target:?}: {failure}")).into_text();
        assert!(!ir.contains("allocation_instance = call"), "{target:?}: {ir}");
        run_linked_ownership_fixture("frame-custom-fixed-array", target, &ir);
    }
}

#[test]
fn prepared_projected_nested_producer_keeps_its_authored_descriptor_scope() {
    let source = r#"%%start
struct Packet { u8 pad; u8 value; }
u8() inspect = fn {
    u8() inner = fn {
        *u8() make = fn {
            Packet packet = { .pad = 2; .value = 7; };
            &packet.value
        };
        *u8 item = make();
        if (item != null) { *item } else { 0 }
    };
    inner()
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, target);
        let plan = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = plan.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert!(matches!(rows[0].scope, crate::SemanticExecutionAddress::Closure { path, .. } if path.len() == 2));
        assert!(matches!(rows[0].calls.as_slice(), [(crate::scalar::PreparedTransportCaller::Lexical(_, _, _),
            crate::scalar::PreparedTransportUse::Retain(_))]));
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(plan.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans).unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("nested-lexical-producer", target, &ir);
    }
}

#[test]
fn prepared_projected_named_wasm_export_uses_the_same_owner_transport_partition() {
    let source = r#"%%start
struct Packet { u32 pad; u32 value; }
*u32() make = fn {
    Packet packet = { .pad = 2; .value = 7; };
    &packet.value
};
u32() inspect = fn {
    *u32 value = make();
    if (value != null) { *value } else { 0 }
};
%%end
"#;
    let prepared = prepare_initializer_test(source, ScalarTargetLayout::WASM32);
    let source = &prepared.project().modules[0].source;
    let requested = BTreeMap::from([("inspect_camera".into(), "inspect".into())]);
    let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared).unwrap();
    let policies = super::test_stdlib_policies();
    let artifact = super::emit_prepared_owner_transport(&prepared, &transport,
        super::ResolvedStdlibPolicies { checked_access: Some(policies.0), integer_modes: Some(policies.1) },
        Some((source, &requested))).unwrap();
    let ir = artifact.into_text();
    let wrapper = ir.split("\ndefine ").find(|part| part.lines().next()
        .is_some_and(|header| header.contains("@inspect_camera("))).expect("owned plan export has a wrapper");
    let body = wrapper.split("\n}").next().unwrap();
    assert!(body.contains(&format!("@{}(", super::project_function_name(source, "inspect"))), "{body}");
    assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{ir}");
}

#[test]
fn prepared_projected_emission_instance_distinguishes_same_width_types() {
    let prepared = prepare_initializer_test(r#"%%start
generic Z;
Z(Z) choose = fn(value) { value };
%%end
"#, ScalarTargetLayout::NATIVE64);
    let item = prepared.project().modules[0].items.iter().position(|item|
        matches!(item, ScalarItem::Function(function) if function.name == "choose")).unwrap();
    let mut substitutions = BTreeMap::from([("Z".into(), ScalarType::I8)]);
    let first = prepared.bind_emission_instance(0, item, None, &substitutions).unwrap();
    use crate::{SemanticPrimitive as P, SemanticType as S};
    assert_eq!(first.type_arguments, [S::Primitive(P::I8)]);
    substitutions.insert("Z".into(), ScalarType::U8);
    assert_ne!(prepared.bind_emission_instance(0, item, None, &substitutions), Some(first));
    substitutions.remove("Z");
    substitutions.insert("B".into(), ScalarType::U8);
    assert!(prepared.bind_emission_instance(0, item, None, &substitutions).is_none());
}

#[test]
fn prepared_projected_transport_chooses_the_exact_overload_not_an_equal_width_arm() {
    let text = r#"%%start
struct Packet { u8 first; u8 payload; }
make = overload {
    u8(i8) => fn(other) { 2 };
    *u8(u8) => fn(tag) {
        Packet packet = { .first = 3; .payload = tag; };
        &packet.payload
    };
};
u8() inspect = fn {
    u8 key = 7;
    *u8 value = make(key);
    if (value != null) { *value } else { 0 }
};
u8() other_arm = fn { i8 key = 1; make(key) };
if (inspect() != 7 || other_arm() != 2) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedRetainedFixture::derive(&prepared, make, inspect, 0)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let crate::SemanticExecutionAddress::Callable(template) = &fixture.body.scope else {
            panic!("expected the actual named overload template");
        };
        assert_eq!(prepared.emission_definition_slot(template), Some((make.0, make.1, Some(1))));
        let layout = fixture.body.resolved(&prepared).unwrap();
        use super::owner_receipt::{ProjectedCallerDefinition, ProjectedCallUse, ProjectedProducerDefinition};
        let plan = ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: layout.projected_fields,
            ordinary_callers: vec![(ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
                ProjectedCallUse::Retain(fixture.authorization()))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("typed-overload-producer", target, &ir);
    }
}

#[test]
fn prepared_projected_receiving_overload_binds_only_the_authored_consumer() {
    let text = r#"%%start
struct Packet { u8 first; u8 payload; }
*u8() make = fn {
    Packet packet = { .first = 3; .payload = 7; };
    &packet.payload
};
inspect = overload {
    u8(u8) => fn(tag) {
        *u8 value = make();
        if (value != null) { *value } else { tag }
    };
    u8(i8) => fn(other) { 2 };
};
u8() main_unsigned = fn { u8 key = 1; inspect(key) };
u8() main_signed = fn { i8 key = 1; inspect(key) };
if (main_unsigned() != 7 || main_signed() != 2) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedRetainedFixture::in_overload(&prepared, make, inspect, 0, 0)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let layout = fixture.body.resolved(&prepared).unwrap();
        use super::owner_receipt::{ProjectedCallerDefinition, ProjectedCallUse, ProjectedProducerDefinition};
        let plan = ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: layout.projected_fields,
            ordinary_callers: vec![(ProjectedCallerDefinition::Overload(inspect.0, inspect.1, 0),
                ProjectedCallUse::Retain(fixture.authorization()))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("typed-overload-caller", target, &ir);
    }
}

#[test]
fn prepared_projected_discard_binds_only_the_actual_generic_producer() {
    let text = r#"%%start
struct Packet { u8 first; u32 payload; }
generic Z;
(Z, *u32)(Z) make = fn(tag) {
    Packet packet = { .first = 3; .payload = 7; };
    tag, &packet.payload
};
u8() inspect = fn {
    u8 result = make<u8>(1);
    result
};
if (inspect() != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedDiscardFixture::derive(&prepared, make, inspect, 1).unwrap();
        let discard = fixture.authorization().unwrap();
        let producer = &fixture.body.scope;
        let instance = |argument| prepared.bind_emission_instance(make.0, make.1, None, &BTreeMap::from([
            ("Z".into(), argument),
        ])).unwrap();
        assert!(discard.exact_binding(&prepared, producer, None, Some(&instance(ScalarType::U8))).is_some());
        assert!(discard.exact_binding(&prepared, producer, None, Some(&instance(ScalarType::I8))).is_none());
        assert!(discard.ordinary_binding(&prepared, producer).is_none());
        let chosen = instance(ScalarType::U8);
        let layout = fixture.body.resolved(&prepared).unwrap();
        use super::owner_receipt::{ProjectedCallerDefinition, ProjectedCallUse, ProjectedProducerDefinition};
        let plan = ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: producer, instance: Some(&chosen),
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(), ordinary_callers: vec![(
                ProjectedCallerDefinition::Callable(inspect.0, inspect.1), ProjectedCallUse::Discard(discard),
            )],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("generic-producer", target, &ir);
    }
}

#[test]
fn prepared_projected_callers_with_same_width_get_distinct_authorizations() {
    let text = r#"%%start
struct Packet { u8 first; u32 payload; }
(u8, *u32)() make = fn {
    Packet packet = { .first = 3; .payload = 7; };
    1, &packet.payload
};
generic Z;
u8(Z) inspect = fn(tag) {
    tag;
    u8 result = make();
    result
};
if (inspect<u8>(0) != 1 || inspect<i8>(0) != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let bind = |ty| prepared.bind_emission_instance(inspect.0, inspect.1, None,
            &BTreeMap::from([("Z".into(), ty)])).unwrap();
        let (unsigned, signed) = (bind(ScalarType::U8), bind(ScalarType::I8));
        let first = crate::scalar::ProjectedDiscardFixture::specialized_caller(&prepared, make, &unsigned, 1).unwrap();
        let second = crate::scalar::ProjectedDiscardFixture::specialized_caller(&prepared, make, &signed, 1).unwrap();
        let first_use = first.authorization().unwrap();
        assert!(first_use.exact_binding(&prepared, &first.body.scope, Some(&unsigned), None).is_some());
        assert!(first_use.exact_binding(&prepared, &first.body.scope, Some(&signed), None).is_none());
        let layout = first.body.resolved(&prepared).unwrap();
        use super::owner_receipt::{ProjectedCallerDefinition, ProjectedCallUse, ProjectedProducerDefinition};
        let caller = ProjectedCallerDefinition::Specialized(inspect.0, inspect.1);
        let plan = ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &first.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(), ordinary_callers: vec![
                (caller, ProjectedCallUse::Discard(first_use)),
                (caller, ProjectedCallUse::Discard(second.authorization().unwrap())),
            ],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 2, "{target:?}: {ir}");
        run_linked_ownership_fixture("specialized-callers", target, &ir);
    }
}

fn render_prepared_qualified_element_case(
    text: &str, target: ScalarTargetLayout, shape: crate::scalar::OwnerResultSlot,
) -> (String, String) {
    let prepared = prepare_initializer_test(text, target);
    let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
        matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
    let make = definition("make");
    let inspect = definition("inspect");
    let fixture = crate::scalar::ProjectedRetainedFixture::qualified_field(&prepared, make, inspect, 0,
        shape).unwrap_or_else(|why| panic!("{target:?}: {why}"));
    let layout = fixture.body.resolved(&prepared).unwrap();
    use super::owner_receipt::{ProjectedCallerDefinition, ProjectedCallUse, ProjectedProducerDefinition};
    let plan = ProjectedProducerDefinition {
        prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &fixture.body.scope, instance: None,
        lanes: layout.lanes, sites: layout.projected_sites, field_sites: layout.projected_fields,
        ordinary_callers: vec![(ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
            ProjectedCallUse::Retain(fixture.authorization()))],
    };
    let ir = render_prepared_projected_case(&prepared, &plan)
        .unwrap_or_else(|why| panic!("{target:?}: {why}"));
    let symbol = project_function_name(&prepared.project().modules[0].source, "make");
    (ir, symbol)
}

#[test]
fn prepared_projected_field_keeps_original_array_past_parent_cleanup() {
    let text = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8[] body; u8[] sibling; }
*u8() make = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    Packet packet = { $heap .body = [7, 9]; .sibling = [1, 2]; };
    &packet.body[0]
};
u8() inspect = fn {
    *u8 value = make();
    if (value != null && *value == 7) { 1 } else { 0 }
};
if (inspect() != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let (ir, symbol) = render_prepared_qualified_element_case(text, target, crate::scalar::OwnerResultSlot::Projected);
        assert!(ir.contains("exported_field_descriptor") && ir.contains("projected_field_array_drop"),
            "{target:?}: {ir}");
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        let producer = ir.split("\ndefine ").find(|part| part.lines().next()
            .is_some_and(|header| header.contains(&format!("@{symbol}(")))).expect("find the producer body");
        let body = producer.split("\n}").next().expect("the emitted producer is finite");
        assert_eq!(body.matches("call void @__wosy_internal_array_drop_").count(), 1,
            "the producer cleans only the other field; the exported field must not be checked again: {target:?}: {body}");
        run_linked_ownership_fixture("qualified-field-element", target, &ir);
    }
}

#[test]
fn prepared_projected_nested_inline_field_keeps_only_its_original_backing() {
    let text = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Inner { u8[] bytes; u8[] sibling; }
struct Packet { Inner inner; u8[] other; }
*u8() make = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    Packet packet = { .inner = { $heap .bytes = [7, 9]; .sibling = [1, 2]; }; .other = [3, 4]; };
    &packet.inner.bytes[1]
};
u8() inspect = fn {
    *u8 value = make();
    if (value != null && *value == 9) { 1 } else { 0 }
};
if (inspect() != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let (ir, _) = render_prepared_qualified_element_case(text, target, crate::scalar::OwnerResultSlot::Projected);
        assert!(ir.contains("exported_field_descriptor"), "{target:?}: {ir}");
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("nested-qualified-field-element", target, &ir);
    }
}

#[test]
fn prepared_projected_sibling_fields_can_publish_distinct_receipts_on_one_edge() {
    let text = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8[] first; u8[] second; }
(*u8, *u8)() make = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    Packet packet = { $heap .first = [7, 9]; $heap .second = [1, 2]; };
    &packet.first[0], &packet.second[1]
};
u8() inspect = fn {
    *u8 value = make();
    if (value != null && *value == 7) { 1 } else { 0 }
};
if (inspect() != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedSharedProducerFixture::separate_fields_in_same_call(&prepared, make, inspect)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let layout = fixture.layout().unwrap();
        use super::owner_receipt::{ProjectedCallerDefinition, ProjectedCallUse, ProjectedProducerDefinition};
        let caller = ProjectedCallerDefinition::Callable(inspect.0, inspect.1);
        let plan = ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: fixture.scope(), instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: layout.projected_fields,
            ordinary_callers: vec![
                (caller, ProjectedCallUse::Discard(fixture.discard().unwrap())),
                (caller, ProjectedCallUse::Retain(fixture.retain().unwrap())),
            ],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 2, "{target:?}: {ir}");
        assert_eq!(ir.lines().filter(|line| line.contains("exported_field_descriptor") && line.contains(" = load ")).count(), 2, "{target:?}: {ir}");
        run_linked_ownership_fixture("two-field-groups-one-call", target, &ir);
    }
}

#[test]
fn prepared_projected_field_authored_free_consumes_one_hidden_receipt_in_ir() {
    let text = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8[] body; u8 other; }
*u8() make = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    Packet packet = { $heap .body = [7, 9]; .other = 1; };
    &packet.body[0]
};
u8() inspect = fn {
    *u8 value = make();
    unsafe { core.free(value); };
    1
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let (ir, _) = render_prepared_qualified_element_case(text, target, crate::scalar::OwnerResultSlot::Projected);
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        assert!(!ir.contains("returned.explicit.release") && !ir.contains("returned_has_address"), "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_conditional_authored_free_and_scope_retire_use_one_receipt() {
    let text = r#"%%start
struct Packet { u8 first; u8 second; }
*u8() make = fn {
    Packet packet = { .first = 3; .second = 7; };
    &packet.second
};
u8(bool) inspect = fn(dispose) {
    *u8 value = make();
    if (dispose) { unsafe { core.free(value); }; }__ALTERNATE__;
    1
};
%%end
"#;
    for alternate in ["", " else { unsafe { core.free(value); }; }"] {
      let source = text.replace("__ALTERNATE__", alternate);
      for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(&source, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedRetainedFixture::derive(&prepared, make, inspect, 0)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let layout = fixture.body.resolved(&prepared).unwrap();
        let authorization = fixture.authorization();
        let (_, _, authored) = authorization.explicit_binding(&prepared, &fixture.body.scope, None, None)
            .expect("exact authored retirement edges");
        assert_eq!(authored.len(), if alternate.is_empty() { 1 } else { 2 }, "{target:?}");
        assert_eq!(authorization.exact_binding(&prepared, &fixture.body.scope, None, None).is_some(), alternate.is_empty(), "{target:?}");
        use super::owner_receipt::{ProjectedCallerDefinition, ProjectedCallUse, ProjectedProducerDefinition};
        let plan = ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: layout.projected_fields,
            ordinary_callers: vec![(ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
                ProjectedCallUse::Retain(authorization))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 2, "{target:?}: {ir}");
        assert_eq!(ir.contains("projected_discard.live") && ir.contains("returned_is_owned"),
            alternate.is_empty(), "{target:?}: {ir}");
        assert!(!ir.contains("returned_has_address") && !ir.contains("returned.explicit.release"), "{target:?}: {ir}");
      }
    }
}

#[test]
fn prepared_projected_field_transports_extent_for_owned_elements() {
    let text = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Row { u8[] values; }
struct Packet { Row[] body; }
*Row() make = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    Packet packet = { $heap .body = [{ .values = [7]; }, { .values = [9]; }]; };
    &packet.body[0]
};
u8() inspect = fn {
    *Row value = make();
    if (value == null) { 0 } else { (*value).values[0] }
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let transport = crate::scalar::PreparedProjectedTransport::derive_for_validation(&prepared)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let rows = transport.rows().unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(rows.len(), 1, "{target:?}");
        assert_eq!(rows[0].layout.lanes, vec![(0, crate::scalar::OwnerResultSlot::ProjectedArray)]);
        assert_eq!(rows[0].layout.projected_fields.len(), 1);
        let plans = rows.into_iter().map(|row|
            super::owner_receipt::ProjectedProducerDefinition::from_prepared_row(transport.prepared(), row)).collect::<Vec<_>>();
        let plans = plans.iter().collect::<Vec<_>>();
        let ir = render_prepared_partition(&prepared, &plans)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert!(ir.contains("returned_array_extent") && ir.contains("array.owner.has_element"),
            "a typed extent must drive nested cleanup from the original array backing: {target:?}: {ir}");
        run_linked_ownership_fixture("qualified-field-owned-elements", target, &ir);
    }
}

#[test]
fn prepared_projected_producer_publishes_the_original_record_before_scope_cleanup() {
    let text = r#"%%start
struct Packet { u8 prefix; u32 payload; }
*u32() inspect = fn {
    Packet packet = { .prefix = 3; .payload = 7; };
    &packet.payload
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let item = prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == "inspect")).unwrap();
        let fixture = crate::scalar::ProjectedBodyFixture::derive(&prepared, 0, item).unwrap();
        let layout = fixture.resolved(&prepared).unwrap();
        assert_eq!(layout.lanes, vec![(0, crate::scalar::OwnerResultSlot::Projected)]);
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(0, item), scope: &fixture.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(), ordinary_callers: Vec::new(),
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert!(!ir.contains("published_backing_live"), "must not retest the producer’s unconditional owner");
        assert!(ir.contains("returned_backing_field"), "{target:?}: {ir}");
        assert!(!ir.contains("return_result_is_null"), "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_discard_retires_the_original_backing_at_commit() {
    let text = r#"%%start
struct Packet { u8 first; u32 payload; }
(u8, *u32)() make = fn {
    Packet packet = { .first = 3; .payload = 7; };
    1, &packet.payload
};
u8() inspect = fn {
    u8 result = make();
    result
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedDiscardFixture::derive(&prepared, make, inspect, 1).unwrap();
        let layout = fixture.body.resolved(&prepared).unwrap();
        assert_eq!(layout.lanes, vec![(1, crate::scalar::OwnerResultSlot::Projected)]);
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: vec![(super::owner_receipt::ProjectedCallerDefinition::Callable(inspect.0, inspect.1), super::owner_receipt::ProjectedCallUse::Discard(fixture.authorization().unwrap()))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert!(ir.contains("returned_allocation_base"), "{target:?}: {ir}");
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        assert!(!ir.contains("projected_discard.live"), "must not retest an unconditional owner");
    }
}

#[test]
fn prepared_projected_retention_moves_the_group_once_and_cleans_its_scope() {
    let text = r#"%%start
struct Packet { u8 first; u8 second; }
(*u8, *u8)() make = fn {
    Packet packet = { .first = 3; .second = 7; };
    &packet.first, &packet.second
};
u8() inspect = fn {
    *u8 first, *u8 second = make();
    if (first == null || second == null) { 0 } else { 1 }
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedRetainedFixture::derive(&prepared, make, inspect, 0).unwrap();
        let layout = fixture.body.resolved(&prepared).unwrap();
        assert_eq!(layout.lanes, vec![(0, crate::scalar::OwnerResultSlot::Projected),
            (1, crate::scalar::OwnerResultSlot::SharedAlias { owner_output: 0 })]);
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: vec![(super::owner_receipt::ProjectedCallerDefinition::Callable(inspect.0, inspect.1), super::owner_receipt::ProjectedCallUse::Retain(fixture.authorization()))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert!(!ir.contains("forwarded_original_backing"), "local bind must retain the original private slot: {target:?}: {ir}");
        assert_eq!(ir.lines().filter(|line| line.contains("returned_original_backing") && line.contains(" = alloca ")).count(), 1,
            "the exact call and its receiving group share one private backing slot: {target:?}: {ir}");
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        assert!(!ir.contains("projected_transfer.live"), "must not retest an unconditional owner");
    }
}

#[test]
fn prepared_projected_startup_retires_the_unused_original_after_publication() {
    let text = r#"%%start
struct Packet { u8 first; u32 payload; }
(u8, *u32)() make = fn {
    Packet packet = { .first = 3; .payload = 7; };
    1, &packet.payload
};
u8 result = make();
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let item = prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == "make")).unwrap();
        let fixture = crate::scalar::ProjectedDiscardFixture::startup(&prepared, (0, item), 0, 1).unwrap();
        let layout = fixture.body.resolved(&prepared).unwrap();
        assert_eq!(layout.lanes, vec![(1, crate::scalar::OwnerResultSlot::Projected)]);
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(0, item), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: vec![(super::owner_receipt::ProjectedCallerDefinition::Startup(0),
                super::owner_receipt::ProjectedCallUse::Discard(fixture.authorization().unwrap()))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert!(ir.contains("returned_allocation_base"), "{target:?}: {ir}");
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_repeated_startup_discards_stay_at_each_typed_initializer() {
    let text = r#"%%start
struct Packet { u8 first; u32 payload; }
(u8, *u32)() make = fn {
    Packet packet = { .first = 3; .payload = 7; };
    1, &packet.payload
};
u8 first = make();
u8 second = make();
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let item = prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == "make")).unwrap();
        let fixture = crate::scalar::ProjectedRepeatedCallFixture::startup(&prepared, (0, item), 0).unwrap();
        let layout = fixture.layout().unwrap();
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(0, item), scope: fixture.scope(), instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: fixture.discards().unwrap().into_iter().map(|discard|(
                super::owner_receipt::ProjectedCallerDefinition::Startup(0),
                super::owner_receipt::ProjectedCallUse::Discard(discard),
            )).collect(),
        };
        let ir = render_prepared_projected_case(&prepared, &plan).unwrap();
        let symbol = project_function_name(&prepared.project().modules[0].source, "make");
        let steps: Vec<_> = ir.lines().filter_map(|line| {
            if line.contains("call ") && line.contains(&symbol) { Some("call") }
            else if line.contains("call void %returned_backing_drop") { Some("drop") }
            else { None }
        }).collect();
        assert_eq!(steps, ["call", "drop", "call", "drop"], "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_relay_forwards_the_backing_without_a_second_allocation() {
    let text = r#"%%start
struct Packet { u32 data; u32 detail; }
(*u32, *u32)() make = fn {
    Packet packet = { .data = 3; .detail = 7; };
    &packet.data, &packet.detail
};
(*u32, *u32)() inspect = fn { make() };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedRelayFixture::derive(&prepared, make, inspect, 0).unwrap();
        let layout = fixture.body.resolved(&prepared).unwrap();
        let relay = fixture.authorization();
        assert_eq!(relay.output_layout(), layout.lanes);
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: vec![(super::owner_receipt::ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
                super::owner_receipt::ProjectedCallUse::Relay(relay))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert!(ir.contains("forwarded_original_backing"), "{target:?}: {ir}");
        assert!(!ir.contains("projected_transfer.live"), "relay must not retest unconditional presence");
        assert!(!ir.contains("return_result_copy"), "relay must not materialize the checked projection again");
    }
}

#[test]
fn prepared_projected_bound_relay_preserves_the_original_receipt_in_ir() {
    let text = r#"%%start
struct Packet { u8 first; u8 second; }
*u8() make = fn {
    Packet packet = { .first = 3; .second = 7; };
    &packet.second
};
*u8() inspect = fn {
    *u8 value = make();
    value
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedRelayFixture::derive(&prepared, make, inspect, 0)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        let layout = fixture.body.resolved(&prepared).unwrap();
        let relay = fixture.authorization();
        assert!(relay.local_install().is_some(), "{target:?}");
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: vec![(super::owner_receipt::ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
                super::owner_receipt::ProjectedCallUse::Relay(relay))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|failure| panic!("{target:?}: {failure}"));
        assert_eq!(ir.lines().filter(|line| line.contains("forwarded_original_backing") && line.contains(" = load ")).count(), 1,
            "{target:?}: {ir}");
        assert!(!ir.contains("call void %returned_backing_drop"), "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_stock_uniform_tail_call_reuses_the_existing_result_tuple() {
    let text = r#"%%start
(u8, u8)() pair = fn { 3, 7 };
(u8, u8)() relay = fn { pair() };
u8 first, u8 second = relay();
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target:?}: {:?}", build.diagnostics());
        for ir in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            assert!(ir.is_ok(), "{target:?}: {ir:?}");
        }
    }
}

#[test]
fn prepared_projected_optional_custom_storage_passes_its_saved_release_only_when_live() {
    let text = r#"%%start
struct Heap { *?u8(u64, u64) alloc; unit(*?u8) free; }
struct Packet { u8 first; u32 payload; }
(u8, *u32)() make = fn {
    Heap heap = {
        .alloc = fn(size, align) { unsafe { core.alloc(size, align, core.global_region()) } };
        .free = fn(address) { unsafe { core.free(address, core.global_region()); } };
    };
    $heap Packet packet =? { .first = 3; .payload = 7; };
    u8 code = 1;
    *u32 value = if (&packet == null) { null } else { &packet.payload };
    code, value
};
u8() inspect = fn {
    u8 result = make();
    result
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedDiscardFixture::derive(&prepared, make, inspect, 1).unwrap();
        let layout = fixture.body.resolved(&prepared).unwrap();
        let [site] = layout.projected_sites.as_slice() else { panic!("one qualified backing"); };
        assert!(site.captured_allocator);
        assert_eq!(site.presence, crate::scalar::OwnerResultPresence::SelectedByReceipt);
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: vec![(super::owner_receipt::ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
                super::owner_receipt::ProjectedCallUse::Discard(fixture.authorization().unwrap()))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert!(ir.contains("published_backing_live") && ir.contains("projected_discard.live"), "{target:?}: {ir}");
        assert!(ir.contains("selected_free_code") && ir.contains("returned_allocation_base"), "{target:?}: {ir}");
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_two_independent_groups_relay_without_premature_release() {
    let text = r#"%%start
struct SmallPacket { u8 first; u32 payload; }
struct LargePacket { u16 first; u64 payload; }
(*u32, *u64)() make = fn {
    SmallPacket small = { .first = 3; .payload = 7; };
    LargePacket large = { .first = 9; .payload = 12; };
    &small.payload, &large.payload
};
(*u32, *u64)() relay = fn { make() };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let relay = definition("relay");
        let fixture = crate::scalar::ProjectedRepeatedCallFixture::derive(&prepared, make, relay).unwrap();
        let layout = fixture.layout().unwrap();
        use super::owner_receipt::{ProjectedCallerDefinition, ProjectedCallUse, ProjectedProducerDefinition};
        let plan = ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: fixture.scope(), instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: fixture.relayed().unwrap().into_iter().map(|route|
                (ProjectedCallerDefinition::Callable(relay.0, relay.1), ProjectedCallUse::Relay(route))).collect(),
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|why| panic!("{target:?}: {why}"));
        let symbol = project_function_name(&prepared.project().modules[0].source, "relay");
        let producer = ir.split("\ndefine ").find(|part| part.lines().next()
            .is_some_and(|header| header.contains(&format!("@{symbol}(")))).expect("find relay");
        let body = producer.split("\n}").next().unwrap();
        assert_eq!(body.lines().filter(|line| line.contains("forwarded_original_backing") && line.contains(" = load ")).count(), 2,
            "{target:?}: {body}");
        assert!(!body.contains("returned_backing_drop") && !body.contains("call void @__wosy"),
            "forwarding owner metadata must not destroy either backing: {target:?}: {body}");
    }
}

#[test]
fn prepared_projected_one_producer_preserves_two_disjoint_storage_groups() {
    let text = r#"%%start
struct SmallPacket { u8 first; u32 payload; }
struct LargePacket { u16 first; u64 payload; }
(*u32, *u64)() make = fn {
    SmallPacket small = { .first = 3; .payload = 7; };
    LargePacket large = { .first = 9; .payload = 12; };
    &small.payload, &large.payload
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let item = prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == "make")).unwrap();
        let fixture = crate::scalar::ProjectedBodyFixture::derive(&prepared, 0, item).unwrap();
        let layout = fixture.resolved(&prepared).unwrap();
        use crate::scalar::OwnerResultSlot::Projected;
        assert_eq!(layout.lanes, [(0, Projected), (1, Projected)]);
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(0, item), scope: &fixture.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(), ordinary_callers: vec![],
        };
        let ir = render_prepared_projected_case(&prepared, &plan).unwrap();
        assert_eq!(ir.lines().filter(|line|
            line.starts_with("define private void @__wosy_internal_returned_backing_drop_")).count(), 2,
            "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_call_retains_one_original_and_discards_another() {
    let text = r#"%%start
struct SmallPacket { u8 first; u32 payload; }
struct LargePacket { u16 first; u64 payload; }
(*u32, *u64)() make = fn {
    SmallPacket small = { .first = 3; .payload = 7; };
    LargePacket large = { .first = 9; .payload = 12; };
    &small.payload, &large.payload
};
u32() inspect = fn {
    *u32 kept = make();
    if (kept == null) { 0 } else { *kept }
};
if (inspect() != 7) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedSharedProducerFixture::same_call(&prepared, make, inspect).unwrap();
        let layout = fixture.layout().unwrap();
        use super::owner_receipt::{ProjectedCallerDefinition, ProjectedCallUse, ProjectedProducerDefinition};
        let caller = ProjectedCallerDefinition::Callable(inspect.0, inspect.1);
        let plan = ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: fixture.scope(), instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(), ordinary_callers: vec![
                (caller, ProjectedCallUse::Discard(fixture.discard().unwrap())),
                (caller, ProjectedCallUse::Retain(fixture.retain().unwrap())),
            ],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 2, "{target:?}: {ir}");
        let callee = format!("@{}(", project_function_name(&prepared.project().modules[0].source, "make"));
        assert_eq!(ir.lines().filter(|line| line.contains(" call ") && line.contains(&callee)).count(), 1,
            "the caller must not reevaluate the producer: {target:?}: {ir}");
        run_linked_ownership_fixture("two-groups-one-call", target, &ir);
    }
}

#[test]
fn prepared_projected_formal_output_does_not_take_the_callers_backing() {
    let text = r#"%%start
struct Packet { u8 first; u32 payload; }
(*u32, *u32)(bool, *u32, *u32) make = fn(flag, left, right) {
    Packet packet = { .first = 3; .payload = 7; };
    *u32 selected = if (flag) { left } else { right };
    selected, &packet.payload
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let item = prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == "make")).unwrap();
        let fixture = crate::scalar::ProjectedBodyFixture::derive(&prepared, 0, item).unwrap();
        let layout = fixture.resolved(&prepared).unwrap();
        assert_eq!(layout.lanes, vec![(1, crate::scalar::OwnerResultSlot::Projected)]);
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(0, item), scope: &fixture.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(), ordinary_callers: vec![],
        };
        let ir = render_prepared_projected_case(&prepared, &plan).unwrap();
        assert!(ir.contains("returned_backing_field"), "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_descriptor_forwards_one_group_and_preserves_the_lexical_entry() {
    use crate::scalar::OwnerResultSlot::{Projected, SharedAlias};

    let context = Context::create();
    let module = context.create_module("projected_descriptor");
    let pointer = context.ptr_type(inkwell::AddressSpace::default());
    let i64 = context.i64_type();
    let bare = i64.fn_type(&[i64.into(), pointer.into()], false);
    let code = module.add_function("produce", bare, None);
    let lexical_type = i64.fn_type(&[i64.into(), pointer.into(), pointer.into()], false);
    let lexical = module.add_function("lexical", lexical_type, None);
    let lanes = [(0, Projected), (1, SharedAlias { owner_output: 0 })];

    let reserve = super::callable_value::projected_descriptor_entry;
    let descriptor = reserve(&context, &module, "adapt", code, bare, 1, &lanes, false).unwrap();
    assert_eq!(descriptor.get_type(), lexical_type);
    assert_eq!(reserve(&context, &module, "not_needed", lexical, bare, 1, &lanes, true).unwrap(), lexical);
    assert!(module.get_function("not_needed").is_none());
    assert!(reserve(&context, &module, "adapt", code, bare, 1, &lanes, false).is_err());

    module.verify().unwrap();
    let ir = descriptor.print_to_string().to_string();
    assert!(ir.contains("call i64 @produce(i64 %0, ptr %1)"), "{ir}");
    assert!(!ir.contains("load") && !ir.contains("store"), "{ir}");
}

#[test]
fn prepared_projected_lexical_producer_is_bound_to_the_selected_occurrence() {
    let text = r#"%%start
struct Packet { u8 first; u32 payload; }
u8() inspect = fn {
    *u32() make = fn {
        Packet packet = { .first = 3; .payload = 7; };
        &packet.payload
    };
    *u32 value = make();
    if (value != null && *value == 7) { 1 } else { 0 }
};
if (inspect() != 1) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let (item, function) = prepared.project().modules[0].items.iter().enumerate().find_map(|(item, row)|
            match row { ScalarItem::Function(function) if function.name == "inspect" => Some((item, function)), _ => None }
        ).unwrap();
        let template = prepared.bind_emission_template(0, item, None).unwrap();
        let parent = crate::SemanticExecutionAddress::Callable(template);
        let fixture = crate::scalar::ProjectedRetainedFixture::lexical(&prepared, parent.clone(), 0).unwrap();
        let layout = fixture.body.resolved(&prepared).unwrap();
        let build = analyze_scalar_build(&prepared);
        let parent_nodes = build.bind_original_project_body(0, item, function).unwrap();
        let [selected] = parent_nodes.lexical_constructions() else { panic!("one authored callable"); };
        let (bound, _, _) = build.bind_lexical_build_body(0, item, None, &[selected.span()], selected.body()).unwrap();
        super::owner_receipt::bind_projected_lexical_body(
            &prepared, &parent, &parent_nodes, *selected, &bound.nodes, &fixture.body.scope, None, &layout.projected_sites,
        ).unwrap();
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(0, item), scope: &fixture.body.scope, instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: vec![(super::owner_receipt::ProjectedCallerDefinition::Callable(0, item),
                super::owner_receipt::ProjectedCallUse::Retain(fixture.authorization()))],
        };
        let ir = render_prepared_projected_case(&prepared, &plan).unwrap();
        assert!(ir.contains("call ptr %callable_code("), "{target:?}: {ir}");
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 1, "{target:?}: {ir}");
        run_linked_ownership_fixture("lexical-producer", target, &ir);
    }
}

#[test]
fn prepared_projected_repeated_calls_discard_at_their_own_commits() {
    let text = r#"%%start
struct Packet { u8 first; u32 payload; }
(u8, *u32)() make = fn {
    Packet packet = { .first = 3; .payload = 7; };
    u8 code = 1;
    code, &packet.payload
};
u8() inspect = fn {
    u8 first = make();
    u8 second = make();
    first + second
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedRepeatedCallFixture::derive(&prepared, make, inspect).unwrap();
        let layout = fixture.layout().unwrap();
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: fixture.scope(), instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: fixture.discards().unwrap().into_iter().map(|discard|(
                super::owner_receipt::ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
                super::owner_receipt::ProjectedCallUse::Discard(discard),
            )).collect(),
        };
        let ir = render_prepared_projected_case(&prepared, &plan).unwrap();
        let symbol = project_function_name(&prepared.project().modules[make.0].source, "make");
        let steps: Vec<_> = ir.lines().filter_map(|line| {
            if line.contains("call ") && line.contains(&symbol) { Some("call") }
            else if line.contains("call void %returned_backing_drop") { Some("drop") }
            else { None }
        }).collect();
        assert_eq!(steps, ["call", "drop", "call", "drop"], "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_repeated_retention_retires_each_distinct_scope() {
    let text = r#"%%start
struct Packet { u8 first; u32 payload; }
*u32() make = fn {
    Packet packet = { .first = 3; .payload = 7; };
    &packet.payload
};
u8() inspect = fn {
    u8 first = if (true) {
        *u32 value = make();
        if (value == null) { 0 } else { 1 }
    } else { 0 };
    u8 second = if (true) {
        *u32 value = make();
        if (value == null) { 0 } else { 1 }
    } else { 0 };
    first + second
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedRepeatedCallFixture::derive(&prepared, make, inspect).unwrap();
        let layout = fixture.layout().unwrap();
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: fixture.scope(), instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: fixture.retained().unwrap().into_iter().map(|retained|(
                super::owner_receipt::ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
                super::owner_receipt::ProjectedCallUse::Retain(retained),
            )).collect(),
        };
        let ir = render_prepared_projected_case(&prepared, &plan).unwrap();
        let symbol = project_function_name(&prepared.project().modules[make.0].source, "make");
        let steps: Vec<_> = ir.lines().filter_map(|line| {
            if line.contains("call ") && line.contains(&symbol) { Some("call") }
            else if line.contains("call void %returned_backing_drop") { Some("drop") }
            else { None }
        }).collect();
        assert_eq!(steps, ["call", "drop", "call", "drop"], "{target:?}: {ir}");
    }
}

#[test]
fn prepared_projected_two_concrete_producers_share_a_caller_not_a_backing() {
    let text = r#"%%start
struct SmallPacket { u8 first; u32 payload; }
struct LargePacket { u16 first; u64 payload; }
(u8, *u32)() small = fn {
    SmallPacket packet = { .first = 3; .payload = 7; };
    1, &packet.payload
};
(u8, *u64)() large = fn {
    LargePacket packet = { .first = 9; .payload = 12; };
    2, &packet.payload
};
u8() inspect = fn {
    u8 first = small();
    u8 second = large();
    first + second
};
if (inspect() != 3) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let producers = [definition("small"), definition("large")];
        let inspect = definition("inspect");
        let fixture = crate::scalar::ProjectedIndependentProducersFixture::derive(&prepared, producers, inspect).unwrap();
        let plans = [0, 1].map(|position| {
            let layout = fixture.layout(position).unwrap();
            super::owner_receipt::ProjectedProducerDefinition {
                prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(producers[position].0, producers[position].1), scope: fixture.scope(position), instance: None,
                lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
                ordinary_callers: vec![(super::owner_receipt::ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
                    super::owner_receipt::ProjectedCallUse::Discard(fixture.discard(position).unwrap()))],
            }
        });
        let ir = render_prepared_partition(&prepared, &[&plans[1], &plans[0]]).unwrap();
        let source = &prepared.project().modules[0].source;
        let (small, large) = (project_function_name(source, "small"), project_function_name(source, "large"));
        let steps: Vec<_> = ir.lines().filter_map(|line| {
            if line.contains("call ") && line.contains(&small) { Some("small") }
            else if line.contains("call ") && line.contains(&large) { Some("large") }
            else if line.contains("call void %returned_backing_drop") { Some("drop") }
            else { None }
        }).collect();
        assert_eq!(steps, ["small", "drop", "large", "drop"], "{target:?}: {ir}");
        run_linked_ownership_fixture("two-producers", target, &ir);
    }
}

#[test]
fn prepared_projected_multiple_callers_share_one_producer_abi() {
    let text = r#"%%start
struct Packet { u32 first; u32 second; }
(u8, *u32)() make = fn {
    Packet packet = { .first = 3; .second = 7; };
    1, &packet.second
};
u8() inspect = fn {
    u8 value = make();
    value
};
u8() probe = fn {
    u8 tag, *u32 value = make();
    if (value == null) { 0 } else { tag }
};
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let definition = |name| (0, prepared.project().modules[0].items.iter().position(|item|
            matches!(item, ScalarItem::Function(function) if function.name == name)).unwrap());
        let make = definition("make");
        let inspect = definition("inspect");
        let probe = definition("probe");
        let fixture = crate::scalar::ProjectedSharedProducerFixture::derive(&prepared, make, inspect, probe).unwrap();
        let layout = fixture.layout().unwrap();
        let plan = super::owner_receipt::ProjectedProducerDefinition {
            prepared: &prepared, definition: crate::scalar::PreparedProducerPosition::Callable(make.0, make.1), scope: fixture.scope(), instance: None,
            lanes: layout.lanes, sites: layout.projected_sites, field_sites: Vec::new(),
            ordinary_callers: vec![
                (super::owner_receipt::ProjectedCallerDefinition::Callable(inspect.0, inspect.1),
                    super::owner_receipt::ProjectedCallUse::Discard(fixture.discard().unwrap())),
                (super::owner_receipt::ProjectedCallerDefinition::Callable(probe.0, probe.1),
                    super::owner_receipt::ProjectedCallUse::Retain(fixture.retain().unwrap())),
            ],
        };
        let ir = render_prepared_projected_case(&prepared, &plan)
            .unwrap_or_else(|error| panic!("{target:?}: {error}"));
        assert_eq!(ir.matches("call void %returned_backing_drop").count(), 2, "{target:?}: {ir}");
        assert_eq!(ir.lines().filter(|line| line.contains("returned_original_backing") && line.contains(" = alloca ")).count(), 2,
            "each caller receives into one separate original backing slot: {target:?}: {ir}");
        assert!(!ir.contains("forwarded_original_backing"), "there is no redundant local receipt copy: {target:?}: {ir}");
    }
}

#[test]
fn callable_array_factory_contract_through_checked_llvm_lowering() {
    let cases = [
        ("returned independent runtime arrays of captured callables", include_str!("../../../../tests/fixtures/build/array_factory_order/returned-callable-arrays.w")),
        ("recursively generated fixed arrays", include_str!("../../../../tests/fixtures/build/array_factory_order/nested-generated-fixed-arrays.w")),
        ("fixed zero and order at startup", include_str!("../../../../tests/fixtures/build/array_factory_order/fixed-zero-and-observable-order.w")),
        ("fixed zero and order in a callable", include_str!("../../../../tests/fixtures/build/array_factory_order/fixed-zero-and-observable-order-lexical.w")),
        ("widen fixed factory output with managed elements", include_str!("../../../../tests/fixtures/build/array_factory_order/fixed-callable-widening.w")),
        ("captured index factory at startup", include_str!("../../../../tests/fixtures/build/array_factory_order/runtime-captured-factory.w")),
        ("captured index factory in a callable", include_str!("../../../../tests/fixtures/build/array_factory_order/runtime-captured-factory-lexical.w")),
        ("factory selection before count at startup", include_str!("../../../../tests/fixtures/build/array_factory_order/selection-before-count.w")),
        ("factory selection before count in a callable", include_str!("../../../../tests/fixtures/build/array_factory_order/selection-before-count-lexical.w")),
        ("ignored formals at startup", include_str!("../../../../tests/fixtures/build/array_factory_order/ignored-arguments-in-startup.w")),
        ("ignored formals in a callable", include_str!("../../../../tests/fixtures/build/array_factory_order/ignored-arguments-in-lexical.w")),
    ];
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (case, source) in cases {
            let prepared = prepare_initializer_test(source, target);
            let build = analyze_scalar_build(&prepared);
            assert!(
                build.diagnostics().is_empty(),
                "{target:?} {case}: {:?}",
                build.diagnostics(),
            );
            emit_scalar_build_single_module_llvm(&build)
                .unwrap_or_else(|error| panic!("{target:?} {case}: {error:?}"));
            emit_scalar_build_project_llvm(&build)
                .unwrap_or_else(|error| panic!("{target:?} {case}: {error:?}"));
        }
    }
}

#[test]
fn callable_storage_uses_two_target_pointers() {
    let context = Context::create();
    let descriptor = super::memory::callable_descriptor_type(&context);
    let fields = descriptor.get_field_types();
    assert_eq!(fields.len(), 2);
    assert!(fields.iter().all(|field| field.is_pointer_type()));
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let declared = crate::scalar::callable_descriptor_layout(target);
        let expected = if target == ScalarTargetLayout::NATIVE64 { (16, 8) } else { (8, 4) };
        assert_eq!((declared.size, declared.alignment), expected);
    }
}

#[test]
fn reborrow_after_scalar_conditional_preserves_typed_parent() {
    let text = r#"%%start
struct Row { f64[4] values; }
u64(*!Row,i32) capture = fn(record,lane) {
 if (lane >= 4) { 0 } else {
  (*record).values[core.int_extend<u64>(lane)] = 1.0;
  u64 bit=if(lane<0){1}else{0};
  bit | capture(&!(*record),lane+1)
 }
};
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        emit_scalar_build_single_module_llvm(&build).unwrap();
        emit_scalar_build_project_llvm(&build).unwrap();
    }
}

#[test]
fn erased_extent_crosses_storage_and_move_without_changing_scalar_entry_abi() {
    let text = r#"%%start
struct copy Sample { u64 value; }
struct Batch { Sample[] rows; }
Sample[] history=[];
unit(u64) reserve=fn(capacity) {
 Sample[capacity] rows;
 Batch next={.rows=rows;};
 Sample first={.value=7;};
 (*(&!next)).rows[0]=first;
 history=next.rows;
};
u64() witness=fn {
 if (core.array_len(&history)!=0) {core.system_panic();};
 reserve(3);
 if (core.array_len(&history)!=3) {core.system_panic();};
 Sample observed=history[0];
 if (observed.value!=7) {core.system_panic();};
 reserve(4);
 core.array_len(&history)
};
if (witness()!=4) { core.system_panic(); };
%%end
"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for text in [
            emit_scalar_build_single_module_llvm(&build).unwrap().to_text(),
            emit_scalar_build_project_llvm(&build).unwrap().to_text(),
        ] {
            assert!(text.contains("extractvalue { ptr, i64, ptr, ptr, ptr }"), "{text}");
            assert!(text.contains("call void @__wosy_std_check_index_in_extent(i64 "), "{text}");
            assert!(text.lines().any(|line| line.starts_with("define i64 @") && line.contains("()")), "{text}");
            assert!(text.contains("store { ptr, i64, ptr, ptr, ptr } zeroinitializer"), "{text}");
        }
    }
}

#[test]
fn storage_scope_undo_restores_shadowed_bindings_and_removes_locals() {
    let context = Context::create();
    let module = context.create_module("storage_scope");
    let pointer = |name| module.add_global(context.i32_type(), None, name).as_pointer_value();
    let outer = pointer("outer");
    let shadow = pointer("shadow");
    let inner = pointer("inner");
    let temporary = pointer("temporary");
    let mut storage = super::StorageBindings::default();
    storage.insert("value".into(), (outer, ScalarType::I32));

    let read_only_scope = storage.enter_scope();
    assert_eq!(storage.get("value"), Some(&(outer, ScalarType::I32)));
    storage.leave_scope(read_only_scope);
    assert_eq!(storage.undo.capacity(), 0);

    let then_scope = storage.enter_scope();
    storage.insert("value".into(), (shadow, ScalarType::I32));
    storage.insert("local".into(), (temporary, ScalarType::U32));
    let inner_scope = storage.enter_scope();
    storage.insert("value".into(), (inner, ScalarType::U32));
    storage.insert("value".into(), (temporary, ScalarType::U32));
    storage.insert("inner".into(), (inner, ScalarType::U32));
    storage.leave_scope(inner_scope);
    assert_eq!(storage.get("value"), Some(&(shadow, ScalarType::I32)));
    assert_eq!(storage.get("local"), Some(&(temporary, ScalarType::U32)));
    assert!(storage.get("inner").is_none());
    storage.leave_scope(then_scope);

    let else_scope = storage.enter_scope();
    assert_eq!(storage.get("value"), Some(&(outer, ScalarType::I32)));
    assert!(storage.get("local").is_none());
    storage.insert("other".into(), (inner, ScalarType::I32));
    storage.leave_scope(else_scope);
    assert!(storage.get("other").is_none());
    assert_eq!(storage.get("value"), Some(&(outer, ScalarType::I32)));
    assert!(storage.undo.is_empty());
    storage.insert("value".into(), (inner, ScalarType::U32));
    assert!(storage.undo.is_empty());
    assert_eq!(storage.get("value"), Some(&(inner, ScalarType::U32)));
}

#[test]
fn callable_lexical_storage_rejects_the_previous_binding_when_a_name_is_shadowed() {
    let context = Context::create();
    let module = context.create_module("checked_binding_scope");
    let outer = module.add_global(context.i32_type(), None, "first").as_pointer_value();
    let inner = module.add_global(context.i32_type(), None, "second").as_pointer_value();
    let mut bindings = super::StorageBindings::default();
    let callable = ScalarType::Callable {
        outputs: ScalarOutputSequence { outputs: Vec::new(), span: ByteSpan::new(0, 0) },
        parameters: Vec::new(),
    };
    let earlier = ByteSpan::new(10, 15);
    let later = ByteSpan::new(30, 35);
    bindings.insert_with_token("operation".into(), (outer, callable.clone()), Some(earlier));
    assert_eq!(bindings.checked_get("operation", earlier), Some(&(outer, callable.clone())));
    let scope = bindings.enter_scope();
    bindings.insert_with_token("operation".into(), (inner, callable.clone()), Some(later));
    assert!(bindings.checked_get("operation", earlier).is_none());
    assert_eq!(bindings.checked_get("operation", later), Some(&(inner, callable.clone())));
    let shadow = bindings.enter_scope();
    bindings.insert("operation".into(), (inner, ScalarType::I32));
    assert!(bindings.checked_get("operation", later).is_none());
    bindings.leave_scope(shadow);
    assert_eq!(bindings.checked_get("operation", later), Some(&(inner, callable.clone())));
    bindings.leave_scope(scope);
    assert_eq!(bindings.checked_get("operation", earlier), Some(&(outer, callable)));
    assert!(bindings.checked_get("operation", later).is_none());
}

#[test]
fn consuming_llvm_text_preserves_exact_header_formatting() {
    for (raw, expected) in [
        ("source_filename = \"x\"\n", "source_filename = \"x\"\n"),
        ("source_filename = \"x\"\n\n", "source_filename = \"x\"\n\n"),
        ("source_filename = \"x\"\n\n\n", "source_filename = \"x\"\n\n"),
        ("préface\nsource_filename = \"日\"\n\n\n\n; finé",
         "préface\nsource_filename = \"日\"\n\n\n; finé"),
        ("source_filename = \"x\"\r\n\r\n\r\n; body\r\n",
         "source_filename = \"x\"\n\n; body\n"),
        ("source_filename = \"x\"\n\n\n\r", "source_filename = \"x\"\n\n\r"),
        ("; no header\n\n\n", "; no header\n\n\n"),
    ] {
        let partition = LlvmPartition {
            module_name: String::new(),
            declarations: Vec::new(),
            functions: Vec::new(),
            text: raw.to_owned(),
        };
        let mut streamed = Vec::new();
        partition.write_text(&mut streamed).expect("write LLVM partition");
        assert_eq!(streamed, expected.as_bytes(), "streamed: {raw:?}");
        assert_eq!(partition.to_text(), expected, "borrowed: {raw:?}");
        assert_eq!(partition.into_text(), expected, "consuming: {raw:?}");
    }
}

#[test]
fn text_only_emission_matches_structured_partitions_on_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        for external_items in [
            "",
            "scene = extern wasm \"showcase\" { unit(u8) mesh; };\nscene.mesh(7);",
        ] {
            let text = format!(
                "%%start\nu8[2] row = [1, 2];\nu8[2][2] grid = [row, row];\nu8(u8) ordinary = fn(value) {{ value }};\nu8 result = ordinary(7);\n{external_items}\n%%end"
            );
            let parsed = parse_source(source.clone(), text.clone(), &[]);
            let raw = derive_scalar_program_with_layout(&parsed.result, layout);
            let raw_partition = emit_scalar_llvm(&raw).unwrap();
            assert!(raw_partition.functions.iter().any(|function| function.parameters.len() == 1));
            assert_eq!(
                crate::emit_scalar_llvm_text(&raw).unwrap(),
                raw_partition.to_text()
            );
            let prepared = prepare_initializer_test(&text, layout);
            let validation = analyze_scalar_build(&prepared);
            assert!(validation.diagnostics().is_empty(), "{:?}", validation.diagnostics());
            for (partition, text) in [
                (
                    emit_scalar_build_single_module_llvm(&validation).unwrap(),
                    crate::emit_scalar_build_single_module_llvm_text(&validation).unwrap(),
                ),
                (
                    emit_scalar_build_project_llvm(&validation).unwrap(),
                    crate::emit_scalar_build_project_llvm_text(&validation).unwrap(),
                ),
            ] {
                assert!(partition.functions.iter().any(|function| function.parameters.len() == 1));
                assert_eq!(partition.declarations.is_empty(), external_items.is_empty());
                assert_eq!(text, partition.to_text());
            }
        }
    }
}

#[test]
fn raw_address_of_checked_dereference_preserves_the_referent() {
    let text = "%%start
unit(*?u8) read_into = fn(destination) { destination; };
unit(*!u8) step = fn(view) { unsafe { read_into(&?*view); }; };
unit(*?u8) raw = fn(view) { unsafe { read_into(&?*view); }; };
unit() wrapper = fn { u8[1] scratch = [0]; step(&!scratch[0]); };
%%end";
    let mut rejected = Vec::new();
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let source = SourceIdentity::new(
            "project".into(),
            "package".into(),
            "src/main.w".into(),
            "r1".into(),
        );
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let standalone = derive_scalar_program_with_layout(&parsed.result, layout);
        if !standalone.diagnostics.is_empty() {
            rejected.push(format!(
                "{layout:?} standalone: {:?}",
                standalone.diagnostics
            ));
        }
        let prepared = prepare_scalar_project(
            vec![(
                derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),
                Vec::new(),
            )],
            vec![source.clone()],
            ScalarPreparationInputs {
                target_layout: layout,
            },
        );
        let prepared = match prepared {
            Ok(prepared) => prepared,
            Err(error) => {
                rejected.push(format!("{layout:?} project: {:?}", error.diagnostics));
                continue;
            }
        };
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let cfg = build.reference_cfg(0, 1, None).unwrap();
        assert_eq!(cfg.facts.len(), 1, "{cfg:?}");
        let [(pointer, candidates)] = cfg
            .points
            .iter()
            .filter_map(|point| match &point.kind {
                CfgPointKind::ReadPlace {
                    pointer_point: Some(pointer),
                    candidates,
                    reads_origin: false,
                    ..
                } => Some((pointer, candidates)),
                _ => None,
            })
            .collect::<Vec<_>>()[..]
        else {
            panic!("one checked access: {cfg:?}");
        };
        let CfgPointKind::Read { binding } = &cfg.points[pointer.0].kind else {
            panic!("one pointer read: {cfg:?}");
        };
        let [candidate] = candidates.as_slice() else {
            panic!("one checked referent: {cfg:?}");
        };
        assert_eq!(&candidate.binding, binding);
        assert!(!cfg.points.iter().any(|point| matches!(
            point.kind,
            CfgPointKind::Borrow { .. }
                | CfgPointKind::Move { .. }
                | CfgPointKind::MoveThrough { .. }
        )));
        let raw_cfg = build.reference_cfg(0, 2, None).unwrap();
        assert!(!raw_cfg
            .points
            .iter()
            .any(|point| matches!(point.kind, CfgPointKind::ReadPlace { .. })));
        for (project, partition) in [
            (false, emit_scalar_build_single_module_llvm(&build)),
            (true, emit_scalar_build_project_llvm(&build)),
            (false, emit_scalar_llvm(&standalone)),
        ] {
            let ir = partition.unwrap().to_text();
            let symbol = |name| self_tail_test_symbol(&source, project, name);
            for (name, checked) in [("step", true), ("raw", false)] {
                let body = self_tail_test_body(&ir, "void", &symbol(name));
                assert_eq!(body.contains("call void @__wosy_std_check_non_null_address("), checked, "{body}");
                assert!(!body.contains("inttoptr"), "{body}");
                assert!(
                    !body.contains("ptrtoint"),
                    "{body}"
                );
                assert!(
                    body.contains(&format!(
                        "call void @{}(ptr %",
                        symbol("read_into")
                    )),
                    "{body}"
                );
                assert!(!body.contains("load i8, ptr"), "{body}");
            }
        }
    }
    assert!(rejected.is_empty(), "{rejected:#?}");
}

#[test]
fn raw_address_of_checked_dereference_preserves_unsafe_and_invalidation_diagnostics() {
    let outside = "%%start\nunit(*!u8) step = fn(view) { &?*view; };\n%%end";
    let wrong = "%%start\nunit(u8) step = fn(view) { unsafe { &?*view; }; };\n%%end";
    let expired = "%%start
unit(u64) step = fn(count) {
    u8[count] bytes;
    *!u8 view = &!bytes[0];
    unsafe { core.invalidate(&bytes); &?*view; };
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (text, build_error, code, message, label) in [
            (
                outside,
                false,
                "B0012",
                "raw address requires an unsafe block",
                "&?*view",
            ),
            (wrong, false, "B0003", "cannot dereference value", "*view"),
            (
                expired,
                true,
                "B0003",
                "missing checked-reference origin",
                "view",
            ),
        ] {
            let source = SourceIdentity::new(
                "project".into(),
                "package".into(),
                "src/main.w".into(),
                "r1".into(),
            );
            let parsed = parse_source(source.clone(), text.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let standalone = derive_scalar_program_with_layout(&parsed.result, layout);
            let project = prepare_scalar_project(
                vec![(
                    derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),
                    Vec::new(),
                )],
                vec![source.clone()],
                ScalarPreparationInputs {
                    target_layout: layout,
                },
            );
            let project_diagnostics = if build_error {
                let prepared = project.unwrap();
                let build = analyze_scalar_build(&prepared);
                assert!(emit_scalar_build_single_module_llvm(&build).is_err());
                assert!(emit_scalar_build_project_llvm(&build).is_err());
                build.diagnostics().to_vec()
            } else {
                project
                    .err()
                    .expect("preparation error")
                    .into_ordered_diagnostics()
            };
            assert_eq!(project_diagnostics, standalone.diagnostics);
            let start = text.rfind(label).unwrap() as u32;
            let end = start + label.len() as u32;
            if !build_error {
                assert_eq!(project_diagnostics.len(), 1, "{project_diagnostics:?}");
            }
            assert_eq!(
                project_diagnostics
                    .iter()
                    .filter(|diagnostic| {
                        diagnostic.code == code
                            && diagnostic.message == message
                            && diagnostic.labels[0].span.source == source
                            && diagnostic.labels[0].span.range == ByteSpan::new(start, end)
                    })
                    .count(),
                1,
                "{project_diagnostics:?}"
            );
        }
    }
}

#[test]
fn prepared_self_tail_stages_crossed_arguments_before_reusing_entry_slots() {
    let text = "%%start
i32 phase = 0;
i32(i32) first = fn(value) { phase = 1; value };
i32(i32) second = fn(value) { phase = 2; value };
unit(i32) observe = fn(value) { phase = value; };
i32(i32, i32, i32) swap = fn(left, right, count) {
    observe(count);
    if (count == 0) { left + right } else {
        swap(first(right), second(left), count - 1)
    }
};
u8(u8, bool) narrow = fn(value, done) {
    if (done) { value } else { unsafe { narrow(17, true) } }
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (project, result) in [
            (false, emit_scalar_build_single_module_llvm(&build)),
            (true, emit_scalar_build_project_llvm(&build)),
        ] {
            let symbol = |name| self_tail_test_symbol(source, project, name);
            let ir = result.unwrap().to_text();
            let body = self_tail_test_body(&ir, "i32", &symbol("swap"));
            let (entry, repeated) = body
                .split_once("self_tail.header:")
                .unwrap_or_else(|| panic!("{body}"));
            assert_eq!(entry.matches("alloca i32").count(), 3, "{body}");
            assert!(!repeated.contains("alloca"), "{body}");
            assert_eq!(
                body.matches("br label %self_tail.header").count(),
                2,
                "{body}"
            );
            assert!(
                !repeated.contains(&format!("call i32 @{}(", symbol("swap"))),
                "{body}"
            );
            assert!(repeated.contains("ret i32"), "{body}");
            let expected_order = [
                "load i32, ptr %right".to_owned(),
                format!("call i32 @{}(", symbol("first")),
                "load i32, ptr %left".to_owned(),
                format!("call i32 @{}(", symbol("second")),
                "sub i32".to_owned(),
            ];
            let backedge = repeated.split_once("self_tail.else:").unwrap().1;
            assert!(
                repeated.contains(&format!("call void @{}(", symbol("observe"))),
                "{body}"
            );
            let (mut remaining, stores) = backedge.split_once("store i32").unwrap();
            for needle in expected_order {
                remaining = remaining
                    .split_once(&needle)
                    .unwrap_or_else(|| panic!("{needle}: {body}"))
                    .1;
            }
            assert!(stores.contains("br label %self_tail.header"), "{body}");
            assert_eq!(backedge.matches("store i32").count(), 3, "{body}");
            let narrow = self_tail_test_body(&ir, "i8", &symbol("narrow"));
            assert!(narrow.contains("store i8 17, ptr %value"), "{narrow}");
            assert_eq!(narrow.matches("br label %self_tail.header").count(), 2);
        }
        let legacy = derive_scalar_program_with_layout(
            &parse_source(source.clone(), text.into(), &[]).result,
            layout,
        );
        let ir = emit_scalar_llvm(&legacy).unwrap().to_text();
        let body = self_tail_test_body(&ir, "i32", "swap");
        assert!(body.contains("call i32 @swap("), "{body}");
        assert!(!body.contains("self_tail.header"), "{body}");
    }
}

fn self_tail_test_symbol(source: &SourceIdentity, project: bool, name: &str) -> String {
    if project {
        project_function_name(source, name)
    } else {
        name.to_owned()
    }
}

#[test]
fn prepared_self_tail_writes_checked_u64_width() {
    let text = "%%start
u64(u64, bool) wide = fn(value, done) {
    if (done) { value } else { wide(0 + 1, true) }
};
u64(u64, bool) overflow = fn(value, done) {
    if (done) { value } else { overflow((2147483647 + 2147483647) + 3, true) }
};
i32(i32, bool) ordinary = fn(value, done) {
    if (done) { value } else { ordinary(-value, true) }
};
u64 result = wide(4294967296, false);
if (result != 1) { core.system_panic(); };
%%end";
    let mut failures = Vec::new();
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (project, partition) in [
            (false, emit_scalar_build_single_module_llvm(&build)),
            (true, emit_scalar_build_project_llvm(&build)),
        ] {
            let ir = partition.unwrap().to_text();
            let symbol = self_tail_test_symbol(source, project, "wide");
            let body = self_tail_test_body(&ir, "i64", &symbol);
            if !body.contains("store i64 1, ptr %value")
                || body.contains("store i32")
                || body.matches("br label %self_tail.header").count() != 2
                || !ir.contains(&format!("call i64 @{symbol}(i64 4294967296, i1 false)"))
            {
                failures.push(format!("{layout:?} project={project}: {body}"));
            }
            let overflow = self_tail_test_symbol(source, project, "overflow");
            let body = self_tail_test_body(&ir, "i64", &overflow);
            if !body.contains("store i64 4294967297, ptr %value") {
                failures.push(format!("{layout:?} project={project}: {body}"));
            }
            let ordinary = self_tail_test_symbol(source, project, "ordinary");
            let body = self_tail_test_body(&ir, "i32", &ordinary);
            assert!(body.contains(&format!("call i32 @{ordinary}(")), "{body}");
            assert!(!body.contains("self_tail.header"), "{body}");
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn self_tail_test_body<'a>(ir: &'a str, ty: &str, symbol: &str) -> &'a str {
    ir.split_once(&format!("define {ty} @{symbol}("))
        .unwrap_or_else(|| panic!("missing definition {symbol}: {ir}"))
        .1
        .split_once("\n}")
        .unwrap()
        .0
}

#[test]
fn prepared_project_checked_forwarding_stages_the_complete_backedge() {
    let text = "%%start
i32(*!u8) step = fn(view) { if (*view == 10) { 1 } else { 0 } };
i32(*!u8, i32) drive = fn(view, outcome) {
    if (outcome == 0) { drive(view, step(view)) } else { outcome }
};
i32(*!u8, i32) ordinary = fn(view, outcome) {
    if (outcome == 0) { step(view); ordinary(view, step(view)) } else { outcome }
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let source = &prepared.project().modules[0].source;
        let symbol = |name| project_function_name(source, name);
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let drive = self_tail_test_body(&ir, "i32", &symbol("drive"));
        let (entry, repeated) = drive
            .split_once("self_tail.header:")
            .unwrap_or_else(|| panic!("{drive}"));
        assert!(
            drive.starts_with("ptr %view, i32 %outcome)"),
            "{drive}"
        );
        assert!(
            entry.contains("%view1 = alloca ptr"),
            "{drive}"
        );
        assert!(entry.contains("%outcome2 = alloca i32"), "{drive}");
        assert_eq!(entry.matches("alloca ").count(), 2, "{drive}");
        assert!(!repeated.contains("alloca "), "{drive}");
        assert!(
            !drive.contains(&format!("call i32 @{}(", symbol("drive"))),
            "{drive}"
        );
        assert_eq!(
            drive
                .matches(&format!("call i32 @{}(", symbol("step")))
                .count(),
            1,
            "{drive}"
        );
        let backedge = repeated.split_once("self_tail.then:").unwrap().1;
        let mut lines = backedge.lines().skip(1);
        let first = lines.next().unwrap().trim();
        let second = lines.next().unwrap().trim();
        let call = lines.next().unwrap().trim();
        let (carried, first_load) = first.split_once(" = ").unwrap();
        let (stepped, second_load) = second.split_once(" = ").unwrap();
        let (outcome, step_call) = call.split_once(" = ").unwrap();
        let load = "load ptr, ptr %view1, align ";
        assert_ne!(carried, stepped);
        assert!(
            first_load.starts_with(load) && second_load.starts_with(load),
            "{drive}"
        );
        assert_eq!(
            step_call,
            format!("call i32 @{}(ptr {stepped})", symbol("step"))
        );
        assert!(
            lines
                .next()
                .unwrap()
                .trim()
                .starts_with(&format!("store ptr {carried}, ptr %view1, align ")),
            "{drive}"
        );
        assert!(
            lines
                .next()
                .unwrap()
                .trim()
                .starts_with(&format!("store i32 {outcome}, ptr %outcome2, align ")),
            "{drive}"
        );
        assert_eq!(lines.next().unwrap().trim(), "br label %self_tail.header");
        let ordinary = self_tail_test_body(&ir, "i32", &symbol("ordinary"));
        assert!(
            ordinary.contains(&format!("call i32 @{}(", symbol("ordinary"))),
            "{ordinary}"
        );
        assert!(!ordinary.contains("self_tail.header"), "{ordinary}");

        let single = emit_scalar_build_single_module_llvm(&build)
            .unwrap()
            .to_text();
        let drive = self_tail_test_body(&single, "i32", "drive");
        assert!(drive.contains("call i32 @drive("), "{drive}");
        assert!(!drive.contains("self_tail.header"), "{drive}");
        let legacy = validate_scalar_project(prepared.project().clone());
        let legacy = emit_scalar_project_llvm(&legacy).unwrap().to_text();
        let drive = self_tail_test_body(&legacy, "i32", &symbol("drive"));
        assert!(
            drive.contains(&format!("call i32 @{}(", symbol("drive"))),
            "{drive}"
        );
        assert!(!drive.contains("self_tail.header"), "{drive}");
    }
}

#[test]
fn checked_forwarding_reports_primitive_call_owner_gate_evidence() {
    let text = "%%start
i32(*!u8) step = fn(view) { if (*view == 10) { 1 } else { 0 } };
i32(*!u8, i32) drive = fn(view, outcome) {
    if (outcome == 0) { drive(view, step(view)) } else { outcome }
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ScalarItem::Function(function) = &prepared.project().modules[0].items[1] else {
            panic!("driver")
        };
        assert!(build.checked_self_tail_forwarding(0, 1).is_some());
        let nodes = build.bind_original_project_body(0, 1, function).unwrap();
        assert!(nodes.has_checked_self_tail());
        let cfg = build.reference_cfg(0, 1, None).unwrap();
        let owners = super::checked_call_owners(cfg).unwrap();
        let mut evidence = Vec::new();
        for point in &cfg.points {
            let CfgPointKind::Call { output, .. } = &point.kind else {
                continue;
            };
            let span = point.source_span.range;
            let owner = owners[&(span.start, span.end, *output)];
            assert!(matches!(owner, super::CheckedCallOwner::Borrowed));
            assert_eq!(
                point.possible_origins,
                Some([crate::scalar::ReferenceOriginId(0)].into())
            );
            evidence.push((point.id.0, span.start, span.end, *output));
        }
        assert_eq!(owners.len(), 2);
        assert_eq!(evidence.len(), 2);
        println!("{layout:?}: bound proof with two Borrowed call-owner entries {evidence:?}");
        let owner_gate = |cfg: &_, owners: &_| {
            super::self_tail::call_owners_allow_reuse(Some(&nodes), cfg, owners)
        };
        assert!(owner_gate(cfg, &owners));
        let key = *owners.keys().next().unwrap();
        let mut missing = owners.clone();
        missing.remove(&key);
        assert!(!owner_gate(cfg, &missing));
        let mut extra = owners.clone();
        extra.insert((0, 0, 0), super::CheckedCallOwner::Borrowed);
        assert!(!owner_gate(cfg, &extra));
        let mut inconsistent = owners.clone();
        inconsistent.insert(key, super::CheckedCallOwner::Fresh);
        assert!(!owner_gate(cfg, &inconsistent));
        inconsistent.insert(key, super::CheckedCallOwner::Mixed);
        assert!(!owner_gate(cfg, &inconsistent));
        let mut missing_mapping = cfg.clone();
        missing_mapping.primary_call_points.clear();
        assert!(!owner_gate(&missing_mapping, &owners));
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let source = &prepared.project().modules[0].source;
        let symbol = project_function_name(source, "drive");
        let drive = self_tail_test_body(&ir, "i32", &symbol);
        assert!(drive.contains("self_tail.header"), "{drive}");
    }
}

#[test]
fn prepared_self_tail_preserves_ordinary_edges_and_resource_cleanup() {
    let text = "%%start
i32(i32) non_tail = fn(n) { if (n == 0) { n } else { non_tail(n - 1) + n } };
i32(i32) mutual_a = fn(n) { mutual_b(n) };
i32(i32) mutual_b = fn(n) { mutual_a(n) };
i32(i32) resource = fn(n) {
    if (n != 0) {
        u64 length = 2;
        u8[length] scratch;
        scratch[0] = 7;
        scratch[0];
    };
    if (n == 0) { 7 } else { resource(n - 1) }
};
i32(i32) local = fn(n) {
    i32 next = n - 1;
    if (n == 0) { next } else { local(next) }
};
u8(*!u8, i32) view = fn(cell, n) {
    if (n == 0) { *cell } else { view(cell, n - 1) }
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let module = &prepared.project().modules[0];
        for (item, expected) in [(0, false), (3, true), (4, true), (5, false)] {
            let ScalarItem::Function(function) = &module.items[item] else {
                panic!("function {item}");
            };
            let nodes = prepared
                .bind_callable_body_call_nodes(0, item, None, &function.body)
                .unwrap();
            assert_eq!(nodes.has_self_tail_candidates(), expected);
        }
        assert!(!build
            .reference_cfg(0, 3, None)
            .unwrap()
            .allocations
            .is_empty());
        for (project, result) in [
            (false, emit_scalar_build_single_module_llvm(&build)),
            (true, emit_scalar_build_project_llvm(&build)),
        ] {
            let symbol = |name| self_tail_test_symbol(&module.source, project, name);
            let ir = result.unwrap().to_text();
            for (ty, function, callee) in [
                ("i32", "non_tail", "non_tail"),
                ("i32", "mutual_a", "mutual_b"),
                ("i32", "mutual_b", "mutual_a"),
                ("i32", "resource", "resource"),
                ("i32", "local", "local"),
                ("i8", "view", "view"),
            ] {
                let body = self_tail_test_body(&ir, ty, &symbol(function));
                assert!(!body.contains("self_tail.header"), "{body}");
                assert!(
                    body.contains(&format!("call {ty} @{}(", symbol(callee))),
                    "{body}"
                );
            }
            let body = self_tail_test_body(&ir, "i32", &symbol("resource"));
            let alloc = body.find("call ptr @__wosy_core_alloc(").unwrap();
            let recur = body
                .find(&format!("call i32 @{}(", symbol("resource")))
                .unwrap();
            let free = body
                .find("call void @__wosy_core_free(")
                .unwrap_or_else(|| panic!("missing scoped cleanup: {body}"));
            assert!(alloc < free && free < recur, "{body}");
        }
    }
}

fn emit_initializer_test_input(
    build: &crate::ScalarBuildValidation<'_>,
    project: &ScalarProject,
    region: &crate::scalar::control::ModuleInitializationRegion,
) -> [Result<LlvmPartition, String>; 2] {
    let module = &project.modules[0];
    let input = super::GenericInitializerInput::PreparedRows(build.prepared(), build);
    [
        super::emit_single_module_llvm(
            &module.source,
            &module.items,
            &module.inferred_storage,
            region,
            &module.structs,
            &module.layouts,
            module.target_layout,
            input,
            &|reservations| build.aggregate(reservations),
            &|item, arm, _| build.reference_cfg(0, item, arm),
            super::PartitionMetadata::Full,
            &[],
        ),
        super::emit_project_llvm(
            project,
            &|_| Some(region),
            input,
            &|reservations| build.aggregate(reservations),
            &|module, item, arm, _| build.reference_cfg(module, item, arm),
            Some(build),
            super::PartitionMetadata::Full,
            &[],
        ),
    ]
}

const BODY_AUTHORITY_SOURCE: &str = "%%start
disk = extern wasm \"disk_abi\" { i32(i32) read; };
u64(u64) length = fn(n) { n };
i32(i32) echo = fn(n) { n };
generic T;
T(T) identity = fn(n) { echo(77); n };
pick = overload { i32(i32) => fn(n) { disk.read(n) }; };
choose = overload { generic T; T(T) => fn(n) { echo(88); n }; };
i64(i32) main_body = fn(n) { i32 value = echo(identity<i32>(n)); value = echo(value); core.int_extend<i64>(pick(value)) };
bool(bool) demand_generic_arm = fn(n) { choose(n) };
(i32, i32)(i32) multi = fn(n) { i32 first, i32 second = echo(n) + 1, echo(99); echo(first), echo(second) };
arrays = overload { u64(u64) => fn(n) { u8[length(n)] bytes; bytes; length(n) }; };
i32 generic_seed = identity<i32>(1);
%%end";

#[test]
fn prepared_body_dispatch_uses_rows_when_call_spelling_differs() {
    use crate::ScalarExpression;

    fn corrupt_call(expression: &mut ScalarExpression) {
        if let ScalarExpression::Binary { left, .. } = expression {
            corrupt_call(left);
            return;
        }
        let ScalarExpression::Call {
            receiver,
            name,
            arguments,
            overload_selection,
            ..
        } = expression
        else {
            panic!("canonical call");
        };
        *receiver = Some("not_a_namespace".into());
        *name = "not_a_callable".into();
        *overload_selection = None;
        for argument in arguments {
            if matches!(argument, ScalarExpression::Call { .. }) {
                corrupt_call(argument);
            }
        }
    }

    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(BODY_AUTHORITY_SOURCE, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let baseline = [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ];
        let mut project = prepared.project().clone();
        for item in &mut project.modules[0].items {
            let ScalarItem::Function(function) = item else {
                continue;
            };
            for body in std::iter::once(&mut function.body)
                .chain(function.overload_arms.iter_mut().map(|arm| &mut arm.body))
            {
                for item in &mut body.items {
                    match item {
                        crate::ScalarBlockItem::Expression(
                            expression @ ScalarExpression::Call { .. },
                        ) => corrupt_call(expression),
                        crate::ScalarBlockItem::LocalBinding(binding) if binding.is_allocation => {
                            corrupt_call(binding.receivers[0].allocation_length.as_mut().unwrap());
                        }
                        crate::ScalarBlockItem::LocalBinding(binding) => {
                            corrupt_call(&mut binding.value);
                            for output in binding.output_values.iter_mut().skip(1) {
                                corrupt_call(&mut output.value);
                            }
                        }
                        crate::ScalarBlockItem::Assignment(assignment) => {
                            corrupt_call(&mut assignment.values[0]);
                        }
                        _ => {}
                    }
                }
            }
        }
        let region = prepared.initialization_region(0).unwrap();
        let changed = emit_initializer_test_input(&build, &project, region);
        for (expected, actual) in baseline.into_iter().zip(changed) {
            let expected = expected.unwrap().to_text();
            let actual = actual.unwrap().to_text();
            assert_eq!(expected, actual, "{layout:?}");
            assert!(actual.contains("sext i32"), "{actual}");
            assert!(actual.contains("(i32 77)"), "{actual}");
            assert!(actual.contains("(i32 88)"), "{actual}");
            assert!(actual.contains("(i32 99)"), "{actual}");
            assert!(actual.contains("call ptr @__wosy_core_alloc"), "{actual}");
        }
    }
}

#[test]
fn prepared_body_dispatch_rejects_missing_allocation_length_target() {
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let mut prepared = prepare_initializer_test(BODY_AUTHORITY_SOURCE, layout);
        let item = prepared.project().modules[0]
            .items
            .iter()
            .position(
                |item| matches!(item, ScalarItem::Function(function) if function.name == "arrays"),
            )
            .unwrap();
        let (span, ordinal) = prepared.remove_body_allocation_length_target(0, item, 0);
        let source = &prepared.project().modules[0].source;
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for result in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            assert_eq!(result.unwrap_err(), format!(
                "internal error: missing callable body call target in {source:?} at {}..{} (occurrence {ordinal})",
                span.start, span.end,
            ));
        }
    }
}

#[test]
fn prepared_initializer_dispatch_uses_rows_when_call_spelling_differs() {
    let text = "%%start
disk = extern wasm \"disk_abi\" { i32(i32) read; };
i32(i32) echo = fn(value) { value };
pick = overload { i32(i32) => fn(value) { value }; };
choose = overload { generic T; T(T) => fn(value) { value }; };
generic T;
T(T) identity = fn(value) { value };
i32 direct = echo(11);
i32 overloaded = pick(22);
bool generic_arm = choose(true);
i32 generic = identity<i32>(33);
i32 external = disk.read(44);
i64 extended = core.int_extend<i64>(echo(55));
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        let baseline = [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ];
        let mut project = prepared.project().clone();
        for item in &mut project.modules[0].items {
            if let ScalarItem::Binding(binding) = item {
                let crate::ScalarExpression::Call {
                    receiver,
                    name,
                    overload_selection,
                    ..
                } = &mut binding.value
                else {
                    panic!("call initializer");
                };
                *receiver = Some("not_a_namespace".into());
                *name = "not_a_callable".into();
                *overload_selection = None;
            }
        }
        let region = prepared.initialization_region(0).unwrap();
        let changed = emit_initializer_test_input(&build, &project, region);
        for (expected, actual) in baseline.into_iter().zip(changed) {
            let expected = expected.unwrap().to_text();
            let actual = actual.unwrap().to_text();
            assert_eq!(expected, actual, "{layout:?}");
            for argument in [11, 22, 33, 44, 55] {
                assert!(actual.contains(&format!("(i32 {argument})")), "{actual}");
            }
            assert!(actual.contains("sext i32"), "{actual}");
            assert!(actual.contains("(i1 true)"), "{actual}");
        }
    }
}

#[test]
fn prepared_initializer_preserves_unsupported_indirect_call_diagnostics() {
    let text = "%%start\ni32() direct = fn { 11 };\ni32() indirect = direct;\ni32 result = indirect();\n%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let mut project = prepared.project().clone();
        let module = &mut project.modules[0];
        let ScalarItem::Binding(binding) = &mut module.items[1] else {
            panic!("indirect binding");
        };
        binding.declared_type = ScalarType::I32;
        binding.receivers[0].ty = ScalarType::I32;
        binding.value = crate::ScalarExpression::Integer {
            value: 0.into(),
            span: binding.span,
        };
        let [single, project] = emit_initializer_test_input(
            &build,
            &project,
            prepared.initialization_region(0).unwrap(),
        );
        assert_eq!(single.err().unwrap(), "unknown LLVM callable indirect",);
        let source = &prepared.project().modules[0].source;
        assert_eq!(
            project.err().unwrap(),
            format!(
                "unknown LLVM callable {}",
                project_function_name(source, "indirect")
            ),
        );
    }
}

#[test]
fn prepared_initializer_missing_row_is_rejected_by_both_emitters() {
    let text = "%%start\ni32(i32) echo = fn(value) { value };\ni32 result = echo(11);\n%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        let mut region = prepared.initialization_region(0).unwrap().clone();
        for result in emit_initializer_test_input(&build, prepared.project(), &region) {
            assert!(result.is_ok());
        }
        region.remove_only_call_target();
        let start = text.find("echo(11)").unwrap();
        let expected = format!(
            "internal error: missing initializer call target in {:?} at {start}..{} (occurrence 0)",
            region.source,
            start + "echo(11)".len(),
        );
        for result in emit_initializer_test_input(&build, prepared.project(), &region) {
            assert_eq!(
                result
                    .err()
                    .expect("missing selected row must fail emission"),
                expected,
                "{layout:?}"
            );
        }
    }
}

#[test]
fn prepared_initializer_member_authority_on_both_emitters_and_layouts() {
    use crate::ScalarExpression as Expr;
    let text = "%%start
struct Record { u8 small; i32 signed_value; f32 floating; }
struct Boxed { u8 payload; }
enum Mode { waiting; ready; }
Record data = { .small = 200; .signed_value = -7; .floating = 1.5; };
Mode status = Mode.ready;
Boxed wrapped = { .payload = unsafe { data.small }; };
bool comparison = data.small < 201;
u16 widened = core.int_extend<u16>(data.small);
u32 bits = core.bitcast<u32>(data.signed_value);
f64 extended = core.float_extend<f64>(data.floating);
%%end";
    fn mutate(expr: &mut Expr) {
        match expr {
            Expr::Member {
                receiver,
                name,
                enum_tag,
                ..
            } => {
                *receiver = "decoy_receiver".into();
                *name = "decoy_member".into();
                *enum_tag = Some(99);
            }
            Expr::StructLiteral { fields, .. } => {
                for field in fields {
                    mutate(&mut field.value);
                }
            }
            Expr::Block(block) => {
                for item in &mut block.items {
                    if let crate::ScalarBlockItem::Expression(expr) = item {
                        mutate(expr);
                    }
                }
            }
            Expr::Binary { left, right, .. } => {
                mutate(left);
                mutate(right);
            }
            Expr::Call { arguments, .. } => {
                for argument in arguments {
                    mutate(argument);
                }
            }
            _ => {}
        }
    }
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        let region = prepared.initialization_region(0).unwrap();
        let baseline = emit_initializer_test_input(&build, prepared.project(), region);
        let mut mutated = prepared.project().clone();
        for item in &mut mutated.modules[0].items {
            if let ScalarItem::Binding(binding) = item {
                mutate(&mut binding.value);
            }
        }
        for (expected, changed) in baseline
            .into_iter()
            .zip(emit_initializer_test_input(&build, &mutated, region))
        {
            let expected = expected.unwrap().to_text();
            assert_eq!(changed.unwrap().to_text(), expected);
            for fragment in ["icmp ult i8", "zext i8", "fpext float", "store i32 1"] {
                assert!(expected.contains(fragment), "{fragment}: {expected}");
            }
        }
        for (remove_type, fact) in [(false, "identity"), (true, "type")] {
            let mut corrupt = region.clone();
            let (span, ordinal) = corrupt.remove_first_member_fact(remove_type);
            let start = (text.find("Mode.ready").unwrap() + "Mode.".len()) as u32;
            assert_eq!(span, ByteSpan::new(start, start + 5));
            let expected = format!("internal error: missing initializer member {fact} in {:?} at {start}..{} (occurrence {ordinal})", region.source, start + 5);
            for result in emit_initializer_test_input(&build, &mutated, &corrupt) {
                assert_eq!(result.unwrap_err(), expected);
            }
        }
    }
}

#[test]
fn prepared_initializer_namespace_member_uses_selected_storage_on_both_layouts() {
    let root_text = "%%start\nmath = namespace package \"math.w\";\ni32 result = math.value;\nstruct Boxed { i32 field; }\nBoxed nested = { .field = math.value; };\n%%end";
    let source = |path: &str| {
        SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into())
    };
    let main = source("main.w");
    let math = source("math.w");
    let declarations = |source, text: &str| {
        let parsed = parse_source(source, text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let root = declarations(main.clone(), root_text);
        let namespace = root.namespaces().next().unwrap();
        let binding = ScalarNamespaceBinding {
            binding: namespace.binding.clone(),
            span: namespace.span,
            target: math.clone(),
        };
        let prepared = prepare_scalar_project(
            vec![
                (root, vec![binding]),
                (
                    declarations(math.clone(), "%%start\ni32 value = 7;\n%%end"),
                    Vec::new(),
                ),
            ],
            vec![main.clone(), math.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap();
        let build = analyze_scalar_build(&prepared);
        let baseline = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        assert!(
            baseline.contains(&format!(
                "load i32, ptr @{}",
                project_global_name(&math, "value")
            )),
            "{baseline}"
        );
        let mut mutated = prepared.project().clone();
        for item in &mut mutated.modules[0].items[1..] {
            let ScalarItem::Binding(binding) = item else {
                panic!("initializer binding")
            };
            let expression = match &mut binding.value {
                crate::ScalarExpression::StructLiteral { fields, .. } => &mut fields[0].value,
                expression => expression,
            };
            let crate::ScalarExpression::Member {
                receiver,
                name,
                enum_tag,
                ..
            } = expression
            else {
                panic!("namespace member")
            };
            *receiver = "decoy_receiver".into();
            *name = "decoy_member".into();
            *enum_tag = Some(99);
        }
        let input = super::GenericInitializerInput::PreparedRows(&prepared, &build);
        let emit = |region: &crate::scalar::control::ModuleInitializationRegion| {
            super::emit_project_llvm(
                &mutated,
                &|module| {
                    if module == 0 {
                        Some(region)
                    } else {
                        prepared.initialization_region(module)
                    }
                },
                input,
                &|reservations| build.aggregate(reservations),
                &|module, item, arm, _| build.reference_cfg(module, item, arm),
                None,
                super::PartitionMetadata::Full,
                &[],
            )
        };
        let region = prepared.initialization_region(0).unwrap();
        assert_eq!(emit(region).unwrap().to_text(), baseline);
        let mut corrupt = region.clone();
        let (span, ordinal) = corrupt.remove_first_member_fact(false);
        let start = (root_text.find("math.value").unwrap() + "math.".len()) as u32;
        assert_eq!(span, ByteSpan::new(start, start + 5));
        assert_eq!(emit(&corrupt).unwrap_err(), format!("internal error: missing initializer member identity in {main:?} at {start}..{} (occurrence {ordinal})", start + 5));
    }
}

#[test]
fn prepared_initializer_emits_canonical_binding_and_block_outputs() {
    use crate::ScalarExpression;

    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let parsed = parse_source(
        source.clone(),
        "%%start
i32(i32) echo = fn(value) { value };
i32 first, i32 second = echo(11) + 1, echo(22);
i32 nested = unsafe { echo(33) };
%%end"
            .into(),
        &[],
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(
                derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),
                Vec::new(),
            )],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let original = [
            emit_scalar_build_single_module_llvm(&build)
                .unwrap()
                .to_text(),
            emit_scalar_build_project_llvm(&build).unwrap().to_text(),
        ];

        let mut project = prepared.project().clone();
        let module = &mut project.modules[0];
        let [_, ScalarItem::Binding(binding), ScalarItem::Binding(nested)] =
            module.items.as_mut_slice()
        else {
            panic!("expected function and two bindings");
        };
        let ScalarExpression::Block(block) = &mut nested.value else {
            panic!("expected initializer block");
        };
        for mirror in [
            &mut binding.output_values[0],
            &mut block.final_output_values[0],
        ] {
            mirror.value = ScalarExpression::Integer {
                value: 99.into(),
                span: mirror.span,
            };
        }

        let region = prepared.initialization_region(0).unwrap();
        let input = super::GenericInitializerInput::PreparedRows(build.prepared(), &build);
        let emitted = [
            super::emit_single_module_llvm(
                &source,
                &module.items,
                &module.inferred_storage,
                region,
                &module.structs,
                &module.layouts,
                target_layout,
                input,
                &|reservations| build.aggregate(reservations),
                &|item, arm, _| build.reference_cfg(0, item, arm),
                super::PartitionMetadata::Full,
                &[],
            )
            .unwrap()
            .to_text(),
            super::emit_project_llvm(
                &project,
                &|_| Some(region),
                input,
                &|reservations| build.aggregate(reservations),
                &|module, item, arm, _| build.reference_cfg(module, item, arm),
                None,
                super::PartitionMetadata::Full,
                &[],
            )
            .unwrap()
            .to_text(),
        ];
        for (route, (original, emitted)) in original.iter().zip(&emitted).enumerate() {
            for argument in [11, 22, 33] {
                assert!(
                    original.contains(&format!("(i32 {argument})")),
                    "{original}"
                );
            }
            assert_eq!(emitted, original, "{target_layout:?}, route {route}");
        }
    }
}

#[test]
fn prepared_initializer_emits_generic_runtime_array_length_on_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\ngeneric T;\nT(T) echo = fn(value) { value };\n\
                u8 initial = echo<u8>(1);\n\
                u8[echo<u64>(2)] module_bytes;\n%%end";
    let parsed = parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let mut failures = Vec::new();
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(
                derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),
                Vec::new(),
            )],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for (route, result) in [
            ("single", emit_scalar_build_single_module_llvm(&build)),
            ("project", emit_scalar_build_project_llvm(&build)),
        ] {
            match result {
                Ok(llvm) => {
                    let ir = llvm.to_text();
                    assert!(ir.contains("call i64 @"), "{target_layout:?} {route}: {ir}");
                    assert!(ir.contains("(i64 2)"), "{target_layout:?} {route}: {ir}");
                }
                Err(error) => failures.push(format!("{target_layout:?} {route}: {error}")),
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn prepared_project_initializer_shares_specialization_across_aliases() {
    let source = |path: &str| {
        SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into())
    };
    let root = source("src/main.w");
    let library = source("src/library.w");
    let main = parse_source(
        root.clone(),
        "%%start
left = namespace package \"library.w\";
right = namespace package \"library.w\";
u64 first = left.echo<u64>(1);
u8[right.echo<u64>(2)] bytes;
%%end"
            .into(),
        &[],
    );
    let implementation = parse_source(
        library.clone(),
        "%%start\ngeneric T;\nT(T) echo = fn(value) { value };\n%%end".into(),
        &[],
    );
    assert!(main.diagnostics.is_empty(), "{:?}", main.diagnostics);
    assert!(
        implementation.diagnostics.is_empty(),
        "{:?}",
        implementation.diagnostics,
    );
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let declarations = derive_scalar_declarations_from_cst(main.result.canonical_cst());
        let namespaces = declarations
            .namespaces()
            .map(|namespace| ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: library.clone(),
                span: namespace.binding_span,
            })
            .collect();
        let prepared = prepare_scalar_project(
            vec![
                (declarations, namespaces),
                (
                    derive_scalar_declarations_from_cst(implementation.result.canonical_cst()),
                    Vec::new(),
                ),
            ],
            vec![root.clone(), library.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        let ir = emit_scalar_build_project_llvm(&build)
            .expect("qualified generic initializer emission")
            .to_text();
        let symbol = super::generic_specialization_name(
            &project_function_name(&library, "echo"),
            &[ScalarType::U64],
        );
        assert_eq!(
            ir.matches(&format!("define i64 @{symbol}(")).count(),
            1,
            "{ir}"
        );
        for argument in [1, 2] {
            assert!(
                ir.contains(&format!("call i64 @{symbol}(i64 {argument})")),
                "{ir}"
            );
        }
    }
}

#[test]
fn checked_aggregate_reads_materialize_sized_values_on_both_targets_and_pipelines() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct copy Point { u8 first; u32 second; }\n*Point(*Point) forward = fn(value) { value };\nu32(*Point) read = fn(value) { u32 field = (*value).second; Point copied_point = *value; copied_point.second + field };\nu8(*(u8[2])) read_array = fn(value) { u8[2] copied_bytes = *value; u8 item = copied_bytes[0]; copied_bytes[1] + item };\nPoint sample = { .first = 3; .second = 8; };\n*Point checked = &sample;\nu32 result = read(forward(checked));\nu8[2] bytes = [4, 5];\n*(u8[2]) array = &bytes;\nu8 array_result = read_array(array);\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            assert!(fixed_aggregate_move_count(&llvm, "%value3", 8) != 0, "{llvm}");
            assert!(fixed_aggregate_move_count(&llvm, "%value2", 2) != 0, "{llvm}");
            assert!(
                llvm.contains("getelementptr inbounds i8, ptr %value2, i8 4"),
                "{llvm}"
            );
            assert!(
                !llvm.contains("inttoptr"),
                "{llvm}"
            );
            assert!(
                llvm.contains("call void @__wosy_core_system_panic"),
                "{llvm}"
            );
            assert!(!llvm.contains("alloca ptr, align 1"), "{llvm}");
        }
    }
}

#[test]
fn checked_aggregate_return_reads_in_caller_on_both_targets_and_pipelines() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct copy Point { u8 first; u32 second; }\n*Point() make = fn { Point local = { .first = 3; .second = 8; }; &local };\n*(u8[2])() make_array = fn { u8[2] local = [4, 5]; &local };\nu32() read = fn { *Point result = make(); u32 field = (*result).second; Point whole = *result; whole.second + field };\nu8() read_array = fn { *(u8[2]) result = make_array(); u8[2] whole = *result; whole[0] + whole[1] };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            assert!(fixed_aggregate_move_count(&llvm, "%result2", 8) != 0, "{llvm}");
            assert!(fixed_aggregate_move_count(&llvm, "%result1", 2) != 0, "{llvm}");
            assert!(
                return_result_move_count(&llvm, 2) != 0,
                "{llvm}"
            );
        }
    }
}

#[test]
fn validated_return_origins_materialize_local_pointees_and_forward_existing_owners() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct copy Point { u8 value; }\nstruct Payload { u8 value; }\n*u8(u8) scalar = fn(v) { unsafe { &v } };\n*Point() make_point = fn { Point local = { .value = 3; }; &local };\n*(u8[2])() make_array = fn { u8[2] local = [4, 5]; &local };\n*!Payload() make_payload = fn { Payload local = { .value = 6; }; &!local };\n*!(Payload[2])() make_payloads = fn { Payload[2] local = [{ .value = 7; }, { .value = 8; }]; &!local };\n*Point() forward = fn { make_point() };\n(*u8, *Point)() pair = fn { u8 first = 9; Point second = { .value = 10; }; &first, &second };\n*u8(*u8) borrow = fn(v) { v };\n*u8() empty = fn { null };\nunit() caller = fn { *Point held = forward(); Point read = *held; read.value; };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            assert!(llvm.contains("return_result_value = load i8"), "{llvm}");
            assert_eq!(return_result_move_count(&llvm, 1), 3, "{llvm}");
            assert_eq!(return_result_move_count(&llvm, 2), 2, "{llvm}");
            assert_eq!(
                llvm.matches("call void @__wosy_core_free(ptr %return_result_owner)")
                    .count(),
                1,
                "{llvm}"
            );
        }
    }
}

#[test]
fn invalid_checked_return_escape_is_diagnosed_before_llvm_on_both_layouts() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct Payload { u8 value; }\n*Payload() escape = fn { Payload local = { .value = 1; }; *Payload held = &local; Payload moved = local; moved; held };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        for diagnostics in [&single.diagnostics, &project.diagnostics] {
            assert!(
                diagnostics.iter().any(|diagnostic| {
                    diagnostic.code == "B0003"
                        && diagnostic.labels[0].span.range.start
                            == text.rfind("held };").unwrap() as u32
                        && diagnostic.labels.iter().any(|label| {
                            label.span.range.start == text.find("&local").unwrap() as u32
                        })
                }),
                "{diagnostics:?}"
            );
        }
    }
}

#[test]
fn fresh_or_null_checked_return_releases_only_live_caller_allocation() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct copy Point { u8 value; }\n*Point(bool) choose = fn(flag) { Point sample = { .value = 1; }; if (flag) { &sample } else { null } };\nunit() caller = fn { *Point result = choose(true); if (result != null) { Point value = *result; value.value; }; };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            assert!(
                llvm.contains("return_result_release_live = icmp ne"),
                "{llvm}"
            );
            assert!(llvm.contains("return_result_release.next"), "{llvm}");
        }
    }
}

fn checked_owner_bit(ir: &str, position: usize) -> Option<&str> {
    let slot = format!("ptr %checked_return_owner_{position},");
    for line in ir.lines() {
        let Some((receipt, load)) = line.trim().split_once(" = load { i1, ptr, ptr, ptr }, ") else {
            continue;
        };
        if !load.starts_with(&slot) {
            continue;
        }
        let extraction = format!("extractvalue {{ i1, ptr, ptr, ptr }} {receipt}, 0");
        if let Some(name) = ir.lines().find_map(|line| {
            let (name, instruction) = line.trim().split_once(" = ")?;
            (instruction == extraction).then_some(name)
        }) {
            return Some(name);
        }
    }
    None
}

#[test]
fn mixed_fresh_and_borrowed_return_materializes_only_fresh_branch() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct copy Point { u8 value; }\n*Point(*Point, bool) choose = fn(input, flag) { Point local = { .value = 1; }; if (flag) { &local } else { input } };\n*Point(*Point, bool) forward = fn(input, flag) { choose(input, flag) };\nunit() caller = fn { Point outside = { .value = 2; }; *Point borrowed = &outside; *Point fresh = forward(borrowed, true); Point first = *fresh; *Point same = forward(borrowed, false); Point second = *same; first.value; second.value; };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            assert_eq!(
                return_result_move_count(&llvm, 1),
                1,
                "{llvm}"
            );
            assert!(llvm.contains("return_owner_0 = phi i1"), "{llvm}");
            assert!(checked_owner_bit(&llvm, 0).is_some(), "{llvm}");
            assert!(llvm.contains("return_result_owned = and i1"), "{llvm}");
        }
    }
}

#[test]
fn mixed_multi_output_checked_returns_transfer_each_owner_independently() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct copy Point { u8 value; }\n(*Point, *Point)(*Point, *Point, bool, bool) choose = fn(left, right, flag, nullable) { Point local_left = { .value = 11; }; Point local_right = { .value = 22; }; if (flag) { &local_left, right } else { if (nullable) { left, null } else { left, &local_right } } };\n(*Point, *Point)(*Point, *Point, bool, bool) forward = fn(left, right, flag, nullable) { *Point from_left, *Point from_right = choose(left, right, flag, nullable); from_left, from_right };\nunit() caller = fn { Point base_left = { .value = 3; }; Point base_right = { .value = 4; }; *Point first_left, *Point first_right = forward(&base_left, &base_right, true, false); Point sample_one = *first_left; Point sample_two = *first_right; *Point second_left, *Point second_right = forward(&base_left, &base_right, false, false); Point sample_three = *second_left; Point sample_four = *second_right; *Point third_left, *Point third_right = forward(&base_left, &base_right, false, true); Point sample_five = *third_left; if (sample_one.value != 11 || sample_two.value != 4 || sample_three.value != 3 || sample_four.value != 22 || sample_five.value != 3 || third_right != null || base_left.value != 3 || base_right.value != 4) { core.system_panic(); }; };\ncaller();\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            for position in 0..2 {
                assert!(
                    llvm.contains(&format!("return_owner_{position} = phi i1")),
                    "{llvm}"
                );
                assert!(
                    llvm.contains(&format!("checked_return_owner_{position}")),
                    "{llvm}"
                );
                assert!(
                    checked_owner_bit(&llvm, position).is_some(),
                    "{llvm}"
                );
            }
            assert_eq!(
                llvm.matches(" = and i1 %return_result_release_live")
                    .count(),
                6,
                "{llvm}"
            );
            assert_eq!(
                llvm.matches("call void @__wosy_core_free(ptr %return_result_owner")
                    .count(),
                6,
                "{llvm}"
            );
        }
    }
}

#[test]
fn joined_local_and_forwarded_checked_assignment_returns_by_runtime_owner() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct copy Point { u8 value; }\n*Point(bool) allocate = fn(flag) { Point local = { .value = 22; }; if (flag) { &local } else { null } };\n*Point(bool, bool) choose = fn(local, external) { *Point result = null; if (local) { Point owned = { .value = 11; }; result = &owned; }; if (external) { result = allocate(true); }; result };\n*Point(*Point, bool, bool) choose_borrow = fn(input, local, borrowed) { *Point result = null; if (local) { Point owned = { .value = 44; }; result = &owned; }; if (borrowed) { result = input; }; result };\nunit() caller = fn { *Point first = choose(true, false); Point one = *first; *Point second = choose(false, true); Point two = *second; *Point absent = choose(false, false); Point outside = { .value = 33; }; *Point local = choose_borrow(&outside, true, false); Point three = *local; *Point borrowed = choose_borrow(&outside, false, true); Point four = *borrowed; *Point replaced = choose_borrow(&outside, true, true); Point five = *replaced; *Point empty = choose_borrow(&outside, false, false); if (one.value != 11 || two.value != 22 || absent != null || three.value != 44 || four.value != 33 || five.value != 33 || empty != null || outside.value != 33) { core.system_panic(); }; };\ncaller();\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            assert!(llvm.contains("return_result_owned"), "{llvm}");
            assert!(checked_owner_bit(&llvm, 0).is_some(), "{llvm}");
        }
    }
}

#[test]
fn joined_assignment_previous_values_are_captured_before_group_writes_on_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct copy Point { u8 value; }\n(*Point, *Point)(*Point, bool, bool) choose = fn(input, local, borrowed) { *Point left = null; *Point right = null; u8 marker = 0; *!u8 marker_writer = &!marker; if (local) { Point first = { .value = 11; }; Point second = { .value = 22; }; left, right, *marker_writer = &first, &second, 3; }; if (borrowed) { left, right, *marker_writer = input, input, 4; }; marker_writer; left, right };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).unwrap().to_text(),
            emit_scalar_project_llvm(&project).unwrap().to_text(),
        ] {
            let lines = llvm.lines().collect::<Vec<_>>();
            let owners = lines
                .iter()
                .enumerate()
                .filter(|(_, line)| {
                    line.contains("joined_previous_owner") && line.contains(" = load i1,")
                })
                .collect::<Vec<_>>();
            let addresses = lines
                .iter()
                .enumerate()
                .filter(|(_, line)| {
                    line.contains("joined_previous_address")
                        && line.contains(" = load ptr,")
                })
                .collect::<Vec<_>>();
            assert_eq!(owners.len(), 4, "{llvm}");
            assert_eq!(addresses.len(), 4, "{llvm}");
            let selectors = lines
                .iter()
                .enumerate()
                .filter(|(_, line)| {
                    if !line.contains(" = load ptr, ptr %marker_writer,") {
                        return false;
                    }
                    let value = line.split_whitespace().next().unwrap();
                    lines.iter().any(|candidate| {
                        candidate.contains(&format!("call void @__wosy_std_check_non_null_address(ptr {value})"))
                    })
                })
                .collect::<Vec<_>>();
            assert_eq!(selectors.len(), 2, "{llvm}");
            for group in 0..2 {
                let first_capture = owners[2 * group].0;
                let last_capture = addresses[2 * group + 1].0;
                let rhs_loads = lines
                    .iter()
                    .enumerate()
                    .filter(|(index, line)| {
                        *index < first_capture
                            && line.contains(" = load ptr, ptr %assignment_value")
                    })
                    .collect::<Vec<_>>();
                assert!(rhs_loads.len() >= 2, "{llvm}");
                assert!(rhs_loads[rhs_loads.len() - 1].0 < first_capture, "{llvm}");
                let (selector_index, selector_line) = selectors[group];
                let selector_value = selector_line.split_whitespace().next().unwrap();
                let destination = lines
                    .iter()
                    .enumerate()
                    .find(|(_, line)| {
                        line.contains(&format!("call void @__wosy_std_check_non_null_address(ptr {selector_value})"))
                    })
                    .expect("retained projected destination");
                assert!(rhs_loads[rhs_loads.len() - 1].0 < selector_index, "{llvm}");
                assert!(
                    selector_index < destination.0 && destination.0 < first_capture,
                    "{llvm}"
                );
                assert!(owners[2 * group].0 < addresses[2 * group].0, "{llvm}");
                assert!(addresses[2 * group].0 < owners[2 * group + 1].0, "{llvm}");
                assert!(owners[2 * group + 1].0 < last_capture, "{llvm}");
                let mut prior_write = last_capture;
                for (position, name) in ["left", "right"].into_iter().enumerate() {
                    let (owner_index, owner_line) = owners[2 * group + position];
                    let (address_index, address_line) = addresses[2 * group + position];
                    assert!(
                        owner_line.contains(&format!(", ptr %{name}_return_owner,")),
                        "{llvm}"
                    );
                    assert!(address_line.contains(&format!(", ptr %{name},")), "{llvm}");
                    let owner = owner_line.split_whitespace().next().unwrap();
                    let address = address_line.split_whitespace().next().unwrap();
                    let different = lines
                        .iter()
                        .enumerate()
                        .find(|(_, line)| {
                            line.contains("joined_owner_replaced")
                                && line.contains(&format!("icmp ne ptr {address},"))
                        })
                        .expect("replacement predicate");
                    let live = lines
                        .iter()
                        .enumerate()
                        .find(|(_, line)| {
                            line.contains("joined_previous_live")
                                && line.contains(&format!("icmp ne ptr {address}, null"))
                        })
                        .expect("previous live predicate");
                    assert!(last_capture < different.0, "{llvm}");
                    assert!(prior_write < different.0, "{llvm}");
                    assert!(
                        address_index < live.0 && owner_index < different.0,
                        "{llvm}"
                    );
                    let different_value = different.1.split_whitespace().next().unwrap();
                    let live_value = live.1.split_whitespace().next().unwrap();
                    let owned = lines
                        .iter()
                        .enumerate()
                        .find(|(_, line)| {
                            line.contains(&format!("and i1 {owner}, {different_value}"))
                        })
                        .expect("previous-owned predicate");
                    let owned_value = owned.1.split_whitespace().next().unwrap();
                    let release = lines
                        .iter()
                        .enumerate()
                        .find(|(_, line)| {
                            line.contains(&format!("and i1 {owned_value}, {live_value}"))
                        })
                        .expect("release predicate");
                    let release_value = release.1.split_whitespace().next().unwrap();
                    let branch = lines
                        .iter()
                        .enumerate()
                        .find(|(_, line)| line.contains(&format!("br i1 {release_value},")))
                        .expect("conditional release");
                    assert!(last_capture < branch.0, "{llvm}");
                    let pointer_value = address;
                    let free = lines
                        .iter()
                        .enumerate()
                        .find(|(_, line)| {
                            line.contains(&format!(
                                "call void @__wosy_core_free(ptr {pointer_value})"
                            ))
                        })
                        .expect("previous owner free");
                    assert!(branch.0 < free.0, "{llvm}");
                    let owner_write = lines
                        .iter()
                        .enumerate()
                        .find(|(index, line)| {
                            *index > branch.0
                                && line.contains("store i1 ")
                                && line.contains(&format!(", ptr %{name}_return_owner,"))
                        })
                        .expect("ordered owner install");
                    let value_write = lines
                        .iter()
                        .enumerate()
                        .find(|(index, line)| {
                            *index > owner_write.0
                                && line.contains("store ptr ")
                                && line.contains(&format!(", ptr %{name},"))
                        })
                        .expect("ordered checked-address install");
                    assert!(
                        last_capture < owner_write.0 && owner_write.0 < value_write.0,
                        "{llvm}"
                    );
                    prior_write = value_write.0;
                }
            }
        }
    }
}

#[test]
fn move_only_checked_aggregate_is_consumed_as_one_sized_value() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct Payload { u8 value; }\nunit(Payload) consume = fn(item) { *!Payload writer = &!item; u8 prior = (*writer).value; Payload taken = *writer; prior; taken; };\nunit(Payload[2]) consume_array = fn(items) { *!(Payload[2]) writer = &!items; Payload[2] taken = *writer; taken; };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            assert!(fixed_aggregate_move_count(&llvm, "%writer3", 1) != 0, "{llvm}");
            assert!(fixed_aggregate_move_count(&llvm, "%writer2", 2) != 0, "{llvm}");
            assert!(
                !llvm.contains("call void @__wosy_core_free(ptr %writer"),
                "{llvm}"
            );
        }
    }
}

#[test]
fn joined_group_transfer_does_not_release_the_address_transferred_to_left() {
    fn release_on_owned_distinct_live_path(
        value: &str,
        definitions: &BTreeMap<String, String>,
        previous_owner: &str,
        different: &str,
        live: &str,
        transferred_owner: &str,
    ) -> bool {
        if value == previous_owner
            || value == different
            || value == live
            || value == transferred_owner
            || value == "true"
        {
            return true;
        }
        if value == "false" {
            return false;
        }
        if let Some(operands) = definitions[value].strip_prefix("xor i1 ") {
            let (left, right) = operands.split_once(", ").unwrap();
            return release_on_owned_distinct_live_path(
                left,
                definitions,
                previous_owner,
                different,
                live,
                transferred_owner,
            ) ^ release_on_owned_distinct_live_path(
                right,
                definitions,
                previous_owner,
                different,
                live,
                transferred_owner,
            );
        }
        let operands = definitions[value]
            .strip_prefix("and i1 ")
            .expect("release conjunction");
        let (left, right) = operands.split_once(", ").unwrap();
        release_on_owned_distinct_live_path(
            left,
            definitions,
            previous_owner,
            different,
            live,
            transferred_owner,
        ) && release_on_owned_distinct_live_path(
            right,
            definitions,
            previous_owner,
            different,
            live,
            transferred_owner,
        )
    }

    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct copy Point { u8 value; }\n(*Point, *Point)(*Point, bool, bool, bool) choose = fn(input, local, borrowed, transfer) { *Point left = null; *Point right = null; if (local) { Point first = { .value = 11; }; Point second = { .value = 22; }; left, right = &first, &second; }; if (borrowed) { left, right = input, input; }; if (transfer) { left, right = right, input; }; left, right };\nunit() caller = fn { Point outside = { .value = 33; }; *Point first, *Point second = choose(&outside, true, false, true); Point one = *first; Point two = *second; one; two; };\ncaller();\n%%end";
    let mut unsafe_routes = Vec::new();
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for (route, llvm) in [
            (
                "standalone",
                emit_scalar_llvm(&single)
                    .expect("accepted standalone emission")
                    .to_text(),
            ),
            (
                "project",
                emit_scalar_project_llvm(&project)
                    .expect("accepted project emission")
                    .to_text(),
            ),
        ] {
            let lines = llvm
                .lines()
                .skip_while(|line| !line.starts_with("define { ptr, ptr } @"))
                .take_while(|line| *line != "}")
                .collect::<Vec<_>>();
            assert!(!lines.is_empty(), "{llvm}");
            let definitions = lines
                .iter()
                .filter_map(|line| {
                    line.split_once(" = ").map(|(name, expression)| {
                        (
                            name.split_whitespace().next().unwrap().to_owned(),
                            expression.to_owned(),
                        )
                    })
                })
                .collect::<BTreeMap<_, _>>();
            let (owner_index, owner_line) = lines
                .iter()
                .enumerate()
                .filter(|(_, line)| {
                    line.contains("joined_previous_owner")
                        && line.contains(" = load i1, ptr %right_return_owner,")
                })
                .last()
                .expect("captured previous right owner");
            let (address_index, address_line) = lines
                .iter()
                .enumerate()
                .filter(|(_, line)| {
                    line.contains("joined_previous_address")
                        && line.contains(" = load ptr, ptr %right,")
                })
                .last()
                .expect("captured previous right address");
            let owner = owner_line.split_whitespace().next().unwrap();
            let address = address_line.split_whitespace().next().unwrap();
            let (left_write, left_store) = lines
                .iter()
                .enumerate()
                .filter(|(_, line)| {
                    line.contains("store ptr ") && line.contains(", ptr %left,")
                })
                .last()
                .expect("transferred right payload installed in left");
            let replacement_value = left_store
                .split_once("store ptr ")
                .unwrap()
                .1
                .split(',')
                .next()
                .unwrap();
            let replacement_slot = definitions[replacement_value]
                .strip_prefix("load ptr, ptr ")
                .unwrap()
                .split(',')
                .next()
                .unwrap();
            let (rhs_store, rhs_line) = lines
                .iter()
                .enumerate()
                .filter(|(index, line)| {
                    *index < owner_index
                        && line.contains("store ptr ")
                        && line.contains(&format!(", ptr {replacement_slot},"))
                })
                .last()
                .expect("staged right payload");
            let right_value = rhs_line
                .split_once("store ptr ")
                .unwrap()
                .1
                .split(',')
                .next()
                .unwrap();
            assert!(
                definitions[right_value].starts_with("load ptr, ptr %right,"),
                "{llvm}"
            );
            assert!(
                rhs_store < owner_index && owner_index < address_index,
                "{llvm}"
            );
            assert!(
                lines[rhs_store + 1..address_index]
                    .iter()
                    .all(|line| !(line.contains("store ") && line.contains(", ptr %right,"))),
                "right address changed before capture: {llvm}"
            );
            let (source_owner_read, source_owner_line) = lines
                .iter()
                .enumerate()
                .filter(|(_, line)| {
                    line.contains("joined_assignment_owned")
                        && line.contains(" = load i1, ptr %right_return_owner,")
                })
                .last()
                .expect("joined RHS owner transfer");
            let source_owner = source_owner_line.split_whitespace().next().unwrap();
            let left_owner_write = lines
                .iter()
                .position(|line| {
                    line.contains(&format!("store i1 {source_owner}, ptr %left_return_owner,"))
                })
                .expect("left receives right ownership");
            let source_clear = lines
                .iter()
                .enumerate()
                .filter(|(index, line)| {
                    *index < left_write && line.contains("store i1 false, ptr %right_return_owner,")
                })
                .last()
                .expect("source owner clear")
                .0;
            assert!(
                source_owner_read < rhs_store && source_owner_read < owner_index,
                "{llvm}"
            );
            assert!(
                address_index < source_clear
                    && source_clear < left_owner_write
                    && left_owner_write < left_write,
                "{llvm}"
            );
            assert!(
                lines[source_owner_read + 1..owner_index]
                    .iter()
                    .all(|line| !(line.contains("store ")
                        && line.contains(", ptr %right_return_owner,"))),
                "right owner changed before capture: {llvm}"
            );
            let different = lines
                .iter()
                .find(|line| {
                    line.contains("joined_owner_replaced")
                        && line.contains(&format!("icmp ne ptr {address},"))
                })
                .expect("old right versus distinct input comparison");
            let different_value = different.split_whitespace().next().unwrap();
            let new_right = different
                .split_once(&format!("icmp ne ptr {address}, "))
                .unwrap()
                .1;
            let input_slot = definitions[new_right]
                .strip_prefix("load ptr, ptr ")
                .unwrap()
                .split(',')
                .next()
                .unwrap();
            let input_store = lines
                .iter()
                .enumerate()
                .filter(|(index, line)| {
                    *index < owner_index
                        && line.contains(&format!(", ptr {input_slot},"))
                        && line.contains("store ptr ")
                })
                .last()
                .expect("staged distinct input")
                .1;
            let input_value = input_store
                .split_once("store ptr ")
                .unwrap()
                .1
                .split(',')
                .next()
                .unwrap();
            assert!(
                definitions[input_value].starts_with("load ptr, ptr %input"),
                "{llvm}"
            );
            let live = lines
                .iter()
                .find(|line| {
                    line.contains("joined_previous_live")
                        && line.contains(&format!("icmp ne ptr {address}, null"))
                })
                .expect("old right live predicate");
            let live_value = live.split_whitespace().next().unwrap();
            let owned = lines
                .iter()
                .find(|line| {
                    line.contains(" = and i1 ") && line.ends_with(&format!(", {different_value}"))
                })
                .expect("captured right owner release input");
            let owned_value = owned.split_whitespace().next().unwrap();
            let release = lines
                .iter()
                .find(|line| line.contains(&format!("and i1 {owned_value}, {live_value}")))
                .expect("right replacement release predicate");
            let release_value = release.split_whitespace().next().unwrap();
            let branch = lines
                .iter()
                .position(|line| line.contains(&format!("br i1 {release_value},")))
                .expect("right release branch");
            assert!(source_clear < left_write && left_write < branch, "{llvm}");
            let pointer_value = address;
            assert!(
                lines.iter().any(|line| line
                    .contains(&format!("call void @__wosy_core_free(ptr {pointer_value})"))),
                "{llvm}"
            );
            let releases_transferred_address = release_on_owned_distinct_live_path(
                release_value,
                &definitions,
                owner,
                different_value,
                live_value,
                source_owner,
            );
            println!("{layout:?} {route}: validation=accepted emission=accepted; old_right={address} old_owner={owner}; left_payload={replacement_value}; clear_line={source_clear}; release={release_value}; frees_transferred_right={releases_transferred_address}");
            println!(
                "{}\n{}\n{}\n{}\n{}\n{}\n{}\n{}",
                source_owner_line,
                owner_line,
                address_line,
                lines[source_clear],
                lines[left_owner_write],
                left_store,
                release,
                lines[branch]
            );
            if releases_transferred_address {
                unsafe_routes.push(format!("{layout:?} {route}"));
            }
        }
    }
    assert!(unsafe_routes.is_empty(), "right replacement frees the owned address transferred to left on local=true, borrowed=false, transfer=true: {unsafe_routes:?}");
}

#[test]
fn joined_group_crossed_self_and_ordinary_replacements_preserve_owner_authority() {
    fn predicate(
        value: &str,
        definitions: &BTreeMap<String, String>,
        inputs: &BTreeMap<String, bool>,
    ) -> bool {
        if value == "true" {
            return true;
        }
        if value == "false" {
            return false;
        }
        if let Some(value) = inputs.get(value) {
            return *value;
        }
        let expression = &definitions[value];
        if let Some(operands) = expression.strip_prefix("xor i1 ") {
            let (left, right) = operands.split_once(", ").unwrap();
            return predicate(left, definitions, inputs) ^ predicate(right, definitions, inputs);
        }
        let operands = expression
            .strip_prefix("and i1 ")
            .expect("joined release conjunction");
        let (left, right) = operands.split_once(", ").unwrap();
        predicate(left, definitions, inputs) && predicate(right, definitions, inputs)
    }

    for (case, group, destination_order, source_names, expected_owner_bits, expected_releases) in [
        (
            "crossed",
            "left, right = right, left;",
            ["left", "right"],
            ["right", "left"],
            [true, true],
            [false, false],
        ),
        (
            "self_then_transfer",
            "right, left = right, right;",
            ["right", "left"],
            ["right", "right"],
            [false, true],
            [false, true],
        ),
        (
            "ordinary",
            "left, right = input, input;",
            ["left", "right"],
            ["input", "input"],
            [false, false],
            [true, true],
        ),
    ] {
        let source = SourceIdentity::new(
            "project".into(),
            "package".into(),
            "src/main.w".into(),
            "r1".into(),
        );
        let text = format!("%%start\nstruct copy Point {{ u8 value; }}\n(*Point, *Point)(*Point, bool, bool, bool) choose = fn(input, local, borrowed, replace) {{ *Point left = null; *Point right = null; if (local) {{ Point first = {{ .value = 11; }}; Point second = {{ .value = 22; }}; left, right = &first, &second; }}; if (borrowed) {{ left, right = input, input; }}; if (replace) {{ {group} }}; left, right }};\n%%end");
        for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
            let parsed = parse_source(source.clone(), text.clone(), &[]);
            assert!(
                parsed.diagnostics.is_empty(),
                "{case}: {:?}",
                parsed.diagnostics
            );
            let single = derive_scalar_program_with_layout(&parsed.result, layout);
            assert!(
                single.diagnostics.is_empty(),
                "{case}: {:?}",
                single.diagnostics
            );
            let project = validate_scalar_project(ScalarProject::new(
                vec![ScalarModule::from_program(
                    single.program.clone(),
                    Vec::new(),
                )],
                vec![source.clone()],
            ));
            assert!(
                project.diagnostics.is_empty(),
                "{case}: {:?}",
                project.diagnostics
            );
            for (route, llvm) in [
                ("standalone", emit_scalar_llvm(&single).unwrap().to_text()),
                (
                    "project",
                    emit_scalar_project_llvm(&project).unwrap().to_text(),
                ),
            ] {
                let lines = llvm
                    .lines()
                    .skip_while(|line| {
                        !line.starts_with("define { ptr, ptr } @")
                    })
                    .take_while(|line| *line != "}")
                    .collect::<Vec<_>>();
                let definitions = lines
                    .iter()
                    .filter_map(|line| {
                        line.split_once(" = ").map(|(name, expression)| {
                            (
                                name.split_whitespace().next().unwrap().to_owned(),
                                expression.to_owned(),
                            )
                        })
                    })
                    .collect::<BTreeMap<_, _>>();
                let captures = destination_order.map(|name| {
                    let owner = lines
                        .iter()
                        .enumerate()
                        .filter(|(_, line)| {
                            line.contains("joined_previous_owner")
                                && line.contains(&format!(" = load i1, ptr %{name}_return_owner,"))
                        })
                        .last()
                        .unwrap();
                    let address = lines
                        .iter()
                        .enumerate()
                        .filter(|(_, line)| {
                            line.contains("joined_previous_address")
                                && line.contains(&format!(" = load ptr, ptr %{name},"))
                        })
                        .last()
                        .unwrap();
                    (owner, address)
                });
                let last_capture = captures.iter().map(|(_, address)| address.0).max().unwrap();
                let staged_owners = lines
                    .iter()
                    .enumerate()
                    .filter(|(_, line)| {
                        line.contains("joined_assignment_owned") && line.contains(" = load i1,")
                    })
                    .collect::<Vec<_>>();
                assert_eq!(
                    staged_owners.len(),
                    if case == "ordinary" { 0 } else { 2 },
                    "{case} {route}: {llvm}"
                );
                let mut inputs = BTreeMap::new();
                for (_, line) in &staged_owners {
                    inputs.insert(line.split_whitespace().next().unwrap().to_owned(), true);
                }
                let mut prior_write = last_capture;
                let mut released = 0;
                for position in 0..2 {
                    let name = destination_order[position];
                    let source_name = source_names[position];
                    let ((owner_index, owner_line), (address_index, address_line)) =
                        captures[position];
                    let owner = owner_line.split_whitespace().next().unwrap();
                    let address = address_line.split_whitespace().next().unwrap();
                    inputs.insert(owner.to_owned(), true);
                    let (write_index, write) = lines
                        .iter()
                        .enumerate()
                        .filter(|(_, line)| {
                            line.contains("store ptr ")
                                && line.contains(&format!(", ptr %{name},"))
                        })
                        .last()
                        .unwrap();
                    let payload = write
                        .split_once("store ptr ")
                        .unwrap()
                        .1
                        .split(',')
                        .next()
                        .unwrap();
                    let temporary = definitions[payload]
                        .strip_prefix("load ptr, ptr ")
                        .unwrap()
                        .split(',')
                        .next()
                        .unwrap();
                    let (rhs_index, rhs) = lines
                        .iter()
                        .enumerate()
                        .filter(|(index, line)| {
                            *index < owner_index
                                && line.contains("store ptr ")
                                && line.contains(&format!(", ptr {temporary},"))
                        })
                        .last()
                        .unwrap();
                    let source_payload = rhs
                        .split_once("store ptr ")
                        .unwrap()
                        .1
                        .split(',')
                        .next()
                        .unwrap();
                    assert!(
                        definitions[source_payload]
                            .starts_with(&format!("load ptr, ptr %{source_name}")),
                        "{case}: {llvm}"
                    );
                    assert!(
                        rhs_index < owner_index && owner_index < address_index,
                        "{case}: {llvm}"
                    );
                    let owner_writes = lines
                        .iter()
                        .enumerate()
                        .filter(|(index, line)| {
                            *index > last_capture
                                && line.contains("store i1 ")
                                && line.contains(&format!(", ptr %{name}_return_owner,"))
                        })
                        .collect::<Vec<_>>();
                    let expected_clear =
                        case == "crossed" || (case == "self_then_transfer" && name == "right");
                    assert_eq!(
                        owner_writes.len(),
                        if expected_clear { 2 } else { 1 },
                        "{case}: {llvm}"
                    );
                    let install = owner_writes.last().unwrap();
                    let installed_bit = install
                        .1
                        .split_once("store i1 ")
                        .unwrap()
                        .1
                        .split(',')
                        .next()
                        .unwrap();
                    assert_eq!(
                        predicate(installed_bit, &definitions, &inputs),
                        expected_owner_bits[position],
                        "{case} owner {name}: {llvm}"
                    );
                    if case != "ordinary" {
                        let staged = staged_owners[position];
                        assert!(
                            staged
                                .1
                                .contains(&format!(", ptr %{source_name}_return_owner,")),
                            "{case}: {llvm}"
                        );
                        assert!(
                            staged.0 < rhs_index && staged.0 < owner_index,
                            "{case}: {llvm}"
                        );
                        if expected_owner_bits[position] {
                            assert_eq!(
                                installed_bit,
                                staged.1.split_whitespace().next().unwrap(),
                                "{case}: {llvm}"
                            );
                        }
                    }
                    if expected_clear {
                        assert!(
                            owner_writes[0].1.contains("store i1 false,"),
                            "{case}: {llvm}"
                        );
                        assert!(
                            last_capture < owner_writes[0].0 && owner_writes[0].0 < install.0,
                            "{case}: {llvm}"
                        );
                        for other in destination_order {
                            let first_install = lines
                                .iter()
                                .enumerate()
                                .filter(|(index, line)| {
                                    *index > last_capture
                                        && line.contains("store i1 ")
                                        && line.contains(&format!(", ptr %{other}_return_owner,"))
                                })
                                .last()
                                .unwrap()
                                .0;
                            assert!(
                                owner_writes[0].0 < first_install,
                                "late source clear in {case}: {llvm}"
                            );
                        }
                    }
                    assert!(
                        prior_write < install.0 && install.0 < write_index,
                        "{case}: {llvm}"
                    );
                    prior_write = write_index;
                    let different = lines
                        .iter()
                        .find(|line| {
                            line.contains("joined_owner_replaced")
                                && line.contains(&format!("icmp ne ptr {address},"))
                        })
                        .unwrap();
                    let different_value = different.split_whitespace().next().unwrap();
                    let live = lines
                        .iter()
                        .find(|line| {
                            line.contains("joined_previous_live")
                                && line.contains(&format!("icmp ne ptr {address}, null"))
                        })
                        .unwrap();
                    let live_value = live.split_whitespace().next().unwrap();
                    inputs.insert(
                        different_value.to_owned(),
                        !(case == "self_then_transfer" && name == "right"),
                    );
                    inputs.insert(live_value.to_owned(), true);
                    let owned = lines
                        .iter()
                        .find(|line| {
                            line.contains(" = and i1 ")
                                && line.ends_with(&format!(", {different_value}"))
                        })
                        .unwrap();
                    let owned_value = owned.split_whitespace().next().unwrap();
                    let release = lines
                        .iter()
                        .find(|line| line.contains(&format!("and i1 {owned_value}, {live_value}")))
                        .unwrap();
                    let release_value = release.split_whitespace().next().unwrap();
                    let release_bit = predicate(release_value, &definitions, &inputs);
                    assert_eq!(
                        release_bit, expected_releases[position],
                        "{case} release {name}: {llvm}"
                    );
                    released += usize::from(release_bit);
                    let pointer_value = address;
                    assert_eq!(
                        lines
                            .iter()
                            .filter(|line| line.contains(&format!(
                                "call void @__wosy_core_free(ptr {pointer_value})"
                            )))
                            .count(),
                        1,
                        "{case}: {llvm}"
                    );
                }
                assert_eq!(
                    released,
                    expected_releases.into_iter().filter(|value| *value).count()
                );
                println!("{case} {layout:?} {route}: staged joined bits={}, eligible old-owner releases={released}; payload/slot/order/clear checks passed", staged_owners.len());
            }
        }
    }
}

#[test]
fn checked_core_free_releases_backing_once_and_preserves_raw_abi_on_both_targets_and_pipelines() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nunit(u64) checked = fn(count) { u8[count] bytes; *u8 reader = &bytes[0]; reader; unsafe { core.free(&bytes); } };\nunit() raw = fn { unsafe { *?u8 pointer = core.alloc(1, 1, core.global_region()); core.free(pointer, core.global_region()); core.free(core.alloc(1, 1, core.global_region()), core.global_region()); } };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for (llvm, checked_name, raw_name) in [
            (
                emit_scalar_llvm(&single).expect("single LLVM").to_text(),
                "checked".to_owned(),
                "raw".to_owned(),
            ),
            (
                emit_scalar_project_llvm(&project)
                    .expect("project LLVM")
                    .to_text(),
                project_function_name(&source, "checked"),
                project_function_name(&source, "raw"),
            ),
        ] {
            let checked = &llvm[llvm.find(&format!("@{checked_name}(")).unwrap()..];
            let checked = &checked[..checked.find("\n}").unwrap()];
            assert!(
                checked.contains("%checked_release_descriptor = load { ptr, i64, ptr, ptr, ptr }, ptr %bytes"),
                "{llvm}"
            );
            assert!(
                checked.contains("call void @__wosy_core_free(ptr %checked_release_backing)"),
                "{llvm}"
            );
            assert!(
                checked.contains("store i1 false, ptr %bytes_live"),
                "{llvm}"
            );
            assert!(
                checked
                    .contains("br i1 %array_owner_has_backing, label %release.live, label %release.next"),
                "{llvm}"
            );
            assert!(!checked.contains("@core.free"), "{llvm}");
            let raw = &llvm[llvm.find(&format!("@{raw_name}(")).unwrap()..];
            let raw = &raw[..raw.find("\n}").unwrap()];
            assert!(!raw.contains("inttoptr"), "{llvm}");
            assert_eq!(
                raw.matches("call void @__wosy_core_free(ptr ")
                    .count(),
                2,
                "{llvm}"
            );
        }
    }
}

#[test]
fn checked_core_free_selects_joined_owner_without_freeing_other_allocation() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nunit(u64, bool) release = fn(count, flag) { u8[count] first; u8[count] second; *u8 alias = &first[0]; if (flag) { alias = &second[0]; }; unsafe { core.free(alias); } };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            assert_eq!(
                llvm.lines()
                    .filter(|line| line.contains("core_effect_target") && line.contains("icmp eq"))
                    .count(),
                2,
                "{llvm}"
            );
            assert!(llvm.contains("load { ptr, i64, ptr, ptr, ptr }, ptr %first"), "{llvm}");
            assert!(llvm.contains("load { ptr, i64, ptr, ptr, ptr }, ptr %second"), "{llvm}");
            assert_eq!(
                llvm.matches("call void @__wosy_core_free(ptr %checked_release_backing")
                    .count(),
                2,
                "{llvm}"
            );
            assert_eq!(
                llvm.matches("br i1 %checked_release_live").count(),
                2,
                "{llvm}"
            );
            assert_eq!(
                llvm.matches("call void @__wosy_core_free(ptr %runtime_array_owner")
                    .count(),
                2,
                "{llvm}"
            );
        }
    }
}

#[test]
fn joined_projections_of_one_owner_apply_each_core_effect_once() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nunit(u64, bool) release = fn(count, flag) { u8[count] bytes; *u8 alias = &bytes[0]; if (flag) { alias = &bytes[1]; }; unsafe { core.free(alias); } };\nunit(u64, bool, *?u8) relocate = fn(count, flag, raw) { u8[count] bytes; *u8 alias = &bytes[0]; if (flag) { alias = &bytes[1]; }; unsafe { core.rebind(alias, raw, count); } };\nunit(u64, bool) discard = fn(count, flag) { u8[count] bytes; *u8 alias = &bytes[0]; if (flag) { alias = &bytes[1]; }; unsafe { core.invalidate(alias); } };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        for (item, operation) in single.program.items.iter().zip([
            CoreOperationId::Free,
            CoreOperationId::Rebind,
            CoreOperationId::Invalidate,
        ]) {
            let crate::ScalarItem::Function(function) = item else {
                panic!("core effect function")
            };
            let candidates = function
                .reference_cfg
                .points
                .iter()
                .find_map(|point| match &point.kind {
                    CfgPointKind::Release {
                        target: ReleaseTarget::Checked { candidates, .. },
                    } if operation == CoreOperationId::Free => Some(candidates),
                    CfgPointKind::Invalidate {
                        candidates,
                        operation: actual,
                        ..
                    } if *actual == operation => Some(candidates),
                    _ => None,
                })
                .expect("typed core effect candidates");
            assert_eq!(candidates.len(), 2);
            assert_eq!(candidates[0].place.binding, candidates[1].place.binding);
            assert_ne!(
                candidates[0].place.projections,
                candidates[1].place.projections
            );
        }
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for (llvm, names) in [
            (
                emit_scalar_llvm(&single).expect("single LLVM").to_text(),
                [
                    "release".to_owned(),
                    "relocate".to_owned(),
                    "discard".to_owned(),
                ],
            ),
            (
                emit_scalar_project_llvm(&project)
                    .expect("project LLVM")
                    .to_text(),
                [
                    project_function_name(&source, "release"),
                    project_function_name(&source, "relocate"),
                    project_function_name(&source, "discard"),
                ],
            ),
        ] {
            let bodies = names.map(|name| {
                let body = &llvm[llvm.find(&format!("@{name}(")).unwrap()..];
                &body[..body.find("\n}").unwrap()]
            });
            assert_eq!(
                bodies[0]
                    .matches("call void @__wosy_core_free(ptr %checked_release_backing")
                    .count(),
                1,
                "{llvm}"
            );
            assert_eq!(
                bodies[0].matches("store i1 false, ptr %bytes_live").count(),
                1,
                "{llvm}"
            );
            assert_eq!(
                bodies[1]
                    .lines().filter(|line| line.contains("insertvalue { ptr, i64, ptr, ptr, ptr } zeroinitializer, ptr %raw"))
                    .count(),
                1,
                "{llvm}"
            );
            assert_eq!(
                bodies[1]
                    .lines()
                    .filter(|line| line.contains("insertvalue { ptr, i64, ptr, ptr, ptr }") && line.ends_with(", 1"))
                    .count(),
                2,
                "{llvm}"
            );
            assert_eq!(
                bodies[2].matches("store i1 false, ptr %bytes_live").count(),
                1,
                "{llvm}"
            );
            for body in bodies {
                assert!(!body.contains("%core_effect_target"), "{llvm}");
            }
        }
    }
}

#[test]
fn detached_project_llvm_matches_attached_for_invalidation_and_selected_overload() {
    let root = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let child = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let root_cst = parse_source(
        root.clone(),
        "%%start
child = namespace package \"src/child.w\";
unit(u64) discard = fn(count) { u8[count] direct; direct[0] = 3; unsafe { core.invalidate(&direct); } };
u8 outside = 2;
*u8 outside_ref = &outside;
bool use_fresh = true;
*u8 selected = child.select(outside_ref, use_fresh);
%%end".into(),
        &[],
    );
    let child_cst = parse_source(
        child.clone(),
        "%%start
*u8(*u8, bool) choose = fn(input, flag) { u8 local = 1; if (flag) { &local } else { input } };
select = overload {
    i64(i64) => fn(value) { value };
    *u8(*u8, bool) => fn(input, flag) { choose(input, flag) };
};
%%end"
            .into(),
        &[],
    );
    assert!(
        root_cst.diagnostics.is_empty(),
        "{:?}",
        root_cst.diagnostics
    );
    assert!(
        child_cst.diagnostics.is_empty(),
        "{:?}",
        child_cst.diagnostics
    );
    for target_layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let declarations = derive_scalar_declarations_from_cst(root_cst.result.canonical_cst());
        let namespace = declarations.namespaces().next().unwrap();
        let binding = ScalarNamespaceBinding {
            binding: namespace.binding.clone(),
            span: namespace.span,
            target: child.clone(),
        };
        let prepared = prepare_scalar_project(
            vec![
                (
                    derive_scalar_declarations_from_cst(child_cst.result.canonical_cst()),
                    Vec::new(),
                ),
                (declarations, vec![binding]),
            ],
            vec![root.clone(), child.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|invalid| panic!("{:?}", invalid.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let legacy = validate_scalar_project(prepared.project().clone());
        assert!(legacy.diagnostics.is_empty(), "{:?}", legacy.diagnostics);

        let detached_ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        assert_eq!(
            detached_ir,
            emit_scalar_project_llvm(&legacy).unwrap().to_text()
        );
        assert!(
            detached_ir.contains("store i1 false, ptr %direct_live"),
            "{detached_ir}"
        );
        assert!(
            detached_ir.lines().any(|line| line.contains("call ")
                && line.contains("@wosy_generic__")
                && line.contains("ptr %checked_return_owner_0")),
            "{detached_ir}"
        );

        let ScalarItem::Function(overload) = &legacy.project.modules[0].items[1] else {
            panic!("expected overload at its original project position");
        };
        let arm = &overload.overload_arms[1];
        assert!(!arm.reference_cfg.points.is_empty());
        let missing = super::emit_project_llvm(
            &legacy.project,
            &|module| prepared.initialization_region(module),
            super::GenericInitializerInput::RawProject(&prepared, &build),
            &|_| Ok(crate::scalar::ClosedAggregates::default()),
            &|module, item, arm, function| {
                if (module, item, arm) == (0, 1, Some(1)) {
                    build.reference_cfg(module, item, Some(overload.overload_arms.len()))
                } else {
                    Some(&function.reference_cfg)
                }
            },
            None,
            super::PartitionMetadata::Full,
            &[],
        )
        .unwrap_err();
        assert!(
            missing.starts_with("internal error: missing reference CFG"),
            "{missing}"
        );
        assert!(missing.contains(&format!("{child:?}")), "{missing}");
        assert!(
            missing.contains(&format!(
                "at {}..{} (module 0, item 1, arm Some(1))",
                arm.span.start, arm.span.end
            )),
            "{missing}"
        );
    }
}

#[test]
fn detached_single_module_llvm_matches_legacy_on_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for target_layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let dereference = "icmp eq ptr";
        for (text, ir_witnesses, main_stores) in [
            (
                "%%start
i32 counter = 10;
unit(u64) discard = fn(count) { u8[count] bytes; bytes[0] = 3; unsafe { core.invalidate(&bytes); } };
*u8(*u8, bool) choose = fn(input, flag) { u8 local = 1; if (flag) { &local } else { input } };
select = overload {
    i64(i64) => fn(value) { value };
    *u8(*u8, bool) => fn(input, flag) { choose(input, flag) };
};
counter = 11;
i32 after = 12;
counter = 13;
u8 outside = 2;
*u8 outside_ref = &outside;
u8 observed = *outside_ref;
bool use_fresh = true;
*u8 selected = select(outside_ref, use_fresh);
%%end",
                [
                    "store i1 false, ptr %bytes_live",
                    "ptr %checked_return_owner_0",
                    dereference,
                ]
                .as_slice(),
                [
                    "store i32 10, ptr @counter,",
                    "store i32 11,",
                    "store i32 12, ptr @after,",
                    "store i32 13,",
                ]
                .as_slice(),
            ),
            (
                "%%start
generic T;
T(T) identity = fn(value) { value };
cast = overload {
    i32(i64) => fn(value) { 1 };
    generic T;
    T(T) => fn(value) { value };
};
i64 wide = identity<i64>(1);
i32 narrow = cast(wide);
bool flag = true;
bool copied = cast(flag);
%%end",
                ["call i64 @wosy_generic__", "call i1 @wosy_generic__"].as_slice(),
                &[],
            ),
        ] {
            let parsed = parse_source(source.clone(), text.into(), &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let prepared = prepare_scalar_project(
                vec![(
                    derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),
                    Vec::new(),
                )],
                vec![source.clone()],
                ScalarPreparationInputs { target_layout },
            )
            .unwrap_or_else(|invalid| panic!("{:?}", invalid.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            let legacy = derive_scalar_program_with_layout(&parsed.result, target_layout);
            assert!(legacy.diagnostics.is_empty(), "{:?}", legacy.diagnostics);

            let detached_ir = emit_scalar_build_single_module_llvm(&build).unwrap().to_text();
            assert_eq!(detached_ir, emit_scalar_llvm(&legacy).unwrap().to_text());
            for witness in ir_witnesses {
                assert!(
                    detached_ir.contains(witness),
                    "missing {witness}: {detached_ir}"
                );
            }
            let main = detached_ir.split("define i32 @main").nth(1).expect("main");
            let mut next = 0;
            for &store in main_stores {
                assert_eq!(main.matches(store).count(), 1, "{store}: {main}");
                next += main[next..]
                    .find(store)
                    .unwrap_or_else(|| panic!("{store}: {main}"))
                    + store.len();
            }
        }
    }
}

#[test]
fn detached_single_module_llvm_rejects_non_single_cardinality() {
    for count in [0, 2] {
        let sources = (0..count)
            .map(|index| {
                SourceIdentity::new(
                    "project".into(),
                    "package".into(),
                    format!("src/module{index}.w"),
                    "r1".into(),
                )
            })
            .collect::<Vec<_>>();
        let declarations = sources
            .iter()
            .map(|source| {
                let parsed =
                    parse_source(source.clone(), "%%start\nu8 value = 1;\n%%end".into(), &[]);
                assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
                (
                    derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),
                    Vec::new(),
                )
            })
            .collect();
        let prepared = prepare_scalar_project(
            declarations,
            sources,
            ScalarPreparationInputs {
                target_layout: ScalarTargetLayout::NATIVE64,
            },
        )
        .unwrap_or_else(|invalid| panic!("{:?}", invalid.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        assert_eq!(
            emit_scalar_build_single_module_llvm(&build).unwrap_err(),
            format!(
                "single-module LLVM emission requires exactly one prepared module, found {count}"
            )
        );
    }
}

#[test]
fn detached_project_llvm_rejects_build_diagnostics() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let parsed = parse_source(
        source.clone(),
        "%%start\nstruct Payload { u8 value; }\nPayload(Payload) consume = fn(input) { next = input; next; next };\n%%end".into(),
        &[],
    );
    for target_layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_scalar_project(
            vec![(
                derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),
                Vec::new(),
            )],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|invalid| panic!("{:?}", invalid.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert_eq!(build.diagnostics()[0].code, "B0003");
        assert_eq!(
            emit_scalar_build_project_llvm(&build).unwrap_err(),
            "cannot emit LLVM for an invalid scalar project"
        );
        assert_eq!(
            emit_scalar_build_single_module_llvm(&build).unwrap_err(),
            "cannot emit LLVM for an invalid scalar program"
        );
    }
}

#[test]
fn emits_typed_invalidation_and_rebind_effects_in_both_pipelines_and_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nunit(u64) discard = fn(count) { u8[count] bytes; bytes[0] = 3; unsafe { core.invalidate(&bytes); } };\nu8(u64, *?u8, u64) replace = fn(count, raw, next) { u8[count] bytes; unsafe { core.rebind(&bytes, raw, next); }; bytes[0] = 9; bytes[0] };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for (llvm, discard_name, replace_name) in [
            (
                emit_scalar_llvm(&single).expect("single LLVM").to_text(),
                "discard".to_owned(),
                "replace".to_owned(),
            ),
            (
                emit_scalar_project_llvm(&project)
                    .expect("project LLVM")
                    .to_text(),
                project_function_name(&source, "discard"),
                project_function_name(&source, "replace"),
            ),
        ] {
            let discard = &llvm[llvm.find(&format!("@{discard_name}(")).unwrap()..];
            let discard = &discard[..discard.find("\n}").unwrap()];
            assert!(
                discard.contains("store i1 false, ptr %bytes_live"),
                "{llvm}"
            );
            assert!(
                discard
                    .contains("br i1 %array_owner_has_backing, label %release.live, label %release.next"),
                "{llvm}"
            );
            assert!(
                discard.find("store i1 false, ptr %bytes_live").unwrap()
                    < discard.find("br i1 %array_owner_has_backing").unwrap(),
                "{llvm}"
            );
            assert!(!discard.contains("@core.invalidate"), "{llvm}");
            let replace = &llvm[llvm.find(&format!("@{replace_name}(")).unwrap()..];
            let replace = &replace[..replace.find("\n}").unwrap()];
            assert!(replace.contains("%bytes = alloca { ptr, i64, ptr, ptr, ptr }"), "{llvm}");
            assert!(!replace.contains("inttoptr"), "{llvm}");
            assert!(replace.contains("insertvalue { ptr, i64, ptr, ptr, ptr } zeroinitializer, ptr %raw5, 0"), "{llvm}");
            assert!(replace.contains("i64 %next6, 1"), "{llvm}");
            assert!(replace.lines().any(|line| line.contains("store { ptr, i64, ptr, ptr, ptr } %array_extent") && line.contains(", ptr %bytes,")), "{llvm}");
            assert!(replace.contains("load { ptr, i64, ptr, ptr, ptr }, ptr %bytes"), "{llvm}");
            assert!(!replace.contains("@core.rebind"), "{llvm}");
        }
    }
}

#[test]
fn invalidation_of_joined_alias_selects_exact_runtime_owner_on_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nunit(u64, bool) discard_one = fn(count, flag) { u8[count] first; u8[count] second; *u8 alias = &first[0]; if (flag) { alias = &second[0]; }; unsafe { core.invalidate(alias); } };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).expect("single LLVM").to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project LLVM")
                .to_text(),
        ] {
            assert_eq!(
                llvm.lines()
                    .filter(|line| line.contains("core_effect_target") && line.contains("icmp eq"))
                    .count(),
                2,
                "{llvm}"
            );
            assert!(llvm.contains("%first_live = alloca i1"), "{llvm}");
            assert!(llvm.contains("%second_live = alloca i1"), "{llvm}");
            assert_eq!(
                llvm.matches("store i1 false, ptr %first_live").count(),
                1,
                "{llvm}"
            );
            assert_eq!(
                llvm.matches("store i1 false, ptr %second_live").count(),
                1,
                "{llvm}"
            );
            assert_eq!(
                llvm.lines()
                    .filter(|line| line.contains("br i1 %array_owner_has_backing"))
                    .count(),
                2,
                "{llvm}"
            );
        }
    }
}

#[test]
fn native64_wide_fixed_array_keeps_exact_extent_and_wasm32_boundary() {
    let layouts = crate::scalar::layout::ScalarLayoutIndex::project(&[]);
    let context = Context::create();
    let array = ScalarType::Array {
        element: Box::new(ScalarType::U8),
        length: u64::from(u32::MAX) + 1,
        length_span: ByteSpan::new(0, 1),
        span: ByteSpan::new(0, 1),
    };
    let native = storage_type(&context, &array, &layouts, ScalarTargetLayout::NATIVE64)
        .expect("Native64 supports a fixed array with a u64 extent");
    assert_eq!(native.print_to_string().to_str().unwrap(), "[4294967296 x i8]");
    assert_eq!(
        storage_type(&context, &array, &layouts, ScalarTargetLayout::WASM32).unwrap_err(),
        "fixed array length exceeds LLVM array size"
    );
}

#[test]
fn native64_wide_fixed_array_still_checks_byte_and_datalayout_arithmetic() {
    let layouts = crate::scalar::layout::ScalarLayoutIndex::project(&[]);
    let context = Context::create();
    let span = ByteSpan::new(0, 1);
    for (element, length, error) in [
        (ScalarType::U8, u64::MAX / 8 + 1, "aggregate bit size exceeds LLVM DataLayout range"),
        (ScalarType::U64, u64::MAX / 8 + 1, "aggregate byte size overflows u64"),
    ] {
        let array = ScalarType::Array {
            element: Box::new(element),
            length,
            length_span: span,
            span,
        };
        assert_eq!(
            storage_type(&context, &array, &layouts, ScalarTargetLayout::NATIVE64).unwrap_err(),
            error
        );
    }
}

#[test]
fn accepts_fixed_array_lengths_at_llvm_array_size_limit() {
    let context = Context::create();
    let array = ScalarType::Array {
        element: Box::new(ScalarType::U8),
        length: u64::from(u32::MAX),
        length_span: ByteSpan::new(0, 1),
        span: ByteSpan::new(0, 1),
    };
    assert!(storage_type(
        &context,
        &array,
        &crate::scalar::layout::ScalarLayoutIndex::project(&[]),
        ScalarTargetLayout::NATIVE64
    )
    .is_ok());
}

#[test]
fn lowers_nested_project_conditionals_with_runtime_array_operations() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let scalar = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\ni32(u64) count = fn(length) { u8[length] bytes; i32 outer = 0; if (outer < 1) { i32 index = 0; if (index < 1) { if (index == 0) { bytes[0] = 1; }; index = index + 1; }; outer = outer + 1; }; outer };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(scalar.diagnostics.is_empty(), "{:?}", scalar.diagnostics);
    let program = scalar.program;
    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::new(source.clone(), program.items, Vec::new())],
        vec![source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let llvm = emit_scalar_project_llvm(&validation)
        .expect("project nested conditional LLVM")
        .to_text();
    assert!(
        llvm.lines().filter(|line| line.contains("br i1 ")).count() >= 3,
        "{llvm}"
    );
    assert!(llvm.contains("store i8 1"), "{llvm}");
    assert!(llvm.contains("getelementptr inbounds i8"), "{llvm}");
}

#[test]
fn lowers_integer_literals_in_binary_expressions_to_the_left_operand_width() {
    let validation = derive_scalar_program(
        &parse_source(
            SourceIdentity::new(
                "project".into(),
                "package".into(),
                "src/main.w".into(),
                "r1".into(),
            ),
            "%%start\nbool() equal = fn { u8 value = 10; value == 10 };\n%%end".into(),
            &[],
        )
        .result,
    );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let llvm = emit_scalar_llvm(&validation)
        .expect("integer comparison LLVM")
        .to_text();
    assert!(llvm.contains("icmp eq i8"), "{llvm}");
}

#[test]
fn emits_contextual_integer_operators_with_literals_on_either_side() {
    let code = r#"%%start
u8(u32) stamp = fn(depth) {
    u8[1] scratch = [0];
    scratch[0] = 16 + core.int_trunc<u8>(depth);
    scratch[0]
};
u8(u8) divide_left = fn(value) { 233 / value };
u8(u8) divide_right = fn(value) { value / 233 };
i8(i8) signed_left = fn(value) { -7 / value };
u8(u8) shift_unsigned = fn(value) { 233 >> value };
i8(i8) shift_signed = fn(value) { -7 >> value };
u8 seed = stamp(3);
u8 quotient = 233 / seed;
%%end"#;
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let project = prepare_initializer_test(code, layout);
        let checked = analyze_scalar_build(&project);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        for llvm in [
            emit_scalar_build_single_module_llvm(&checked).unwrap().to_text(),
            emit_scalar_build_project_llvm(&checked).unwrap().to_text(),
        ] {
            assert!(llvm.contains("add i8 16, %int_trunc"), "{llvm}");
            let left_divisions = llvm.lines().filter(|line| {
                line.contains("udiv i8 -23, ") || line.contains("udiv i8 233, ")
            }).count();
            assert_eq!(left_divisions, 2, "{llvm}");
            assert!(llvm.lines().any(|line| line.contains("udiv i8 %")
                && (line.ends_with(", -23") || line.ends_with(", 233"))), "{llvm}");
            assert!(llvm.contains("sdiv i8 -7, "), "{llvm}");
            assert!(llvm.contains("lshr i8 -23, %value")
                || llvm.contains("lshr i8 233, %value"), "{llvm}");
            assert!(llvm.contains("ashr i8 -7, %value"), "{llvm}");
        }
    }
}

#[test]
fn emits_multiple_unit_conditionals_in_a_branch() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\n(i32, bool)() run = fn { bool running = true; if (true) { if (running) { if (running) { running = false; } else { running = false; }; if (running) { running = running; } else { running = running; }; }; running = false; 1, true } else { 2, false } };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let llvm = emit_scalar_llvm(&validation)
        .expect("multiple nested unit conditional LLVM")
        .to_text();
    assert_eq!(
        llvm.lines()
            .filter(|line| line.contains("br i1 "))
            .count(),
        4,
        "{llvm}"
    );
}

#[test]
fn discards_terminated_call_result_but_preserves_effects_and_value_conditional() {
    let text = r#"%%start
i32 saved = 0;
i32() touch = fn {
    saved = 5;
    saved
};
unit(bool) attempt = fn(enabled) {
    if (enabled) {
        touch();
    } else {
        saved = 2;
    };
};
i32(bool) choose = fn(enabled) {
    if (enabled) { saved } else { 3 }
};
unit done = attempt(true);
i32 result = choose(true);
%%end"#;
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let module = &prepared.project().modules[0];
        let attempt = module.items.iter().find_map(|item| match item {
            ScalarItem::Function(function) if function.name == "attempt" => Some(function),
            _ => None,
        }).unwrap();
        let [ScalarBlockItem::Expression(ScalarExpression::If { then_branch, .. })] =
            attempt.body.items.as_slice()
        else {
            panic!("expected conditional statement");
        };
        assert_eq!(then_branch.terminated_items, [true]);
        assert!(then_branch.final_output_values.is_empty());
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let scalar = derive_scalar_program_with_layout(&parse_source(source, text.into(), &[]).result, layout);
        assert!(scalar.diagnostics.is_empty(), "{:?}", scalar.diagnostics);
        for partition in [
            emit_scalar_llvm(&scalar),
            emit_scalar_build_single_module_llvm(&checked),
            emit_scalar_build_project_llvm(&checked),
        ] {
            let ir = partition.unwrap().to_text();
            let effects = ir.lines().filter(|line| line.contains(" = call i32 @")).count();
            assert_eq!(effects, 2, "{layout:?}: {ir}");
            assert_eq!(ir.matches("phi i32").count(), 1, "{layout:?}: {ir}");
            assert!(ir.contains("store i32 5"), "{layout:?}: {ir}");
            assert!(ir.contains("store i32 2"), "{layout:?}: {ir}");
            let ctx = Context::create();
            let memory = inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "discarded-call");
            ctx.create_module_from_ir(memory).unwrap().verify().unwrap();
        }
    }
}

#[test]
fn emits_project_multiple_unit_conditionals_in_a_branch_once() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let scalar = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\n(i32, bool)() run = fn { bool running = true; if (true) { if (running) { if (running) { running = false; } else { running = false; }; if (running) { running = running; } else { running = running; }; }; running = false; 1, true } else { 2, false } };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(scalar.diagnostics.is_empty(), "{:?}", scalar.diagnostics);
    let program = scalar.program;
    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::new(source.clone(), program.items, Vec::new())],
        vec![source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let llvm = emit_scalar_project_llvm(&validation)
        .expect("project multiple nested unit conditional LLVM")
        .to_text();
    assert_eq!(
        llvm.lines()
            .filter(|line| line.contains("br i1 "))
            .count(),
        4,
        "{llvm}"
    );
}

fn fixed_aggregate_move_count(ir: &str, source: &str, bytes: u64) -> usize {
    let source = format!(", ptr align 1 {source}");
    let size = format!(" {bytes}, i1 false)");
    ir.lines()
        .filter(|line| {
            line.contains("call void @llvm.memmove")
                && line.contains(&source)
                && line.ends_with(&size)
        })
        .count()
}

fn return_result_move_count(ir: &str, bytes: u64) -> usize {
    let size = format!(" {bytes}, i1 false)");
    ir.lines()
        .filter(|line| line.contains("call void @llvm.memmove")
            && line.contains("(ptr align 1 %allocation")
            && line.ends_with(&size))
        .count()
}

#[test]
fn emits_bulk_transfer_for_large_fixed_array_literals_on_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start
f32[6] point = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
POINTS
%%end"
        .replace(
            "POINTS",
            &[("point", "row", 24), ("row", "plane", 24), ("plane", "layer", 24), ("layer", "grid", 12)]
                .into_iter()
                .scan(String::from("f32[6]"), |ty, (item, name, count)| {
                    ty.push_str(&format!("[{count}]"));
                    Some(format!("{ty} {name} = [{}];", vec![item; count].join(", ")))
                })
                .collect::<Vec<_>>()
                .join("\n"),
        );
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.clone(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let single_ir = emit_scalar_llvm(&single).unwrap().to_text();
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(single.program, Vec::new())],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        let project_ir = emit_scalar_project_llvm(&project).unwrap().to_text();
        for ir in [single_ir, project_ir] {
            assert_eq!(fixed_aggregate_move_count(&ir, "%array_literal", 3_981_312), 1, "{ir}");
            assert!(ir.lines().all(|line| !line.contains("load [") && !line.contains("store [")), "{ir}");
            if layout == ScalarTargetLayout::WASM32 {
                assert!(ir.contains("@llvm.memmove.p0.p0.i32"), "{ir}");
                assert!(ir.contains("\"target-features\"=\"+bulk-memory\""), "{ir}");
            } else {
                assert!(ir.contains("@llvm.memmove.p0.p0.i64"), "{ir}");
                assert!(!ir.contains("+bulk-memory"), "{ir}");
            }
        }
    }
}

#[test]
fn emits_recursive_fixed_array_index_reads_and_addresses_for_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nu8() read = fn { u8[2][2] matrix = [[1, 2], [3, 4]]; u64 row = 1; u64 column = 0; u8 value = matrix[row][column]; *u8 shared = &matrix[row][column]; shared; unsafe { *?u8 raw = &?matrix[row][column]; raw; }; value };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let validation = crate::derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );
        let llvm = emit_scalar_llvm(&validation)
            .expect("indexed LLVM")
            .to_text();
        assert!(
            llvm.contains("getelementptr inbounds [2 x [2 x i8]]"),
            "{llvm}"
        );
        assert!(llvm.contains("getelementptr inbounds [2 x i8]"), "{llvm}");
        assert!(!llvm.contains("ptrtoint"), "{llvm}");
        assert!(!llvm.contains("icmp ult"), "{llvm}");
    }
}

fn length_loaded_for_runtime_array(llvm: &str) -> &str {
    let slot = llvm
        .lines()
        .find_map(|line| {
            line.trim_start()
                .strip_prefix("store i64 %length, ptr ")
                .map(|rest| rest.split(',').next().unwrap())
        })
        .expect("length parameter storage");
    llvm.lines()
        .find_map(|line| {
            let (value, load) = line.trim_start().split_once(" = load i64, ptr ")?;
            (load.split(',').next() == Some(slot)).then_some(value)
        })
        .expect("length parameter load")
}

#[test]
fn emits_runtime_array_allocation_and_indexing_for_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text =
        "%%start\nu8(u64) read = fn(length) { u8[length] bytes; bytes[0] = 7; bytes[0] };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let validation = crate::derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                validation.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&validation)
                .expect("runtime array LLVM")
                .to_text(),
            emit_scalar_project_llvm(&project)
                .expect("project runtime array LLVM")
                .to_text(),
        ] {
            assert!(
                llvm.contains("declare ptr @__wosy_core_alloc(i64, i64)"),
                "{llvm}"
            );
            let length = length_loaded_for_runtime_array(&llvm);
            assert!(
                llvm.contains(&format!("call ptr @__wosy_core_alloc(i64 {length}, i64 1)")),
                "{llvm}"
            );
            assert!(llvm.contains("icmp eq ptr %allocation, null"), "{llvm}");
            assert!(
                llvm.contains("call void @__wosy_core_system_panic()\n  unreachable"),
                "{llvm}"
            );
            assert!(llvm.contains("getelementptr inbounds i8"), "{llvm}");
            assert!(
                llvm.lines().any(|line| line.contains("getelementptr inbounds i8, ptr %array_data") && line.ends_with(" 0")),
                "{llvm}"
            );
            assert!(!llvm.contains("%bytes_backing"), "{llvm}");
            assert!(!llvm.contains("icmp ult"), "{llvm}");
        }
    }
}

#[test]
fn checks_runtime_array_byte_products_before_calling_the_allocator() {
    let text = "%%start
unit(u64) wide = fn(length) { u64[length] words; words; };
unit(u64) narrow = fn(length) { u8[length] bytes; bytes; };
%%end";
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(single.program.clone(), Vec::new())],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for (project_route, llvm) in [
            (false, emit_scalar_llvm(&single).unwrap().to_text()),
            (true, emit_scalar_project_llvm(&project).unwrap().to_text()),
        ] {
            let body = |name: &str| {
                let name = if project_route {
                    project_function_name(&source, name)
                } else {
                    name.to_owned()
                };
                llvm.split_once(&format!("@{name}("))
                    .and_then(|(_, rest)| rest.split_once("\n}"))
                    .map(|(body, _)| body)
                    .unwrap_or_else(|| panic!("{name}: {llvm}"))
            };
            let wide = body("wide");
            let length = length_loaded_for_runtime_array(wide);
            assert!(
                wide.contains(&format!("icmp ugt i64 {length}, {}", u64::MAX / 8)),
                "{wide}"
            );
            assert!(
                wide.contains("br i1 %allocation_size_overflow, label %allocation_panic, label %allocation_size_valid"),
                "{wide}"
            );
            let (_, valid) = wide.split_once("\nallocation_size_valid:").expect("valid size");
            let size = valid
                .lines()
                .find_map(|line| {
                    let (value, operands) = line.trim_start().split_once(" = mul nuw i64 ")?;
                    (operands == format!("{length}, 8")).then_some(value)
                })
                .expect("unsigned product uses guarded length");
            assert!(
                valid.contains(&format!("call ptr @__wosy_core_alloc(i64 {size}, i64 8)")),
                "{valid}"
            );
            let (_, panic) = wide.split_once("\nallocation_panic:").expect("shared panic");
            let (panic, _) = panic.split_once("\nallocation_size_valid:").expect("panic end");
            assert!(panic.contains("call void @__wosy_core_system_panic()"), "{panic}");
            assert!(panic.contains("unreachable"), "{panic}");
            assert!(!panic.contains("@__wosy_core_alloc("), "{panic}");
            let narrow = body("narrow");
            let length = length_loaded_for_runtime_array(narrow);
            assert!(
                narrow.contains(&format!("call ptr @__wosy_core_alloc(i64 {length}, i64 1)")),
                "{narrow}"
            );
            assert!(!narrow.contains("allocation_size_overflow"), "{narrow}");
            assert!(!narrow.contains("mul "), "{narrow}");
        }
    }
}

#[test]
fn releases_runtime_array_backing_after_copying_primitive_returns() {
    let text = "%%start
u8(u64) indexed = fn(length) { u8[length] bytes; bytes[0] = 7; bytes[0] };
u8(u64) copied = fn(length) { u8[length] bytes; bytes[0] = 7; u8 result = bytes[0]; result };
u8(u64) indirect = fn(length) { u8[length] bytes; bytes[0] = 7; *u8 view = &bytes[0]; *view };
enum copy Event { none; started; }
Event(u64) enum_indexed = fn(length) { Event[length] events; events[0] = Event::started; events[0] };
Event(u64) enum_copied = fn(length) { Event[length] events; events[0] = Event::started; Event result = events[0]; result };
%%end";
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(single.program.clone(), Vec::new())],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for (project_route, llvm) in [
            (false, emit_scalar_llvm(&single).unwrap().to_text()),
            (true, emit_scalar_project_llvm(&project).unwrap().to_text()),
        ] {
            for (name, output) in [
                ("indexed", "i8"),
                ("copied", "i8"),
                ("indirect", "i8"),
                ("enum_indexed", "i32"),
                ("enum_copied", "i32"),
            ] {
                let symbol = if project_route {
                    project_function_name(&source, name)
                } else {
                    name.to_owned()
                };
                let (_, tail) = llvm
                    .split_once(&format!("@{symbol}("))
                    .unwrap_or_else(|| panic!("{name}: {llvm}"));
                let (body, _) = tail.split_once("\n}").expect("function end");
                let allocation = "call ptr @__wosy_core_alloc";
                let release = "call void @__wosy_core_free";
                assert_eq!(body.matches(allocation).count(), 1, "{name}: {body}");
                assert_eq!(body.matches(release).count(), 1, "{name}: {body}");
                let allocation = body.find(allocation).unwrap();
                let loaded = body
                    .rfind(&format!("load {output}, ptr"))
                    .expect("result load");
                let decision = body.find("br i1 %array_owner_has_backing").expect("release decision");
                let continuation = body.split_once("\nrelease.next:").expect("release continuation").1;
                let (header, next) = continuation.split_once('\n').unwrap();
                assert!(header.contains("%array.release.done"), "{name}: {body}");
                assert!(next.split("\n\n").next().unwrap().contains(&format!("ret {output} ")), "{name}: {body}");
                assert!(allocation < loaded && loaded < decision, "{name}: {body}");
            }
        }
    }
}

#[test]
fn publishes_runtime_array_storage_for_ordinary_module_calls_before_root_cleanup() {
    let text = "%%start\nu64 length = 2;\nu8[length] values;\nvalues[0] = 7;\nu8() read = fn { values[0] };\nunit(u8) write = fn(value) { values[0] = value; };\nu8 first = read();\nwrite(9);\nu8 second = read();\n%%end";
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target_layout);
        let source = &prepared.project().modules[0].source;
        let parsed = parse_source(source.clone(), text.into(), &[]);
        let standalone = derive_scalar_program_with_layout(&parsed.result, target_layout);
        assert!(standalone.diagnostics.is_empty(), "{:?}", standalone.diagnostics);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for (partition, global, read, write) in [
            (emit_scalar_llvm(&standalone), "values".to_owned(), "read".to_owned(), "write".to_owned()),
            (emit_scalar_build_single_module_llvm(&build), "values".to_owned(), "read".to_owned(), "write".to_owned()),
            (
                emit_scalar_build_project_llvm(&build),
                project_global_name(source, "values"),
                project_function_name(source, "read"),
                project_function_name(source, "write"),
            ),
        ] {
            let text = partition.unwrap().to_text();
            let body = |definition: &str| {
                text.split_once(definition).unwrap_or_else(|| panic!("{definition}: {text}"))
                    .1.split_once("\n}").unwrap().0
            };
            let entry = body("define i32 @main()");
            let allocation = entry.find("call ptr @__wosy_core_alloc").unwrap();
            let publication = entry.lines().find(|line| line.contains("store { ptr, i64, ptr, ptr, ptr } %array_extent") && line.contains(&format!(", ptr @{global},"))).and_then(|line| entry.find(line)).unwrap();
            let first_write = entry.find("store i8 7").unwrap();
            let first_read = entry.find(&format!("call i8 @{read}()")).unwrap();
            let write_call = entry.find(&format!("call void @{write}(i8 9)")).unwrap();
            let last_read = entry.rfind(&format!("call i8 @{read}()")).unwrap();
            let cleanup = entry.find("call void @__wosy_core_free").unwrap();
            assert!(allocation < publication && publication < first_write && first_write < first_read
                && first_read < write_call && write_call < last_read && last_read < cleanup, "{entry}");
            assert_eq!(text.matches("call ptr @__wosy_core_alloc").count(), 1, "{text}");
            assert_eq!(text.matches("call void @__wosy_core_free").count(), 1, "{text}");
            for name in [read, write] {
                let definition = text.lines().find(|line| line.starts_with("define ")
                    && line.contains(&format!("@{name}("))).unwrap();
                assert!(body(definition).contains(&format!("load {{ ptr, i64, ptr, ptr, ptr }}, ptr @{global}")), "{text}");
            }
        }
    }
}

#[test]
fn emits_one_release_for_a_moved_top_level_runtime_array_for_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nu64 length = 1;\nu8[length] first;\nu8[] second = first;\nsecond[0] = 7;\nu8 value = second[0];\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let validation = crate::derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );
        let llvm = emit_scalar_llvm(&validation)
            .expect("moved runtime array LLVM")
            .to_text();
        assert!(llvm.contains("call ptr @__wosy_core_alloc"), "{llvm}");
        assert_eq!(
            llvm.matches("call void @__wosy_core_free").count(),
            1,
            "{llvm}"
        );
    }
}

#[test]
fn transfers_runtime_array_ownership_through_a_returned_aggregate_pointer() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct Packet { *?u8 data; u64 length; }\n*Packet() make_packet = fn { u64 length = 1; u8[length] bytes; bytes[0] = 4; *?u8 data = null; unsafe { data = &?bytes[0]; }; Packet result = { .data = data; .length = length; }; &result };\nunit() release = fn { u64 length = 1; u8[length] temporary; temporary[0] = 9; };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let validation = crate::derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );
        let llvm = emit_scalar_llvm(&validation)
            .expect("returned aggregate pointer LLVM")
            .to_text();
        let packet = &llvm[llvm.find("@make_packet(").expect("packet function")..];
        let packet = &packet[..packet.find("\n}").expect("packet function end")];
        assert!(!packet.contains("call void @__wosy_core_free"), "{llvm}");
        assert_eq!(
            llvm.matches("call void @__wosy_core_free").count(),
            1,
            "{llvm}"
        );
    }
}

#[test]
fn primitive_return_lanes_do_not_release_backing_escaped_by_sibling() {
    let text = "%%start
struct Packet { *?u8 data; u64 length; }
(u8, *Packet)(u64) scalar_first = fn(length) { u8[length] bytes; bytes[0] = 7; *?u8 data = null; unsafe { data = &?bytes[0]; }; Packet result = { .data = data; .length = length; }; bytes[0], &result };
(*Packet, u8)(u64) pointer_first = fn(length) { u8[length] bytes; bytes[0] = 7; *?u8 data = null; unsafe { data = &?bytes[0]; }; Packet result = { .data = data; .length = length; }; &result, bytes[0] };
%%end";
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(single.program.clone(), Vec::new())],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for (project_route, llvm) in [
            (false, emit_scalar_llvm(&single).unwrap().to_text()),
            (true, emit_scalar_project_llvm(&project).unwrap().to_text()),
        ] {
            let pointer = "ptr";
            for (name, shape) in [
                ("scalar_first", format!("{{ i8, {pointer} }}")),
                ("pointer_first", format!("{{ {pointer}, i8 }}")),
            ] {
                let symbol = if project_route {
                    project_function_name(&source, name)
                } else {
                    name.to_owned()
                };
                let (_, tail) = llvm
                    .split_once(&format!("@{symbol}("))
                    .unwrap_or_else(|| panic!("{name}: {llvm}"));
                let (body, _) = tail.split_once("\n}").expect("function end");
                assert!(body.contains("call ptr @__wosy_core_alloc"), "{name}: {body}");
                assert!(body.contains("load i8, ptr"), "{name}: {body}");
                assert!(body.contains(&format!("ret {shape} ")), "{name}: {body}");
                assert!(!body.contains("call void @__wosy_core_free"), "{name}: {body}");
            }
        }
    }
}

#[test]
fn runtime_array_group_captures_previous_releases_before_installs_on_both_routes() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for (case, group, expected_previous, expected_total) in [
        ("ordinary", "left, right = third, fourth;", 2, 4),
        ("transfer", "left, right = right, third;", 1, 4),
        ("crossed", "left, right = right, left;", 0, 4),
        ("local_live", "left, right = third, fourth;", 2, 4),
    ] {
        let text = if case == "local_live" {
            format!("%%start\nunit() replace = fn {{ u64 length = 1; u8[length] left; u8[length] right; u8[length] third; u8[length] fourth; left; right; {group} left; right; }};\n%%end")
        } else {
            format!("%%start\nu64 length = 1;\nu8[length] first;\nu8[length] second;\nu8[length] third;\nu8[length] fourth;\nu8[] left = first;\nu8[] right = second;\n{group}\n%%end")
        };
        for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
            let parsed = parse_source(source.clone(), text.clone(), &[]);
            assert!(
                parsed.diagnostics.is_empty(),
                "{case}: {:?}",
                parsed.diagnostics
            );
            let single = crate::derive_scalar_program_with_layout(&parsed.result, layout);
            assert!(
                single.diagnostics.is_empty(),
                "{case}: {:?}",
                single.diagnostics
            );
            let project = validate_scalar_project(ScalarProject::new(
                vec![ScalarModule::from_program(
                    single.program.clone(),
                    Vec::new(),
                )],
                vec![source.clone()],
            ));
            assert!(
                project.diagnostics.is_empty(),
                "{case}: {:?}",
                project.diagnostics
            );
            for (route, llvm) in [
                ("standalone", emit_scalar_llvm(&single).unwrap().to_text()),
                (
                    "project",
                    emit_scalar_project_llvm(&project).unwrap().to_text(),
                ),
            ] {
                let lines = llvm.lines().collect::<Vec<_>>();
                let slots = ["left", "right"].map(|name| {
                    if case == "local_live" {
                        format!("%{name}")
                    } else if route == "standalone" {
                        format!("@{name}")
                    } else {
                        format!("@{}", project_global_name(&source, name))
                    }
                });
                let installs = slots.each_ref().map(|slot| {
                    lines
                        .iter()
                        .enumerate()
                        .filter(|(_, line)| {
                            line.contains("store { ptr, i64, ptr, ptr, ptr } ") && line.contains(&format!(", ptr {slot},"))
                        })
                        .last()
                        .unwrap_or_else(|| {
                            panic!("missing {slot} install in {case} {route}: {llvm}")
                        })
                        .0
                });
                assert!(installs[0] < installs[1], "{case} {route}: {llvm}");
                let captures = lines
                    .iter()
                    .enumerate()
                    .filter(|(index, line)| {
                        *index < installs[0]
                            && (line.contains("runtime_array_owner") || line.contains("global_runtime_array_previous"))
                            && line.contains(" = load { ptr, i64, ptr, ptr, ptr },")
                    })
                    .collect::<Vec<_>>();
                assert_eq!(captures.len(), expected_previous, "{case} {route}: {llvm}");
                let first_release = lines
                    .iter()
                    .position(|line| line.contains("call void @__wosy_core_free"))
                    .unwrap();
                if case == "local_live" {
                    let live = lines
                        .iter()
                        .enumerate()
                        .filter(|(index, line)| {
                            *index < installs[0]
                                && line.contains("allocation_live")
                                && line.contains(" = load i1,")
                        })
                        .collect::<Vec<_>>();
                    assert_eq!(live.len(), 2, "{case} {route}: {llvm}");
                    for (index, line) in live {
                        assert!(index < first_release, "{case} {route}: {llvm}");
                        let bit = line.split_whitespace().next().unwrap();
                        let guard = lines.iter().find_map(|line| {
                            let (name, operands) = line.trim().split_once(" = and i1 ")?;
                            operands.starts_with(&format!("{bit}, %runtime_array_owner_is_live")).then_some(name)
                        }).expect("previous ownership combines live flag and non-null backing");
                        assert_eq!(
                            lines
                                .iter()
                                .filter(|line| line
                                    .contains(&format!("br i1 {guard}, label %release.live")))
                                .count(),
                            1,
                            "{case} {route}: {llvm}"
                        );
                    }
                }
                for (index, line) in captures {
                    assert!(index < first_release, "{case} {route}: {llvm}");
                    let descriptor = line.split_whitespace().next().unwrap();
                    let (extract_index, extract) = lines.iter().enumerate().find(|(_, line)|
                        line.contains(&format!("extractvalue {{ ptr, i64, ptr, ptr, ptr }} {descriptor}, 0")))
                        .expect("extract the previous allocation's data pointer");
                    assert!(index < extract_index && extract_index < first_release, "{case} {route}: {llvm}");
                    let pointer = extract.split_whitespace().next().unwrap();
                    assert_eq!(
                        lines
                            .iter()
                            .filter(|line| line
                                .contains(&format!("call void @__wosy_core_free(ptr {pointer})")))
                            .count(),
                        1,
                        "{case} {route}: {llvm}"
                    );
                }
                assert_eq!(
                    llvm.matches("call void @__wosy_core_free").count(),
                    expected_total,
                    "{case} {route}: {llvm}"
                );
                for slot in &slots {
                    let remaining = lines
                        .iter()
                        .enumerate()
                        .filter(|(index, line)| {
                            *index > installs[1]
                                && line.contains("runtime_array_owner")
                                && line.contains(&format!("load {{ ptr, i64, ptr, ptr, ptr }}, ptr {slot},"))
                        })
                        .collect::<Vec<_>>();
                    assert_eq!(
                        remaining.len(),
                        1,
                        "scope owner {slot} in {case} {route}: {llvm}"
                    );
                    let descriptor = remaining[0].1.split_whitespace().next().unwrap();
                    let pointer = lines.iter().skip(remaining[0].0 + 1)
                        .find(|line| line.contains(&format!("extractvalue {{ ptr, i64, ptr, ptr, ptr }} {descriptor}, 0")))
                        .expect("extract the scope owner's data pointer")
                        .split_whitespace().next().unwrap();
                    assert_eq!(
                        lines
                            .iter()
                            .filter(|line| line
                                .contains(&format!("call void @__wosy_core_free(ptr {pointer})")))
                            .count(),
                        1,
                        "scope release {slot} in {case} {route}: {llvm}"
                    );
                }
                if case == "transfer" || case == "crossed" {
                    assert!(
                        !lines[..installs[0]]
                            .iter()
                            .any(|line| line.contains("runtime_array_owner")
                                && line.contains(&format!("load {{ ptr, i64, ptr, ptr, ptr }}, ptr {},", slots[1]))),
                        "transferred right released: {llvm}"
                    );
                }
                println!("{case} {layout:?} {route}: captured previous releases={expected_previous}, total releases={expected_total}");
            }
        }
    }
}

#[test]
fn emits_shared_core_allocation_release_and_panic_abi_for_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nunit() release = fn { unsafe { *?u8 storage = core.alloc(16, 8, core.global_region()); core.free(storage, core.global_region()); }; };\nunit() panic = fn { core.system_panic(); };\ni64(u64) allocate = fn(length) { i64[length] values; values[0] = 7; values[0] };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let validation = crate::derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );
        let llvm = emit_scalar_llvm(&validation)
            .expect("core allocation LLVM")
            .to_text();
        assert!(
            llvm.contains("declare ptr @__wosy_core_alloc(i64, i64)"),
            "{llvm}"
        );
        assert!(
            llvm.contains("declare void @__wosy_core_free(ptr)"),
            "{llvm}"
        );
        assert!(
            llvm.contains("declare void @__wosy_core_system_panic()"),
            "{llvm}"
        );
        assert!(
            llvm.contains("call ptr @__wosy_core_alloc(i64 16, i64 8)"),
            "{llvm}"
        );
        assert!(
            llvm.contains("store ptr %allocation, ptr %storage"),
            "{llvm}"
        );
        assert!(
            llvm.contains("load ptr, ptr %storage"),
            "{llvm}"
        );
        assert!(
            llvm.contains("call void @__wosy_core_free(ptr %storage1)"),
            "{llvm}"
        );
        assert!(
            llvm.contains("call ptr @__wosy_core_alloc(i64 %allocation_size, i64 8)"),
            "{llvm}"
        );
        assert!(llvm.contains("allocation_panic:"), "{llvm}");
        assert!(llvm.contains("unreachable"), "{llvm}");
        assert!(llvm.contains("define void @panic()"), "{llvm}");
    }
}

#[test]
fn retains_core_runtime_declarations_when_serializing_wasm_externs() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let parsed = parse_source(
            source,
            "%%start\nenv = extern wasm \"host\" { unit() log; };\nunit() run = fn { u64 length = 1; u8[length] bytes; bytes[0] = 1; env.log(); };\nrun();\n%%end".into(),
            &[],
        );
    let validation =
        crate::derive_scalar_program_with_layout(&parsed.result, ScalarTargetLayout::WASM32);
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let llvm = emit_scalar_llvm(&validation)
        .expect("core runtime LLVM with wasm extern")
        .to_text();
    assert!(
        llvm.contains("declare ptr @__wosy_core_alloc(i64, i64)"),
        "{llvm}"
    );
    assert!(
        llvm.contains("declare void @__wosy_core_system_panic()"),
        "{llvm}"
    );
    assert!(llvm.contains("wasm-import-module\"=\"host\""), "{llvm}");
}

#[test]
fn emits_mutable_typed_place_writes_for_wasm32_and_native64() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nstruct Buffer { u8 value; u8[3] bytes; }\nu8() write = fn { u8[3] values = [1, 2, 3]; Buffer holder = { .value = 4; .bytes = [5, 6, 7]; }; *!u8 writer = &!values[1]; values[0] = 8; holder.value = 9; *writer = 10; holder.bytes[2] = 11; values[0], values[2] = 12, 13; values[0] };\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.to_owned(), &[]);
        let validation = crate::derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );
        let llvm = emit_scalar_llvm(&validation)
            .expect("mutable place LLVM")
            .to_text();
        assert!(llvm.contains("getelementptr inbounds [3 x i8]"), "{llvm}");
        assert!(!llvm.contains("inttoptr"), "{llvm}");
        assert!(!llvm.contains("icmp ult"), "{llvm}");
    }
}

#[test]
fn serializes_each_extern_with_its_wasm_import_attribute_group() {
    let partition = LlvmPartition {
            module_name: "test".into(),
            declarations: vec![
                LlvmFunction {
                    name: "first".into(),
                    result: LlvmValueType::I32,
                    parameters: Vec::new(),
                    attributes: vec![LlvmFunctionAttributes {
                        group: 3,
                        wasm_import_module: "one".into(),
                        wasm_import_name: "first_import".into(),
                    }],
                    body: String::new(),
                },
                LlvmFunction {
                    name: "second".into(),
                    result: LlvmValueType::Void,
                    parameters: Vec::new(),
                    attributes: vec![LlvmFunctionAttributes {
                        group: 7,
                        wasm_import_module: "two".into(),
                        wasm_import_name: "second_import".into(),
                    }],
                    body: String::new(),
                },
            ],
            functions: Vec::new(),
            text: "; ModuleID = 'test'\nsource_filename = \"test\"\n\ndeclare i32 @first()\ndeclare void @second()\n".into(),
        };

    let text = partition.to_text();

    assert!(text.contains("declare i32 @first() #3"), "{text}");
    assert!(text.contains("declare void @second() #7"), "{text}");
    assert!(
            text.contains(
                "attributes #3 = { \"wasm-import-module\"=\"one\" \"wasm-import-name\"=\"first_import\" }"
            ),
            "{text}"
        );
    assert!(
            text.contains(
                "attributes #7 = { \"wasm-import-module\"=\"two\" \"wasm-import-name\"=\"second_import\" }"
            ),
            "{text}"
        );
}

#[test]
fn serializes_imports_in_metadata_order_without_changing_body_lines() {
    let attribute = |name: &str, group| LlvmFunction {
        name: name.into(),
        result: LlvmValueType::Void,
        parameters: Vec::new(),
        attributes: vec![LlvmFunctionAttributes {
            group,
            wasm_import_module: "imports".into(),
            wasm_import_name: format!("import{group}"),
        }],
        body: String::new(),
    };
    let source = "; ModuleID = 'test'\r\nsource_filename = \"test\"\r\n";
    for name in ["\"quoted\"", "\"quoted(@name)\""] {
        let raw = format!(
            "{source}\r\ndeclare void @first_extra()\r\ndeclare void @first()\r\ndeclare void @{name}()\r\ndeclare void @first() ; second instance\r\n\r\ndefine void @main() {{\r\n  ret void\r\n}}\r\n\r\n"
        );
        let partition = LlvmPartition {
            module_name: "test".into(),
            declarations: vec![attribute(name, 7), attribute("first", 3)],
            functions: Vec::new(),
            text: raw,
        };
        let expected = format!(
            "; ModuleID = 'test'\nsource_filename = \"test\"\n\ndeclare void @{name}() #7\ndeclare void @first() #3\n\nattributes #3 = {{ \"wasm-import-module\"=\"imports\" \"wasm-import-name\"=\"import3\" }}\nattributes #7 = {{ \"wasm-import-module\"=\"imports\" \"wasm-import-name\"=\"import7\" }}\n\ndeclare void @first_extra()\n\ndefine void @main() {{\n  ret void\n}}\n"
        );
        let mut streamed = Vec::new();
        partition.write_text(&mut streamed).expect("write extern declarations");
        assert_eq!(streamed, expected.as_bytes(), "{name}");
        assert_eq!(partition.to_text(), expected, "{name}");
    }
}

#[test]
fn serializes_without_externs_preserving_line_endings_and_separator() {
    let cases = [
        ("", ""),
        ("first\nsecond", "first\nsecond"),
        ("\r\nfirst\r\nlast\r", "\nfirst\nlast\r"),
        ("source_filename = \"m\"\n\n\nbody\n", "source_filename = \"m\"\n\nbody\n"),
        ("source_filename = \"m\"\r\n\r\n\r\n", "source_filename = \"m\"\n\n"),
    ];
    for (raw, expected) in cases {
        let partition = LlvmPartition {
            module_name: "test".into(),
            declarations: Vec::new(),
            functions: Vec::new(),
            text: raw.into(),
        };
        assert_eq!(partition.to_text(), expected);
    }
}

#[test]
fn preserves_callable_return_metadata_for_every_output_form() {
    let sequence = |types: Vec<ScalarType>| ScalarOutputSequence {
        outputs: types
            .into_iter()
            .map(|ty| ScalarOutput {
                ty,
                span: wosy_syntax::ByteSpan::new(0, 0),
            })
            .collect(),
        span: wosy_syntax::ByteSpan::new(0, 0),
    };

    assert_eq!(
        function_value_result(&sequence(Vec::new())).expect("zero-output function type"),
        LlvmValueType::Void
    );
    assert_eq!(
        function_value_result(&sequence(vec![ScalarType::I32])).expect("direct function type"),
        LlvmValueType::I32
    );
    assert_eq!(
        function_value_result(&sequence(vec![ScalarType::I32, ScalarType::Bool])).expect("aggregate function type"),
        LlvmValueType::Aggregate(vec![LlvmValueType::I32, LlvmValueType::I1])
    );
    assert_eq!(
        function_value_result(&sequence(vec![ScalarType::Unit, ScalarType::I32])).expect("unit aggregate function type"),
        LlvmValueType::Aggregate(vec![LlvmValueType::I8, LlvmValueType::I32])
    );
}

#[test]
fn collects_function_and_declaration_aggregate_metadata() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nenv = extern wasm \"metadata\" { unit() void_result; i32() direct_result; (i32, bool)() aggregate_result; (unit, i32)() unit_aggregate_result; };\nunit() local_void = fn { env.void_result() };\ni32() local_direct = fn { env.direct_result() };\n(i32, bool)() local_aggregate = fn { env.aggregate_result() };\n(unit, i32)() local_unit_aggregate = fn { env.unit_aggregate_result() };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let partition = emit_scalar_llvm(&validation).expect("LLVM metadata");
    let function_results = partition
        .functions
        .iter()
        .filter(|function| function.name.starts_with("local_"))
        .map(|function| function.result.clone())
        .collect::<Vec<_>>();
    let declaration_results = partition
        .declarations
        .iter()
        .map(|declaration| declaration.result.clone())
        .collect::<Vec<_>>();
    assert_eq!(
        function_results,
        vec![
            LlvmValueType::Aggregate(vec![LlvmValueType::I32, LlvmValueType::I1]),
            LlvmValueType::I32,
            LlvmValueType::Aggregate(vec![LlvmValueType::I8, LlvmValueType::I32]),
            LlvmValueType::Void,
        ]
    );
    assert_eq!(
        declaration_results,
        vec![
            LlvmValueType::Void,
            LlvmValueType::I32,
            LlvmValueType::Aggregate(vec![LlvmValueType::I32, LlvmValueType::I1]),
            LlvmValueType::Aggregate(vec![LlvmValueType::I8, LlvmValueType::I32]),
        ]
    );
}

#[test]
fn emits_typed_scalar_calls_and_verified_module() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let parsed = parse_source(
            source,
            "%%start\nbool() flag = fn { true };\nunit() touch = fn { i32 marker = 0; marker = marker; };\ni32() count = fn { 42 };\nbool selected = flag();\nunit done = touch();\ni32 result = count();\n%%end"
                .into(),
            &[],
        );
    let partition = emit_scalar_llvm(&derive_scalar_program(&parsed.result)).expect("LLVM");
    let text = partition.to_text();
    assert!(text.contains("call i1 @flag"));
    assert!(text.contains("call void @touch"));
    assert!(text.contains("call i32 @count"));
}

#[test]
fn emits_concrete_ordinary_generic_direct_call() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\ngeneric T;\nT(T) identity = fn(value) { value };\ni64 result = identity<i64>(1);\n%%end"
                    .into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let text = emit_scalar_llvm(&validation)
        .expect("ordinary generic LLVM")
        .to_text();

    assert!(text.contains("define i64 @wosy_generic__"), "{text}");
    assert!(text.contains("call i64 @wosy_generic__"), "{text}");

    let project = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(
            validation.program.clone(),
            Vec::new(),
        )],
        vec![source],
    ));
    let project_text = emit_scalar_project_llvm(&project)
        .expect("project ordinary generic LLVM")
        .to_text();
    assert!(
        project_text.contains("call i64 @wosy_generic__"),
        "{project_text}"
    );
}

#[test]
fn emits_concrete_ordinary_generic_multi_output_call() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\ngeneric T;\n(T, T)(T) pair = fn(value) { value };\ni64 first, i64 second = pair<i64>(1);\n%%end"
                    .into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let text = emit_scalar_llvm(&validation)
        .expect("ordinary generic multi-output LLVM")
        .to_text();

    assert!(
        text.contains("define { i64, i64 } @wosy_generic__"),
        "{text}"
    );
    assert!(text.contains("call { i64, i64 } @wosy_generic__"), "{text}");
    assert!(text.contains("extractvalue { i64, i64 }"), "{text}");
}

#[test]
fn lowers_ordinary_and_generic_overload_arms_with_ordered_outputs() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\ncast = overload {\n    i32(i64) => fn(value) { 1 };\n    generic T;\n    T(T) => fn(value) { value };\n};\npair = overload {\n    generic T;\n    (T, T)(T) => fn(value) { value, value };\n};\ni64 wide = 1;\ni32 narrow = cast(wide);\nbool flag = true;\nbool copied = cast(flag);\ni64 first, i64 second = pair(wide);\n%%end"
                    .into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let text = emit_scalar_llvm(&validation)
        .expect("overload LLVM")
        .to_text();

    assert!(text.contains("define i32 @wosy_generic__"), "{text}");
    assert!(text.contains("define i1 @wosy_generic__"), "{text}");
    assert!(
        text.contains("define { i64, i64 } @wosy_generic__"),
        "{text}"
    );
    assert!(text.contains("call i32 @wosy_generic__"), "{text}");
    assert!(text.contains("call i1 @wosy_generic__"), "{text}");
    assert!(text.contains("call { i64, i64 } @wosy_generic__"), "{text}");
    assert!(
        text.contains("extractvalue { i64, i64 } %call3, 0"),
        "{text}"
    );
    assert!(
        text.contains("extractvalue { i64, i64 } %call3, 1"),
        "{text}"
    );

    let project = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(
            validation.program.clone(),
            Vec::new(),
        )],
        vec![source],
    ));
    let project_text = emit_scalar_project_llvm(&project)
        .expect("project overload LLVM")
        .to_text();
    assert!(
        project_text.contains("call { i64, i64 } @wosy_generic__"),
        "{project_text}"
    );
}

#[test]
fn emits_explicit_generic_overload_returns_in_both_routes_and_targets() {
    let text = "%%start
pair = overload {
    generic T;
    (bool, T)(T) => fn(input) { true, input };
};
i64 value = 17;
bool flag, i64 number = pair(value);
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for (route, llvm) in [
            ("single", emit_scalar_build_single_module_llvm(&build)),
            ("project", emit_scalar_build_project_llvm(&build)),
        ] {
            let llvm = llvm
                .unwrap_or_else(|error| panic!("{route} {layout:?}: {error}"))
                .to_text();
            assert!(
                llvm.contains("define { i1, i64 } @wosy_generic__"),
                "{llvm}"
            );
            assert!(llvm.contains("call { i1, i64 } @wosy_generic__"), "{llvm}");
            assert!(llvm.contains("ret { i1, i64 }"), "{llvm}");
            for position in 0..2 {
                assert!(
                    llvm.contains(&format!("extractvalue {{ i1, i64 }} %call, {position}")),
                    "{llvm}"
                );
            }
        }
    }
}

#[test]
fn emits_distinct_overload_arms_for_shared_input_types() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nselect = overload {\n    (i32, bool)(i64) => fn(value) { 1, true };\n    (bool, i32)(i64) => fn(value) { true, 1 };\n};\ni64 input = 1;\ni32 integer, bool flag = select(input);\nbool boolean, i32 number = select(input);\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let text = emit_scalar_llvm(&validation)
        .expect("selected overload LLVM")
        .to_text();
    assert!(
        text.contains("define { i32, i1 } @wosy_generic__"),
        "{text}"
    );
    assert!(
        text.contains("define { i1, i32 } @wosy_generic__"),
        "{text}"
    );
    assert!(text.contains("call { i32, i1 } @wosy_generic__"), "{text}");
    assert!(text.contains("call { i1, i32 } @wosy_generic__"), "{text}");
}

#[test]
fn lowers_overload_arms_through_project_namespaces() {
    let child_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let child = derive_scalar_program(
        &parse_source(
            child_source.clone(),
            "%%start\nidentity = overload {\n    i64(i64) => fn(value) { value };\n};\n%%end"
                .into(),
            &[],
        )
        .result,
    )
    .program;
    let root_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
            &parse_source(
                root_source.clone(),
                "%%start\nchild = namespace package \"src/child.w\";\ni64 value = 1;\ni64 copied = child.identity(value);\n%%end".into(),
                &[],
            )
            .result,
        )
        .program;
    let namespace_bindings = root
        .items
        .iter()
        .filter_map(|item| match item {
            crate::ScalarItem::Namespace(namespace) => Some(crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: child_source.clone(),
                span: namespace.span,
            }),
            _ => None,
        })
        .collect();
    let validation = validate_scalar_project(ScalarProject::new(
        vec![
            ScalarModule::new(root_source.clone(), root.items, namespace_bindings),
            ScalarModule::new(child_source.clone(), child.items, Vec::new()),
        ],
        vec![root_source, child_source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let text = emit_scalar_project_llvm(&validation)
        .expect("namespaced overload LLVM")
        .to_text();
    assert!(text.contains("define i64 @wosy_generic__"), "{text}");
    assert!(text.contains("call i64 @wosy_generic__"), "{text}");
}

#[test]
fn lowers_generic_overload_arms_through_project_namespaces() {
    let child_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let child = derive_scalar_program(
            &parse_source(
                child_source.clone(),
                "%%start\nidentity = overload {\n    i32(i64) => fn(value) { 1 };\n    generic T;\n    T(T) => fn(value) { value };\n};\nbool initial = true;\nbool copied = identity(initial);\n%%end"
                    .into(),
                &[],
            )
            .result,
        )
        .program;
    let root_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let mut root = derive_scalar_program(
            &parse_source(
                root_source.clone(),
                "%%start\nchild = namespace package \"src/child.w\";\nchar value = 'a';\nchar copied = child.identity(value);\n%%end".into(),
                &[],
            )
            .result,
        )
        .program;
    let crate::ScalarItem::Binding(binding) = root
        .items
        .last_mut()
        .expect("qualified generic overload binding")
    else {
        panic!("qualified generic overload binding");
    };
    let crate::ScalarExpression::Call {
        overload_selection, ..
    } = &mut binding.value
    else {
        panic!("qualified generic overload call");
    };
    *overload_selection = Some(ScalarOverloadSelection {
        arm_index: 1,
        substitutions: BTreeMap::from([("T".into(), crate::ScalarType::Char)]),
    });
    let namespace_bindings = root
        .items
        .iter()
        .filter_map(|item| match item {
            crate::ScalarItem::Namespace(namespace) => Some(crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: child_source.clone(),
                span: namespace.span,
            }),
            _ => None,
        })
        .collect();
    let validation = crate::ScalarProjectValidation {
        project: ScalarProject::new(
            vec![
                ScalarModule::new(root_source.clone(), root.items, namespace_bindings),
                ScalarModule::new(child_source.clone(), child.items, Vec::new()),
            ],
            vec![root_source, child_source],
        ),
        diagnostics: Vec::new(),
    };

    let text = emit_scalar_project_llvm(&validation)
        .expect("namespaced generic overload LLVM")
        .to_text();
    assert!(text.contains("define i32 @wosy_generic__"), "{text}");
    assert!(text.contains("call i32 @wosy_generic__"), "{text}");
}

#[test]
fn rejects_source_invalid_utf8_rewrite_in_typed_call_arguments() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let mut program = derive_scalar_program(
        &parse_source(
            source.clone(),
            "%%start
struct utf8 {
    *?u8 data;
    u64 length;
}
u64(utf8) print = fn(text) { text.length };
utf8 value = { .data = null; .length = 0; };
u64 reported = print(value);
%%end"
                .into(),
            &[],
        )
        .result,
    );
    assert!(program.diagnostics.is_empty(), "{:?}", program.diagnostics);
    let crate::ScalarItem::Binding(binding) = &mut program.program.items[2] else {
        panic!("call binding");
    };
    let crate::ScalarExpression::Call { arguments, .. } = &mut binding.value else {
        panic!("call expression");
    };
    arguments[0] = crate::ScalarExpression::Utf8 {
        value: Vec::new(),
        span: wosy_syntax::ByteSpan::new(0, 0),
    };
    assert_eq!(
        emit_scalar_llvm(&program).expect_err("source-invalid typed rewrite must be rejected"),
        "cannot emit LLVM for an invalid scalar program",
    );
}

#[test]
fn emits_project_public_empty_utf8_output_call() {
    let std_source = SourceIdentity::new(
        "project".into(),
        "stdlib".into(),
        "src/bootstrap.w".into(),
        "r1".into(),
    );
    let std = derive_scalar_program(
        &parse_source(
            std_source.clone(),
            "%%start
struct utf8 {
    *?u8 data;
    u64 length;
}
(u64, bool)(utf8) print = fn(text) { text.length, true };
%%end"
                .into(),
            &[],
        )
        .result,
    )
    .program;
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
        &parse_source(
            source.clone(),
            "%%start
text = namespace stdlib \"src/bootstrap.w\";
u64 reported, bool complete = text.print(\"\");
%%end"
                .into(),
            &[],
        )
        .result,
    )
    .program;
    let validation = validate_scalar_project(ScalarProject::new(
        vec![
            ScalarModule::from_program(
                root,
                vec![crate::ScalarNamespaceBinding {
                    binding: "text".into(),
                    target: std_source.clone(),
                    span: wosy_syntax::ByteSpan::new(0, 0),
                }],
            ),
            ScalarModule::from_program(std, Vec::new()),
        ],
        vec![source, std_source.clone()],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_project_llvm(&validation)
        .expect("project public empty UTF-8 output LLVM")
        .to_text();

    assert!(
        text.contains("@wosy_utf8_literal_0 = private constant [0 x i8]"),
        "{text}"
    );
    assert!(text.contains("store i64 0"), "{text}");
    assert!(
        text.contains(&format!(
            "call {{ i64, i1 }} @{}(ptr %utf8_literal)",
            project_function_name(&std_source, "print")
        )),
        "{text}"
    );
}

#[test]
fn emits_wasi_read_into_with_one_iovec_for_wasm32_and_native64() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/read_into.w".into(),
        "r1".into(),
    );
    let text = "%%start
struct _Iovec { *?u8 data; u32 length; }
struct _Nread { u32 value; }
_wasi = extern wasm \"wasi_snapshot_preview1\" { unsafe i32(i32, *?_Iovec, i32, *?_Nread) _fd_read; };
i32(i32, *?_Iovec, *?_Nread) _fd_read_once = fn(descriptor, iovec_address, count_address) { unsafe { _wasi._fd_read(descriptor, iovec_address, 1, count_address) } };
(u64, bool)(*?u8, u64) read_into = fn(destination, capacity) {
	_Iovec entry = { .data = destination; .length = core.int_trunc<u32>(capacity); };
	_Nread count_cell = { .value = 0; };
	i32 result = 0;
	unsafe { result = _fd_read_once(0, &?entry, &?count_cell); };
	core.int_extend<u64>(count_cell.value), result == 0
};
*?u8 buffer = null;
u64 requested_capacity = 4;
u64 count = 0;
bool complete = false;
count, complete = read_into(buffer, requested_capacity);
%%end";
    for (layout, iovec_size) in [
        (ScalarTargetLayout::WASM32, 8),
        (ScalarTargetLayout::NATIVE64, 16),
    ] {
        let validation = derive_scalar_program_with_layout(
            &parse_source(source.clone(), text.into(), &[]).result,
            layout,
        );
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );
        let llvm = emit_scalar_llvm(&validation)
            .expect("read_into LLVM")
            .to_text();
        assert!(llvm.contains("wasm-import-name\"=\"fd_read"), "{llvm}");
        assert!(
            llvm.contains("i32 %descriptor4, ptr %iovec_address5, i32 1, ptr %count_address6"),
            "{llvm}"
        );
        assert!(
            llvm.contains(&format!("alloca [{iovec_size} x i8]")),
            "{llvm}"
        );
        assert!(llvm.contains("trunc i64"), "{llvm}");
        assert!(llvm.contains("zext i32"), "{llvm}");
        assert!(!llvm.contains("icmp eq i32 %destination"), "{llvm}");
    }
}

#[test]
fn emits_generic_integer_conversions_for_single_file_and_project() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let program = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\ni8() signed_result = fn { 1 };\ni16 signed_from_call = core.int_extend<i16>(signed_result());\ni64 signed_source = 42;\ni128 signed_wide = core.int_extend<i128>(signed_source);\nu64 unsigned_source = 42;\nu128 unsigned_wide = core.int_extend<u128>(unsigned_source);\ni8 signed_narrow = core.int_trunc<i8>(signed_wide);\nu8 unsigned_narrow = core.int_trunc<u8>(unsigned_wide);\n%%end".into(),
                &[],
            )
            .result,
        );
    let single = emit_scalar_llvm(&program)
        .expect("single-file conversion LLVM")
        .to_text();
    assert!(single.contains("sext i64"), "{single}");
    assert!(single.contains("sext i8"), "{single}");
    assert!(single.contains("zext i64"), "{single}");
    assert!(single.contains("trunc i128"), "{single}");

    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(program.program, Vec::new())],
        vec![source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let project = emit_scalar_project_llvm(&validation)
        .expect("project conversion LLVM")
        .to_text();
    assert!(project.contains("sext i64"), "{project}");
    assert!(project.contains("zext i64"), "{project}");
    assert!(project.contains("trunc i128"), "{project}");
}

#[test]
fn emits_float_conversions_for_single_file_and_project() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let program = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\nu64 uint_source = 42;\ni64 sint_source = 42;\nf64 wide_source = 1.5;\nf32 narrow_source = 1.5;\nf64 from_uint = core.uint_to_float<f64>(uint_source);\nf32 from_sint = core.sint_to_float<f32>(sint_source);\nf64 from_uint_literal = core.uint_to_float<f64>(7);\ni32 to_sint = core.float_to_sint_trunc<i32>(wide_source);\nu64 to_uint = core.float_to_uint_trunc<u64>(narrow_source);\nf32 narrowed = core.float_trunc<f32>(wide_source);\nf64 widened = core.float_extend<f64>(narrow_source);\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(program.diagnostics.is_empty(), "{:?}", program.diagnostics);
    let single = emit_scalar_llvm(&program)
        .expect("single-file float conversion LLVM")
        .to_text();
    assert!(single.contains("uitofp"), "{single}");
    assert!(single.contains("sitofp"), "{single}");
    assert!(single.contains("fptosi"), "{single}");
    assert!(single.contains("fptoui"), "{single}");
    assert!(single.contains("fptrunc"), "{single}");
    assert!(single.contains("fpext"), "{single}");

    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(program.program, Vec::new())],
        vec![source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let project = emit_scalar_project_llvm(&validation)
        .expect("project float conversion LLVM")
        .to_text();
    assert!(project.contains("uitofp"), "{project}");
    assert!(project.contains("sitofp"), "{project}");
    assert!(project.contains("fptosi"), "{project}");
    assert!(project.contains("fptoui"), "{project}");
    assert!(project.contains("fptrunc"), "{project}");
    assert!(project.contains("fpext"), "{project}");
}

#[test]
fn lowers_runtime_float_negation_as_ieee_fneg() {
    let text = r#"%%start
f32(f32) narrow = fn(value) { -value };
f64(f64) wide = fn(value) { -(value + value) };
f64(f64) flip_wide = fn(value) { -value };
i32(i32) integer = fn(value) { ~(-value) };
f32 positive32 = 0.0;
f32 negative32 = -0.0;
f64 positive64 = 0.0;
f64 negative64 = -0.0;
u32 sign32 = core.bitcast<u32>(narrow(positive32));
u32 clear32 = core.bitcast<u32>(narrow(negative32));
u64 sign64 = core.bitcast<u64>(flip_wide(positive64));
u64 clear64 = core.bitcast<u64>(flip_wide(negative64));
wide(positive64);
integer(2);
%%end"#;
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let standalone = derive_scalar_program_with_layout(
            &parse_source(source, text.into(), &[]).result,
            layout,
        );
        assert!(standalone.diagnostics.is_empty(), "{:?}", standalone.diagnostics);
        for partition in [
            emit_scalar_llvm(&standalone),
            emit_scalar_build_single_module_llvm(&checked),
            emit_scalar_build_project_llvm(&checked),
        ] {
            let ir = partition.unwrap().to_text();
            for expected in [
                "fneg float", "fneg double", "fadd double",
                "bitcast float", "bitcast double", "sub i32 0", "xor i32",
                "store float 0.000000e+00", "store float -0.000000e+00",
                "store double 0.000000e+00", "store double -0.000000e+00",
            ] {
                assert!(ir.contains(expected), "{layout:?}, missing {expected}: {ir}");
            }
            assert!(!ir.contains("fsub"), "{layout:?}: {ir}");
        }
    }
}

#[test]
fn emits_float_conversions_of_width_inferred_arithmetic() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start
i32(f32, f32) narrow = fn(a, b) { core.float_to_sint_trunc<i32>(a / b) };
u64(f64, f64) wide = fn(a, b) { core.float_to_uint_trunc<u64>(a * b) };
narrow(1.5, 2.0);
wide(1.5, 2.0);
%%end";
    let program = derive_scalar_program(&parse_source(source.clone(), text.into(), &[]).result);
    assert!(program.diagnostics.is_empty(), "{:?}", program.diagnostics);
    let single = emit_scalar_llvm(&program).unwrap().to_text();
    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(program.program, Vec::new())],
        vec![source],
    ));
    assert!(validation.diagnostics.is_empty(), "{:?}", validation.diagnostics);
    let project = emit_scalar_project_llvm(&validation).unwrap().to_text();
    for ir in [single, project] {
        for operation in ["fdiv float", "fptosi float", "fmul double", "fptoui double"] {
            assert!(ir.contains(operation), "{operation}: {ir}");
        }
        for operation in ["bitcast", "fptrunc", "fpext"] {
            assert!(!ir.contains(operation), "{operation}: {ir}");
        }
    }
}

#[test]
fn infers_float_width_for_literal_arithmetic_in_conversion_operands() {
    let text = r#"%%start
i32(f32) cell = fn(x) {
    core.float_to_sint_trunc<i32>((x + 344.0) / 56.0)
};
i32(f32) opposite = fn(x) {
    core.float_to_sint_trunc<i32>((2.0 + 3.0) - x)
};
u64(f64) wide = fn(x) {
    core.float_to_uint_trunc<u64>(x * 2.0 % 7.0)
};
u64(f64) wide_opposite = fn(x) {
    core.float_to_uint_trunc<u64>(10.0 / x)
};
i32 a = cell(7.0);
i32 b = opposite(2.0);
u64 c = wide(3.0);
u64 d = wide_opposite(2.0);
%%end"#;
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let standalone = derive_scalar_program_with_layout(
            &parse_source(source, text.into(), &[]).result,
            layout,
        );
        assert!(standalone.diagnostics.is_empty(), "{:?}", standalone.diagnostics);
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        for partition in [
            emit_scalar_llvm(&standalone),
            emit_scalar_build_single_module_llvm(&checked),
            emit_scalar_build_project_llvm(&checked),
        ] {
            let ir = partition.unwrap().to_text();
            for operation in [
                "fadd float", "fdiv float", "fsub float", "fptosi float",
                "fmul double", "frem double", "fdiv double", "fptoui double",
            ] {
                assert!(ir.contains(operation), "{layout:?}, missing {operation}: {ir}");
            }
            for forbidden in ["fpext", "fptrunc", "fptosi double", "fptoui float"] {
                assert!(!ir.contains(forbidden), "{layout:?}, unexpected {forbidden}: {ir}");
            }
        }
    }
}

#[test]
fn reports_ambiguous_or_mixed_float_literal_arithmetic_before_emission() {
    for argument in ["1.0 + (2.0 * 3.0)", "x + 1.0", "1.0 + x"] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let text = format!(
            "%%start\ni32(i32) convert = fn(x) {{ core.float_to_sint_trunc<i32>({argument}) }};\nconvert(2);\n%%end",
        );
        let parsed = parse_source(source.clone(), text, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let standalone = derive_scalar_program(&parsed.result);
        let project = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        );
        let project_diagnostics = match project {
            Ok(prepared) => analyze_scalar_build(&prepared).diagnostics().to_vec(),
            Err(error) => error.diagnostics.clone(),
        };
        for diagnostics in [standalone.diagnostics, project_diagnostics] {
            assert!(diagnostics.iter().any(|diagnostic|
                diagnostic.code == "B0003"
                    && diagnostic.message == "floating-point arithmetic requires a matching f32 or f64 context"
            ), "{argument}: {diagnostics:?}");
        }
    }
}

#[test]
fn emits_integer_conversions_with_checked_indexed_operand_types() {
    let text = r#"%%start
i32[2] stage = [-17, 0];
u32[2] unsigned_stage = [4000000000, 0];
u8() word = fn { core.int_trunc<u8>(stage[0] % 256) };
i64() signed_word = fn { core.int_extend<i64>(stage[0]) };
u64() unsigned_word = fn { core.int_extend<u64>(unsigned_stage[0]) };
u8 body_trunc = word();
i64 body_signed = signed_word();
u64 body_unsigned = unsigned_word();
u8 initializer_trunc = core.int_trunc<u8>(stage[0] % 256);
i64 initializer_signed = core.int_extend<i64>(stage[0]);
u64 initializer_unsigned = core.int_extend<u64>(unsigned_stage[0]);
f64 initializer_float = core.uint_to_float<f64>(unsigned_stage[0]);
%%end"#;
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        for partition in [
            emit_scalar_build_single_module_llvm(&checked),
            emit_scalar_build_project_llvm(&checked),
        ] {
            let ir = partition.unwrap().to_text();
            assert_eq!(ir.matches("srem i32").count(), 2, "{layout:?}: {ir}");
            for (op, destination) in [("trunc", "i8"), ("sext", "i64"), ("zext", "i64")] {
                assert_eq!(ir.lines().filter(|line| line.contains(" = ")
                    && line.contains("int_")
                    && line.contains(&format!(" = {op} i32 "))
                    && line.ends_with(&format!(" to {destination}"))).count(), 2, "{layout:?}: {ir}");
            }
            assert!(ir.lines().any(|line| line.contains(" = uitofp i32 ")
                    && line.ends_with(" to double")), "{layout:?}: {ir}");
        }
    }
}

#[test]
fn emits_bitcast_for_single_file_and_project() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let program = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\nchar letter = 'A';\nu32 code = core.bitcast<u32>(letter);\nf32 bits = core.bitcast<f32>(code);\nu32 roundtrip = core.bitcast<u32>(bits);\ni64 wider = 42;\nf64 dwbits = core.bitcast<f64>(wider);\ni64 back = core.bitcast<i64>(dwbits);\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(program.diagnostics.is_empty(), "{:?}", program.diagnostics);
    let single = emit_scalar_llvm(&program)
        .expect("single-file bitcast LLVM")
        .to_text();
    assert!(single.contains("bitcast"), "{single}");

    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(program.program, Vec::new())],
        vec![source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let project = emit_scalar_project_llvm(&validation)
        .expect("project bitcast LLVM")
        .to_text();
    assert!(project.contains("bitcast"), "{project}");
}

#[test]
fn emits_pointer_cast_for_single_file_and_project() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let program = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\nstruct Block {\n\tu8 tag;\n\tu32 value;\n}\n*?u8 base = null;\n*?u8 roundtrip = unsafe { core.pointer_cast<*?u8>(core.pointer_cast<*?Block>(base)) };\n*?u8(*?u8) ident = fn(pointer) { unsafe { core.pointer_cast<*?u8>(pointer) } };\nu8[4] bytes = [1, 2, 3, 4];\n*?u8 addr = unsafe { core.pointer_cast<*?u8>(&?bytes[2]) };\n*u8 shared = unsafe { core.pointer_cast<*u8>(base) };\n*!u8 exclusive = unsafe { core.pointer_cast<*!u8>(base) };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(program.diagnostics.is_empty(), "{:?}", program.diagnostics);
    let single = emit_scalar_llvm(&program)
        .expect("single-file pointer cast LLVM")
        .to_text();
    assert!(
        single.contains("define ptr @ident(ptr %pointer)"),
        "{single}"
    );
    assert!(single.contains("ret ptr %pointer2"), "{single}");
    assert!(
        single.contains("store ptr %base, ptr @roundtrip"),
        "{single}"
    );
    assert!(single.contains("store ptr %base4, ptr @shared"), "{single}");
    assert!(
        single.contains("store ptr %base5, ptr @exclusive"),
        "{single}"
    );
    assert!(!single.contains("inttoptr"), "{single}");
    assert!(!single.contains("deref_null"), "{single}");

    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(program.program, Vec::new())],
        vec![source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let project = emit_scalar_project_llvm(&validation)
        .expect("project pointer cast LLVM")
        .to_text();
    assert!(project.contains("(ptr %pointer)"), "{project}");
    assert!(project.contains("ret ptr %pointer2"), "{project}");
    assert!(project.contains("store ptr %base, ptr @"), "{project}");
    assert!(project.contains("store ptr %base4, ptr @"), "{project}");
    assert!(project.contains("store ptr %base5, ptr @"), "{project}");
    assert!(!project.contains("inttoptr"), "{project}");
    assert!(!project.contains("deref_null"), "{project}");
}

#[test]
fn emits_guard_for_direct_pointer_cast_dereference_in_single_file_and_project() {
    for (destination, field) in [
        ("*u8", false),
        ("*!u8", false),
        ("*Record", true),
        ("*!Record", true),
    ] {
        let source = SourceIdentity::new(
            "project".into(),
            "package".into(),
            "src/main.w".into(),
            "r1".into(),
        );
        let program = derive_scalar_program(
            &parse_source(
                source.clone(),
                format!(
                    "%%start\n{}u8(*?u8) read = fn(pointer) {{ unsafe {{ {} }} }};\n%%end",
                    if field {
                        "struct Record { u8 tag; }\n"
                    } else {
                        ""
                    },
                    if field {
                        format!("(*core.pointer_cast<{destination}>(pointer)).tag")
                    } else {
                        format!("*core.pointer_cast<{destination}>(pointer)")
                    },
                ),
                &[],
            )
            .result,
        );
        assert!(program.diagnostics.is_empty(), "{:?}", program.diagnostics);
        let single = emit_scalar_llvm(&program)
            .expect("single-file direct pointer cast dereference LLVM")
            .to_text();
        assert!(single.contains("call void @__wosy_std_check_non_null_address("), "{single}");
        assert!(single.contains("define internal void @__wosy_std_check_non_null_address("), "{single}");
        assert!(!single.contains("deref_null"), "{single}");
        assert!(
            single.contains("call void @__wosy_core_system_panic()"),
            "{destination}: {single}"
        );
        assert!(!single.contains("inttoptr"), "{destination}: {single}");
        assert!(single.contains("load i8"), "{destination}: {single}");
        if field {
            assert!(
                single.contains("getelementptr inbounds"),
                "{destination}: {single}"
            );
        }

        let validation = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(program.program, Vec::new())],
            vec![source],
        ));
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );
        let project = emit_scalar_project_llvm(&validation)
            .expect("project direct pointer cast dereference LLVM")
            .to_text();
        assert!(project.contains("call void @__wosy_std_check_non_null_address("), "{project}");
        assert!(project.contains("define internal void @__wosy_std_check_non_null_address("), "{project}");
        assert!(!project.contains("deref_null"), "{project}");
        assert!(
            project.contains("call void @__wosy_core_system_panic()"),
            "{destination}: {project}"
        );
        assert!(!project.contains("inttoptr"), "{destination}: {project}");
        assert!(project.contains("load i8"), "{destination}: {project}");
        if field {
            assert!(
                project.contains("getelementptr inbounds"),
                "{destination}: {project}"
            );
        }
    }
}

#[test]
fn emits_raw_offset_and_load_for_single_file_and_project() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let program = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\nu8(*?u8, i64) read = fn(pointer, index) { unsafe { core.load<u8>(core.offset<u8>(pointer, index)) } };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(program.diagnostics.is_empty(), "{:?}", program.diagnostics);
    let single = emit_scalar_llvm(&program)
        .expect("single-file offset and load LLVM")
        .to_text();
    assert!(!single.contains("inttoptr"), "{single}");
    assert!(single.contains("getelementptr inbounds i8"), "{single}");
    assert!(!single.contains("ptrtoint"), "{single}");
    assert!(single.contains("load i8"), "{single}");

    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(program.program, Vec::new())],
        vec![source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let project = emit_scalar_project_llvm(&validation)
        .expect("project offset and load LLVM")
        .to_text();
    assert!(!project.contains("inttoptr"), "{project}");
    assert!(project.contains("getelementptr inbounds i8"), "{project}");
    assert!(!project.contains("ptrtoint"), "{project}");
    assert!(project.contains("load i8"), "{project}");
}

#[test]
fn emits_generic_integer_conversion_for_struct_member_source() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let program = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\nstruct utf8 {\n\tu64 length;\n}\nu32(utf8) truncate = fn(text) { core.int_trunc<u32>(text.length) };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(program.diagnostics.is_empty(), "{:?}", program.diagnostics);
    let single = emit_scalar_llvm(&program)
        .expect("single-file member conversion LLVM")
        .to_text();
    assert!(single.contains("trunc i64"), "{single}");

    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(program.program, Vec::new())],
        vec![source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let project = emit_scalar_project_llvm(&validation)
        .expect("project member conversion LLVM")
        .to_text();
    assert!(project.contains("trunc i64"), "{project}");
}

#[test]
fn emits_unary_bitwise_and_shift_instructions() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/operators.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nbool(bool) logical_not = fn(value) { !value };\ni32(i32) bitwise_not = fn(value) { ~value };\ni32(i32, i32) bitwise = fn(left, right) { (left & right) | (left ^ right) };\ni32(i32, i32) signed_shift = fn(value, count) { (value << count) >> count };\nu32(u32, u32) unsigned_shift = fn(value, count) { value >> count };\nbool inverted = logical_not(true);\ni32 complemented = bitwise_not(1);\ni32 combined = bitwise(7, 3);\ni32 shifted = signed_shift(8, 1);\nu32 logical_shifted = unsigned_shift(8, 1);\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("operator LLVM")
        .to_text();
    assert!(text.contains("xor i1"), "{text}");
    assert!(text.contains("xor i32"), "{text}");
    assert!(text.contains("and i32"), "{text}");
    assert!(text.contains("or i32"), "{text}");
    assert!(text.contains("shl i32"), "{text}");
    assert!(text.contains("ashr i32"), "{text}");
    assert!(text.contains("lshr i32"), "{text}");
}

#[test]
fn emits_signed_comparisons_to_contextual_negative_literals() {
    let text = "%%start
bool(i8) at_minimum = fn(value) { value != -128 };
bool(i16) above_minimum = fn(value) { value > -32768 };
i8(i8) calc = fn(value) { value };
i8 answer = calc(-128);
if (answer != -128) { core.system_panic(); };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for partition in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = partition.expect("typed integer comparisons must produce valid LLVM").to_text();
            assert!(ir.contains("icmp ne i8") && ir.contains(", -128"), "{ir}");
            assert!(ir.contains("icmp sgt i16") && ir.contains(", -32768"), "{ir}");
        }
    }
}

#[test]
fn emits_typed_integer_negation_and_signed_division_remainder() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/negate.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\ni32(i32) negate = fn(value) { -value };\ni8(i8) negate_narrow = fn(value) { -value };\ni32 quotient = -7 / 3;\ni32 remainder = -7 % 3;\ni32 computed_quotient = negate(7) / 3;\ni32 computed_remainder = negate(7) % 3;\ni8 seed = 7;\ni8 signed = negate_narrow(seed);\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("negation LLVM")
        .to_text();
    assert!(text.contains("store i32 -2"), "{text}");
    assert!(text.contains("store i32 -1"), "{text}");
    assert!(text.contains("sub i32 0, %value"), "{text}");
    assert!(text.contains("sdiv i32 %call, 3"), "{text}");
    assert!(text.contains("srem i32 %call1, 3"), "{text}");
    assert!(text.contains("sub i8 0, %value"), "{text}");
    assert!(text.contains("store i8 %call2"), "{text}");
}

#[test]
fn emits_unit_if_with_then_and_merge_blocks_without_phi() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/unit_if.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nunit() touch = fn { 1; };\nunit() run = fn { if (true) { touch(); }; };\n%%end"
                    .into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("unit conditional LLVM")
        .to_text();
    let run = text.split("define void @run").nth(1).expect("run function");
    assert!(
        run.contains("br i1 true, label %if.then, label %if.merge"),
        "{run}"
    );
    assert!(run.contains("if.then:"), "{run}");
    assert!(run.contains("if.merge:"), "{run}");
    assert!(!run.contains(" phi "), "{run}");
}

#[test]
fn prepared_ordered_bitwise_comparisons_use_checked_integer_signedness() {
    let source = r#"%%start
        bool(u32) below_unsigned = fn(input) { (1 | input) < 2 };
        bool(i32) below_signed = fn(input) { (1 | input) < 2 };
        u32 unsigned_input = 17;
        i32 signed_input = 17;
        (1 | unsigned_input) < 2;
        (1 | signed_input) < 2;
    %%end"#;
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for ir in [
            emit_scalar_build_single_module_llvm(&build).unwrap().to_text(),
            emit_scalar_build_project_llvm(&build).unwrap().to_text(),
        ] {
            assert_eq!(ir.matches("icmp ult i32").count(), 2, "{ir}");
            assert_eq!(ir.matches("icmp slt i32").count(), 2, "{ir}");
        }
    }
}

#[test]
fn emits_float_types_literals_operations_and_comparisons() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/floats.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nf32(f32) identity = fn(value) { value };\nf32 a = 1.25;\nf64 b = 2e1;\nf32 sum = a + 2.5;\nf32 echoed = identity(4e-1);\nb < 3e1;\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation).expect("float LLVM").to_text();
    assert!(text.contains("global float"), "{text}");
    assert!(text.contains("global double"), "{text}");
    assert!(text.contains("fadd float"), "{text}");
    assert!(text.contains("fcmp olt double"), "{text}");
    assert!(text.contains("call float @identity(float"), "{text}");
}

#[test]
fn emits_distinct_char_and_artifact_id_primitive_signatures() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nenv = extern wasm \"primitive\" { char() read_char; artifact_id() read_artifact; };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let partition = emit_scalar_llvm(&validation).expect("primitive LLVM");
    let text = partition.to_text();
    assert!(text.contains("declare i32 @wosy_extern__"));
    assert!(text.contains("declare ptr @wosy_extern__"));
    assert!(text.contains("wasm-import-name\"=\"read_char"));
    assert!(text.contains("wasm-import-name\"=\"read_artifact"));
}

#[test]
fn emits_generic_extern_module_symbol_and_signature() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nenv = extern wasm \"helper\" { i32(i32) read; unit() flush; };\ni32 value = env.read(7);\nenv.flush();\n%%end".into(),
                &[],
            )
            .result,
        );
    let partition = emit_scalar_llvm(&validation).expect("generic extern LLVM");
    assert_eq!(partition.declarations.len(), 2);
    assert!(partition.declarations[0].name.starts_with("wosy_extern__"));
    assert_eq!(
        partition.declarations[0].attributes[0].wasm_import_module,
        "helper"
    );
    assert!(partition.declarations[1].name.starts_with("wosy_extern__"));
    assert!(partition.to_text().contains("declare i32 @wosy_extern__"));
    assert!(partition.to_text().contains("declare void @wosy_extern__"));
    assert!(partition.to_text().contains("call i32 @wosy_extern__"));
}

#[test]
fn extern_import_module_roundtrips_escaped_llvm_attribute_bytes() {
    use inkwell::{attributes::AttributeLoc, memory_buffer::MemoryBuffer};

    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
        &parse_source(
            source,
            r#"%%start
env = extern wasm "café\" tools\\path\n\t" { i32() read; };
i32 value = env.read();
%%end"#
                .into(),
            &[],
        )
        .result,
    );
    assert!(validation.diagnostics.is_empty(), "{:?}", validation.diagnostics);
    let partition = emit_scalar_llvm(&validation).expect("valid Wosy import");
    let [declaration] = partition.declarations.as_slice() else {
        panic!("expected one extern declaration")
    };
    let ir = partition.to_text();
    assert!(ir.contains(r#"wasm-import-module"="caf\C3\A9\22 tools\5Cpath\0A\09""#));
    let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "extern-attribute");
    let context = Context::create();
    let module = context.create_module_from_ir(buffer).expect("parse emitted LLVM");
    module.verify().expect("verify emitted LLVM");
    let function = module.get_function(&declaration.name).expect("extern symbol");
    for (key, expected) in [
        ("wasm-import-module", "café\" tools\\path\n\t"),
        ("wasm-import-name", "read"),
    ] {
        let attribute = function
            .get_string_attribute(AttributeLoc::Function, key)
            .expect("extern string attribute");
        assert_eq!(attribute.get_string_value().to_bytes(), expected.as_bytes());
    }
}

#[test]
fn extern_import_groups_do_not_replace_llvm_function_attributes() {
    use inkwell::{attributes::AttributeLoc, memory_buffer::MemoryBuffer};

    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start
scene = extern wasm \"showcase\" { unit() mesh; };
events = extern wasm \"events\" { unit() frame; };
u8[2] row = [1, 2];
u8[2][2] grid = [row, row];
scene.mesh();
events.frame();
%%end";
    let parsed = parse_source(source.clone(), text.into(), &[]);
    let single = derive_scalar_program_with_layout(&parsed.result, ScalarTargetLayout::WASM32);
    assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
    let single_partition = emit_scalar_llvm(&single).unwrap();
    let project = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(single.program, Vec::new())],
        vec![source],
    ));
    assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
    let project_partition = emit_scalar_project_llvm(&project).unwrap();

    for partition in [single_partition, project_partition] {
        let ir = partition.to_text();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "extern-groups");
        let context = Context::create();
        let module = context.create_module_from_ir(buffer).expect("parse emitted LLVM");
        module.verify().expect("verify emitted LLVM");
        assert_eq!(partition.declarations.len(), 2, "{ir}");
        for (declaration, (module_name, import_name)) in partition
            .declarations
            .iter()
            .zip([("showcase", "mesh"), ("events", "frame")])
        {
            let attributes = &declaration.attributes[0];
            assert_eq!(attributes.wasm_import_module, module_name);
            assert_eq!(attributes.wasm_import_name, import_name);
            assert!(
                ir.contains(&format!("declare void @{}() #{}", declaration.name, attributes.group)),
                "{ir}"
            );
            let function = module.get_function(&declaration.name).unwrap();
            for (key, expected) in [
                ("wasm-import-module", module_name),
                ("wasm-import-name", import_name),
            ] {
                let attribute = function.get_string_attribute(AttributeLoc::Function, key).unwrap();
                assert_eq!(attribute.get_string_value().to_bytes(), expected.as_bytes());
            }
        }
        assert!(module.get_functions().any(|function| {
            !function.is_null()
                && function.count_basic_blocks() > 0
                && function
                    .get_string_attribute(AttributeLoc::Function, "target-features")
                    .is_some_and(|attribute| attribute.get_string_value().to_bytes() == b"+bulk-memory")
        }), "{ir}");
        assert!(ir.contains("attributes #") && ir.contains("memory(argmem: readwrite)"), "{ir}");
    }
}

#[test]
fn emits_injective_extern_identity_for_same_symbols() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nleft = extern wasm \"shared\" { i32() same; };\nright = extern wasm \"shared\" { i32() same; };\nother = extern wasm \"other\" { i32() same; };\ni32 first = left.same();\ni32 second = right.same();\ni32 third = other.same();\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let partition = emit_scalar_llvm(&validation).expect("colliding extern LLVM");
    assert_eq!(partition.declarations.len(), 3, "{}", partition.to_text());
    assert_eq!(
        partition
            .declarations
            .iter()
            .map(|declaration| declaration.name.as_str())
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        3
    );
    assert_eq!(
        partition
            .declarations
            .iter()
            .map(|declaration| declaration.attributes[0].wasm_import_name.as_str())
            .collect::<Vec<_>>(),
        vec!["same", "same", "same"]
    );
    assert_eq!(
        partition
            .declarations
            .iter()
            .map(|declaration| declaration.attributes[0].wasm_import_module.as_str())
            .collect::<Vec<_>>(),
        vec!["shared", "shared", "other"]
    );
    let text = partition.to_text();
    for declaration in &partition.declarations {
        assert!(text.contains(&format!("call i32 @{}()", declaration.name)));
        let attributes = &declaration.attributes[0];
        assert!(
            text.contains(&format!(
                "declare i32 @{}() #{}",
                declaration.name, attributes.group
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!(
                "attributes #{} = {{ \"wasm-import-module\"=\"{}\" \"wasm-import-name\"=\"{}\" }}",
                attributes.group, attributes.wasm_import_module, attributes.wasm_import_name
            )),
            "{text}"
        );
    }
}

#[test]
fn emits_ordered_multi_output_aggregate_returns_calls_and_receivers() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nenv = extern wasm \"helper\" { (i32, u64)() read; };\n(i32, u64)() pair = fn { env.read() };\ni32 first, u64 second = pair();\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let partition = emit_scalar_llvm(&validation).expect("multi-output LLVM");
    let text = partition.to_text();
    assert!(text.contains("define { i32, i64 } @pair"), "{text}");
    assert!(
        text.contains("declare { i32, i64 } @wosy_extern__"),
        "{text}"
    );
    assert!(text.contains("call { i32, i64 } @pair"), "{text}");
    assert!(text.contains("extractvalue { i32, i64 }"), "{text}");
    assert!(
        text.contains("extractvalue { i32, i64 } %call, 0"),
        "{text}"
    );
    assert!(
        text.contains("extractvalue { i32, i64 } %call, 1"),
        "{text}"
    );
}

#[test]
fn forwards_ordered_scalar_call_in_conditional_arm() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), "%%start\n(i32, f64)() pair = fn { 17, 2.5 };\n(i32, f64)(bool) choose = fn(flag) { if (flag) { pair() } else { 42, 3.5 } };\n%%end".into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let checked = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(checked.diagnostics.is_empty(), "{:?}", checked.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(checked.program.clone(), Vec::new())], vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for emitted in [emit_scalar_llvm(&checked), emit_scalar_project_llvm(&project)] {
            let llvm = emitted.expect("scalar aggregate call").to_text();
            assert_eq!(llvm.lines().filter(|line| line.contains("call { i32, double }")).count(), 1, "{llvm}");
            assert!(llvm.contains("ret { i32, double }"), "{llvm}");
        }
    }
}

#[test]
fn preserves_contextual_records_and_concrete_i64_in_scalar_calls() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let text = "%%start\nstruct Event { i64 tick; }\nEvent(bool, i64) make_event = fn(flag, tick) { if (flag) { if (true) { { .tick = tick; } } else { { .tick = 4; } } } else { { .tick = 2; } } };\nbool(i64, i64) compare = fn(a, b) { (a + b) < a };\nbool(i64, i64) one = fn(end, begin) { end-begin==1 };\nu8(i64) bit = fn(begin) { core.int_trunc<u8>(begin%8) };\nu64(i64,i64) bits = fn(a,b) { core.bitcast<u64>(a+b) };\n%%end";
    let parsed = parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(single.program.clone(), Vec::new())], vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for ir in [emit_scalar_llvm(&single), emit_scalar_project_llvm(&project)] {
            let ir = ir.expect("typed record and i64 arithmetic").to_text();
            assert!(ir.contains("add i64"), "{ir}");
            assert!(ir.contains("icmp slt i64"), "{ir}");
        }
    }
}

#[test]
fn rejects_wrong_scalar_forwarded_outputs_and_mixed_concrete_widths() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for (code, program) in [
        ("B0004", "i32() only = fn { 7 }; (i32, f64)(bool) choose = fn(flag) { if (flag) { only() } else { 4, 1.5 } };"),
        ("B0003", "bool(i64,i32) different = fn(a,b) { (a+b) == a };"),
    ] {
        let parsed = parse_source(source.clone(), format!("%%start\n{program}\n%%end"), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, ScalarTargetLayout::NATIVE64);
        assert!(single.diagnostics.iter().any(|d| d.code == code), "{:?}", single.diagnostics);
    }
}

#[test]
fn emits_canonical_tail_conditionals_in_both_routes_and_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let parse = |outputs: &str| {
        parse_source(
            source.clone(),
            format!(
                "%%start\nbool() choose = fn {{ true }};\n{outputs:11}() pair = fn {{ if (choose()) {{ if (true) {{ 17, true }} else {{ 42, false }} }} else {{ 8, true }} }};\n%%end"
            ),
            &[],
        )
    };
    let parsed = parse("(i32, bool)");
    // The one-output declaration preserves the raw body during extraction; the
    // output field's fixed width keeps the original source spans.
    let raw = parse("i32");
    assert!(raw.diagnostics.is_empty(), "{:?}", raw.diagnostics);
    let raw = derive_scalar_program(&raw.result);
    let [_, ScalarItem::Function(pair)] = raw.program.items.as_slice() else {
        panic!("expected choose and pair");
    };
    assert_eq!(pair.body.final_expressions().count(), 1);

    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let mut single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let mut project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for items in [
            &mut single.program.items,
            &mut project.project.modules[0].items,
        ] {
            let [_, ScalarItem::Function(function)] = items.as_mut_slice() else {
                panic!("expected choose and pair");
            };
            assert_eq!(function.body.span, pair.body.span);
            function.body = pair.body.clone();
        }

        for llvm in [
            emit_scalar_llvm(&single)
                .expect("canonical single LLVM")
                .to_text(),
            emit_scalar_project_llvm(&project)
                .expect("canonical project LLVM")
                .to_text(),
        ] {
            assert_eq!(llvm.matches("call i1").count(), 1, "{llvm}");
            assert_eq!(llvm.matches("phi { i32, i1 }").count(), 2, "{llvm}");
            assert!(llvm.contains("{ i32 17, i1 true }"), "{llvm}");
            assert!(llvm.contains("{ i32 42, i1 false }"), "{llvm}");
            assert!(llvm.contains("{ i32 8, i1 true }"), "{llvm}");
            assert!(llvm.contains("ret { i32, i1 }"), "{llvm}");
        }
    }
}

#[test]
fn emits_nested_conditional_multi_outputs_in_aggregate_order() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\n(i32, bool)() pair = fn { if (true) { if (true) { 1, true } else { 2, false } } else { 3, true } };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );

    let text = emit_scalar_llvm(&validation)
        .expect("nested conditional LLVM")
        .to_text();
    let pair = text
        .split("define { i32, i1 } @pair")
        .nth(1)
        .expect("pair function");
    assert_eq!(pair.matches("phi { i32, i1 }").count(), 2, "{pair}");
    assert!(pair.contains("{ i32 1, i1 true }"), "{pair}");
    assert!(pair.contains("{ i32 2, i1 false }"), "{pair}");
    assert!(pair.contains("{ i32 3, i1 true }"), "{pair}");
    assert!(pair.contains("ret { i32, i1 }"), "{pair}");
}

#[test]
fn materializes_multi_output_assignments_before_ordered_writes() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\n(i32, i32)(i32, i32) pair = fn(first, second) { first, second };\ni32() swap = fn { i32 left = 1; i32 right = 2; right, left = pair(left, right); left };\ni32() inferred = fn { first, second = pair(3, 4); first + second };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("ordered assignment LLVM")
        .to_text();
    let swap = text.split("define i32 @swap").nth(1).expect("swap");
    let call = swap.find("call { i32, i32 } @pair").expect("pair call");
    let first_output = swap
        .find("extractvalue { i32, i32 } %call, 0")
        .expect("first output");
    let second_output = swap
        .find("extractvalue { i32, i32 } %call, 1")
        .expect("second output");
    let right_store = swap.rfind("ptr %right").expect("right store");
    let left_store = swap.rfind("ptr %left").expect("left store");
    assert!(call < first_output, "{swap}");
    assert!(first_output < second_output, "{swap}");
    assert!(second_output < right_store, "{swap}");
    assert!(right_store < left_store, "{swap}");

    let inferred = text.split("define i32 @inferred").nth(1).expect("inferred");
    assert!(inferred.contains("%first = alloca i32"), "{inferred}");
    assert!(inferred.contains("%second = alloca i32"), "{inferred}");
}

#[test]
fn assignment_destinations_are_retained_before_any_write_on_both_targets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let text = "%%start\nunit() check = fn { u8 first = 1; u8 second = 2; *!u8 selected = &!first; selected, *selected = &!second, 9; u8 observed = *selected; u8 first_expected = 9; u8 observed_expected = 2; if (first != first_expected || observed != observed_expected) { core.system_panic(); }; };\ncheck();\n%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(
                single.program.clone(),
                Vec::new(),
            )],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).unwrap().to_text(),
            emit_scalar_project_llvm(&project).unwrap().to_text(),
        ] {
            let lines = llvm.lines().collect::<Vec<_>>();
            let selected_stores = lines
                .iter()
                .enumerate()
                .filter_map(|(index, line)| {
                    (line.contains("store ptr ")
                        && line.contains(", ptr %selected,"))
                    .then_some(index)
                })
                .collect::<Vec<_>>();
            assert_eq!(selected_stores.len(), 2, "{llvm}");
            let byte_write = lines
                .iter()
                .enumerate()
                .find_map(|(index, line)| (index > selected_stores[1] && line.contains("store i8 ") && !line.contains("ptr %assignment_value")).then_some(index))
                .unwrap_or_else(|| panic!("retained byte destination: {llvm}"));
            let selector_loads = lines
                .iter()
                .enumerate()
                .filter(|(index, line)| {
                    *index > selected_stores[0]
                        && *index < byte_write
                        && line.contains("load ptr, ptr %selected,")
                })
                .collect::<Vec<_>>();
            assert_eq!(selector_loads.len(), 1, "{llvm}");
            let (selector_index, selector_line) = selector_loads[0];
            assert!(selected_stores[0] < selector_index, "{llvm}");
            assert!(selector_index < selected_stores[1], "{llvm}");
            assert!(selected_stores[1] < byte_write, "{llvm}");
            let selector_value = selector_line.split_whitespace().next().unwrap();
            let null_test = lines
                .iter()
                .enumerate()
                .find(|(_, line)| {
                    line.contains(&format!("call void @__wosy_std_check_non_null_address(ptr {selector_value})"))
                })
                .expect("retained selector pointer");
            assert!(selector_index < null_test.0, "{llvm}");
            assert!(null_test.0 < selected_stores[1], "{llvm}");
            let retained_pointer = selector_value;
            let staged_nine = lines
                .iter()
                .position(|line| line.contains("store i8 9, ptr %assignment_value"))
                .expect("staged byte replacement");
            let replacement_slot = lines[staged_nine]
                .split_once(", ptr ")
                .unwrap()
                .1
                .split(',')
                .next()
                .unwrap();
            let replacement_load = lines
                .iter()
                .enumerate()
                .find(|(_, line)| line.contains(&format!("load i8, ptr {replacement_slot},")))
                .expect("materialized byte replacement");
            assert!(staged_nine < replacement_load.0, "{llvm}");
            assert!(replacement_load.0 < selector_index, "{llvm}");
            let replacement = replacement_load.1.split_whitespace().next().unwrap();
            assert!(
                lines[byte_write]
                    .contains(&format!("store i8 {replacement}, ptr {retained_pointer},")),
                "{llvm}"
            );
        }
    }
}

#[test]
fn fixed_bool_array_places_use_target_width_addresses() {
    let text = "%%start\nbool[2] ready = [false, false];\nu64(u64) select_index = fn(index) { index };\nbool(u64) set_ready = fn(index) { ready[select_index(index)] = true; ready[index] };\n%%end";
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let source = SourceIdentity::new(
            "project".into(), "package".into(), "src/main.w".into(), "r1".into(),
        );
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|invalid| panic!("{:?}", invalid.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let llvm = emit_scalar_build_single_module_llvm(&build).expect("fixed bool array LLVM").to_text();
        let body = llvm.split_once("define i1 @set_ready(").expect("bool function").1
            .split_once("\n}").expect("bool body").0;
        assert_eq!(body.matches("call i64 @select_index(").count(), 1, "{body}");
        let policy = body.find("call void @__wosy_std_check_index_in_extent(i64").expect("scalar write uses the selected std");
        let address = body.find("getelementptr inbounds [2 x i1]").expect("fixed scalar destination");
        assert!(policy < address, "{body}");
        let addresses = body.lines().filter(|line| {
            line.contains("getelementptr inbounds [2 x i1]")
        }).collect::<Vec<_>>();
        assert_eq!(addresses.len(), 2, "{body}");
        if target_layout == ScalarTargetLayout::WASM32 {
            assert_eq!(body.lines().filter(|line| {
                line.contains("trunc i64") && line.contains(" to i32")
            }).count(), 2, "{body}");
            assert!(addresses.iter().all(|line| line.contains(", i32 %array_address_index")), "{body}");
        } else {
            assert!(!body.contains("trunc i64"), "{body}");
            assert!(addresses.iter().all(|line| line.contains(", i64 %")), "{body}");
        }
    }
}

#[test]
fn indexed_copy_aggregate_assignment_guards_the_single_saved_selector() {
    let text = "%%start\nstruct copy Entry { u8 value; }\nEntry[2] entries = [{ .value = 1; }, { .value = 2; }];\nu64(u64) select_index = fn(index) { index };\nu8(u8) replacement = fn(value) { value };\nunit(u64, u8) update = fn(index, value) { entries[select_index(index)] = { .value = replacement(value); }; };\n%%end";
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|invalid| panic!("{:?}", invalid.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let llvm = emit_scalar_build_single_module_llvm(&build).expect("checked assignment LLVM").to_text();
        let body = llvm.split_once("define void @update(").expect("update function").1
            .split_once("\n}").expect("update body").0;
        let selector = "call i64 @select_index(";
        let rhs = body.find("call i8 @replacement(").expect("replacement");
        let selector_at = body.find(selector).expect("selector");
        assert_eq!(body.matches(selector).count(), 1);
        let check = body.find("call void @__wosy_std_check_index_in_extent(i64").expect("full-width std helper");
        let address = body[check..].find("getelementptr inbounds").expect("valid destination") + check;
        assert!(rhs < selector_at && selector_at < check && check < address, "{body}");
        assert!(body[check..address].contains(", i64 2)"), "{body}");
        assert!(!body.contains("call void @__wosy_core_system_panic()"), "{body}");
        assert!(body[address..].contains("@llvm.memmove"), "{body}");
    }
}

#[test]
fn assignment_selector_effects_execute_once_after_rhs_on_both_targets() {
    for (target_layout, pointer_type, text) in [
        (
            ScalarTargetLayout::NATIVE64,
            "i64",
            include_str!("../../../../tests/fixtures/build/static_assignment_destinations_native/project/src/main.w"),
        ),
        (
            ScalarTargetLayout::WASM32,
            "i32",
            include_str!("../../../../tests/fixtures/build/static_assignment_destinations_wasm/project/src/main.w"),
        ),
    ] {
        let source = SourceIdentity::new(
            "project".into(),
            "package".into(),
            "src/main.w".into(),
            "r1".into(),
        );
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(
                derive_scalar_declarations_from_cst(parsed.result.canonical_cst()),
                Vec::new(),
            )],
            vec![source],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|invalid| panic!("{:?}", invalid.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let llvm = emit_scalar_build_single_module_llvm(&build)
            .expect("selector witness LLVM")
            .to_text();
        assert_eq!(llvm.matches("call void @check_selector_effects()").count(), 1);
        let (body, _) = llvm
            .split_once("define void @check_selector_effects()")
            .expect("selector witness function")
            .1
            .split_once("\n}")
            .expect("end of selector witness function");
        let lines = body.lines().collect::<Vec<_>>();
        let once = |instruction: &str| {
            let mut matches = lines
                .iter()
                .enumerate()
                .filter(|(_, line)| line.contains(instruction));
            let matched = matches
                .next()
                .unwrap_or_else(|| panic!("{instruction}: {body}"));
            assert!(matches.next().is_none(), "{instruction}: {body}");
            matched
        };
        let value = |line: &str| line.split_whitespace().next().unwrap().to_owned();
        let (rhs, _) = once("call i8 @replacement()");
        let (selector, selector_call) = once("call i64 @select_index(");
        let selector_input = selector_call
            .split_once("@select_index(i64 ")
            .unwrap()
            .1
            .strip_suffix(')')
            .unwrap();
        let (index_read, _) = once(&format!("{selector_input} = load i64, ptr %index,"));
        let selector_value = value(selector_call);
        let narrowing = format!("trunc i64 {selector_value} to i32");
        let (address_index, narrowed_at) = if target_layout == ScalarTargetLayout::WASM32 {
            let (index, instruction) = once(&narrowing);
            (value(instruction), Some(index))
        } else {
            assert!(!body.contains(&narrowing), "{body}");
            (selector_value, None)
        };
        let gep_operand = format!("i32 0, {pointer_type} {address_index}");
        let (element, element_address) = once(&gep_operand);
        assert!(element_address.contains("getelementptr inbounds [2 x i8]"), "{body}");
        assert!(element_address.trim_end().ends_with(&gep_operand), "{body}");
        if let Some(narrowed) = narrowed_at {
            assert!(selector < narrowed && narrowed < element, "{body}");
        }
        let (retain, retained_item) = once("call ptr @retain_item(");
        assert!(
            retained_item.contains(&format!("ptr {}", value(element_address))),
            "{body}"
        );
        let (freeze, _) = once(&format!("call void @__wosy_std_check_non_null_address(ptr {})", value(retained_item)));
        let index_stores = lines
            .iter()
            .enumerate()
            .filter(|(_, line)| line.contains("store i64 ") && line.contains(", ptr %index,"))
            .map(|(index, _)| index)
            .collect::<Vec<_>>();
        let [index_init, index_write] = index_stores.as_slice() else {
            panic!("expected initialized index and one assignment write: {body}");
        };
        let (item_write, store) = once(&format!(", ptr {},", value(retained_item)));
        assert!(store.contains("store i8 "), "{body}");
        let sequence = [
            *index_init,
            rhs,
            index_read,
            selector,
            element,
            retain,
            freeze,
            *index_write,
            item_write,
        ];
        assert!(sequence.windows(2).all(|pair| pair[0] < pair[1]), "{body}");
    }
}

#[test]
fn emits_distinct_independent_output_values_in_source_order() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
        &parse_source(
            source,
            "%%start\ni32 first, u64 second = 1, 2;\n%%end".into(),
            &[],
        )
        .result,
    );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("independent output LLVM")
        .to_text();
    assert!(text.contains("store i32 1"), "{text}");
    assert!(text.contains("store i64 2"), "{text}");
}

#[test]
fn emits_function_final_outputs_from_locals_in_order() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
        &parse_source(
            source,
            "%%start\n(i32, u64)() pair = fn { i32 local = 1; local, 2 };\n%%end".into(),
            &[],
        )
        .result,
    );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("final output LLVM")
        .to_text();
    let pair = text
        .split("define { i32, i64 } @pair")
        .nth(1)
        .expect("pair");
    assert!(pair.contains("load i32"), "{pair}");
    assert!(pair.contains("insertvalue { i32, i64 }"), "{pair}");
    assert!(
        pair.contains("insertvalue { i32, i64 } %output, i64 2, 1"),
        "{pair}"
    );
}

#[test]
fn emits_project_final_outputs_with_single_file_parity() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let program = derive_scalar_program(
        &parse_source(
            source.clone(),
            "%%start\n(i32, u64)() pair = fn { i32 local = 1; local, 2 };\n%%end".into(),
            &[],
        )
        .result,
    )
    .program;
    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::new(source.clone(), program.items, Vec::new())],
        vec![source.clone()],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_project_llvm(&validation)
        .expect("project final output LLVM")
        .to_text();
    let pair = text
        .split(&format!(
            "define {{ i32, i64 }} @{}",
            project_function_name(&source, "pair")
        ))
        .nth(1)
        .expect("project pair");
    assert!(pair.contains("load i32"), "{pair}");
    assert!(
        pair.contains("insertvalue { i32, i64 } %output, i64 2, 1"),
        "{pair}"
    );
}

#[test]
fn preserves_direct_one_output_and_void_zero_output_function_abis() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\ni32() one = fn { i32 local = 1; local };\nunit() zero = fn { i32 local = 1; local; };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation).expect("arity LLVM").to_text();
    assert!(text.contains("define i32 @one"), "{text}");
    assert!(text.contains("define void @zero"), "{text}");
}

#[test]
fn emits_equal_independent_output_values_with_typed_receivers() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let mut validation = derive_scalar_program(
        &parse_source(
            source,
            "%%start\ni32 first, u64 second = 1, 1;\n%%end".into(),
            &[],
        )
        .result,
    );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let crate::ScalarItem::Binding(binding) = &mut validation.program.items[0] else {
        panic!("output binding");
    };
    binding.output_values[1].value = binding.output_values[0].value.clone();
    let text = emit_scalar_llvm(&validation)
        .expect("equal independent output LLVM")
        .to_text();
    assert!(text.contains("store i32 1"), "{text}");
    assert!(text.contains("store i64 1"), "{text}");
}

#[test]
fn emits_zero_initialized_unit_output_fields_without_truncation() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nenv = extern wasm \"helper\" { (i32, unit, u64)() read; };\ni32 first, unit done, u64 last = env.read();\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("unit aggregate LLVM")
        .to_text();
    assert!(
        text.contains("declare { i32, i8, i64 } @wosy_extern__"),
        "{text}"
    );
    assert!(
        text.contains("extractvalue { i32, i8, i64 } %call, 0"),
        "{text}"
    );
    assert!(
        text.contains("extractvalue { i32, i8, i64 } %call, 2"),
        "{text}"
    );
    assert!(
        !text.contains("extractvalue { i32, i8, i64 } %call, 3"),
        "{text}"
    );
}

#[test]
fn emits_ordered_multi_output_project_namespace_calls() {
    let child_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let child = derive_scalar_program(
            &parse_source(
                child_source.clone(),
                "%%start\nenv = extern wasm \"helper\" { (i32, u64)() read; };\n(i32, u64)() pair = fn { env.read() };\n%%end".into(),
                &[],
            )
            .result,
        )
        .program;
    let root_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
            &parse_source(
                root_source.clone(),
                "%%start\nchild = namespace package \"src/child.w\";\ni32 first, u64 second = child.pair();\n%%end".into(),
                &[],
            )
            .result,
        )
        .program;
    let namespace_bindings = root
        .items
        .iter()
        .filter_map(|item| match item {
            crate::ScalarItem::Namespace(namespace) => Some(crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: child_source.clone(),
                span: namespace.span,
            }),
            _ => None,
        })
        .collect();
    let validation = validate_scalar_project(ScalarProject::new(
        vec![
            ScalarModule::new(root_source.clone(), root.items, namespace_bindings),
            ScalarModule::new(child_source.clone(), child.items, Vec::new()),
        ],
        vec![root_source, child_source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_project_llvm(&validation)
        .expect("project LLVM")
        .to_text();
    assert!(text.contains("define { i32, i64 } @wosy_fn__"), "{text}");
    assert!(text.contains("call { i32, i64 } @wosy_fn__"), "{text}");
}

#[test]
fn emits_local_extern_and_public_import_with_the_same_symbol_on_both_targets() {
    let source = |path: &str| {
        SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into())
    };
    let root = source("src/main.w");
    let library = source("src/library.w");
    let declarations = |source: &SourceIdentity, text: &str| {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let main = declarations(
            &root,
            "%%start
disk = namespace package \"src/library.w\";
peer = namespace package \"src/library.w\";
i32 first = disk.read(7);
i32 second = peer.read(8);
%%end",
        );
        let namespaces = main
            .namespaces()
            .map(|namespace| ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: library.clone(),
                span: namespace.span,
            })
            .collect();
        let dependency = declarations(
            &library,
            "%%start
i32(i32) read = fn(value) { disk.read() + value };
disk = extern wasm \"disk_abi\" { i32() read; };
%%end",
        );
        let prepared = prepare_scalar_project(
            vec![(main, namespaces), (dependency, Vec::new())],
            vec![root.clone(), library.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|invalid| panic!("{target_layout:?}: {:?}", invalid.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let partition = emit_scalar_build_project_llvm(&build).expect("project LLVM");
        let text = partition.to_text();
        let public = project_function_name(&library, "read");
        for value in [7, 8] {
            assert!(
                text.contains(&format!("call i32 @{public}(i32 {value})")),
                "{text}"
            );
        }
        let [external] = partition.declarations.as_slice() else {
            panic!("one extern declaration: {text}");
        };
        assert_eq!(external.attributes[0].wasm_import_module, "disk_abi");
        assert_eq!(external.attributes[0].wasm_import_name, "read");
        let call = format!("call i32 @{}()", external.name);
        let public_body = text
            .split_once(&format!("define i32 @{public}("))
            .unwrap()
            .1
            .split_once("\n}")
            .unwrap()
            .0;
        assert!(public_body.contains(&call), "{text}");
        assert_eq!(text.matches(&call).count(), 1, "{text}");
    }
}

#[test]
fn emits_project_binding_store_and_function_load() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let parsed = parse_source(
        source.clone(),
        "%%start\ni32 count = 41;\ni32() read = fn { count + 1 };\n%%end".into(),
        &[],
    );
    let program = derive_scalar_program(&parsed.result).program;
    let project = ScalarProject::new(
        vec![ScalarModule::new(source.clone(), program.items, Vec::new())],
        vec![source],
    );
    let validation = validate_scalar_project(project);
    let text = emit_scalar_project_llvm(&validation)
        .expect("LLVM")
        .to_text();
    let main = text.split("define i32 @main").nth(1).expect("main");
    let read = text
        .split("define i32 @wosy_fn__7061636b616765__7372632f6d61696e2e77__7231__72656164")
        .nth(1)
        .expect("read");
    assert!(main.contains("store i32 41"));
    assert!(read.contains("load i32, ptr"));
}

#[test]
fn initializes_namespaces_recursively_in_source_order_once() {
    let child_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let child = derive_scalar_program(
        &parse_source(
            child_source.clone(),
            "%%start\ni32 value = 7;\ni32() read = fn { value };\n%%end".into(),
            &[],
        )
        .result,
    )
    .program;
    let root_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
            &parse_source(
                root_source.clone(),
                "%%start\nfirst = namespace package \"src/child.w\";\ni32 observed = first.read();\nagain = namespace package \"src/child.w\";\ni32 after = 9;\n%%end".into(),
                &[],
            )
            .result,
        )
        .program;
    let namespace_bindings = root
        .items
        .iter()
        .filter_map(|item| match item {
            crate::ScalarItem::Namespace(namespace) => Some(crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: child_source.clone(),
                span: namespace.span,
            }),
            _ => None,
        })
        .collect();
    let project = ScalarProject::new(
        vec![
            ScalarModule::new(root_source.clone(), root.items, namespace_bindings),
            ScalarModule::new(child_source.clone(), child.items, Vec::new()),
        ],
        vec![root_source, child_source.clone()],
    );
    let text = emit_scalar_project_llvm(&validate_scalar_project(project))
        .expect("verified project LLVM")
        .to_text();
    let main = text.split("define i32 @main").nth(1).expect("main");
    let child_global = project_global_name(&child_source, "value");
    let child_store = main.find(&format!("store i32 7, ptr @{child_global}"));
    let read_call = main.find(&format!(
        "call i32 @{}",
        project_function_name(&child_source, "read")
    ));
    let observed_store = main.find("store i32 %call, ptr");
    assert_eq!(
        main.matches(&format!("store i32 7, ptr @{child_global}"))
            .count(),
        1
    );
    assert!(child_store.expect("child initialization") < read_call.expect("read call"));
    assert!(read_call.expect("read call") < observed_store.expect("observed store"));
}

#[test]
fn detached_project_llvm_initializes_interleaved_namespace_diamond_once() {
    let source = |name| {
        SourceIdentity::new(
            "project".into(),
            "package".into(),
            format!("src/{name}.w"),
            "r1".into(),
        )
    };
    let (root, left, right, shared) = (
        source("main"),
        source("left"),
        source("right"),
        source("shared"),
    );
    let declarations = |source: &SourceIdentity, text: &str, targets: &[&SourceIdentity]| {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        assert_eq!(declarations.namespaces().count(), targets.len());
        let bindings = declarations
            .namespaces()
            .zip(targets)
            .map(|(namespace, &target)| ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                span: namespace.span,
                target: target.clone(),
            })
            .collect();
        (declarations, bindings)
    };

    for target_layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_scalar_project(
            vec![
                declarations(&shared, "%%start\ni32 value = 30;\n%%end", &[]),
                declarations(
                    &right,
                    "%%start\ncommon = namespace package \"src/shared.w\";\ni32 value = 40;\n%%end",
                    &[&shared],
                ),
                declarations(
                    &root,
                    "%%start\ni32 value = 10;\nleft = namespace package \"src/left.w\";\nvalue = 11;\nright = namespace package \"src/right.w\";\ni32 after = 12;\n%%end",
                    &[&left, &right],
                ),
                declarations(
                    &left,
                    "%%start\ni32() read = fn { 20 };\ni32 value = 20;\ncommon = namespace package \"src/shared.w\";\ni32 after = 21;\n%%end",
                    &[&shared],
                ),
            ],
            vec![root.clone(), left.clone(), shared.clone(), right.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|invalid| panic!("{:?}", invalid.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let detached_ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let legacy = validate_scalar_project(prepared.project().clone());
        assert_eq!(
            detached_ir,
            emit_scalar_project_llvm(&legacy).unwrap().to_text(),
        );

        let main = detached_ir.split("define i32 @main").nth(1).expect("main");
        let global_store = |source, name, value| {
            format!(
                "store i32 {value}, ptr @{},",
                project_global_name(source, name),
            )
        };
        let mut next = 0;
        for store in [
            global_store(&root, "value", 10),
            global_store(&left, "value", 20),
            global_store(&shared, "value", 30),
            global_store(&left, "after", 21),
            "store i32 11, ptr %assignment_value,".to_owned(),
            global_store(&right, "value", 40),
            global_store(&root, "after", 12),
        ] {
            assert_eq!(main.matches(&store).count(), 1, "{store}: {main}");
            next += main[next..]
                .find(&store)
                .unwrap_or_else(|| panic!("{store}: {main}"))
                + store.len();
        }

        let missing = super::emit_project_llvm(
            prepared.project(),
            &|module| {
                if module == 0 {
                    prepared.initialization_region(prepared.project().modules.len())
                } else {
                    prepared.initialization_region(module)
                }
            },
            super::GenericInitializerInput::PreparedRows(&prepared, &build),
            &|reservations| build.aggregate(reservations),
            &|module, item, arm, _| build.reference_cfg(module, item, arm),
            None,
            super::PartitionMetadata::Full,
            &[],
        )
        .unwrap_err();
        assert_eq!(
            missing,
            format!(
                "internal error: missing module initialization region for {shared:?} (module 0)"
            ),
        );
    }
}

#[test]
fn releases_same_named_top_level_runtime_arrays_per_project_module() {
    let first_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/first.w".into(),
        "r1".into(),
    );
    let second_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/second.w".into(),
        "r1".into(),
    );
    let first_module_text = "%%start\nu64 length = 1;\nu8[length] bytes;\nbytes[0] = 7;\nu8() read = fn { bytes[0] };\n%%end";
    let second_module_text = "%%start\nu64 length = 1;\nu8[length] bytes;\nbytes[0] = 11;\nu8() read = fn { bytes[0] };\n%%end";
    let first = derive_scalar_program(
        &parse_source(first_source.clone(), first_module_text.into(), &[]).result,
    )
    .program;
    let second = derive_scalar_program(
        &parse_source(second_source.clone(), second_module_text.into(), &[]).result,
    )
    .program;
    let root_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
            &parse_source(
                root_source.clone(),
                "%%start\nfirst = namespace package \"src/first.w\";\nsecond = namespace package \"src/second.w\";\nu8 first_value = first.read();\nu8 second_value = second.read();\nu8 first_expected = 7;\nu8 second_expected = 11;\nif (first_value != first_expected || second_value != second_expected) { core.system_panic(); };\n%%end".into(),
                &[],
            )
            .result,
        )
        .program;
    let namespace_bindings = root
        .items
        .iter()
        .filter_map(|item| match item {
            crate::ScalarItem::Namespace(namespace) => Some(crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: match namespace.binding.as_str() {
                    "first" => first_source.clone(),
                    "second" => second_source.clone(),
                    binding => panic!("unexpected namespace binding {binding}"),
                },
                span: namespace.span,
            }),
            _ => None,
        })
        .collect();
    let project = ScalarProject::new(
        vec![
            ScalarModule::new(root_source.clone(), root.items, namespace_bindings),
            ScalarModule::new(first_source.clone(), first.items, Vec::new()),
            ScalarModule::new(second_source.clone(), second.items, Vec::new()),
        ],
        vec![root_source, first_source.clone(), second_source.clone()],
    );
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let mut project = project.clone();
        for module in &mut project.modules {
            module.target_layout = layout;
        }
        let validation = validate_scalar_project(project);
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );
        let text = emit_scalar_project_llvm(&validation)
            .expect("project runtime-array LLVM")
            .to_text();
        assert_eq!(
            text.matches("call ptr @__wosy_core_alloc").count(),
            2,
            "{text}"
        );
        assert_eq!(
            text.matches("call void @__wosy_core_free").count(),
            2,
            "{text}"
        );
        for (source, value) in [(&first_source, 7), (&second_source, 11)] {
            let global = project_global_name(source, "bytes");
            let read = project_function_name(source, "read");
            assert!(
                text.lines().any(|line| {
                    line.contains("store { ptr, i64, ptr, ptr, ptr } %") && line.contains(&format!("ptr @{global}"))
                }),
                "{text}"
            );
            let body = text
                .split(&format!("define i8 @{read}"))
                .nth(1)
                .expect("read function")
                .split("\n}")
                .next()
                .expect("read function body");
            let load = body
                .find(&format!("load {{ ptr, i64, ptr, ptr, ptr }}, ptr @{global}"))
                .expect("global pointer load");
            let gep = body.find("getelementptr inbounds i8").expect("indexed GEP");
            assert!(load < gep, "{body}");
            assert!(text.contains(&format!("store i8 {value}")), "{text}");
        }
    }
}

#[test]
fn emits_ordered_top_level_assignment_and_global_function_load() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let parsed = parse_source(
        source.clone(),
        "%%start\ni32 value = 0;\nvalue = 1;\ni32() read = fn { value };\nvalue;\n%%end".into(),
        &[],
    );
    let validation = derive_scalar_program(&parsed.result);
    let text = emit_scalar_llvm(&validation)
        .expect("verified LLVM")
        .to_text();
    let main = text.split("define i32 @main").nth(1).expect("main");
    assert!(
        main.find("store i32 0").expect("initial store")
            < main.find("store i32 1").expect("assignment store")
    );
    assert!(text.contains("@value = internal global i32 0"));
    assert!(text.contains("define i32 @read"));
    assert!(text.contains("load i32, ptr @value"));

    let program = validation.program;
    let project = ScalarProject::new(
        vec![ScalarModule::new(source.clone(), program.items, Vec::new())],
        vec![source],
    );
    let project_text = emit_scalar_project_llvm(&validate_scalar_project(project))
        .expect("verified project LLVM")
        .to_text();
    let project_main = project_text
        .split("define i32 @main")
        .nth(1)
        .expect("project main");
    assert!(
        project_main
            .find("store i32 0")
            .expect("project initial store")
            < project_main
                .find("store i32 1")
                .expect("project assignment store")
    );
    assert!(project_text.contains("load i32, ptr @wosy_fn__7061636b616765__7372632f6d61696e2e77__7231__676c6f62616c5f76616c7565"));
}

#[test]
fn encodes_colliding_source_paths_as_distinct_verified_symbols() {
    let first_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/a-b.w".into(),
        "r1".into(),
    );
    let second_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/a/b.w".into(),
        "r1".into(),
    );
    let first_program = derive_scalar_program(
        &parse_source(
            first_source.clone(),
            "%%start\ni32() same = fn { 1 };\n%%end".into(),
            &[],
        )
        .result,
    )
    .program;
    let second_program = derive_scalar_program(
        &parse_source(
            second_source.clone(),
            "%%start\ni32() same = fn { 2 };\n%%end".into(),
            &[],
        )
        .result,
    )
    .program;
    let project = ScalarProject::new(
        vec![
            ScalarModule::new(first_source.clone(), first_program.items, Vec::new()),
            ScalarModule::new(second_source.clone(), second_program.items, Vec::new()),
        ],
        vec![first_source.clone(), second_source.clone()],
    );
    let text = emit_scalar_project_llvm(&validate_scalar_project(project))
        .expect("verified LLVM")
        .to_text();
    let first_name = project_function_name(&first_source, "same");
    let second_name = project_function_name(&second_source, "same");

    assert_ne!(first_name, second_name);
    assert!(text.contains(&format!("define i32 @{first_name}")));
    assert!(text.contains(&format!("define i32 @{second_name}")));
}

#[test]
fn emits_qualified_member_load_and_store() {
    let child_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let child = derive_scalar_program(
        &parse_source(
            child_source.clone(),
            "%%start\ni32 value = 7;\n%%end".into(),
            &[],
        )
        .result,
    )
    .program;
    let root_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
            &parse_source(
                root_source.clone(),
                "%%start\nmath = namespace package \"src/child.w\";\ni32() read = fn { math.value };\ni32 result = read();\nmath.value = result + 1;\n%%end".into(),
                &[],
            )
            .result,
        )
        .program;
    let namespace_bindings = root
        .items
        .iter()
        .filter_map(|item| match item {
            crate::ScalarItem::Namespace(namespace) => Some(crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: child_source.clone(),
                span: namespace.span,
            }),
            _ => None,
        })
        .collect();
    let project = ScalarProject::new(
        vec![
            ScalarModule::new(root_source, root.items, namespace_bindings),
            ScalarModule::new(child_source.clone(), child.items, Vec::new()),
        ],
        vec![
            SourceIdentity::new(
                "project".into(),
                "package".into(),
                "src/main.w".into(),
                "r1".into(),
            ),
            child_source.clone(),
        ],
    );
    let text = emit_scalar_project_llvm(&validate_scalar_project(project))
        .expect("qualified member LLVM")
        .to_text();
    let global = project_global_name(&child_source, "value");
    let main = text.split("define i32 @main").nth(1).expect("main");
    let temporary_store = main.find("store i32 %add, ptr %assignment_value");
    let member_store = main.rfind(&format!("ptr @{global}"));
    assert!(temporary_store.is_some(), "{main}");
    assert!(member_store.is_some(), "{main}");
    assert!(temporary_store < member_store, "{main}");
    let read = text
        .split(&format!(
            "define i32 @{}",
            project_function_name(
                &SourceIdentity::new(
                    "project".into(),
                    "package".into(),
                    "src/main.w".into(),
                    "r1".into(),
                ),
                "read"
            )
        ))
        .nth(1)
        .expect("read");
    assert!(read.contains(&format!("load i32, ptr @{global}")));
}

#[test]
fn verifies_qualified_member_project_module() {
    let child_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let child = derive_scalar_program(
        &parse_source(
            child_source.clone(),
            "%%start\ni32 value = 7;\n%%end".into(),
            &[],
        )
        .result,
    )
    .program;
    let root_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
        &parse_source(
            root_source.clone(),
            "%%start\nmath = namespace package \"src/child.w\";\ni32 result = math.value;\n%%end"
                .into(),
            &[],
        )
        .result,
    )
    .program;
    let namespace_bindings = root
        .items
        .iter()
        .filter_map(|item| match item {
            crate::ScalarItem::Namespace(namespace) => Some(crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: child_source.clone(),
                span: namespace.span,
            }),
            _ => None,
        })
        .collect();
    let validation = validate_scalar_project(ScalarProject::new(
        vec![
            ScalarModule::new(root_source.clone(), root.items, namespace_bindings),
            ScalarModule::new(child_source.clone(), child.items, Vec::new()),
        ],
        vec![root_source, child_source],
    ));
    assert!(emit_scalar_project_llvm(&validation).is_ok());
}

#[test]
fn emits_single_file_unit_bindings_as_effect_only() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
        &parse_source(
            source,
            "%%start
unit() touch = fn { touch(); };
unit done = touch();
unit() use = fn {
    unit local = touch();
    local;
    local = touch();
    done;
    done = touch();
};
%%end"
                .into(),
            &[],
        )
        .result,
    );
    let text = emit_scalar_llvm(&validation).expect("unit LLVM").to_text();

    assert_eq!(text.matches("call void @touch()").count(), 5);
    assert!(!text.contains("declare i32 @fd_write("));
    assert!(
        text.contains("source_filename = \"src/main.w\"") && text.contains("define void @touch()"),
        "{text}"
    );
    assert!(!text.contains("global"), "{text}");
    assert!(!text.contains("alloca"));
    assert!(!text.contains("load"));
    assert!(!text.contains("store"));
}

#[test]
fn emits_all_integer_widths_in_textual_llvm() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/integers.w".into(),
        "r1".into(),
    );
    let validation = crate::derive_scalar_program(
            &crate::parse_source(
                source,
                "%%start\ni8 a = 1;\ni16 b = 2;\ni32 c = 3;\ni64 d = 4;\ni128 e = 5;\nu8 f = 6;\nu16 g = 7;\nu32 h = 8;\nu64 i = 9;\nu128 j = 10;\n%%end".into(),
                &[],
            )
            .result,
        );
    let text = emit_scalar_llvm(&validation)
        .expect("integer LLVM")
        .to_text();
    for ty in ["i8", "i16", "i32", "i64", "i128"] {
        assert!(text.contains(&format!("global {ty}")), "{ty}: {text}");
    }
}

#[test]
fn emits_single_file_top_level_unit_reads_and_assignments_as_effect_only() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
        &parse_source(
            source,
            "%%start
unit() touch = fn { touch(); };
unit marker = touch();
marker;
marker = touch();
%%end"
                .into(),
            &[],
        )
        .result,
    );
    let text = emit_scalar_llvm(&validation)
        .expect("unit top-level LLVM")
        .to_text();

    assert_eq!(text.matches("call void @touch()").count(), 3);
    assert!(!text.contains("@marker"));
    assert!(!text.contains("alloca"));
    assert!(!text.contains("load"));
    assert!(!text.contains("store"));
}

#[test]
fn emits_project_unit_export_reads_and_assignments_as_effect_only() {
    let child_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let child = derive_scalar_program(
        &parse_source(
            child_source.clone(),
            "%%start
unit() touch = fn { touch(); };
unit marker = touch();
%%end"
                .into(),
            &[],
        )
        .result,
    )
    .program;
    let root_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
        &parse_source(
            root_source.clone(),
            "%%start
child = namespace package \"src/child.w\";
unit() use = fn {
    unit local = child.marker;
    local;
    child.marker = child.touch();
};
unit observed = child.marker;
child.marker = child.touch();
%%end"
                .into(),
            &[],
        )
        .result,
    )
    .program;
    let namespace_bindings = root
        .items
        .iter()
        .filter_map(|item| match item {
            crate::ScalarItem::Namespace(namespace) => Some(crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: child_source.clone(),
                span: namespace.span,
            }),
            _ => None,
        })
        .collect();
    let validation = validate_scalar_project(ScalarProject::new(
        vec![
            ScalarModule::new(root_source.clone(), root.items, namespace_bindings),
            ScalarModule::new(child_source.clone(), child.items, Vec::new()),
        ],
        vec![root_source, child_source.clone()],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_project_llvm(&validation)
        .expect("unit project LLVM")
        .to_text();

    let child_global = project_global_name(&child_source, "marker");
    assert_eq!(text.matches("call void @wosy_fn").count(), 4);
    assert!(!text.contains(&child_global));
    assert!(!text.contains("alloca"));
    assert!(!text.contains("load"));
    assert!(!text.contains("store"));
}

#[test]
fn emits_short_circuit_cfg_for_all_boolean_paths() {
    let cases = [
        ("false_and", "false && right()", "false"),
        ("true_and", "true && right()", "true"),
        ("true_or", "true || right()", "true"),
        ("false_or", "false || right()", "false"),
    ];

    for (name, expression, left) in cases {
        let source = SourceIdentity::new(
            "project".into(),
            "package".into(),
            format!("src/{name}.w"),
            "r1".into(),
        );
        let validation = derive_scalar_program(
            &parse_source(
                source,
                format!(
                    "%%start\nbool() right = fn {{ true }};\nbool result = {expression};\n%%end"
                ),
                &[],
            )
            .result,
        );
        let text = emit_scalar_llvm(&validation)
            .expect("short-circuit LLVM")
            .to_text();
        let main = text.split("define i32 @main").nth(1).expect("main");
        assert_eq!(main.matches("call i1 @right()").count(), 1);
        assert!(main.contains("phi i1"));
        assert!(main.contains(&format!("br i1 {left}")));
        assert!(main.contains("short_circuit.rhs"));
        assert!(main.contains("short_circuit.merge"));
        assert!(
            main.find("br i1").expect("conditional branch")
                < main.find("call i1 @right()").expect("RHS call")
        );
    }
}

#[test]
fn emits_project_short_circuit_cfg_with_qualified_rhs() {
    let child_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let child = derive_scalar_program(
        &parse_source(
            child_source.clone(),
            "%%start\nbool() right = fn { true };\n%%end".into(),
            &[],
        )
        .result,
    )
    .program;
    let root_source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
            &parse_source(
                root_source.clone(),
                "%%start\nchild = namespace package \"src/child.w\";\nbool result = false && child.right();\n%%end".into(),
                &[],
            )
            .result,
        )
        .program;
    let namespace_bindings = root
        .items
        .iter()
        .filter_map(|item| match item {
            crate::ScalarItem::Namespace(namespace) => Some(crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(),
                target: child_source.clone(),
                span: namespace.span,
            }),
            _ => None,
        })
        .collect();
    let validation = validate_scalar_project(ScalarProject::new(
        vec![
            ScalarModule::new(root_source.clone(), root.items, namespace_bindings),
            ScalarModule::new(child_source.clone(), child.items, Vec::new()),
        ],
        vec![root_source, child_source.clone()],
    ));
    let text = emit_scalar_project_llvm(&validation)
        .expect("project short-circuit LLVM")
        .to_text();
    assert!(text.contains("phi i1"));
    assert!(text.contains(&format!(
        "call i1 @{}",
        project_function_name(&child_source, "right")
    )));
}

#[test]
fn aligns_byte_backed_aggregate_storage_at_each_typed_producer() {
    let text = "%%start
struct copy Packet { u8 tag; *?u8 data; }
Packet first = { .tag = 7; .data = null; };
Packet[2] collection = [first, first];
*?u8(Packet) read_packet = fn(input) { *Packet view = &input; (*view).data };
u8() read_local = fn { Packet local = { .tag = 9; .data = null; }; local.tag };
%%end";
    let source = SourceIdentity::new(
        "project".into(), "package".into(), "src/main.w".into(), "r1".into(),
    );
    for (layout, alignment, size) in [
        (ScalarTargetLayout::WASM32, 4, 8),
        (ScalarTargetLayout::NATIVE64, 8, 16),
    ] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(single.program.clone(), Vec::new())],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for (project_route, llvm) in [
            (false, emit_scalar_llvm(&single).unwrap().to_text()),
            (true, emit_scalar_project_llvm(&project).unwrap().to_text()),
        ] {
            for (name, ty) in [
                ("first", format!("[{size} x i8]")),
                ("collection", format!("[2 x [{size} x i8]]")),
            ] {
                let name = if project_route {
                    project_global_name(&source, name)
                } else {
                    name.to_owned()
                };
                assert!(
                    llvm.contains(&format!(
                        "@{name} = internal global {ty} zeroinitializer, align {alignment}"
                    )),
                    "{llvm}"
                );
            }
            for (name, ty) in [
                ("struct_literal", format!("[{size} x i8]")),
                ("local", format!("[{size} x i8]")),
                ("array_literal", format!("[2 x [{size} x i8]]")),
            ] {
                assert!(
                    llvm.contains(&format!("%{name} = alloca {ty}, align {alignment}")),
                    "{llvm}"
                );
            }
            assert!(
                llvm.lines().any(|line| line.trim_start().starts_with("%input")
                    && line.contains(&format!(" = alloca [{size} x i8], align {alignment}"))),
                "{llvm}"
            );
            assert!(
                llvm.lines().any(|line| line.contains("getelementptr inbounds i8, ptr %view2")
                    && line.ends_with(&format!(", i8 {alignment}"))),
                "{llvm}"
            );
        }
    }
}

#[test]
fn preserves_large_aggregate_byte_offsets_in_literals_and_resolved_accesses() {
    let padding = vec!["0"; 127].join(", ");
    let middle = vec!["0"; 126].join(", ");
    let text = format!(
        "%%start\nstruct Wide {{ u8[127] padding; u8 a; u8 b; u8[126] middle; u8 c; u8 d; }}\nu8() probe = fn {{ Wide item = {{ .padding = [{padding}]; .a = 11; .b = 17; .middle = [{middle}]; .c = 23; .d = 31; }}; *Wide view = &item; (*view).a + (*view).b + (*view).c + (*view).d }};\n%%end"
    );
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for (layout, width) in [(ScalarTargetLayout::WASM32, "i32"), (ScalarTargetLayout::NATIVE64, "i64")] {
        let parsed = parse_source(source.clone(), text.clone(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(single.program.clone(), Vec::new())],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for llvm in [
            emit_scalar_llvm(&single).unwrap().to_text(),
            emit_scalar_project_llvm(&project).unwrap().to_text(),
        ] {
            for (offset, index_width) in [(127, "i8"), (128, width), (255, width), (256, width)] {
                let position = format!(", {index_width} {offset}");
                for base in ["%struct_literal", "%view"] {
                    assert!(
                        llvm.lines().any(|line| {
                            line.contains(&format!("getelementptr inbounds i8, ptr {base}"))
                                && line.ends_with(&position)
                        }),
                        "byte offset {offset} from {base}: {llvm}"
                    );
                }
            }
        }
    }
}

#[test]
fn emits_wasm32_struct_layout_literals_and_field_addresses() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nstruct Pair {\n\tu8 first;\n\tu32 second;\n}\nPair item = { .second = 2; .first = 1; };\nunsafe { *?u8 address = &?item.first; };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("struct LLVM")
        .to_text();
    assert!(
        text.contains("@item = internal global [8 x i8] zeroinitializer"),
        "{text}"
    );
    let first = text.find("store i8 1").expect("first field store");
    let second = text.find("store i32 2").expect("second field store");
    assert!(first < second, "{text}");
    assert!(
        text.contains("getelementptr inbounds i8, ptr %struct_literal, i8 4"),
        "{text}"
    );
    assert!(!text.contains("ptrtoint"), "{text}");
}

#[test]
fn emits_wasm32_pointer_struct_layout_for_wasi_iovec() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/wasi.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nstruct WasiIovec {\n\t*?u8 buf;\n\tu32 len;\n}\nWasiIovec iovec = { .buf = null; .len = 2; };\nunsafe { *?u32 len_address = &?iovec.len; };\n%%end".into(),
                &[],
            )
            .result,
        );

    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("WASI iovec LLVM")
        .to_text();
    assert!(
        text.contains("@iovec = internal global [8 x i8] zeroinitializer"),
        "{text}"
    );
    assert!(text.contains("store ptr null, ptr %buf, align 4"), "{text}");
    assert!(text.contains("store i32 2, ptr %len, align 4"), "{text}");
    assert!(
        text.contains("getelementptr inbounds i8, ptr %struct_literal, i8 4"),
        "{text}"
    );
}

#[test]
fn emits_native64_pointer_struct_layout_literals_and_field_addresses() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let parsed = parse_source(
            source,
            "%%start\nstruct Pair {\n\t*?u8 address;\n\tu32 count;\n}\nPair item = { .address = null; .count = 2; };\nunsafe { *?u32 count_address = &?item.count; };\n%%end".into(),
            &[],
        );
    let validation =
        crate::derive_scalar_program_with_layout(&parsed.result, ScalarTargetLayout::NATIVE64);

    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("native struct LLVM")
        .to_text();
    assert!(
        text.contains("@item = internal global [16 x i8] zeroinitializer"),
        "{text}"
    );
    assert!(text.contains("store ptr null, ptr %address, align 8"), "{text}");
    assert!(
        text.contains("getelementptr inbounds i8, ptr %struct_literal, i8 8"),
        "{text}"
    );
    assert!(
        text.contains("ptr getelementptr inbounds (i8, ptr @item, i8 8)"),
        "{text}"
    );
}

#[test]
fn lowers_checked_reference_field_addresses_and_callable_transport_at_target_width() {
    for (layout, field_offset) in [
        (ScalarTargetLayout::WASM32, 4),
        (ScalarTargetLayout::NATIVE64, 8),
    ] {
        let source = SourceIdentity::new(
            "project".into(),
            "package".into(),
            "src/checked_references.w".into(),
            "r1".into(),
        );
        let parsed = parse_source(
            source,
            "%%start
struct Record {
    *?u8 bytes;
    u32 count;
}
*u32(*u32) transport = fn(value) { value };
*!u32(*!u32) transport_mutable = fn(value) { value };
Record item = { .bytes = null; .count = 2; };
*u32 shared = &item.count;
*!u32 mutable = &!item.count;
*Record record_shared = &item;
u32 shared_value = *shared;
u32 mutable_value = *mutable;
u32 field_value = (*record_shared).count;
*u32 forwarded = transport(shared);
*!u32 mutable_forwarded = transport_mutable(mutable);
u32 forwarded_value = *transport(shared);
u32 mutable_forwarded_value = *transport_mutable(mutable);
forwarded;
mutable_forwarded;
%%end"
                .into(),
            &[],
        );
        let validation = crate::derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(
            validation.diagnostics.is_empty(),
            "{:?}",
            validation.diagnostics
        );

        let text = emit_scalar_llvm(&validation)
            .expect("checked-reference LLVM")
            .to_text();

        assert!(
            text.contains(&format!(
                "define ptr @transport(ptr %value)"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!(
                "define ptr @transport_mutable(ptr %value)"
            )),
            "{text}"
        );
        assert!(
            text.contains("call ptr @transport(ptr"),
            "{text}"
        );
        assert!(
            text.contains(&format!(
                "call ptr @transport_mutable(ptr"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!(
                "getelementptr inbounds i8, ptr %struct_literal, i8 {field_offset}"
            )),
            "{text}"
        );
        assert!(
                text.contains(&format!(
                    "ptr getelementptr inbounds (i8, ptr @item, i8 {field_offset})"
                )),
                "{text}"
            );
        assert!(!text.contains("inttoptr"), "{text}");
        assert!(text.contains("load i32"), "{text}");
    }
}

#[test]
fn emits_imported_callable_result_field_read_for_target_layouts() {
    for (layout, field_offset) in [
        (ScalarTargetLayout::WASM32, 4),
        (ScalarTargetLayout::NATIVE64, 4),
    ] {
        let child_source = SourceIdentity::new(
            "project".into(),
            "package".into(),
            "src/child.w".into(),
            "r1".into(),
        );
        let child = crate::derive_scalar_program_with_layout(
                &parse_source(
                    child_source.clone(),
                    "%%start\nstruct Pair {\n\tu8 first;\n\tu32 second;\n}\n*Pair(*Pair) forward = fn(value) { value };\n%%end".into(),
                    &[],
                )
                .result,
                layout,
            )
            .program;
        let root_source = SourceIdentity::new(
            "project".into(),
            "package".into(),
            "src/main.w".into(),
            "r1".into(),
        );
        let root = crate::derive_scalar_program_with_layout(
                &parse_source(
                    root_source.clone(),
                    "%%start\nchild = namespace package \"src/child.w\";\nchild.Pair item = { .first = 1; .second = 2; };\n*child.Pair pair = &item;\nu32 forwarded_read = (*child.forward(pair)).second;\n%%end".into(),
                    &[],
                )
                .result,
                layout,
            )
            .program;
        let namespace = match &root.items[0] {
            crate::ScalarItem::Namespace(namespace) => (namespace.binding.clone(), namespace.span),
            _ => panic!("namespace item"),
        };
        let forward = project_function_name(&child_source, "forward");
        let validation = validate_scalar_project(ScalarProject::new(
            vec![
                ScalarModule::from_program(
                    root,
                    vec![crate::ScalarNamespaceBinding {
                        binding: namespace.0,
                        target: child_source.clone(),
                        span: namespace.1,
                    }],
                ),
                ScalarModule::from_program(child, Vec::new()),
            ],
            vec![root_source, child_source],
        ));
        let text = emit_scalar_project_llvm(&validation)
            .expect("imported struct LLVM")
            .to_text();
        assert!(text.contains("[8 x i8]"), "{text}");
        assert!(
            text.contains(&format!(
                "getelementptr inbounds i8, ptr %call, i8 {field_offset}"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!("call ptr @{forward}(ptr")),
            "{text}"
        );
        assert!(!text.contains("inttoptr"), "{text}");
    }
}

#[test]
fn emits_direct_local_struct_addresses_and_loaded_pointer_bindings_for_externs() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let program = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\nstruct Outer {\n\tPair pair;\n}\nstruct Pair {\n\tu32 value;\n\tu8 tag;\n}\nraw = extern wasm \"env\" { unit(*?Pair) touch; unit(*?u8) inspect; };\nunit(Outer) forward = fn(value) {\n\tOuter local = { .pair = { .value = 2; .tag = 1; }; };\n\tlocal;\n\tunsafe {\n\t\t*?Outer outer = &?value;\n\t\t*?Pair pointer = &?(*outer).pair;\n\t\traw.touch(pointer);\n\t\t*?u8 field = &?(*pointer).tag;\n\t\traw.inspect(field);\n\t};\n};\n%%end"
                    .into(),
                &[],
            )
            .result,
        )
        .program;
    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(program, Vec::new())],
        vec![source.clone()],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_project_llvm(&validation)
        .expect("raw struct pointer LLVM")
        .to_text();
    let forward = text
        .split(&format!(
            "define void @{}",
            project_function_name(&source, "forward")
        ))
        .nth(1)
        .expect("forward");

    assert!(text.contains("declare void @wosy_extern__"), "{text}");
    assert!(text.contains("wasm-import-name\"=\"touch"), "{text}");
    assert!(text.contains("wasm-import-name\"=\"inspect"), "{text}");
    assert!(forward.contains("alloca [8 x i8]"), "{forward}");
    assert!(forward.contains("%local = alloca [8 x i8]"), "{forward}");
    assert!(
        forward.contains("ptr align 1 %local, ptr align 1 %struct_literal"),
        "{forward}"
    );
    assert!(forward.contains("store ptr %pair5"), "{forward}");
    assert!(
        forward.contains("getelementptr inbounds i8, ptr %pointer7, i8 4"),
        "{forward}"
    );
    assert!(forward.contains("load ptr, ptr %pointer"), "{forward}");
    assert!(forward.contains("call void @wosy_extern__"), "{forward}");
    assert!(forward.contains("load ptr, ptr %field"), "{forward}");
    assert!(forward.contains("call void @wosy_extern__"), "{forward}");
}

#[test]
fn emits_project_struct_storage_address_for_generic_extern() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let program = derive_scalar_program(
            &parse_source(
                source.clone(),
                "%%start\nstruct Outer {\n\tPair pair;\n}\nstruct Pair {\n\tu8 tag;\n\tu32 value;\n}\nraw = extern wasm \"env\" { unit(*?Pair) touch; };\nOuter value = { .pair = { .tag = 1; .value = 2; }; };\nunsafe { *?Pair pointer = &?value.pair; raw.touch(pointer); };\n%%end"
                    .into(),
                &[],
            )
            .result,
        )
        .program;
    let validation = validate_scalar_project(ScalarProject::new(
        vec![ScalarModule::from_program(program, Vec::new())],
        vec![source.clone()],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_project_llvm(&validation)
        .expect("project raw struct pointer LLVM")
        .to_text();
    let main = text.split("define i32 @main").nth(1).expect("main");
    let value = project_global_name(&source, "value");

    assert!(text.contains("declare void @wosy_extern__"), "{text}");
    assert!(text.contains("wasm-import-name\"=\"touch"), "{text}");
    assert!(
        text.contains(&format!("@{value} = internal global [8 x i8]")),
        "{text}"
    );
    assert!(
        main.contains(&format!("store ptr @{value}")),
        "{main}"
    );
    assert!(main.contains("load ptr, ptr %pointer"), "{main}");
    assert!(main.contains("call void @wosy_extern__"), "{main}");
}

#[test]
fn emits_utf8_literal_as_private_struct_storage() {
    let std_source = SourceIdentity::new(
        "project".into(),
        "stdlib".into(),
        "src/bootstrap.w".into(),
        "r1".into(),
    );
    let std = derive_scalar_program(
        &parse_source(
            std_source.clone(),
            "%%start
struct utf8 {
    *?u8 data;
    u64 length;
}
%%end"
                .into(),
            &[],
        )
        .result,
    )
    .program;
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let root = derive_scalar_program(
        &parse_source(
            source.clone(),
            "%%start
text = namespace stdlib \"src/bootstrap.w\";
text.utf8 value = \"hé\";
%%end"
                .into(),
            &[],
        )
        .result,
    )
    .program;
    let validation = validate_scalar_project(ScalarProject::new(
        vec![
            ScalarModule::from_program(
                root,
                vec![crate::ScalarNamespaceBinding {
                    binding: "text".into(),
                    target: std_source.clone(),
                    span: wosy_syntax::ByteSpan::new(0, 0),
                }],
            ),
            ScalarModule::from_program(std, Vec::new()),
        ],
        vec![source, std_source],
    ));
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_project_llvm(&validation)
        .expect("UTF-8 LLVM")
        .to_text();
    assert!(
        text.contains("@wosy_utf8_literal_0 = private constant [3 x i8]"),
        "{text}"
    );
    assert!(text.contains("store i64 3"), "{text}");
    assert!(text.contains("i8 0"), "{text}");
}

#[test]
fn emits_fixed_array_callable_transport_with_typed_address_storage() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
            &parse_source(
                source,
                "%%start\nu8[2](u8[2]) transport = fn(bytes) { bytes };\nunit(u8) observe = fn(value) { value; };\nunit() run = fn { u8[2] bytes = [7, 9]; transport(bytes); observe(1); };\n%%end".into(),
                &[],
            )
            .result,
        );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let text = emit_scalar_llvm(&validation)
        .expect("fixed array callable LLVM")
        .to_text();
    let transport = text
        .split("define [2 x i8] @transport(ptr %bytes)")
        .nth(1)
        .expect("transport function");
    let run = text
        .split("define void @run()")
        .nth(1)
        .expect("run function");

    assert!(text.contains("[2 x i8]"), "{text}");
    assert!(run.contains("%array_literal = alloca [2 x i8]"), "{run}");
    let first = run
        .find("store i8 7, ptr %array_element")
        .expect("first element");
    let second = run
        .find("store i8 9, ptr %array_element")
        .expect("second element");
    assert!(first < second, "{run}");
    assert!(run.contains("%bytes = alloca [2 x i8]"), "{run}");
    assert!(run.contains("call [2 x i8] @transport(ptr %bytes)"), "{run}");
    assert!(transport.contains("load [2 x i8], ptr %bytes"), "{transport}");
    assert!(transport.contains("ret [2 x i8]"), "{transport}");
}

#[test]
fn emits_valid_nested_struct_array_storage_with_final_layout_offsets() {
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let validation = derive_scalar_program(
        &parse_source(
            source,
            "%%start
struct Leaf {
    u16 value;
}
struct Grid {
    Leaf[2][2] leaves;
    u8 marker;
}
raw = extern wasm \"env\" { unit(*?u8) inspect; };
unit(Grid) store_grid = fn(value) {
    value;
};
unit(*?Grid) marker_address = fn(pointer) {
    unsafe {
        *?u8 marker = &?(*pointer).marker;
        raw.inspect(marker);
    };
};
%%end"
                .into(),
            &[],
        )
        .result,
    );
    assert!(
        validation.diagnostics.is_empty(),
        "{:?}",
        validation.diagnostics
    );
    let leaf = validation
        .program
        .structs
        .iter()
        .find(|structure| structure.name == "Leaf")
        .expect("Leaf layout");
    let grid = validation
        .program
        .structs
        .iter()
        .find(|structure| structure.name == "Grid")
        .expect("Grid layout");
    let leaf = validation.program.layouts.aggregate(&leaf.id).unwrap();
    let grid = validation.program.layouts.aggregate(&grid.id).unwrap();

    assert_eq!(
        leaf.layout
            .as_ref()
            .map(|layout| (layout.size, layout.alignment)),
        Some((2, 2))
    );
    assert_eq!(leaf.fields[0].offset, Some(0));
    assert_eq!(
        grid.layout
            .as_ref()
            .map(|layout| (layout.size, layout.alignment)),
        Some((10, 2))
    );
    assert_eq!(grid.fields[0].offset, Some(0));
    assert_eq!(grid.fields[1].offset, Some(8));

    let text = emit_scalar_llvm(&validation)
        .expect("nested aggregate LLVM")
        .to_text();

    assert!(text.contains("alloca [10 x i8]"), "{text}");
    assert!(
        text.contains("getelementptr inbounds i8, ptr %pointer2, i8 8"),
        "{text}"
    );
}

#[test]
fn raw_final_output_ignores_redundant_expression_and_uses_actual_suffix() {
    let text = "%%start
i32(i32) first = fn(n) { n };
i32(i32) second = fn(n) { n + 1 };
i32(i32) relay = fn(n) { first(n) };
%%end";
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let valid = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(valid.diagnostics.is_empty(), "{:?}", valid.diagnostics);
        let project = |program: &crate::ScalarProgram| crate::ScalarProjectValidation {
            project: ScalarProject::new(
                vec![ScalarModule::from_program(program.clone(), Vec::new())],
                vec![source.clone()],
            ),
            diagnostics: Vec::new(),
        };
        let standalone = emit_scalar_llvm(&valid).unwrap();
        let project_partition = emit_scalar_project_llvm(&project(&valid.program)).unwrap();
        for (actual_suffix, selected) in [(false, "first"), (true, "second")] {
            let mut changed = crate::ScalarValidation {
                program: valid.program.clone(),
                diagnostics: Vec::new(),
            };
            let ScalarItem::Function(relay) = &mut changed.program.items[2] else {
                panic!("relay");
            };
            let body = &mut relay.body;
            let value = if actual_suffix {
                let crate::ScalarBlockItem::Expression(expression) = body.items.last_mut().unwrap()
                else {
                    panic!("canonical suffix");
                };
                expression
            } else {
                &mut body.final_output_values[0].value
            };
            let crate::ScalarExpression::Call { name, .. } = value else {
                panic!("final expression call");
            };
            assert_eq!(name, "first");
            *name = "second".into();

            let project_input = project(&changed.program);
            let raw_decoded =
                serde_json::from_slice(&serde_json::to_vec(&changed).unwrap()).unwrap();
            let project_decoded =
                serde_json::from_slice(&serde_json::to_vec(&project_input).unwrap()).unwrap();
            for (raw, project) in [(&changed, &project_input), (&raw_decoded, &project_decoded)] {
                let raw_output = emit_scalar_llvm(raw).unwrap();
                let project_output = emit_scalar_project_llvm(project).unwrap();
                assert_eq!(raw_output == standalone, !actual_suffix);
                assert_eq!(project_output == project_partition, !actual_suffix);
                let standalone_body =
                    self_tail_test_body(&raw_output.to_text(), "i32", "relay").to_owned();
                let project_body = self_tail_test_body(
                    &project_output.to_text(),
                    "i32",
                    &project_function_name(&source, "relay"),
                )
                .to_owned();
                assert_eq!(standalone_body.matches("call i32").count(), 1);
                assert_eq!(project_body.matches("call i32").count(), 1);
                assert!(standalone_body.contains(&format!("call i32 @{selected}(")));
                assert!(project_body.contains(&format!(
                    "call i32 @{}(",
                    project_function_name(&source, selected)
                )));
            }
        }
    }
}

#[test]
fn raw_call_selection_uses_checked_occurrences_instead_of_ast_mirrors() {
    let text = "%%start
pick = overload {
    (i32, bool)(i64) => fn(n) { n; 1, true };
    (bool, i32)(i64) => fn(n) { n; true, 2 };
};
i64(i64) pass = fn(n) { n };
i64 input = pass(9);
i32 value, bool flag = pick(input);
%%end";
    let source = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let typed = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(typed.diagnostics.is_empty(), "{:?}", typed.diagnostics);
        let project = |program: &crate::ScalarProgram| crate::ScalarProjectValidation {
            project: ScalarProject::new(
                vec![ScalarModule::from_program(program.clone(), Vec::new())],
                vec![source.clone()],
            ),
            diagnostics: Vec::new(),
        };
        let standalone = emit_scalar_llvm(&typed).unwrap();
        let project_result = emit_scalar_project_llvm(&project(&typed.program)).unwrap();
        for replacement in [
            None,
            Some(crate::scalar::ScalarOverloadSelection {
                arm_index: 1,
                substitutions: BTreeMap::new(),
            }),
            Some(crate::scalar::ScalarOverloadSelection {
                arm_index: 0,
                substitutions: BTreeMap::from([("T".into(), crate::ScalarType::U8)]),
            }),
        ] {
            let mut changed = crate::ScalarValidation {
                program: typed.program.clone(),
                diagnostics: Vec::new(),
            };
            let mut changed_calls = 0;
            for item in &mut changed.program.items {
                if let ScalarItem::Binding(binding) = item {
                    if let crate::ScalarExpression::Call {
                        overload_selection, ..
                    } = &mut binding.value
                    {
                        *overload_selection = replacement.clone();
                        changed_calls += 1;
                    }
                }
            }
            assert_eq!(changed_calls, 2);
            let altered_project = project(&changed.program);
            let decoded_single =
                serde_json::from_slice(&serde_json::to_vec(&changed).unwrap()).unwrap();
            let decoded_project =
                serde_json::from_slice(&serde_json::to_vec(&altered_project).unwrap()).unwrap();
            assert_eq!(emit_scalar_llvm(&changed).unwrap(), standalone);
            assert_eq!(emit_scalar_llvm(&decoded_single).unwrap(), standalone);
            assert_eq!(
                emit_scalar_project_llvm(&altered_project).unwrap(),
                project_result
            );
            assert_eq!(
                emit_scalar_project_llvm(&decoded_project).unwrap(),
                project_result
            );
        }
    }
}

#[test]
fn raw_imported_overload_result_uses_bound_declaration_for_nested_conversion() {
    let root = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/main.w".into(),
        "r1".into(),
    );
    let child = SourceIdentity::new(
        "project".into(),
        "package".into(),
        "src/child.w".into(),
        "r1".into(),
    );
    let root_text = "%%start
library = namespace package \"src/child.w\";
i8 initial = 1;
i16 converted = core.int_extend<i16>(library.pick(initial));
%%end";
    let child_text = "%%start
pick = overload {
    i8(i8) => fn(value) { value };
    i64(i64) => fn(value) { value };
};
%%end";
    let declarations = |source: SourceIdentity, text: &str| {
        let parsed = parse_source(source, text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let root_declarations = declarations(root.clone(), root_text);
        let namespace = root_declarations.namespaces().next().unwrap();
        let bindings = vec![crate::ScalarNamespaceBinding {
            binding: namespace.binding.clone(),
            target: child.clone(),
            span: namespace.span,
        }];
        let prepared = prepare_scalar_project(
            vec![
                (root_declarations, bindings),
                (declarations(child.clone(), child_text), vec![]),
            ],
            vec![root.clone(), child.clone()],
            ScalarPreparationInputs {
                target_layout: layout,
            },
        )
        .unwrap();
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let raw = validate_scalar_project(prepared.project().clone());
        let raw = emit_scalar_project_llvm(&raw).unwrap();
        let prepared_partition = emit_scalar_build_project_llvm(&build).unwrap();
        let base = project_function_name(&child, "pick");
        let indexed_arm = super::encoded_llvm_name("wosy_overload", [base.as_str(), "0"]);
        let expected = super::generic_specialization_name(&indexed_arm, &[]);
        for partition in [raw, prepared_partition] {
            let text = partition.to_text();
            assert_eq!(
                text.matches(&format!("call i8 @{expected}(")).count(),
                1,
                "{text}"
            );
            assert!(text.contains("sext i8"), "{text}");
            assert!(!text.contains("sext i64"), "{text}");
        }
    }
}

#[test]
fn closed_ordinary_struct_result_writes_caller_storage_before_returning() {
    let text = "%%start
struct Pair { u8 tag; u64 total; }
Pair(bool) _make = fn(flag) { if (flag) { Pair item = { .tag = 7; .total = 19; }; item } else { Pair item = { .tag = 5; .total = 23; }; item } };
u64(bool) verify = fn(flag) { Pair value = _make(flag); value.total };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (producer, caller, llvm) in [
            ("_make".to_owned(), "verify".to_owned(),
                emit_scalar_build_single_module_llvm(&checked).unwrap().to_text()),
            (project_function_name(source, "_make"), project_function_name(source, "verify"),
                emit_scalar_build_project_llvm(&checked).unwrap().to_text()),
        ] {
            let definition = format!("define internal void @{producer}(");
            let (_, tail) = llvm.split_once(&definition).expect("private ordinary definition");
            let (body, _) = tail.split_once("\n}").expect("producer end");
            let (_, hidden) = body.split_once("ptr ").expect("caller destination parameter");
            let destination = hidden.split(')').next().unwrap();
            assert!(body.contains("phi ptr "), "{body}");
            assert!(body.lines().any(|line| {
                line.contains("@llvm.memmove.")
                    && line.contains(&format!("ptr align 1 {destination}, ptr align 1 %if,"))
                    && (line.contains("i32 16, i1 false") || line.contains("i64 16, i1 false"))
            }), "{body}");
            assert!(body.contains("ret void"), "{body}");
            assert!(!body.contains("ret ptr"), "{body}");

            let (_, tail) = llvm.split_once(&format!("define i64 @{caller}(")).expect("caller");
            let (body, _) = tail.split_once("\n}").expect("caller end");
            let slot = body.lines().find_map(|line| {
                let (name, rest) = line.trim_start().split_once(" = alloca ")?;
                (name.starts_with("%ordinary_result_destination") && rest.starts_with("[16 x i8], align 8"))
                    .then_some(name)
            }).expect("caller-owned aligned storage");
            assert!(body.lines().any(|line| line.contains(&format!("call void @{producer}("))
                && line.ends_with(&format!(", ptr {slot})"))), "{body}");
            assert_eq!(fixed_aggregate_move_count(body, slot, 16), 1, "{body}");
        }
    }
}

#[test]
fn private_projection_remains_at_exact_binding_assignment_and_branch_sites() {
    let text = "%%start
struct copy Pair { u8 tag; u64 value; }
u64 trace = 0;
u64(u64) record = fn(digit) { trace = trace * 10 + digit; digit };
Pair(u64) _make_pair = fn(seed) { { .tag = 7; .value = seed; } };
u64(bool) read_slots = fn(selected) {
    u64 before = record(1);
    u64 value = _make_pair(record(2)).value;
    value = value + (if (selected) { (_make_pair(record(3))).value } else { 11 });
    u64 after = record(4);
    before + value + after
};
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (project, partition) in [
            (false, emit_scalar_build_single_module_llvm(&checked).unwrap()),
            (true, emit_scalar_build_project_llvm(&checked).unwrap()),
        ] {
            let symbol = |name: &str| if project { project_function_name(source, name) } else { name.to_owned() };
            let producer = symbol("_make_pair");
            let record = symbol("record");
            let reader = symbol("read_slots");
            let llvm = partition.to_text();
            assert!(llvm.contains(&format!("define internal void @{producer}(")), "{llvm}");
            let reader = llvm.split_once(&format!("define i64 @{reader}(")).unwrap()
                .1.split_once("\n}").unwrap().0;
            let constructor_call = format!("call void @{producer}(");
            let trace_call = format!("call i64 @{record}(");
            assert_eq!(reader.matches(&constructor_call).count(), 2, "{reader}");
            assert_eq!(reader.matches(&trace_call).count(), 4, "{reader}");
            assert_eq!(reader.lines().filter(|line| line.trim_start().starts_with("%ordinary_result_destination")
                && line.contains("alloca [16 x i8], align 8")).count(), 2, "{reader}");
            assert!(!reader.contains("call ptr "), "{reader}");
        }
    }
}

fn assert_ordinary_copy_fallback(text: &str, layout: ScalarTargetLayout, producer: &str, bytes: u32) {
    let prepared = prepare_initializer_test(text, layout);
    let checked = analyze_scalar_build(&prepared);
    assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
    let source = &prepared.project().modules[0].source;
    for (symbol, partition) in [
        (producer.to_owned(), emit_scalar_build_single_module_llvm(&checked).unwrap()),
        (project_function_name(source, producer), emit_scalar_build_project_llvm(&checked).unwrap()),
    ] {
        let llvm = partition.to_text();
        assert!(!llvm.contains(&format!("define internal void @{symbol}(")), "{llvm}");
        assert!(!llvm.contains("ordinary_result_destination"), "{llvm}");
        let shape = format!("[{bytes} x i8]");
        let body = llvm.split_once(&format!("define {shape} @{symbol}(")).unwrap()
            .1.split_once("\n}").unwrap().0;
        assert!(body.contains(&format!("ret {shape} ")), "{body}");
        assert!(!body.contains("ret ptr"), "{body}");
        assert!(llvm.contains(&format!("call {shape} @{symbol}(")), "{llvm}");
        assert!(llvm.contains("inline_result_storage"), "{llvm}");
    }
}

#[test]
fn private_projection_refuses_same_producer_when_an_aggregate_assignment_is_unproved() {
    let text = "%%start
struct copy Pair { u64 value; }
Pair(u64) _make_pair = fn(seed) { { .value = seed; } };
u64(u64) read_value = fn(seed) { u64 word = _make_pair(seed).value; word };
u64(u64) replace_value = fn(seed) {
    Pair item = { .value = 13; };
    u64 original = item.value;
    item = _make_pair(seed);
    original + item.value
};
%%end";
    assert_ordinary_copy_fallback(text, ScalarTargetLayout::WASM32, "_make_pair", 8);
}

#[test]
fn private_terminal_global_copy_snapshot_checks_each_arm_and_copies_before_return() {
    let text = "%%start
struct copy Pair { u8 tag; u64 value; }
u32 side = 0;
Pair[2] left = [{ .tag = 1; .value = 40; }, { .tag = 2; .value = 42; }];
Pair[2] right = [{ .tag = 3; .value = 70; }, { .tag = 4; .value = 71; }];
Pair(u64) _pick = fn(index) { if (side == 0) { left[index] } else { right[index] } };
u64(u64) read_direct = fn(index) { _pick(index).value };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (partition, project) in [
            (emit_scalar_build_single_module_llvm(&checked).unwrap(), false),
            (emit_scalar_build_project_llvm(&checked).unwrap(), true),
        ] {
            let symbol = |name: &str| if project { project_function_name(source, name) } else { name.to_owned() };
            let producer = symbol("_pick");
            let reader = symbol("read_direct");
            let llvm = partition.to_text();
            let producer_body = llvm.split_once(&format!("define internal void @{producer}(")).unwrap()
                .1.split_once("\n}").unwrap().0;
            assert_eq!(producer_body.matches("icmp uge i64").count(), 2, "{producer_body}");
            assert_eq!(producer_body.matches("@__wosy_core_system_panic()").count(), 2, "{producer_body}");
            assert!(producer_body.contains("phi ptr "), "{producer_body}");
            let copy = producer_body.find("@llvm.memmove.").expect("copy before returning");
            assert!(copy < producer_body.find("ret void").unwrap(), "{producer_body}");
            assert!(!producer_body.contains("ret ptr"), "{producer_body}");
            let reader_body = llvm.split_once(&format!("define i64 @{reader}(")).unwrap()
                .1.split_once("\n}").unwrap().0;
            assert_eq!(reader_body.matches(&format!("call void @{producer}(")).count(), 1);
            assert!(reader_body.contains("ordinary_result_destination"));
            assert!(reader_body.contains("load i64, ptr %value"));
        }
    }
}

#[test]
fn private_terminal_global_copy_snapshot_refuses_calling_conditions_and_computed_indexes() {
    for (condition, index) in [("choose()", "index"), ("side == 0", "index + 1")] {
        let text = format!("%%start
struct copy Pair {{ u64 value; }}
u32 side = 0;
bool() choose = fn {{ side == 0 }};
Pair[2] left = [{{ .value = 40; }}, {{ .value = 42; }}];
Pair[2] right = [{{ .value = 70; }}, {{ .value = 71; }}];
Pair(u64) _pick = fn(index) {{ if ({condition}) {{ left[{index}] }} else {{ right[index] }} }};
u64(u64) read_direct = fn(index) {{ _pick(index).value }};
%%end");
        assert_ordinary_copy_fallback(&text, ScalarTargetLayout::WASM32, "_pick", 8);
    }
}

#[test]
fn closed_copy_result_uses_caller_storage_for_all_exact_consumers() {
    let text = "%%start
struct copy Pair { u8 tag; u64 value; }
Pair(u64) _make = fn(seed) { { .tag = 7; .value = seed; } };
u64(u64) read_named = fn(seed) { Pair item = _make(seed); item.value };
u64(u64) read_direct = fn(seed) { _make(seed).value };
u64(u64) read_grouped = fn(seed) { (_make(seed)).value };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (partition, project) in [
            (emit_scalar_build_single_module_llvm(&checked).unwrap(), false),
            (emit_scalar_build_project_llvm(&checked).unwrap(), true),
        ] {
            let symbol = |name: &str| if project { project_function_name(source, name) } else { name.to_owned() };
            let producer = symbol("_make");
            let llvm = partition.to_text();
            assert_eq!(llvm.matches(&format!("define internal void @{producer}(")).count(), 1);
            for reader in ["read_named", "read_direct", "read_grouped"] {
                let reader = symbol(reader);
                let body = llvm.split_once(&format!("define i64 @{reader}(")).unwrap()
                    .1.split_once("\n}").unwrap().0;
                let call = format!("call void @{producer}(");
                assert_eq!(body.matches(&call).count(), 1);
                assert!(body.lines().any(|line| line.contains(&call)
                    && line.ends_with(", ptr %ordinary_result_destination)")), "{body}");
                assert!(!body.contains("call ptr "), "{body}");
            }
        }
    }
}

#[test]
fn closed_copy_result_refuses_every_consumer_when_any_use_is_unproved() {
    let prefix = "%%start
struct copy Pair { u8 tag; u64 value; }
Pair(u64) _make = fn(seed) { { .tag = 7; .value = seed; } };
u64(u64) read_named = fn(seed) { Pair item = _make(seed); item.value };
Pair(u64) retain_value = fn(seed) { _make(seed) };
";
    let text = format!("{prefix}u64(u64) read_direct = fn(seed) {{ _make(seed).value }};\n%%end");
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        assert_ordinary_copy_fallback(&text, layout, "_make", 16);
    }
}

#[test]
fn value_field_projection_loads_only_from_proven_caller_storage() {
    for expression in ["_make(seed).value", "(_make(seed)).value"] {
        let text = format!("%%start
struct copy Pair {{ u8 tag; u64 value; }}
Pair(u64) _make = fn(seed) {{ {{ .tag = 7; .value = seed; }} }};
u64(u64) verify = fn(seed) {{ {expression} }};
%%end");
        for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
            let prepared = prepare_initializer_test(&text, layout);
            let checked = analyze_scalar_build(&prepared);
            assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
            let source = &prepared.project().modules[0].source;
            for (make, verify, partition) in [
                ("_make".to_owned(), "verify".to_owned(),
                    emit_scalar_build_single_module_llvm(&checked).unwrap()),
                (project_function_name(source, "_make"), project_function_name(source, "verify"),
                    emit_scalar_build_project_llvm(&checked).unwrap()),
            ] {
                let llvm = partition.to_text();
                assert!(llvm.contains(&format!("define internal void @{make}(")), "{llvm}");
                let verify = llvm.split_once(&format!("define i64 @{verify}(")).unwrap()
                    .1.split_once("\n}").unwrap().0;
                assert_eq!(verify.matches(&format!("call void @{make}(")).count(), 1);
                assert!(verify.contains("%ordinary_result_destination = alloca [16 x i8], align 8"));
                assert!(verify.contains("load i64, ptr %value"), "{verify}");
                assert!(!verify.contains("call ptr "), "{verify}");
            }
        }
    }
}

#[test]
fn value_field_projection_uses_ordinary_value_when_the_caller_slot_is_unproved() {
    let text = "%%start
struct copy Pair { i32 value; }
Pair(i32) make = fn(seed) { { .value = seed; } };
i32(i32) verify = fn(seed) { make(seed).value };
%%end";
    assert_ordinary_copy_fallback(text, ScalarTargetLayout::WASM32, "make", 4);
}

#[test]
fn value_field_projection_reports_the_selected_field_for_typing_errors() {
    for (structure, field, message) in [
        ("struct Pair { i32 value; }", "value", "field value receiver must be a copy struct"),
        ("struct copy Pair { i32 value; }", "missing", "unknown struct field"),
    ] {
        let text = format!("%%start
{structure}
Pair(i32) _make = fn(seed) {{ {{ .value = seed; }} }};
i32(i32) verify = fn(seed) {{ _make(seed).{field} }};
%%end");
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let start = text.rfind(field).unwrap() as u32;
        let parsed = parse_source(source.clone(), text, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let rejected = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        );
        let error = rejected.err().expect("unsupported field type");
        let diagnostic = error.diagnostics.iter().find(|diagnostic| diagnostic.message == message)
            .expect("field diagnostic");
        assert_eq!(diagnostic.labels[0].span.range, ByteSpan::new(start, start + field.len() as u32));
    }
}

#[test]
fn closed_copy_parameter_result_writes_caller_storage_before_returning() {
    let text = "%%start
struct copy Pair { u8 tag; u64 total; }
Pair(u64) _make = fn(seed) { { .tag = 7; .total = seed; } };
u64(u64) verify = fn(seed) { Pair item = _make(seed); item.total };
%%end";
    for (layout, size_ty) in [
        (ScalarTargetLayout::WASM32, "i32"),
        (ScalarTargetLayout::NATIVE64, "i64"),
    ] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (producer, caller, partition) in [
            ("_make".to_owned(), "verify".to_owned(),
                emit_scalar_build_single_module_llvm(&checked).unwrap()),
            (project_function_name(source, "_make"), project_function_name(source, "verify"),
                emit_scalar_build_project_llvm(&checked).unwrap()),
        ] {
            let llvm = partition.to_text();
            let (_, tail) = llvm.split_once(&format!("define internal void @{producer}(i64 %seed, ptr "))
                .expect("checked caller destination parameter");
            let (destination, body) = tail.split_once(')').expect("producer parameters");
            let (body, _) = body.split_once("\n}").expect("producer end");
            let copy = body.lines().find(|line| line.contains("@llvm.memmove.")
                && line.contains(&format!("ptr align 1 {destination},"))
                && line.contains(&format!("{size_ty} 16, i1 false")))
                .expect("aligned result bytes copied into caller destination");
            assert!(body.contains("store i64 %seed"), "{body}");
            assert!(body.find(copy).unwrap() < body.find("ret void").unwrap(), "{body}");
            assert!(!body.contains("ret ptr"), "{body}");

            let caller = llvm.split_once(&format!("define i64 @{caller}(")).expect("caller")
                .1.split_once("\n}").expect("caller end").0;
            assert!(caller.contains("alloca [16 x i8], align 8"), "{caller}");
            assert_eq!(caller.matches(&format!("call void @{producer}(")).count(), 1);
            assert!(caller.lines().any(|line| line.contains(&format!("call void @{producer}("))
                && line.ends_with(", ptr %ordinary_result_destination)")), "{caller}");
            assert!(caller.contains("ret i64 "), "{caller}");
        }
    }
}

#[test]
fn closed_nested_copy_local_result_uses_caller_storage_for_scalar_projection() {
    let text = "%%start
struct copy Part { u8 tag; u64 score; }
struct copy Bundle { Part selected; u64 other; }
Bundle() _make_bundle = fn {
    Bundle prepared_value = { .selected = { .tag = 7; .score = 41; }; .other = 17; };
    prepared_value
};
u64() observe = fn { Bundle received = _make_bundle(); received.selected.score };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let checked_project = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&checked_project);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let source = &checked_project.project().modules[0].source;
        for (producer, caller, partition) in [
            ("_make_bundle".to_owned(), "observe".to_owned(),
                emit_scalar_build_single_module_llvm(&checked).unwrap().to_text()),
            (project_function_name(source, "_make_bundle"), project_function_name(source, "observe"),
                emit_scalar_build_project_llvm(&checked).unwrap().to_text()),
        ] {
            let producer_body = partition.split_once(&format!("define internal void @{producer}("))
                .expect("producer caller-owned boundary").1.split_once("\n}").unwrap().0;
            let (producer_args, producer_ir) = producer_body.split_once(')').unwrap();
            let destination = producer_args.strip_prefix("ptr ").expect("caller storage parameter");
            let transfer = producer_ir.lines().find(|line| {
                line.contains("@llvm.memmove.")
                    && line.contains(&format!("ptr align 1 {destination},"))
                    && (line.contains("i32 24, i1 false") || line.contains("i64 24, i1 false"))
            }).expect("layout-sized pre-return transfer");
            assert!(producer_ir.find(transfer).unwrap() < producer_ir.find("ret void").unwrap());
            assert!(!producer_ir.contains("ret ptr"), "{producer_ir}");
            let caller_ir = partition.split_once(&format!("define i64 @{caller}("))
                .expect("ordinary scalar caller").1.split_once("\n}").unwrap().0;
            assert_eq!(caller_ir.matches(&format!("call void @{producer}(")).count(), 1);
            assert!(caller_ir.contains("alloca [24 x i8], align 8"), "{caller_ir}");
            assert!(caller_ir.contains("ordinary_result_destination"), "{caller_ir}");
            assert!(caller_ir.contains("ret i64"), "{caller_ir}");
        }
    }
}

#[test]
fn ordinary_result_transport_uses_inline_value_when_destination_passing_is_unproven() {
    let pair = "struct Pair { u8 tag; u64 total; }";
    for body in [
        "Pair() old_make = fn { Pair item = { .tag = 7; .total = 19; }; item }; Pair() _make = fn { old_make() }; u64() verify = fn { Pair value = _make(); value.total };",
        "Pair() _make = fn { Pair item = { .tag = 7; .total = 19; }; item }; Pair() forward = fn { _make() };",
        "Pair() _make = fn { Pair item = { .tag = 7; .total = 19; }; item }; Pair() forward = fn { Pair value = _make(); value };",
    ] {
        let text = format!("%%start\n{pair}\n{body}\n%%end");
        for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
            let prepared = prepare_initializer_test(&text, layout);
            let checked = analyze_scalar_build(&prepared);
            assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
            let source = &prepared.project().modules[0].source;
            for (producer, llvm) in [
                ("_make".to_owned(), emit_scalar_build_single_module_llvm(&checked).unwrap().to_text()),
                (project_function_name(source, "_make"), emit_scalar_build_project_llvm(&checked).unwrap().to_text()),
            ] {
                let value = format!("[16 x i8] @{producer}(");
                assert!(llvm.contains(&value), "{llvm}");
                assert!(!llvm.contains("ret ptr"), "{llvm}");
                assert!(!llvm.contains("ordinary_result_destination"), "{llvm}");
            }
        }
    }
}

#[test]
fn projected_named_checked_result_retains_the_exact_acquired_owner() {
    let text = "%%start
struct copy Cell { u8 value; }
(*Cell, u8)(bool) new_or_null = fn(present) {
    Cell item = { .value = 7; };
    if (present) { &item, 1 } else { null, 2 }
};
(*Cell, u8)(*Cell, bool) new_or_borrowed = fn(input, own) {
    Cell item = { .value = 8; };
    if (own) { &item, 1 } else { input, 3 }
};
(*Cell, u8)(bool, bool) nullable = fn(local, present) {
    if (local) { Cell item = { .value = 9; }; &item, 4 } else {
        *Cell result, u8 status = new_or_null(present);
        result, status
    }
};
(*Cell, u8)(*Cell, bool, bool) mixed = fn(input, local, own) {
    if (local) { Cell item = { .value = 10; }; &item, 4 } else {
        *Cell result, u8 status = new_or_borrowed(input, own);
        result, status
    }
};
%%end";
    let source = SourceIdentity::new(
        "project".into(), "package".into(), "src/main.w".into(), "r1".into(),
    );
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        let single = derive_scalar_program_with_layout(&parsed.result, layout);
        assert!(single.diagnostics.is_empty(), "{:?}", single.diagnostics);
        let project = validate_scalar_project(ScalarProject::new(
            vec![ScalarModule::from_program(single.program.clone(), Vec::new())],
            vec![source.clone()],
        ));
        assert!(project.diagnostics.is_empty(), "{:?}", project.diagnostics);
        for (project_route, llvm) in [
            (false, emit_scalar_llvm(&single).unwrap().to_text()),
            (true, emit_scalar_project_llvm(&project).unwrap().to_text()),
        ] {
            let body = |name: &str| {
                let symbol = if project_route {
                    project_function_name(&source, name)
                } else {
                    name.to_owned()
                };
                llvm.split_once(&format!("define {{ ptr, i8 }} @{symbol}("))
                    .and_then(|(_, rest)| rest.split_once("\n}"))
                    .map(|(body, _)| body)
                    .expect("wrapper definition")
            };
            let nullable = body("nullable");
            let phi = nullable.lines()
                .find(|line| line.contains("return_owner_0 = phi i1"))
                .expect("nullable owner merge");
            assert_eq!(phi.matches("[ true,").count(), 2, "{nullable}");
            let mixed = body("mixed");
            let flag = checked_owner_bit(mixed, 0).expect("exact owner flag from callee");
            let phi = mixed.lines()
                .find(|line| line.contains("return_owner_0 = phi i1"))
                .expect("mixed owner merge");
            assert!(phi.contains("[ true,") && phi.contains(&format!("[ {flag},")), "{mixed}");
            assert!(!nullable.contains("forwarded_return_present"), "{nullable}");
        }
    }
}


#[test]
fn emits_contextual_float_literals_in_left_operands_and_conditional_arms() {
    let source = "
%%start
f32(f32) f32_ratio = fn(v) { 1.0 / v };
f64(f64) f64_ratio = fn(v) { 1.0 / v };
f32(f32) f32_branch = fn(v) { if (v < 0.0) { 1.0 } else { v } };
f64(f64) f64_branch = fn(v) { if (v < 0.0) { v } else { 1.0 } };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(source, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for partition in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = partition.expect("contextual float LLVM").to_text();
            let context = Context::create();
            let buffer = inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "contextual-float",
            );
            let module = context.create_module_from_ir(buffer).expect("parse contextual LLVM");
            module.verify().expect("verify contextual LLVM");
            for ty in ["float", "double"] {
                assert!(ir.contains(&format!("fdiv {ty} 1.000000e+00,")), "{ir}");
                assert!(ir.contains(&format!("phi {ty} ")), "{ir}");
            }
        }
    }
}

#[test]
fn emits_fixed_width_integer_results_for_both_conditional_arms() {
    let source = "
%%start
u8(bool, u8) mixed = fn(b, n) { if (b) { n } else { 0 } };
u8(bool) literals = fn(b) { if (b) { 1 } else { 0 } };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(source, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for partition in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = partition.expect("conditional result LLVM").to_text();
            let context = Context::create();
            let buffer = inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "conditional-integer-width",
            );
            let module = context.create_module_from_ir(buffer).expect("parse conditional LLVM");
            module.verify().expect("verify conditional LLVM");
            assert_eq!(ir.matches("phi i8 ").count(), 2, "{ir}");
            assert!(!ir.contains("phi i32"), "{ir}");
        }
    }
}

#[test]
fn namespace_copy_snapshots_use_distinct_caller_slots_in_startup_and_value_arms() {
    let root = "%%start
shapes = namespace package \"shapes.w\";
seeds = namespace package \"seeds.w\";
shapes.Bundle stored = seeds.first();
u64(bool) choose = fn(flag) {
    u64 prior = stored.unit_item.total;
    stored = if (flag) { seeds.first() } else { seeds.second() };
    prior * 100 + stored.unit_item.total
};
%%end";
    let shapes = "%%start
struct copy Sample { u64 total; }
struct copy Bundle { Sample unit_item; u64 guard; }
%%end";
    let seeds = "%%start
shapes = namespace package \"shapes.w\";
shapes.Sample yellow = { .total = 13; };
shapes.Sample blue = { .total = 29; };
shapes.Bundle() first = fn {
    shapes.Bundle snapshot = { .unit_item = yellow; .guard = 7; };
    snapshot
};
shapes.Bundle() second = fn {
    shapes.Bundle snapshot = { .unit_item = blue; .guard = 19; };
    snapshot
};
%%end";
    let source = |path: &str| SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into());
    let main = source("main.w");
    let seed_source = source("seeds.w");
    let shape_source = source("shapes.w");
    let declarations = |source, text: &str| {
        let parsed = parse_source(source, text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    let bindings = |input: &crate::ScalarSourceDeclarations, targets: &[&SourceIdentity]| {
        input.namespaces().zip(targets.iter().copied()).map(|(namespace, target)| ScalarNamespaceBinding {
            binding: namespace.binding.clone(), span: namespace.span, target: target.clone(),
        }).collect::<Vec<_>>()
    };
    let prepare = |target_layout, root_text: &str, seed_text: &str| {
        let root = declarations(main.clone(), root_text);
        let seeds = declarations(seed_source.clone(), seed_text);
        let root_bindings = bindings(&root, &[&shape_source, &seed_source]);
        let seed_bindings = bindings(&seeds, &[&shape_source]);
        prepare_scalar_project(
            vec![(root, root_bindings), (seeds, seed_bindings),
                 (declarations(shape_source.clone(), shapes), Vec::new())],
            vec![main.clone(), seed_source.clone(), shape_source.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap()
    };
    for target_layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare(target_layout, root, seeds);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let first = project_function_name(&seed_source, "first");
        let second = project_function_name(&seed_source, "second");
        for producer in [&first, &second] {
            let body = llvm.split_once(&format!("define internal void @{producer}("))
                .expect("ordinary compiler-owned producer ABI").1.split_once("\n}").unwrap().0;
            let (arguments, body) = body.split_once(')').unwrap();
            let destination = arguments.strip_prefix("ptr ").expect("fixed destination");
            assert!(body.lines().any(|line| line.contains("@llvm.memmove.")
                && line.contains(&format!("ptr align 1 {destination},"))
                && (line.contains("i32 16, i1 false") || line.contains("i64 16, i1 false"))), "{body}");
            assert!(body.contains("ret void"), "{body}");
        }
        let global = format!("@{}", project_global_name(&main, "stored"));
        let startup = llvm.lines().skip_while(|line| !line.starts_with("define ") || !line.contains("@main("))
            .skip(1).take_while(|line| *line != "}").collect::<Vec<_>>();
        let startup_call = startup.iter().position(|line| line.contains(&format!("call void @{first}(")))
            .expect("ordinary startup call");
        let startup_destination = startup[startup_call].split_once("(ptr ").unwrap().1.trim_end_matches(')');
        let destination_alloca = startup.iter().position(|line| line.contains(
            &format!("{startup_destination} = alloca [16 x i8], align 8")
        )).expect("caller startup result storage");
        let startup_store = startup.iter().position(|line| line.contains("@llvm.memmove.")
            && line.contains(&format!("ptr align 1 {global},"))
            && line.contains(startup_destination)).expect("post-return startup copy");
        assert!(destination_alloca < startup_call && startup_call < startup_store);
        let choose = project_function_name(&main, "choose");
        let choose = llvm.split_once(&format!("define i64 @{choose}("))
            .expect("original scalar consumer ABI").1.split_once("\n}").unwrap().0;
        assert_eq!(llvm.matches(&format!("call void @{first}(")).count(), 2);
        assert_eq!(llvm.matches(&format!("call void @{second}(")).count(), 1);
        let destination_of = |producer| choose.lines().find_map(|line| {
            line.trim().strip_prefix(&format!("call void @{producer}(ptr "))
                .and_then(|argument| argument.strip_suffix(')')).map(str::to_owned)
        }).expect("one caller destination in selected arm");
        let left = destination_of(&first);
        let right = destination_of(&second);
        assert_ne!(left, right);
        let final_store = choose.lines().find(|line| line.contains("@llvm.memmove.")
            && line.contains(&format!("ptr align 1 {global},"))).expect("canonical final assignment store");
        let stage = choose.lines().find(|line| line.contains("@llvm.memmove.")
            && line.contains("assignment_value")).expect("assignment snapshot staging");
        assert!(choose.find(&format!("call void @{first}(")).unwrap() < choose.find(stage).unwrap());
        assert!(choose.find(&format!("call void @{second}(")).unwrap() < choose.find(stage).unwrap());
        assert!(choose.find(stage).unwrap() < choose.find(final_store).unwrap());
        for root in [left, right] {
            assert!(choose.contains(&format!("{root} = alloca [16 x i8], align 8")), "{choose}");
        }

        let extra_use = root.replace(
            "u64 prior = stored.unit_item.total;",
            "shapes.Bundle extra_value = seeds.second(); u64 prior = extra_value.unit_item.total;",
        );
        let no_candidate = seeds.replace("shapes.Bundle snapshot = { .unit_item = yellow; .guard = 7; };
    snapshot",
                "{ .unit_item = yellow; .guard = 7; }")
            .replace("shapes.Bundle snapshot = { .unit_item = blue; .guard = 19; };
    snapshot",
                "{ .unit_item = blue; .guard = 19; }");
        let local_only = seeds.replace("%%end", "shapes.Bundle stored = first();
u64(bool) choose = fn(flag) {
    u64 prior = stored.unit_item.total;
    stored = if (flag) { first() } else { second() };
    prior * 100 + stored.unit_item.total
};
%%end");
        let scalar_caller = "%%start
shapes = namespace package \"shapes.w\";
seeds = namespace package \"seeds.w\";
u64(bool) choose_local = fn(flag) { seeds.choose(flag) };
%%end";
        for (root_variant, seeds_variant) in [
            (extra_use.as_str(), seeds),
            (root, no_candidate.as_str()),
            (scalar_caller, local_only.as_str()),
        ] {
            let prepared = prepare(target_layout, root_variant, seeds_variant);
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            let project = prepared.project();
            let snapshot_struct = |id: &crate::ScalarStructId| {
                let module = project.modules.iter().find(|module| module.source == id.source)?;
                let structure = module.structs.get(id.index)?;
                (&structure.id == id && module.layouts.aggregate(id).is_some()).then_some(structure)
            };
            let mut reservations = crate::scalar::AggregateReservations::default();
            reservations.snapshot_struct = Some(&snapshot_struct);
            for (module, input) in project.modules.iter().enumerate() {
                reservations.modules.push(module);
                reservations.bodies.extend(input.items.iter().enumerate().filter_map(|(item, declaration)|
                    matches!(declaration, ScalarItem::Function(_)).then_some(((module, item, None), true))));
            }
            let plans = build.aggregate(&reservations).unwrap();
            assert!(plans.initializer(&main).is_none_or(|plan| plan.ordinary_calls.is_empty()));
            assert!(reservations.bodies.keys().all(|&(module, item, arm)|
                plans.body(module, item, arm).is_none_or(|plan| !plan.ordinary_result && plan.ordinary_calls.is_empty())));
        }
    }
}

#[test]
fn namespace_indexed_copy_snapshots_guard_before_copy_and_use_paired_local_binding() {
    let root = "%%start
shapes = namespace package \"shapes.w\";
seeds = namespace package \"seeds.w\";
u64(bool,u64) choose = fn(flag,selector) {
    shapes.Measure sample_value = if (flag) { seeds.first(selector) } else { seeds.second(selector) };
    sample_value.total + sample_value.guard
};
%%end";
    let shapes = "%%start
struct copy Measure { u64 total; u64 guard; }
%%end";
    let seeds = "%%start
shapes = namespace package \"shapes.w\";
shapes.Measure yellow = { .total = 13; .guard = 7; };
shapes.Measure blue = { .total = 29; .guard = 19; };
shapes.Measure[2] first_values = [yellow,blue];
shapes.Measure[2] second_values = [blue,yellow];
shapes.Measure(u64) first = fn(position) { first_values[position] };
shapes.Measure(u64) second = fn(position) { second_values[position] };
%%end";
    let source = |path: &str| SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into());
    let main = source("main.w");
    let seed_source = source("seeds.w");
    let shape_source = source("shapes.w");
    let declarations = |source, text: &str| {
        let parsed = parse_source(source, text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    let bindings = |input: &crate::ScalarSourceDeclarations, targets: &[&SourceIdentity]| {
        input.namespaces().zip(targets.iter().copied()).map(|(namespace, target)| ScalarNamespaceBinding {
            binding: namespace.binding.clone(), span: namespace.span, target: target.clone(),
        }).collect::<Vec<_>>()
    };
    let prepare = |target_layout, root_text: &str| {
        let root = declarations(main.clone(), root_text);
        let seeds = declarations(seed_source.clone(), seeds);
        let root_bindings = bindings(&root, &[&shape_source, &seed_source]);
        let seed_bindings = bindings(&seeds, &[&shape_source]);
        prepare_scalar_project(
            vec![(root, root_bindings), (seeds, seed_bindings),
                 (declarations(shape_source.clone(), shapes), Vec::new())],
            vec![main.clone(), seed_source.clone(), shape_source.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap()
    };
    for target_layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare(target_layout, root);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let first = project_function_name(&seed_source, "first");
        let second = project_function_name(&seed_source, "second");
        for producer in [&first, &second] {
            let function = llvm.split_once(&format!("define internal void @{producer}("))
                .expect("checked internal snapshot producer").1.split_once("\n}").unwrap().0;
            let (arguments, body) = function.split_once(')').unwrap();
            let destination = arguments.split_once(", ptr ").expect("fixed destination").1;
            let std_check = "call void @__wosy_std_check_index_in_extent(i64";
            let guard = body.lines().find(|line| line.contains(std_check) && line.ends_with(", i64 2)"))
                .expect("one full-width call to the selected bounded policy");
            assert_eq!(body.matches(std_check).count(), 1);
            assert!(!body.contains("snapshot_index_continue:"));
            let element = body.lines().find(|line| line.contains(" = getelementptr inbounds")
                && line.contains("array_element")).expect("checked fixed array address");
            let transfer = body.lines().find(|line| line.contains("@llvm.memmove.")
                && line.contains(&format!("ptr align 1 {destination},"))
                && (line.contains("i32 16, i1 false") || line.contains("i64 16, i1 false")))
                .expect("fixed transfer into caller storage");
            assert!(body.find(guard) < body.find(element));
            assert!(body.find(element) < body.find(transfer));
            assert!(body.find(transfer) < body.find("ret void"));
            if target_layout == ScalarTargetLayout::WASM32 {
                let narrow = body.lines().find(|line| line.contains("trunc i64") && line.ends_with(" to i32"))
                    .expect("wasm32 address-width normalization");
                assert!(body.find(guard) < body.find(narrow) && body.find(narrow) < body.find(element));
            }
        }
        let choose = project_function_name(&main, "choose");
        let caller = llvm.split_once(&format!("define i64 @{choose}("))
            .expect("original scalar caller ABI").1.split_once("\n}").unwrap().0;
        let call_slot = |producer| caller.lines().find_map(|line| {
            line.trim().strip_prefix(&format!("call void @{producer}("))
                .and_then(|arguments| arguments.split_once(", ptr "))
                .and_then(|(_, argument)| argument.strip_suffix(')')).map(str::to_owned)
        }).expect("one caller destination per selected arm");
        let left = call_slot(&first);
        let right = call_slot(&second);
        assert_ne!(left, right);
        for slot in [&left, &right] {
            assert!(caller.contains(&format!("{slot} = alloca [16 x i8], align 8")), "{caller}");
        }
        let local_copy = caller.lines().find(|line| line.contains("@llvm.memmove.")
            && line.contains("ptr align 1 %sample_value,")).expect("post-branch canonical local snapshot");
        assert!(caller.find(&format!("call void @{first}(")) < caller.find(local_copy));
        assert!(caller.find(&format!("call void @{second}(")) < caller.find(local_copy));
        assert_eq!(caller.matches(&format!("call void @{first}(")).count(), 1);
        assert_eq!(caller.matches(&format!("call void @{second}(")).count(), 1);

        let extra = root.replace("    sample_value.total + sample_value.guard",
            "    shapes.Measure another_value = seeds.first(selector);\n    sample_value.total + another_value.guard");
        let prepared = prepare(target_layout, &extra);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let project = prepared.project();
        let snapshot_struct = |id: &crate::ScalarStructId| {
            let module = project.modules.iter().find(|module| module.source == id.source)?;
            let structure = module.structs.get(id.index)?;
            (&structure.id == id && module.layouts.aggregate(id).is_some()).then_some(structure)
        };
        let mut reservations = crate::scalar::AggregateReservations::default();
        reservations.snapshot_struct = Some(&snapshot_struct);
        for (module, input) in project.modules.iter().enumerate() {
            reservations.modules.push(module);
            reservations.bodies.extend(input.items.iter().enumerate().filter_map(|(item, declaration)|
                matches!(declaration, ScalarItem::Function(_)).then_some(((module, item, None), true))));
        }
        let plans = build.aggregate(&reservations).unwrap();
        assert!(reservations.bodies.keys().all(|&(module, item, arm)|
            plans.body(module, item, arm).is_none_or(|plan| plan.ordinary_indexed.is_none()
                && !plan.ordinary_result && plan.ordinary_calls.is_empty())));
    }
}

#[test]
fn inline_copy_result_keeps_local_backing_release_after_value_capture() {
    let text = "%%start
struct copy Sample { u8 byte; }
Sample(u64) read_sample = fn(length) {
    u8[length] bytes;
    bytes[0] = 7;
    { .byte = bytes[0]; }
};
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (symbol, module) in [
            ("read_sample".to_owned(), emit_scalar_build_single_module_llvm(&checked).unwrap()),
            (project_function_name(source, "read_sample"), emit_scalar_build_project_llvm(&checked).unwrap()),
        ] {
            let llvm = module.to_text();
            let body = llvm.split_once(&format!("define [1 x i8] @{symbol}("))
                .expect("authenticated value-returning definition").1.split_once("\n}").unwrap().0;
            let field = body.find("load i8, ptr").expect("read the copied field");
            let capture = body.find("load [1 x i8], ptr").expect("capture the result bytes");
            let decision = body.find("br i1 %array_owner_has_backing").expect("release decision");
            let continuation = body.split_once("\nrelease.next:").expect("release continuation").1;
            let (header, next) = continuation.split_once('\n').unwrap();
            assert!(header.contains("%array.release.done"), "{body}");
            assert!(next.split("\n\n").next().unwrap().contains("ret [1 x i8]"), "{body}");
            assert!(field < capture && capture < decision, "{body}");
            assert_eq!(body.matches("call void @__wosy_core_free").count(), 1, "{body}");
        }
    }
}

#[test]
fn exclusive_formals_emit_scoped_llvm_alias_facts_on_both_targets() {
    let text = "%%start
f32(*!f32, *f32) update = fn(a,b) {
    f32 before = *b;
    *a = *a + before;
    *b
};
f32(*f32, *f32) read_pair = fn(a,b) { *a + *b };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let validation = analyze_scalar_build(&prepared);
        assert!(validation.diagnostics().is_empty(), "{:?}", validation.diagnostics());
        let ir = emit_scalar_build_single_module_llvm(&validation).unwrap().to_text();
        let body = |name: &str| -> &str {
            let (_, rest) = ir.split_once(&format!("@{name}(")).unwrap();
            rest.split_once("\n}").unwrap().0
        };
        let update = body("update");
        assert_eq!(update.matches("!alias.scope").count(), 4, "{update}");
        assert_eq!(update.matches("!noalias").count(), 4, "{update}");
        assert!(update.contains("@llvm.experimental.noalias.scope.decl"), "{update}");
        assert!(!body("read_pair").contains("!alias.scope"), "{ir}");
    }
}

#[test]
fn inline_copy_results_contain_values_not_callee_addresses() {
    let text = "%%start
struct copy Leaf { u8 tag; u32 number; }
struct copy Outer { Leaf leaf; u64 extra; }
Leaf(u32) make_leaf = fn(value) { { .tag = 7; .number = value + 3; } };
Leaf(bool, u32) pick_leaf = fn(flag, value) {
    if (flag) { make_leaf(value) } else { { .tag = 9; .number = value + 5; } }
};
Outer(bool, u32) compose = fn(flag, value) {
    Leaf leaf = pick_leaf(flag, value);
    { .leaf = leaf; .extra = 11; }
};
u32(bool, u32) consume = fn(flag, value) {
    Outer result = compose(flag, value);
    Leaf part = result.leaf;
    part.number
};
u32(u32) project_direct = fn(value) { make_leaf(value).number };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (project, partition) in [
            (false, emit_scalar_build_single_module_llvm(&checked).unwrap()),
            (true, emit_scalar_build_project_llvm(&checked).unwrap()),
        ] {
            let llvm = partition.to_text();
            let symbol = |name: &str| {
                if project { project_function_name(source, name) } else { name.to_owned() }
            };
            for (name, size) in [("make_leaf", 8), ("pick_leaf", 8), ("compose", 16)] {
                let function = symbol(name);
                let result = format!("[{size} x i8]");
                let body = llvm.split_once(&format!("define {result} @{function}("))
                    .expect("value-returning definition").1.split_once("\n}").unwrap().0;
                assert!(body.contains(&format!("ret {result} ")), "{body}");
                assert!(!body.contains("ret ptr"), "{body}");
            }
            for (caller, callee, size) in [("consume", "compose", 16), ("project_direct", "make_leaf", 8)] {
                let body = llvm.split_once(&format!("define i32 @{}(", symbol(caller)))
                    .expect("scalar consumer").1.split_once("\n}").unwrap().0;
                let call = format!("call [{size} x i8] @{}(", symbol(callee));
                assert_eq!(body.matches(&call).count(), 1, "{body}");
                assert!(body.contains(&format!("store [{size} x i8] %call, ptr %inline_result_storage")), "{body}");
            }
        }
    }
}

#[test]
fn inline_copy_result_crosses_a_qualified_call_and_scalar_wasm_export() {
    let root = SourceIdentity::new("project".into(), "package".into(), "main.w".into(), "r1".into());
    let child = SourceIdentity::new("project".into(), "package".into(), "geometry.w".into(), "r1".into());
    let declarations = |source, text: &str| {
        let parsed = parse_source(source, text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    let root_text = "%%start
geometry = namespace package \"geometry.w\";
f64(f64) read_x = fn(value) { geometry.vector(value).x };
%%end";
    let child_text = "%%start
struct copy Vector { f64 x; f64 y; f64 z; }
Vector(f64) vector = fn(value) { { .x = value + 1.0; .y = 2.0; .z = 3.0; } };
%%end";
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parent = declarations(root.clone(), root_text);
        let namespace = parent.namespaces().next().unwrap();
        let binding = ScalarNamespaceBinding {
            binding: namespace.binding.clone(), target: child.clone(), span: namespace.span,
        };
        let prepared = prepare_scalar_project(
            vec![(parent, vec![binding]), (declarations(child.clone(), child_text), vec![])],
            vec![root.clone(), child.clone()], ScalarPreparationInputs { target_layout },
        ).unwrap();
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let producer = project_function_name(&child, "vector");
        let consumer = project_function_name(&root, "read_x");
        let llvm = if target_layout == ScalarTargetLayout::WASM32 {
            super::emit_scalar_build_wasm_root_exports_llvm_text(&checked, &root, &BTreeMap::from([("inspect_x".into(), "read_x".into())])).unwrap()
        } else {
            emit_scalar_build_project_llvm(&checked).unwrap().to_text()
        };
        assert!(llvm.contains(&format!("define [24 x i8] @{producer}(")), "{llvm}");
        assert!(llvm.contains(&format!("define double @{consumer}(")), "{llvm}");
        assert_eq!(llvm.matches(&format!("call [24 x i8] @{producer}(")).count(), 1, "{llvm}");
        assert!(llvm.contains("store [24 x i8] %call, ptr %inline_result_storage"), "{llvm}");
        if target_layout == ScalarTargetLayout::WASM32 {
            assert!(llvm.contains("define double @inspect_x("), "{llvm}");
        }
    }
}

#[test]
fn inline_aggregate_results_keep_static_outputs_and_pointer_fields_by_value() {
    let static_pair = "%%start
struct copy Sample { u32 number; }
Sample fixed = { .number = 11; };
(Sample, u32)() pair = fn { fixed, 7 };
%%end";
    let pointer_record = "%%start
struct copy Packet { *?u8 data; }
Packet() packet = fn { { .data = null; } };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(static_pair, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let llvm = emit_scalar_build_single_module_llvm(&checked).unwrap().to_text();
        assert!(llvm.contains("define { [4 x i8], i32 } @pair("), "{llvm}");
        let prepared = prepare_initializer_test(pointer_record, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let bytes = layout.pointer_size;
        for emitted in [emit_scalar_build_single_module_llvm(&checked), emit_scalar_build_project_llvm(&checked)] {
            let llvm = emitted.unwrap().to_text();
            assert!(llvm.contains(&format!("ret [{bytes} x i8]")), "{llvm}");
            assert!(llvm.contains("store ptr null"), "{llvm}");
        }
    }
}

#[test]
fn ordinary_generic_runtime_array_references_keep_concrete_argument_type() {
    let text = "%%start
generic T;
*(T[])(*(T[])) forward = fn(values) { values };
unit(u64) run = fn(count) {
    u8[count] bytes;
    u64[count] words;
    *(u8[]) first = forward<u8>(&bytes);
    *(u64[]) second = forward<u64>(&words);
    first;
    second;
};
run(4);
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let ir = emit_scalar_build_project_llvm(&checked).unwrap().to_text();
        let ty = "ptr";
        assert_eq!(ir.matches(&format!("define {ty} @wosy_generic__")).count(), 2, "{ir}");
        assert_eq!(ir.matches(&format!("call {ty} @wosy_generic__")).count(), 2, "{ir}");
        let incompatible = text.replace("forward<u64>(&words)", "forward<u8>(&words)");
        let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
        let parsed = parse_source(source.clone(), incompatible, &[]);
        let result = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source], ScalarPreparationInputs { target_layout: layout },
        );
        assert!(result.err().is_some_and(|r| r.diagnostics.iter().any(|d| d.code == "B0003")));
    }
}

#[test]
fn adjacent_pointer_fields_use_target_alignment_and_transport_null_without_casts() {
    let text = "%%start
struct Pair { *?u8 first; *?u8 second; }
*?u8(*?u8) roundtrip = fn(input) {
    Pair pair = { .first = null; .second = input; };
    pair.second
};
%%end";
    for (layout, width) in [(ScalarTargetLayout::WASM32, 4), (ScalarTargetLayout::NATIVE64, 8)] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        let source = &prepared.project().modules[0].source;
        for (definition, emitted) in [
            ("roundtrip".to_owned(), emit_scalar_build_single_module_llvm(&build)),
            (project_function_name(source, "roundtrip"), emit_scalar_build_project_llvm(&build)),
        ] {
            let ir = emitted.unwrap().to_text();
            let body = self_tail_test_body(&ir, "ptr", &definition);
            assert!(body.starts_with("ptr %input)"), "{body}");
            assert!(body.contains(&format!(" = alloca [{} x i8], align {width}", width * 2)), "{body}");
            assert!(body.contains(&format!("store ptr null, ptr %first, align {width}")), "{body}");
            assert!(body.lines().any(|line| line.contains("getelementptr inbounds i8, ptr %pair,")
                && line.ends_with(&format!(" i8 {width}"))), "{body}");
            assert!(body.lines().any(|line| line.contains(" = load ptr, ptr %second")
                && line.ends_with(&format!(", align {width}"))), "{body}");
            assert!(body.contains("ret ptr"), "{body}");
            assert!(!body.contains("inttoptr") && !body.contains("ptrtoint"), "{body}");
        }
    }
}

#[test]
fn only_invariant_tail_checked_loans_receive_function_alias_attributes() {
    let text = "%%start
struct Buffer { f32[16] data; }
unit(*!Buffer, *!Buffer, u64, u64) stable = fn(a,b,i,n) {
    if (i < n) { (*a).data[i] = (*a).data[i] + (*b).data[i]; stable(a,b,i+1,n); };
};
unit(*!Buffer, *!Buffer, u64) wrapper = fn(a,b,n) { stable(a,b,0,n); };
unit(*!Buffer, *!Buffer, u64) wrong_roles = fn(a,b,n) { stable(b,a,0,n); };
unit(*!Buffer, *!Buffer, u64, u64) swapped = fn(a,b,i,n) {
    if (i < n) { (*a).data[i] = (*a).data[i] + (*b).data[i]; swapped(b,a,i+1,n); };
};
unit(*!Buffer, *Buffer, u64) ordinary = fn(a,b,i) {
    (*a).data[i] = (*a).data[i] + (*b).data[i];
};
unit(*!Buffer, *Buffer, u64, u64) partial = fn(a,b,i,n) {
    if (i < n) { (*a).data[i] = (*a).data[i] + (*b).data[i]; if (i != 0) { partial(a,b,i+1,n); }; };
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let validation = analyze_scalar_build(&prepared);
        assert!(validation.diagnostics().is_empty(), "{:?}", validation.diagnostics());
        let ir = emit_scalar_build_single_module_llvm(&validation).unwrap().to_text();
        for (name, expected) in [("stable", true), ("wrapper", true), ("wrong_roles", false), ("swapped", false), ("ordinary", false), ("partial", false)] {
            let declaration = ir.lines().find(|line| line.starts_with(&format!("define void @{name}(")))
                .expect("authored function");
            assert_eq!(declaration.contains("ptr noalias %a"), expected, "{declaration}");
            assert_eq!(declaration.contains("ptr noalias %b"), expected, "{declaration}");
        }
    }
}

#[test]
fn module_initializer_has_exact_lexical_callable_entries() {
    let text = "%%start
u64(u64) value = (fn(_) { 7 });
u64 received = value(9);
if (received != 7) { core.system_panic(); };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for llvm in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let llvm = llvm.expect("initializer lexical callable emission").to_text();
            assert!(llvm.contains("wosy_lexical_entry"), "{llvm}");
        }
    }
}

#[test]
fn ignored_runtime_array_parameter_keeps_ownership_until_ordinary_exit() {
    let text = "%%start
unit(u8[], u64) discard = fn(_, _) {};
unit() use_discard = fn { u8[] values = [1, 2]; discard(values, 7); };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let source = &prepared.project().modules[0].source;
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for (llvm, discard, caller) in [
            (emit_scalar_build_single_module_llvm(&build), "discard".into(), "use_discard".into()),
            (emit_scalar_build_project_llvm(&build), project_function_name(source, "discard"), project_function_name(source, "use_discard")),
        ] {
            let llvm = llvm.expect("positional ignored ABI arguments").to_text();
            for (symbol, is_caller) in [(discard.clone(), false), (caller, true)] {
                let signature = format!("@{symbol}(");
                let definition = llvm.lines().find(|line| line.starts_with("define ") && line.contains(&signature))
                    .expect("authored callable body");
                let body = llvm.split_once(definition).unwrap().1.split_once("
}").unwrap().0;
                assert_eq!(body.matches("call void @__wosy_core_free").count(), 1, "{symbol}: {body}");
                if is_caller {
                    let clear = body.find("store { ptr, i64, ptr, ptr, ptr } zeroinitializer")
                        .expect("moving the argument clears its source descriptor");
                    let call = body.find(&format!("call void @{discard}("))
                        .expect("caller passes the owned argument");
                    let guard = body[call..].find("icmp ne ptr ").map(|offset| call + offset)
                        .expect("the remaining lexical cleanup checks for an owner");
                    let free = body.find("call void @__wosy_core_free").unwrap();
                    assert!(clear < call && call < guard && guard < free, "{symbol}: {body}");
                }
            }
        }
    }
}

#[test]
fn returns_literal_initialized_runtime_array_as_one_owner() {
    let text = "%%start
u8[]() make = fn { u8[] values = [7, 8]; values };
u64() count = fn { u8[] values = make(); core.array_len(&values) };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let source = &prepared.project().modules[0].source;
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for (llvm, make, count) in [
            (emit_scalar_build_single_module_llvm(&build), "make".into(), "count".into()),
            (emit_scalar_build_project_llvm(&build), project_function_name(source, "make"), project_function_name(source, "count")),
        ] {
            let llvm = llvm.expect("erasable runtime array return").to_text();
            for (symbol, expected_releases) in [(make, 0), (count, 1)] {
                let signature = format!("@{symbol}(");
                let definition = llvm.lines().find(|line| line.starts_with("define ") && line.contains(&signature)).expect("descriptor function definition");
                let body = llvm.split_once(definition).unwrap().1.split_once("\n}").unwrap().0;
                assert_eq!(body.matches("call void @__wosy_core_free").count(), expected_releases, "{symbol}: {body}");
            }
        }
    }
}


#[test]
fn runtime_array_literal_branches_carry_selected_extent_and_one_release() {
    let source = "%%start
u8[](bool) make = fn(short) { if (short) { SHORT } else { LONG } };
u64(bool) count = fn(short) { u8[] values = make(short); core.array_len(&values) };
%%end";
    for (short, long) in [
        ("[7, 8]", "[9, 10, 11]"),
        ("u8[] values = [7, 8]; values", "u8[] values = [9, 10, 11]; values"),
    ] {
        let text = source.replace("SHORT", short).replace("LONG", long);
        for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
            let prepared = prepare_initializer_test(&text, layout);
            let source = &prepared.project().modules[0].source;
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            for (llvm, make, count) in [
                (emit_scalar_build_single_module_llvm(&build), "make".into(), "count".into()),
                (emit_scalar_build_project_llvm(&build), project_function_name(source, "make"), project_function_name(source, "count")),
            ] {
                let llvm = llvm.expect("runtime array conditional return").to_text();
                let body = |symbol: &str| {
                    let signature = format!("@{symbol}(");
                    let definition = llvm.lines().find(|line| line.starts_with("define ") && line.contains(&signature)).expect("descriptor function definition");
                    llvm.split_once(definition).unwrap().1.split_once("\n}").unwrap().0
                };
                let make = body(&make);
                assert!(make.contains("phi { ptr, i64, ptr, ptr, ptr }"), "{make}");
                assert!(make.contains("i64 2, 1") && make.contains("i64 3, 1"), "{make}");
                assert_eq!(make.matches("call ptr @__wosy_core_alloc").count(), 2, "{make}");
                assert!(!make.contains("call void @__wosy_core_free"), "{make}");
                let count = body(&count);
                assert_eq!(count.matches("call void @__wosy_core_free").count(), 1, "{count}");
            }
        }
    }
}

#[test]
fn named_fixed_array_widens_to_owned_runtime_descriptor() {
    let text = "%%start
u8[]() make = fn { u8[3] values = [7, 8, 9]; values };
u64() count = fn { u8[] values = make(); core.array_len(&values) };
u64() local_count = fn { u8[2] fixed = [4, 5]; u8[] erased = fixed; core.array_len(&erased) };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let source = &prepared.project().modules[0].source;
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for (llvm, symbol) in [
            (emit_scalar_build_single_module_llvm(&build), ["make".into(), "count".into(), "local_count".into()]),
            (emit_scalar_build_project_llvm(&build), ["make", "count", "local_count"].map(|name| project_function_name(source, name))),
        ] {
            let llvm = llvm.expect("fixed source with dynamic destination").to_text();
            for ((name, release), extent) in symbol.iter().zip([0, 1, 1]).zip([Some(3), None, Some(2)]) {
                let signature = format!("@{name}(");
                let definition = llvm.lines().find(|line| line.starts_with("define ") && line.contains(&signature)).expect("descriptor function definition");
                let body = llvm.split_once(definition).unwrap().1.split_once("\n}").unwrap().0;
                assert_eq!(body.matches("call void @__wosy_core_free").count(), release, "{name}: {body}");
                if let Some(extent) = extent {
                    assert!(body.contains(&format!("i64 {extent}, 1")), "{name}: {body}");
                    assert_eq!(body.matches("call ptr @__wosy_core_alloc").count(), 1, "{name}: {body}");
                }
            }
        }
    }
}

#[test]
fn runtime_array_argument_adopts_fresh_or_moved_backing_once() {
    let text = "%%start
u64(u8[]) count = fn(values) { core.array_len(&values) };
u64() fixed_count = fn { u8[3] values = [1, 2, 3]; count(values) };
u64() moved_count = fn { u8[] values = [1, 2]; count(values) };
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let source = &prepared.project().modules[0].source;
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for (llvm, symbols) in [
            (emit_scalar_build_single_module_llvm(&build), ["count".into(), "fixed_count".into(), "moved_count".into()]),
            (emit_scalar_build_project_llvm(&build), ["count", "fixed_count", "moved_count"].map(|name| project_function_name(source, name))),
        ] {
            let llvm = llvm.expect("runtime array formal transfer").to_text();
            let body = |symbol: &str| {
                let signature = format!("@{symbol}(");
                let definition = llvm.lines().find(|line| line.starts_with("define ") && line.contains(&signature)).expect("descriptor function definition");
                llvm.split_once(definition).unwrap().1.split_once("\n}").unwrap().0
            };
            assert_eq!(body(&symbols[0]).matches("call void @__wosy_core_free").count(), 1, "{llvm}");
            assert!(body(&symbols[1]).contains("i64 3, 1"), "{llvm}");
            assert!(body(&symbols[2]).contains("store { ptr, i64, ptr, ptr, ptr } zeroinitializer"), "{llvm}");
        }
    }
}

#[test]
fn replacing_runtime_array_field_retires_previous_backing_before_install() {
    let text = "%%start
struct Record { u8[] values; }
u64() measure = fn {
    Record record = { .values = [1, 2]; };
    record.values = [3, 4, 5];
    core.array_len(&record.values)
};
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let source = &prepared.project().modules[0].source;
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for (llvm, name) in [
            (emit_scalar_build_single_module_llvm(&build), "measure".into()),
            (emit_scalar_build_project_llvm(&build), project_function_name(source, "measure")),
        ] {
            let llvm = llvm.expect("runtime-array field replacement").to_text();
            let signature = format!("@{name}(");
            let definition = llvm.lines().find(|line| line.starts_with("define ") && line.contains(&signature)).expect("field check");
            let body = llvm.split_once(definition).unwrap().1.split_once("\n}").unwrap().0;
            let capture = body.find("runtime_array_field_previous = load").expect("captured old descriptor");
            let decision = body.find("br i1 %field_previous_eligible").expect("release decision");
            let continuation = body.split_once("\nrelease.next:").expect("release continuation").1;
            let (header, next) = continuation.split_once('\n').unwrap();
            assert!(header.contains("%array.release.done"), "{body}");
            assert!(next.trim_start().starts_with("store { ptr, i64, ptr, ptr, ptr }"), "{body}");
            assert!(body.contains("call void @__wosy_core_free(ptr %array_data"), "{body}");
            assert!(capture < decision, "{body}");
        }
    }
}

#[test]
fn widening_fixed_array_moves_contained_runtime_array_receipts() {
    let text = "%%start
struct Record { u8[] values; }
u64() measure = fn {
    Record first = { .values = [1, 2]; };
    Record[1] fixed = [first];
    Record[] erased = fixed;
    core.array_len(&erased)
};
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for llvm in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = llvm.expect("fixed array ownership transfer").to_text();
            assert!(llvm.contains("array.owner.place"), "{llvm}");
            assert!(llvm.lines().any(|line| line.contains("store { ptr, i64, ptr, ptr, ptr } zeroinitializer") && line.contains("%values")), "{llvm}");
        }
    }
}

#[test]
fn local_record_owns_and_indexes_moved_runtime_array_on_both_targets() {
    let text = "%%start
struct Row { u8[] items; }
u8() read = fn {
    u64 count = 1;
    u8[count] items;
    items[0] = 5;
    Row original = { .items = items; };
    Row moved = original;
    moved.items[0]
};
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let llvm = emitted.expect("compile an indexed local record field").to_text();
            assert!(llvm.contains("store i8 5"), "{llvm}");
            assert!(llvm.contains("load i8,"), "{llvm}");
        }
    }
}

#[test]
fn local_plain_record_assignment_snapshots_previous_before_replacement() {
    let text = "%%start
struct Cell { u8 value; }
u8() inspect = fn {
    Cell left = { .value = 3; };
    Cell right = { .value = 8; };
    Cell previous = (left = right);
    previous.value + 2 * left.value
};
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let llvm = emitted.expect("capture the old record").to_text();
            assert!(llvm.contains("assignment_previous"), "{llvm}");
        }
    }
}

#[test]
fn enum_match_pipeline_switches_on_tag_and_borrows_the_actual_payload() {
    let text = "%%start
enum Data { one(u8); two(u8, u8); }
u8() inspect = fn {
    Data sample = Data::one(7);
    match (&sample) {
        one(value) { *value }
        two(first, second) { *first + *second }
    }
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        assert!(declarations.diagnostics().is_empty());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("match LLVM lowering").to_text();
            assert!(llvm.contains("switch i32"));
            assert!(llvm.contains("match.field"));
            assert!(llvm.contains("phi i8"));
        }
    }
}

#[test]
fn tagged_enum_moves_across_authored_function_inputs_and_returns() {
    let text = "%%start
enum Data { one(u8); two(u8, u8); }
Data(u8) make = fn(value) { Data::one(value) };
u8(Data) read = fn(sample) {
    match (sample) {
        one(value) { value }
        two(first, second) { first + second }
    }
};
u8() inspect = fn { read(make(7)) };
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("return tagged enum by value and call by storage pointer").to_text();
            assert!(llvm.contains("inline_return_value"));
            assert!(llvm.contains("inline_result_storage"));
            assert!(llvm.contains("switch i32"));
        }
    }
}

#[test]
fn borrowed_match_mutates_only_the_selected_enum_payload() {
    let text = "%%start
enum Data { one(u8); two(u8, u8); }
u8() inspect = fn {
    Data sample = Data::two(3, 8);
    match (&!sample) {
        one(value) { *value = 5; }
        two(first, second) { *first = 4; *second = 9; }
    };
    match (&sample) {
        one(value) { *value }
        two(first, second) { *first + 2 * *second }
    }
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("mutate only the active enum payload fields").to_text();
            assert!(llvm.contains("store i8 4"));
            assert!(llvm.contains("store i8 9"));
            assert!(llvm.contains("phi i8"));
        }
    }
}

#[test]
fn returned_owned_array_record_keeps_descriptor_bytes_across_sequential_calls() {
    let text = "%%start
struct Packet { u8[] bytes; i64 start; }
Packet(u8) make = fn(value) {
    u64 length = 1;
    u8[length] storage;
    storage[0] = value;
    Packet packet = { .bytes = storage; .start = 0; };
    packet
};
u8() inspect = fn {
    Packet first = make(3);
    Packet second = make(8);
    first.bytes[0] + second.bytes[0]
};
%%end";
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("record return preserves the caller's descriptor").to_text();
            assert!(llvm.contains("inline_return_value"), "{llvm}");
            assert!(!llvm.contains("ret ptr %packet"), "{llvm}");
        }
    }
}

#[test]
fn match_returns_the_complete_ordered_output_sequence_from_each_arm() {
    let text = "%%start
enum Data { one(u8); two(u8, u8); }
(u8,f64)(Data) read = fn(sample) {
    match (sample) {
        one(value) { value, 1.25 }
        two(first, second) { first + second, 2.5 }
    }
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("merge complete ordered match results").to_text();
            assert!(llvm.contains("phi { i8, double }"));
        }
    }
}

#[test]
fn match_projects_all_lanes_into_a_multi_destination_assignment() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let text = "%%start
enum Pick { before; after; }
u8(Pick) collect = fn(choice) {
    u8 count = 2;
    f64 factor = 1.5;
    u8 extra = 1;
    count, factor, extra = match (choice) {
        before { 4, 1.25 }
        after { 9, 2.5 }
    }, 3;
    if (factor == 2.5) { count + extra } else { 0 }
};
u8(Pick) owned = fn(which) {
    u8[] buffer = [1];
    u64 index = 0;
    buffer, index = match (which) { before { [7,8], 0 } after { [3,9], 1 } };
    buffer[index]
};
(u8,f64)(u8) pair = fn(value) { value, 2.5 };
u8(Pick) forward = fn(which) {
    first, second, third = match (which) { before { pair(4) } after { pair(9) } }, 2;
    if (first == 9 && second == 2.5 && third == 2) { 1 } else { 0 }
};
u8(Pick,bool) infer = fn(which,toggle) {
    f64 low = 1.25;
    f64 medium = 1.5;
    f64 high = 2.5;
    first, second = match (which) { before { 4, low } after {
        if (toggle) { 9, high } else { 5, medium }
    } };
    if (first == 9 && second == 2.5) { 1 } else { 0 }
};
Pick global_choice = Pick::after;
u8 global_count = 2;
f64 global_factor = 1.5;
global_count, global_factor = match (global_choice) { before { 4, 1.25 } after { 9, 2.5 } };
if (global_count != 9 || global_factor != 2.5 || collect(global_choice) != 12 || owned(Pick::after) != 9
    || forward(Pick::after) != 1 || infer(Pick::after,true) != 1) { core.system_panic(); };
%%end";
    let parsed = crate::parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let project = crate::prepare_scalar_project(
            vec![(declarations, vec![])], vec![source.clone()],
            crate::ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("validate both ordered assignment lanes: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&project);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("lower startup and local assignments").to_text();
            assert!(llvm.contains("switch i32"));
            assert!(llvm.contains("%match.results = phi") || llvm.contains("match.results"));
            assert!(llvm.contains("phi { { ptr, i64, ptr, ptr, ptr }, i64 }"), "{llvm}");
        }
    }
}

#[test]
fn inferred_startup_receivers_are_retained_for_later_initializer_items() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let text = "%%start
u8 left = 3;
u8 right = 8;
first, second = (left, right = right, left);
u8 witness = second;
if (first != 3 || witness != 8 || left != 8 || right != 3) { core.system_panic(); };
first, second = second, first;
if (first != 8 || second != 3) { core.system_panic(); };
%%end";
    let parsed = crate::parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let project = crate::prepare_scalar_project(
            vec![(declarations, vec![])], vec![source.clone()],
            crate::ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("retain both inferred destinations: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&project);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("initialize and subsequently read both inferred destinations").to_text();
            assert!(llvm.contains("load i8"));
            assert!(llvm.contains("store i8"));
        }
    }
}

#[test]
fn inferred_startup_record_receivers_can_be_assigned_through_fields() {
    let source = SourceIdentity::new(
        "project".into(), "package".into(), "src/main.w".into(), "r1".into(),
    );
    let text = "%%start
struct Cell { u8 value; }
Cell left = { .value = 3; }; Cell right = { .value = 8; };
Cell next_left = { .value = 4; }; Cell next_right = { .value = 7; };
first, second = (left, right = next_left, next_right);
first.value, second.value = 5, 6;
if (first.value != 5 || second.value != 6) { core.system_panic(); };
%%end";
    let parsed = crate::parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let project = crate::prepare_scalar_project(
            vec![(declarations, vec![])],
            vec![source.clone()],
            crate::ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("resolve inferred places: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&project);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let llvm = emitted.expect("retain canonical inferred record places").to_text();
            assert!(llvm.contains("store i8 5"));
            assert!(llvm.contains("store i8 6"));
        }
    }
}

#[test]
fn inferred_assignment_bindings_keep_their_lexical_name_identity() {
    let source = SourceIdentity::new(
        "project".into(), "package".into(), "src/main.w".into(), "r1".into(),
    );
    for (text, diagnostic) in [
        ("u8 seed = 4;
value, second = seed, seed;
VALUE = second;
if (value != VALUE) { core.system_panic(); };", "B0008"),
        ("u8(u8) f = fn(seed) { value = seed; u8 value = seed; value };
if (f(1) != 1) { core.system_panic(); };", "B0002"),
        ("u8 seed = 4;
value = seed;
if (value != 0) { u8 value = seed; if (value == 0) { core.system_panic(); }; };", "B0002"),
    ] {
        let parsed = crate::parse_source(
            source.clone(),
            format!("%%start\n{text}\n%%end"),
            &[],
        );
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            let error = match crate::prepare_scalar_project(
                vec![(declarations, vec![])], vec![source.clone()],
                crate::ScalarPreparationInputs { target_layout },
            ) {
                Ok(_) => panic!("an inferred name cannot be redeclared in a visible scope"),
                Err(error) => error,
            };
            assert!(error.diagnostics.iter().any(|value| value.code == diagnostic),
                "{:?}: {:?}", target_layout, error.diagnostics);
        }
    }
}

#[test]
fn match_executes_all_ordered_results_but_delivers_only_the_receiver_prefix() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let text = "%%start
enum Choice { one; two; }
u8(Choice) choose = fn(tag) {
    match (tag) { one { 4, 1 } two { 9, 2 } }
};
u8(Choice) record = fn(tag) {
    u8 changed = 0;
    match (tag) { one { changed = 1; 4, 1 } two { changed = 2; 9, 2 } };
    changed
};
(u8,u8)(Choice) second_position = fn(case_input) {
    3, match (case_input) { one { 4, 1 } two { 9, 2 } }
};
Choice active_case = Choice::two;
u8 a, u8 b = second_position(active_case);
u8 count = match (active_case) { one { 4, 1 } two { 9, 2 } };
if (a != 3 || b != 9 || count != 9 || choose(Choice::two) != 9 || record(Choice::two) != 2) { core.system_panic(); };
%%end";
    let parsed = crate::parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let project = crate::prepare_scalar_project(
            vec![(declarations, vec![])], vec![source.clone()],
            crate::ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("validate the entire match sequence: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&project);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("lower the selected prefix and discarded effects").to_text();
            assert!(llvm.contains("switch i32"));
            assert!(llvm.contains("match.result"));
        }
    }
}

#[test]
fn tag_only_enum_evaluates_and_binds_zero_width_payloads() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let text = "%%start
enum copy EmptyValue { none; value(unit,u8[0]); }
enum copy SizedValue { none; value(unit,u8); }
unit(*!u8) witness = fn(counter) { *counter = *counter + 1; };
u8[0] nothing = [];
u8 count = 0;
EmptyValue tag = EmptyValue::value(witness(&!count),nothing);
u8 answer = match (tag) { none { 8 } value(empty,array) { empty; array; 9 } };
SizedValue sized = SizedValue::value(witness(&!count),41);
u8 number = match (sized) { none { 0 } value(empty,selected) { empty; selected } };
if (answer != 9 || number != 41 || count != 2) { core.system_panic(); };
%%end";
    let parsed = crate::parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let project = crate::prepare_scalar_project(
            vec![(declarations, vec![])], vec![source.clone()],
            crate::ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("validate the zero-width enum: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&project);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("zero-width fields do not need an addressable enum").to_text();
            assert!(llvm.contains("switch i32"));
        }
    }
}

#[test]
fn moved_enum_retains_the_active_array_payload_across_calls() {
    let text = "%%start
enum Data { empty; bytes(u8[]); }
Data(u8) make = fn(value) {
    u64 length = 1;
    u8[length] storage;
    storage[0] = value;
    Data::bytes(storage)
};
u8(Data) read = fn(sample) {
    match (sample) {
        empty { 0 }
        bytes(payload) { payload[0] }
    }
};
u8() inspect = fn {
    Data first = make(3);
    Data second = make(8);
    read(first) + read(second)
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("move active tagged array through its owner").to_text();
            assert!(llvm.contains("switch i32"));
            assert!(llvm.contains("match.field"));
            assert!(llvm.contains("inline_return_value"));
        }
    }
}

#[test]
fn match_reports_missing_cases_and_distinct_output_positions() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for (match_body, expected) in [
        ("one(v) { v, 1.25 }", "match must cover every enum variant"),
        (
            "one(v) { v, 1.25 } two(first, second) { first + second }",
            "match arms must return the same sequence of types",
        ),
    ] {
        let text = format!("%%start\nenum Data {{ one(u8); two(u8,u8); }}\n(u8,f64)(Data) read = fn(sample) {{ match (sample) {{ {match_body} }} }};\n%%end");
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let result = prepare_scalar_project(vec![(declarations, Vec::new())], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 });
        let error = result.err().expect("reject invalid match");
        assert!(error.diagnostics.iter().any(|entry| entry.message.contains(expected)), "{:?}", error.diagnostics);
    }
}

#[test]
fn enum_and_variant_names_obey_case_folding_in_their_own_namespaces() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for text in [
        "%%start\nenum State { idle; }\nu8() state = fn { 0 };\n%%end",
        "%%start\nenum State { idle; IDLE; }\n%%end",
    ] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let result = prepare_scalar_project(vec![(declarations, Vec::new())], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 });
        let error = result.err().expect("reject ASCII equivalent names in the same namespace");
        assert!(error.diagnostics.iter().any(|entry| entry.code == "B0008"), "{:?}", error.diagnostics);
    }
}

#[test]
fn captures_two_ordinary_assignment_destinations_before_any_write() {
    let text = "%%start
u64() inspect = fn {
    u64 left = 3;
    u64 right = 8;
    u64 old_left, u64 old_right = (left, right = right, left);
    1000 * old_left + 100 * old_right + 10 * left + right
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("capture all old destinations into one ordered result").to_text();
            assert!(llvm.contains("load i64, ptr %left"));
            assert!(llvm.contains("load i64, ptr %right"));
            assert!(llvm.contains("insertvalue { i64, i64 }"));
        }
    }
}

#[test]
fn preserves_evaluated_array_destination_and_two_previous_values() {
    let text = "%%start
u64() inspect = fn {
    u64[2] items = [20, 30];
    u64 index = 0;
    u64 old_index, u64 old_item = (index, items[index] = 1, 99);
    1000 * old_index + 100 * old_item + 10 * items[1] + items[0]
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("save the index and both old values before overwriting").to_text();
            let index = llvm.find("getelementptr").unwrap_or_else(|| panic!("materialized indexed destination: {llvm}"));
            let capture = llvm.find("assignment_previous").expect("old-value capture");
            assert!(index < capture, "{llvm}");
        }
    }
}

#[test]
fn rejects_same_or_overlapping_previous_assignment_destinations() {
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for (targets, replacements, expected) in [
        ("items[0], items[0]", "11, 12", "duplicate assignment target"),
        ("items, items[0]", "[11, 12], 13", "assignment targets require a distinctness proof"),
    ] {
        let text = format!("%%start\nu64() inspect = fn {{ u64[2] items = [3, 8]; ({targets} = {replacements}); items[1] }};\n%%end");
        let parsed = parse_source(source.clone(), text, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())], vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 });
        let error = prepared.err().expect("reject overlapping places before lowering");
        assert!(error.diagnostics.iter().any(|entry| entry.message.contains(expected)), "{:?}", error.diagnostics);
    }
}

#[test]
fn forwards_both_previous_values_into_an_enclosing_assignment() {
    let text = "%%start
u64() inspect = fn {
    u64 left = 3;
    u64 right = 8;
    first, second = (left, right = right, left);
    1000 * first + 100 * second + 10 * left + right
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("forward both previous values without re-executing assignment").to_text();
            assert!(llvm.contains("extractvalue { i64, i64 }"));
        }
    }
}

#[test]
fn returns_the_previous_values_from_a_function_in_destination_order() {
    let text = "%%start
(u64,u64)() previous_pair = fn {
    u64 left = 3;
    u64 right = 8;
    (left, right = right, left)
};
u64() inspect = fn {
    u64 first, u64 second = previous_pair();
    10 * first + second
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("return the ordered tuple from one assignment").to_text();
            assert!(llvm.contains("ret { i64, i64 }"));
        }
    }
}

#[test]
fn runtime_array_previous_values_retain_their_original_allocation() {
    let text = "%%start
u8() inspect = fn {
    u8[] left = [3];
    u8[] right = [8];
    u8[] next_left = [4];
    u8[] next_right = [7];
    u8[] first, u8[] second = (left, right = next_left, next_right);
    first[0] + 2 * second[0] + 4 * left[0] + right[0]
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("transfer the old array owners instead of releasing them").to_text();
            assert!(llvm.contains("assignment_previous"));
            assert!(llvm.contains("release.live"));
        }
    }
}

#[test]
fn previous_checked_reference_lanes_keep_their_own_referents() {
    let text = "%%start
u8() inspect = fn {
    u8 first_value = 3;
    u8 second_value = 8;
    u8 next_left = 4;
    u8 next_right = 7;
    *u8 left = &first_value;
    *u8 right = &second_value;
    *u8 first, *u8 second = (left, right = &next_left, &next_right);
    *first + 2 * *second + 4 * *left + *right
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("retain the real referent in each previous reference lane").to_text();
            assert!(llvm.contains("assignment_previous"));
            assert!(llvm.contains("insertvalue { ptr, ptr }"));
        }
    }
}

#[test]
fn old_move_only_storage_is_not_read_after_the_rhs_consumes_it() {
    let text = "%%start
struct Cell { u8 value; }
u8() inspect = fn {
    Cell left = { .value = 3; };
    Cell right = { .value = 8; };
    Cell old_left, Cell old_right = (left, right = right, left);
    old_left.value + old_right.value + left.value + right.value
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
    let prepared = prepare_scalar_project(vec![(declarations, Vec::new())], vec![source],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 });
    let diagnostics = match prepared {
        Ok(prepared) => analyze_scalar_build(&prepared).diagnostics().to_vec(),
        Err(error) => error.diagnostics.clone(),
    };
    assert!(diagnostics.iter().any(|entry| entry.message == "read or move of unavailable place"),
        "a move-only previous value cannot be recovered after the RHS takes it: {diagnostics:?}");
}

#[test]
fn previous_record_results_cross_a_function_frame_as_value_bytes() {
    let text = "%%start
struct Cell { u8 value; }
(Cell, Cell)() previous_pair = fn {
    Cell left = { .value = 3; };
    Cell right = { .value = 8; };
    Cell next_left = { .value = 4; };
    Cell next_right = { .value = 7; };
    (left, right = next_left, next_right)
};
u8() inspect = fn {
    Cell first, Cell second = previous_pair();
    first.value + 2 * second.value
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("previous records are not stack addresses in authored multiple return values").to_text();
            assert!(llvm.contains("ret { [1 x i8], [1 x i8] }"));
            assert!(llvm.contains("aggregate_output_storage"));
        }
    }
}

#[test]
fn two_call_lanes_then_a_single_lane_replace_three_destinations_once() {
    let text = "%%start
u8 order = 0;
(u8,u8)() produce_pair = fn { order = 1; 4, 7 };
u8() produce_last = fn {
    if (order != 1) { core.system_panic(); };
    order = 2;
    9
};
u8() inspect = fn {
    u8 left = 3;
    u8 middle = 8;
    u8 right = 5;
    u8 first, u8 second, u8 third = (left, middle, right = produce_pair(), produce_last());
    first + second + third + left + middle + right + order
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("stage the two call results before evaluating the final producer").to_text();
            assert!(llvm.contains("ret { i8, i8 }"));
            assert!(llvm.contains("insertvalue { i8, i8, i8 }"));
        }
    }
}

#[test]
fn previous_checked_fields_use_their_proved_borrowed_origins() {
    let text = "%%start
struct Lanes { *u8 left; *u8 right; }
u8() inspect = fn {
    u8 first_value = 3;
    u8 second_value = 8;
    u8 next_left = 4;
    u8 next_right = 7;
    Lanes slots = { .left = &first_value; .right = &second_value; };
    *u8 first, *u8 second = (slots.left, slots.right = &next_left, &next_right);
    *u8 now_left = slots.left;
    *u8 now_right = slots.right;
    *first + 2 * *second + 4 * *now_left + *now_right
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("read borrowed checked references from the saved field locations").to_text();
            assert!(llvm.contains("assignment_previous"));
            assert!(llvm.contains("insertvalue { ptr, ptr }"));
        }
    }
}

#[test]
fn previous_assignment_does_not_move_one_element_out_of_an_array() {
    let text = "%%start
struct Cell { u8 value; }
u8() inspect = fn {
    Cell[2] cells = [{ .value = 3; }, { .value = 8; }];
    Cell old = (cells[0] = { .value = 4; });
    old.value
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
    let prepared = prepare_scalar_project(vec![(declarations, Vec::new())], vec![source],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 });
    let diagnostics = match prepared {
        Ok(prepared) => analyze_scalar_build(&prepared).diagnostics().to_vec(),
        Err(error) => error.diagnostics.clone(),
    };
    assert!(diagnostics.iter().any(|entry| entry.message == "array elements cannot be moved individually"),
        "{diagnostics:?}");
}

#[test]
fn captured_previous_checked_results_keep_their_real_heap_owners() {
    let text = "%%start
struct Cell { u8 value; }
*Cell(u8) make = fn(input) {
    Cell item = { .value = input; };
    &item
};
u8() inspect = fn {
    *Cell left = make(3);
    *Cell right = make(8);
    *Cell first, *Cell second = (left, right = make(4), make(7));
    u8 first_seen = (*first).value;
    u8 second_seen = (*second).value;
    u8 left_seen = (*left).value;
    u8 right_seen = (*right).value;
    first_seen + 2 * second_seen + 4 * left_seen + right_seen
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("retain physical ownership of both old automatic results").to_text();
            assert!(llvm.contains("assignment_previous"));
            assert!(llvm.contains("return_result_release"));
        }
    }
}

#[test]
fn a_saved_previous_checked_pointer_keeps_only_its_actual_loan() {
    let text = "%%start
struct Cell { u8 value; }
u8() inspect = fn {
    Cell original = { .value = 3; };
    Cell replacement = { .value = 8; };
    *Cell selected = &original;
    *Cell previous = (selected = &replacement);
    Cell moved = original;
    u8 before = (*previous).value;
    u8 after = (*selected).value;
    before + after + moved.value
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let parsed = parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
    let prepared = prepare_scalar_project(vec![(declarations, Vec::new())], vec![source],
        ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 });
    let diagnostics = match prepared {
        Ok(prepared) => analyze_scalar_build(&prepared).diagnostics().to_vec(),
        Err(error) => error.diagnostics.clone(),
    };
    assert!(diagnostics.iter().any(|entry| entry.message == "read or move of unavailable place"
        && entry.labels.iter().any(|label| label.message == "origin of conflicting place or loan")),
        "the saved output still borrows the original: {diagnostics:?}");
}

#[test]
fn a_generic_callable_preserves_both_previous_values_after_specialization() {
    let text = "%%start
generic T;
(T,T)(T,T,T,T) replace_pair = fn(left, right, next_left, next_right) {
    (left, right = next_left, next_right)
};
u8() inspect = fn {
    u8 first, u8 second = replace_pair<u8>(3, 8, 4, 7);
    first + 2 * second
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .expect("generic return transports both old values").to_text();
        assert!(llvm.contains("ret { i8, i8 }"));
    }
}

#[test]
fn generic_indirect_call_uses_each_checked_concrete_signature() {
    let text = "%%start
generic T;
T((T(T)), T) apply = fn(operation, value) { operation(value) };
u32 wide = apply<u32>(fn(value) { value + 1 }, 40);
u8 narrow = apply<u8>(fn(value) { value + 2 }, 15);
if (wide != 41 || narrow != 17) { core.system_panic(); };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("substitute the exact checked indirect signature").to_text();
            assert!(llvm.contains("call i32 %callable_code"), "{llvm}");
            assert!(llvm.contains("call i8 %callable_code"), "{llvm}");
        }
    }
}

#[test]
fn lexical_entries_use_the_checked_types_of_each_enclosing_instantiation() {
    let text = "%%start
generic T;
T(T)(T) factory = fn(amount) {
    T(T) select = fn(ignored) {
        ignored;
        amount
    };
    select
};
u32(u32) wide = factory<u32>(1027);
u8(u8) narrow = factory<u8>(29);
if (wide(2) != 1027 || narrow(2) != 29) { core.system_panic(); };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("reserve concrete lexical entries and captured cells").to_text();
            for width in ["i8", "i32"] {
                assert!(llvm.lines().any(|line| line.contains(&format!("define private {width}")) &&
                    line.contains("wosy_lexical_entry") && line.contains(&format!("({width}"))), "{llvm}");
            }
        }
    }
}

#[test]
fn generic_call_reservation_closes_checked_instances_across_lexical_bodies() {
    let text = "%%start
generic T;
T(T) identity = fn(value) { value };
generic T;
T(T, u32) repeat = fn(value, steps) {
    if (steps == 0) { identity<T>(value) } else { repeat<T>(value, steps - 1) }
};
generic T;
T(T)(T) factory = fn(saved) {
    T(T) select = fn(ignored) {
        ignored;
        repeat<T>(saved, 2)
    };
    select
};
u32(u32) wide = factory<u32>(1027);
u8(u8) narrow = factory<u8>(29);
if (wide(2) != 1027 || narrow(2) != 29) { core.system_panic(); };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for result in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = result.expect("emit finite checked generic call closure").to_text();
            for width in ["i8", "i32"] {
                assert_eq!(llvm.lines().filter(|line| line.starts_with("define ") &&
                    line.contains(&format!("{width} @wosy_generic"))).count(), 2, "{llvm}");
            }
        }
    }
}

#[test]
fn old_aggregate_field_and_scalar_sibling_are_saved_in_order() {
    let text = "%%start
struct Cell { u8 value; }
struct Holder { Cell cell; u8 counter; }
u8() inspect = fn {
    Holder slot = { .cell = { .value = 3; }; .counter = 8; };
    Cell next = { .value = 4; };
    Cell old_cell, u8 old_counter = (slot.cell, slot.counter = next, 7);
    old_cell.value + old_counter + slot.cell.value + slot.counter
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("capture the full old field through its retained location").to_text();
            assert!(llvm.contains("insertvalue { [1 x i8], i8 }"));
        }
    }
}

#[test]
fn a_discarded_previous_lane_does_not_read_a_destination_moved_on_the_rhs() {
    let text = "%%start
struct Cell { u8 value; }
u8() inspect = fn {
    Cell left = { .value = 3; };
    Cell right = { .value = 8; };
    Cell next = { .value = 9; };
    Cell old_left = (left, right = right, next);
    old_left.value + 2 * left.value + 4 * right.value
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("do not read a moved destination just to discard it").to_text();
            assert!(llvm.contains("assignment_previous"));
            assert!(!llvm.contains("insertvalue { [1 x i8], [1 x i8] }"));
        }
    }
}

#[test]
fn a_bound_match_result_retains_the_active_payload_reference() {
    let text = "%%start
enum Data { one(u8); two(u8, u8); }
u8(Data) read = fn(sample) {
    *u8 selected = match (&sample) {
        one(value) { value }
        two(first, second) { if (*first == 0) { first } else { second } }
    };
    *selected
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("use the actual payload address selected by the match").to_text();
            assert!(llvm.contains("phi ptr"), "{llvm}");
        }
    }
}

#[test]
fn bound_match_selects_the_complete_ordered_output_sequence_once() {
    let text = "%%start
enum Data { one(u8); two(u8, u8); }
u8(Data) read = fn(sample) {
    u8 first, f64 second = match (sample) {
        one(value) { value, 1.25 }
        two(left, right) { left + right, 2.5 }
    };
    if (second > 2.0) { first + 1 } else { first }
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("project ordered match result lanes into the two bindings").to_text();
            assert!(llvm.contains("phi { i8, double }"), "{llvm}");
            assert_eq!(llvm.matches("switch i32").count(), 1, "{llvm}");
        }
    }
}

#[test]
fn module_startup_projects_ordered_match_outputs_once() {
    let text = "%%start
enum Data { one(u8); two(u8, u8); }
Data source = Data::two(3, 5);
u8 count, f64 rating = match (source) {
    one(value) { value, 1.25 }
    two(left, right) { left + right, 2.5 }
};
u8() inspect = fn { if (rating > 2.0) { count + 1 } else { count } };
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("run the match only once when initializing both module receivers").to_text();
            assert!(llvm.contains("phi { i8, double }"), "{llvm}");
            assert_eq!(llvm.matches("switch i32").count(), 1, "{llvm}");
        }
    }
}

#[test]
fn qualified_enum_constructor_and_match_share_the_defining_modules_layout() {
    let source = |path: &str| SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into());
    let root = source("src/main.w");
    let library = source("src/library.w");
    let declarations = |source: &SourceIdentity, text: &str| {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        declarations
    };
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let main = declarations(&root, "%%start
library = namespace package \"src/library.w\";
u64() inspect = fn {
    library.Result outcome = library.Result::payload(3, 17);
    match (&outcome) {
        missing { 0 }
        payload(kind, amount) { *amount + core.int_extend<u64>(*kind) }
    }
};
%%end");
        let namespaces = main.namespaces().map(|namespace| ScalarNamespaceBinding {
            binding: namespace.binding.clone(),
            target: library.clone(),
            span: namespace.span,
        }).collect();
        let dependency = declarations(&library, "%%start
enum Result { missing; payload(u8, u64); }
%%end");
        let prepared = prepare_scalar_project(vec![(main, namespaces), (dependency, Vec::new())],
            vec![root.clone(), library.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let text = emit_scalar_build_project_llvm(&build)
            .expect("resolve the constructor and all arms using the imported nominal definition").to_text();
        assert!(text.contains("switch i32"), "{text}");
        assert!(text.contains("phi i64"), "{text}");
        assert!(text.contains("store i64 17"), "{text}");
    }
}

#[test]
fn selected_match_array_result_owns_its_backing_until_receiver_scope_exit() {
    let text = "%%start
enum Data { bytes(u8[]); other(u8[]); }
u8(Data) inspect = fn(sample) {
    u8[] selected = match (sample) {
        bytes(value) { value }
        other(value) { value }
    };
    selected[0]
};
%%end";
    let source = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(vec![(declarations, Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for emitted in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let llvm = emitted.expect("the selected array must keep the actual backing owner").to_text();
            assert!(llvm.contains("phi { ptr, i64, ptr, ptr, ptr }"), "{llvm}");
            assert!(llvm.lines().any(|line| line.contains("runtime_array_owner") && line.contains("load") && line.contains("ptr %selected")), "{llvm}");
        }
    }
}

#[test]
fn ordinary_raw_pointer_record_result_outlives_producer_storage() {
    let text = "%%start
struct TextView { *?u8 bytes; u64 length; }
TextView(bool) make = fn(short) {
    if (short) {
        TextView item = { .bytes = null; .length = 5; };
        item
    } else {
        TextView item = { .bytes = null; .length = 12; };
        item
    }
};
u64(TextView) count = fn(text) { text.length };
u64(bool) inspect = fn(short) { count(make(short)) };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&checked),
            emit_scalar_build_project_llvm(&checked),
        ] {
            let llvm = emitted.expect("return descriptor by value").to_text();
            assert!(llvm.contains("inline_return_value"), "{llvm}");
            assert!(llvm.contains("inline_result_storage"), "{llvm}");
            assert!(!llvm.contains("ret ptr %if"), "{llvm}");
        }
    }
}

#[test]
fn plain_move_record_result_outlives_producer_storage() {
    let text = "%%start
struct TextView { u8 first; u64 length; }
TextView(bool) make = fn(short) {
    if (short) {
        TextView item = { .first = 102; .length = 5; };
        item
    } else {
        TextView item = { .first = 102; .length = 12; };
        item
    }
};
u64(TextView) count = fn(text) { text.length };
u64(bool) inspect = fn(short) { count(make(short)) };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&checked),
            emit_scalar_build_project_llvm(&checked),
        ] {
            let llvm = emitted.expect("move the record out by value").to_text();
            assert!(llvm.contains("inline_return_value"), "{llvm}");
            assert!(llvm.contains("inline_result_storage"), "{llvm}");
            assert!(!llvm.contains("ret ptr %if"), "{llvm}");
        }
    }
}

#[test]
fn inferred_function_assignment_receivers_resolve_exact_nested_fields() {
    let text = "%%start
struct Cell { u8 value; }
u8(u8) change = fn(value) {
    Cell initial = { .value = value; };
    result, received = initial, value;
    result.value = received + 1;
    if (true) {
        Cell sample = { .value = result.value; };
        nested, repeated = sample, result.value;
        nested.value = repeated + 1;
        result.value = nested.value;
    };
    result.value
};
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&checked),
            emit_scalar_build_project_llvm(&checked),
        ] {
            assert!(emitted.is_ok(), "{:?}", emitted.err());
        }
    }
}

#[test]
fn inferred_initializer_receivers_are_persistent_module_storage_for_callables() {
    let text = "%%start
struct Cell { u8 value; }
Cell seed = { .value = 41; };
current = seed;
unit() produce = fn { };
empty = produce();
unit() consume_unit = fn { empty; };
consume_unit();
u8() inspect = fn { current.value };
unit() increment = fn { current.value = current.value + 1; };
if (inspect() != 41) { core.system_panic(); };
increment();
if (inspect() != 42 || current.value != 42) { core.system_panic(); };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        let module = &prepared.project().modules[0];
        for (name, rendered) in [
            ("current".to_owned(), emit_scalar_build_single_module_llvm(&checked)),
            (project_global_name(&module.source, "current"), emit_scalar_build_project_llvm(&checked)),
        ] {
            let llvm = rendered.expect("persistent initializer binding").to_text();
            assert_eq!(llvm.matches(&format!("@{name} = internal global")).count(), 1, "{llvm}");
            assert!(llvm.matches(&format!("@{name}")).count() >= 4, "{llvm}");
        }
    }
}

#[test]
fn fixed_array_return_inherits_branch_literal_type_and_transfers_owned_storage() {
    let text = "%%start
u64[2](i32) make = fn(mode) {
    if (mode == 1) { [5, 102] } else { [12, 116] }
};
u64(u64[2]) inspect = fn(values) { values[0] + values[1] };
u64(i32) run = fn(mode) { inspect(make(mode)) };
%%end";
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, layout);
        let checked = analyze_scalar_build(&prepared);
        assert!(checked.diagnostics().is_empty(), "{:?}", checked.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&checked),
            emit_scalar_build_project_llvm(&checked),
        ] {
            let partition = emitted.expect("inline array returns");
            let llvm = partition.to_text();
            assert!(llvm.contains("ret [2 x i64]"), "{llvm}");
            assert!(llvm.contains("inline_result_storage"), "{llvm}");
            assert!(partition.functions.iter().any(|function| function.result == LlvmValueType::InlineBytes(16)));
        }
    }
}

#[test]
fn imported_storage_projections_preserve_the_declared_global_on_both_targets() {
    let main = SourceIdentity::new("project".into(), "package".into(), "src/main.w".into(), "r1".into());
    let child = SourceIdentity::new("project".into(), "package".into(), "src/store.w".into(), "r1".into());
    let source = parse_source(child.clone(), r#"%%start
struct Record { u8 value; u8[2] bytes; }
Record record = { .value = 1; .bytes = [2,3]; };
u8[2] values = [4,5];
%%end"#.into(), &[]);
    assert!(source.diagnostics.is_empty(), "{:?}", source.diagnostics);
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let root = parse_source(main.clone(), r#"%%start
data = namespace package "src/store.w";
unit() update = fn {
    data.record.value, data.record.bytes[0] = 9, 8;
    data.values[1] = 7;
    u64 lane = 0;
    data.values[lane] = data.record.bytes[lane];
    if (data.values[lane] != 8) { core.system_panic(); };
};
update();
%%end"#.into(), &[]);
        assert!(root.diagnostics.is_empty(), "{:?}", root.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(root.result.canonical_cst());
        let span = declarations.namespaces().next().unwrap().span;
        let project = prepare_scalar_project(vec![
            (declarations, vec![ScalarNamespaceBinding {
                binding: "data".into(),
                target: child.clone(),
                span,
            }]),
            (derive_scalar_declarations_from_cst(source.result.canonical_cst()), vec![]),
        ], vec![child.clone(), main.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let build = analyze_scalar_build(&project);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("qualified storage LLVM").to_text();
        assert!(ir.contains(&project_global_name(&child, "record")), "{ir}");
        assert!(ir.contains(&project_global_name(&child, "values")), "{ir}");
    }
}

#[test]
fn ordinary_callable_value_uses_an_exact_typed_entry_in_both_emitters() {
    let text = r#"%%start
u8(u8) first = fn(value) { value + 10 };
u8(u8) second = fn(value) { value + 20 };
u8(bool, u8) choose = fn(flag, input) {
    u8(u8) selected = if (flag) { first } else { second };
    selected(input)
};
u8(u8) alias = first;
u8 observed = alias(23);
if (observed != 33 || choose(false, 3) != 23) { core.system_panic(); };
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("ordinary callable value emits").to_text();
            assert!(ir.contains("define private i8 @wosy_callable_entry"), "{ir}");
            assert!(ir.contains("call i8 %callable_code"), "{ir}");
            assert!(ir.lines().any(|line| line.contains("call i8 %callable_code")
                && line.contains("ptr %callable_context")), "{ir}");
        }
    }
}

#[test]
fn callable_field_uses_the_resolved_record_slot_in_both_emitters() {
    let text = r#"%%start
struct Work { u8() step; u8 id; }
u8() first = fn { 11 };
Work ready = { .step = first; .id = 1; };
u8 start = ready.step();
u8((u8())) apply = fn(step) { step() };
if (start != 11 || apply(first) != 11) { core.system_panic(); };
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("resolved callable field emits").to_text();
            assert!(ir.contains("call i8 %callable_code"), "{ir}");
        }
    }
}

#[test]
fn higher_order_descriptors_match_the_entry_in_both_emitters() {
    let text = r#"%%start
u8() one = fn { 11 };
u8() two = fn { 22 };
u8((u8())) evaluate = fn(operation) { operation() };
(u8())(bool) choose = fn(flag) { if (flag) { one } else { two } };
u8((u8())) evaluate_alias = evaluate;
(u8())(bool) choose_alias = choose;
u8() selected = choose_alias(false);
if (evaluate_alias(one) != 11 || evaluate_alias(selected) != 22) {
    core.system_panic();
};
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("higher-order callable entries emit").to_text();
            let indirect = |line: &str| line.contains("%callable_code") && line.contains("call ");
            assert!(ir.lines().any(|line| indirect(line)
                && line.split_once("%callable_code").is_some_and(|(_, operands)|
                    operands.contains("{ ptr, ptr }"))), "{ir}");
            assert!(ir.lines().any(|line| indirect(line)
                && line.contains("call { ptr, ptr } %callable_code")), "{ir}");
        }
    }
}

#[test]
fn indirect_runtime_array_transfers_and_widening_emit_in_both_emitters() {
    let text = r#"%%start
u8[](u8[]) identity = fn(items) { items };
u8(u8[]) second = fn(items) { items[1] };
u8[](u8[]) move_values = identity;
u8(u8[]) read_values = second;
u8[] input = [11, 12];
u8[] output = move_values(input);
u8[2] fixed = [21, 22];
if (output[0] != 11 || read_values(fixed) != 22) {
    core.system_panic();
};
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("indirect runtime-array transfers emit").to_text();
            // Array lengths are u64 in the package ABI, even on WASM32.
            let descriptor = "{ ptr, i64, ptr, ptr, ptr }";
            assert!(ir.contains(&format!("call {descriptor} %callable_code")), "{ir}");
            assert!(ir.lines().any(|line| line.contains("call i8 %callable_code")
                && line.contains(descriptor)), "{ir}");
        }
    }
}

#[test]
fn indirect_runtime_array_widens_fixed_field_in_both_emitters() {
    let text = r#"%%start
struct Packet { u8[2] bytes; }
u8(u8[]) second = fn(items) { items[1] };
u8(u8[]) read_values = second;
Packet packet = { .bytes=[11,12]; };
if (read_values(packet.bytes) != 12 || packet.bytes[0] != 11) {
    core.system_panic();
};
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("fixed member must widen before the call").to_text();
            assert!(ir.lines().any(|line| line.contains("call i8 %callable_code")
                && line.contains("{ ptr, i64, ptr, ptr, ptr }")), "{ir}");
        }
    }
}

#[test]
fn passive_record_and_tag_values_use_the_typed_indirect_convention() {
    let text = r#"%%start
struct Pair { u8 first; u8 second; }
enum Mode { idle; active; }
Pair(u8) fill = fn(x) { { .first=3; .second=x; } };
u8(Pair) read = fn(input) { input.second };
Mode(Mode) echo = fn(input) { input };
Pair(u8) fill_value = fill;
u8(Pair) read_value = read;
Mode(Mode) echo_value = echo;
Pair result = fill_value(8);
if (read_value(result) != 8 || echo_value(Mode.active) != Mode.active) {
    core.system_panic();
};
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("passive nominal values use the ordinary typed entry").to_text();
            assert!(ir.contains("call [2 x i8] %callable_code"), "{ir}");
            assert!(ir.contains("call i8 %callable_code"), "{ir}");
            assert!(ir.contains("call i32 %callable_code"), "{ir}");
        }
    }
}

#[test]
fn fixed_array_call_results_widen_for_indirect_runtime_formals() {
    let text = r#"%%start
u8[2]() make = fn { [11,12] };
u8[2]() make_value = make;
u8(u8[]) read = fn(items) { items[1] };
u8(u8[]) select = read;
if (select(make()) != 12 || select(make_value()) != 12) {
    core.system_panic();
};
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("fixed call values widen before indirect dispatch").to_text();
            assert_eq!(ir.lines().filter(|line| line.contains("call i8 %callable_code")
                && line.contains("{ ptr, i64, ptr, ptr, ptr }")).count(), 2, "{ir}");
        }
    }
}


#[test]
fn generated_enum_values_resolve_static_variants_inside_callable_branches() {
    let text = r#"%%start
enum Data { empty; pair(u64,u64); }
u64() size = fn { 2 };
Data[] values = [fn(position) {
    if (position == 0) { Data::pair(position + 2, position + 3) } else { Data::empty }
}; size()];
u64 first = match (&values[0]) { empty { 0 } pair(left,right) { *left + *right } };
u64 second = match (&values[1]) { empty { 0 } pair(left,right) { *left + *right } };
if (first != 5 || second != 0) { core.system_panic(); };
%%end"#;
    for layout in [ScalarTargetLayout::WASM32, ScalarTargetLayout::NATIVE64] {
        let prepared = prepare_initializer_test(text, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("materialize nullary and payload enum variants").to_text();
            assert!(ir.contains("switch i32"), "{ir}");
            assert!(ir.contains("enum_variant"), "{ir}");
        }
    }
}

#[test]
fn passive_enum_payload_moves_through_typed_indirect_calls() {
    let text = r#"%%start
enum Data { none; item(u8,u8); }
Data(bool) produce = fn(flag) {
    if (flag) { Data::item(3,8) } else { Data.none }
};
u8(Data) read = fn(input) {
    match (input) {
        none { 0 }
        item(left,right) { left + right }
    }
};
Data(bool) producer = produce;
u8(Data) consumer = read;
Data payload = producer(true);
Data empty = producer(false);
if (consumer(payload) != 11 || consumer(empty) != 0) { core.system_panic(); };
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("passive enum payload with inline lifetime").to_text();
            assert!(ir.lines().any(|line| line.contains("call [")
                && line.contains(" x i8] %callable_code")), "{ir}");
            assert!(ir.contains("call i8 %callable_code"), "{ir}");
            assert!(ir.contains("switch i32"), "{ir}");
        }
    }
}

#[test]
fn imported_fixed_array_widens_before_typed_indirect_dispatch() {
    let source = |path: &str| SourceIdentity::new("project".into(), "package".into(), path.into(), "r1".into());
    let root = source("src/main.w");
    let child = source("src/child.w");
    let declarations = |source: &SourceIdentity, text: &str| {
        let parsed = parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    };
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let main = declarations(&root, r#"%%start
inputs = namespace package "src/child.w";
u8(u8[]) read = fn(items) { items[1] };
u8(u8[]) apply = read;
if (apply(inputs.source) != 22 || inputs.source[0] != 21) { core.system_panic(); };
%%end"#);
        let namespaces = main.namespaces().map(|namespace| ScalarNamespaceBinding {
            binding: namespace.binding.clone(), target: child.clone(), span: namespace.span,
        }).collect();
        let child_source = declarations(&child, "%%start\nu8[2] source = [21,22];\n%%end");
        let prepared = prepare_scalar_project(vec![(main, namespaces), (child_source, Vec::new())],
            vec![root.clone(), child.clone()], ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .expect("imported fixed values widen after exact source resolution").to_text();
        assert!(llvm.lines().any(|line| line.contains("call i8 %callable_code")
            && line.contains("{ ptr, i64, ptr, ptr, ptr }")), "{llvm}");
    }
}

#[test]
fn chained_callable_type_preserves_inner_and_outer_parameters() {
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let text = r#"%%start
u8(u8) increment = fn(number) { number + 1 };
u8(u8) identity = fn(number) { number };
u8(u8)(bool) choose = fn(enable) {
    if (enable) { increment } else { identity }
};
(u8(u8))(bool) same = choose;
u8(u8) first = same(true);
u8(u8) second = choose(false);
if (first(7) != 8 || second(7) != 7) { core.system_panic(); };
%%end"#;
        let prepared = prepare_initializer_test(text, target_layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for result in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let ir = result.expect("lower both callable signatures to the same nested ABI").to_text();
            assert!(ir.lines().any(|line| line.contains("call i8 %callable_code")), "{ir}");
        }
    }
}

#[test]
fn named_checked_callables_publish_exact_owner_slots_through_the_value_entry() {
    let source = r#"%%start
struct copy Sample {
    i32 mark;
}
*Sample(bool, *Sample) select = fn(make_new, supplied) {
    if (make_new) {
        Sample fresh = { .mark = 61; };
        &fresh
    } else {
        supplied
    }
};
i32(bool, i32) execute = fn(use_fresh, previous) {
    Sample existing = { .mark = previous; };
    *Sample(bool, *Sample) descriptor = select;
    *Sample selected = descriptor(use_fresh, &existing);
    i32 observed = (*selected).mark;
    if (existing.mark != previous) { core.system_panic(); };
    observed
};
if (execute(false, 22) != 22 || execute(true, 24) != 61) { core.system_panic(); };
%%end"#;
    for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(source, layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{layout:?}: {:?}", build.diagnostics());
        for artifact in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let ir = artifact.expect("carry the same checked ownership contract through a callable descriptor").to_text();
            let call = ir.lines().find(|line| line.contains("call ptr %callable_code")).expect("indirect checked call");
            assert!(call.contains("%checked_return_owner_0"), "{ir}");
            assert!(call.contains("%callable_context"), "{ir}");
            assert!(checked_owner_bit(&ir, 0).is_some(), "{ir}");
        }
    }
}

#[test]
fn lexical_emission_reserves_named_and_anonymous_authored_body_occurrences() {
    let text = r#"%%start
u8((u8(u8)), u8) apply = fn(operation, input) { operation(input) };
u8() outer = fn {
    u8(u8) inner = fn(input) { input + 1 };
    u8 first = apply(inner, 3);
    apply(fn(second) { second + 2 }, first)
};
if (outer() != 6) { core.system_panic(); };
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("lexical declarations and literals must emit their own bodies").to_text();
            assert_eq!(ir.lines().filter(|line| line.contains("define private i8 @wosy_lexical_entry")
                && line.contains("i8 %0, ptr %1")).count(), 2, "{ir}");
            assert!(ir.contains("call i8 %callable_code"), "{ir}");
        }
    }
}

#[test]
fn confined_lexical_copies_reference_the_same_mutable_live_cell() {
    let text = r#"%%start
i32() outer = fn {
    i32 counter = 3;
    i32() read_counter = fn { counter };
    i32() alias = read_counter;
    counter = counter + 2;
    alias() + read_counter()
};
if (outer() != 10) { core.system_panic(); };
%%end"#;
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for emitted in [
            emit_scalar_build_single_module_llvm(&build),
            emit_scalar_build_project_llvm(&build),
        ] {
            let ir = emitted.expect("proven confined captures emit").to_text();
            assert!(ir.contains("alloca { ptr, ptr }"), "{ir}");
            assert!(ir.contains("store ptr %counter, ptr %captured_cell_slot"), "{ir}");
            assert!(ir.contains("load i32, ptr %captured_cell_address"), "{ir}");
        }
    }
}

#[test]
fn indirect_call_reads_current_descriptor_before_writing_slot_in_argument() {
    let text = r#"%%start
u8(u8) first = fn(input) { input + 1 };
u8(u8) second = fn(input) { input + 2 };
u8() exercise = fn {
    u8(u8) slot = first;
    u8 captured = slot(if (true) { slot = second; 10 } else { 10 });
    u8 next = slot(20);
    if (next != 22) { core.system_panic(); };
    captured
};
if (exercise() != 11) { core.system_panic(); };
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target_layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for result in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let ir = result.expect("lower indirect calls that replace the callable slot in an operand").to_text();
            let mut loads = Vec::new();
            let mut writes = Vec::new();
            let mut invocations = Vec::new();
            for (index, line) in ir.lines().enumerate() {
                if line.contains("load { ptr, ptr }, ptr %slot") { loads.push(index); }
                if line.contains("store { ptr, ptr }") && line.contains("ptr %slot") { writes.push(index); }
                if line.contains("call i8 %callable_code") { invocations.push(index); }
            }
            assert_eq!(loads.len(), 2, "{ir}");
            assert_eq!(writes.len(), 2, "{ir}");
            assert_eq!(invocations.len(), 2, "{ir}");
            assert!(writes[0] < loads[0] && loads[0] < writes[1] && writes[1] < invocations[0]
                && invocations[0] < loads[1] && loads[1] < invocations[1], "{ir}");
        }
    }
}

#[test]
fn zero_argument_callable_suffix_preserves_nested_ordered_outputs() {
    let text = r#"%%start
(u8,u8)(bool) split = fn(use_first) {
    if (use_first) { 3, 5 } else { 8, 13 }
};

(u8,u8)(bool)() choose = fn { split };
((u8,u8)(bool))() same = choose;
(u8,u8)(bool) call_split = same();

u8 first, u8 second = call_split(true);
u8 third, u8 fourth = call_split(false);
if (first != 3 || second != 5 || third != 8 || fourth != 13) {
    core.system_panic();
};
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_initializer_test(text, target_layout);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        for result in [emit_scalar_build_single_module_llvm(&build), emit_scalar_build_project_llvm(&build)] {
            let ir = result.expect("lower the returned callable and its separate outputs").to_text();
            let invocations = ir.lines().filter(|line| line.contains("call ") && line.contains("%callable_code")).count();
            assert_eq!(invocations, 3, "{ir}");
        }
    }
}

#[test]
fn repeated_core_runtime_registration_keeps_one_declaration_per_abi_symbol() {
    let context = inkwell::context::Context::create();
    let module = context.create_module("core_runtime_declarations");
    for _ in 0..3 {
        super::declare_core_runtime(&context, &module);
    }
    assert_eq!(
        module.get_functions().map(|function| function.get_name().to_str().unwrap().to_owned()).collect::<Vec<_>>(),
        [super::CORE_ALLOC_SYMBOL, super::CORE_FREE_SYMBOL, super::CORE_SYSTEM_PANIC_SYMBOL]
    );
    module.verify().unwrap();
}

#[test]
fn only_unused_internal_global_region_anchors_are_omitted() {
    let context = Context::create();
    for observed in [false, true] {
        let module = context.create_module("global_region");
        let token = module.add_global(context.i8_type(), None, super::CORE_GLOBAL_REGION_SYMBOL);
        token.set_initializer(&context.i8_type().const_zero());
        token.set_linkage(inkwell::module::Linkage::Internal);
        if observed {
            let export = module.add_global(context.ptr_type(inkwell::AddressSpace::default()), None, "region_user");
            export.set_initializer(&token.as_pointer_value());
        }
        super::omit_unobserved_global_region(&module);
        assert_eq!(module.get_global(super::CORE_GLOBAL_REGION_SYMBOL).is_some(), observed);
        module.verify().unwrap();
    }
}

#[test]
fn cli_artifact_routing_preserves_validated_ir_and_checked_access() {
    let text = "%%start\nu32(u32) echo = fn(value) { value };\nu8 item = 7;\n*u8 checked = &item;\nu8 read = *checked;\n%%end";
    let (checked_access, integer_modes) = super::test_stdlib_policies();
    let policy = || super::ResolvedStdlibPolicies {
        checked_access: Some(checked_access),
        integer_modes: Some(integer_modes),
    };
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let fixture = prepare_initializer_test(text, target);
        let build = analyze_scalar_build(&fixture);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for singleton in [false, true] {
            let normal = if singleton {
                super::emit_scalar_build_single_module_artifact_llvm(&build).unwrap()
            } else {
                super::emit_scalar_build_project_artifact_llvm(&build).unwrap()
            };
            let cli = super::emit_scalar_build_cli_artifact_llvm(&build, singleton, None, policy()).unwrap();
            assert_eq!(cli.to_text(), normal.to_text());
            assert!(cli.to_text().contains(super::CHECKED_NON_NULL));
        }
        if target == ScalarTargetLayout::WASM32 {
            let root = &fixture.project().modules[0].source;
            let exports = BTreeMap::from([("echo_u32".into(), "echo".into())]);
            let normal = super::emit_scalar_build_wasm_root_exports_artifact_llvm(&build, root, &exports).unwrap();
            let cli = super::emit_scalar_build_cli_artifact_llvm(&build, true, Some((root, &exports)), policy()).unwrap();
            assert_eq!(cli.to_text(), normal.to_text());
        }
    }
}

#[test]
fn linked_checked_access_guards_keep_comparison_and_panic_without_parameter_spills() {
    use inkwell::attributes::{Attribute, AttributeLoc};
    use inkwell::values::{CallSiteValue, InstructionOpcode};
    for target in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let context = Context::create();
        let module = context.create_module("checked_guard");
        let unit = context.void_type();
        module.add_function(super::CHECKED_NON_NULL, unit.fn_type(&[context.ptr_type(inkwell::AddressSpace::default()).into()], false), None);
        module.add_function(super::CHECKED_IN_EXTENT, unit.fn_type(&[context.i64_type().into(), context.i64_type().into()], false), None);
        super::link_checked_access_stdlib(&context, &module, target, super::PartitionMetadata::ExternsOnly).unwrap();
        for (symbol, predicate) in [
            (super::CHECKED_NON_NULL, inkwell::IntPredicate::EQ),
            (super::CHECKED_IN_EXTENT, inkwell::IntPredicate::UGE),
        ] {
            let function = module.get_function(symbol).unwrap();
            assert!(function.get_enum_attribute(AttributeLoc::Function, Attribute::get_named_enum_kind_id("alwaysinline")).is_some());
            let mut saw_predicate = false;
            let mut saw_panic = false;
            for instruction in function.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                match instruction.get_opcode() {
                    InstructionOpcode::ICmp => saw_predicate |= instruction.get_icmp_predicate() == Some(predicate),
                    InstructionOpcode::Call => saw_panic |= CallSiteValue::try_from(instruction).unwrap()
                        .get_called_fn_value().is_some_and(|callee| callee.get_name().to_bytes() == super::CORE_SYSTEM_PANIC_SYMBOL.as_bytes()),
                    InstructionOpcode::Alloca | InstructionOpcode::Load | InstructionOpcode::Store => {
                        panic!("guard {symbol} still has parameter stack traffic");
                    }
                    _ => {}
                }
            }
            assert!(saw_predicate && saw_panic, "guard {symbol} lost runtime semantics");
        }
        module.verify().unwrap();
    }
}
