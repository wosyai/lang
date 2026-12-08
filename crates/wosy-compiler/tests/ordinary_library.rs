use inkwell::context::Context;
use inkwell::memory_buffer::MemoryBuffer;
use inkwell::module::Module;
use inkwell::values::{BasicValue, CallSiteValue, InstructionOpcode};
use wosy_compiler::{
    analyze_scalar_build, derive_scalar_declarations_from_cst, emit_scalar_build_project_llvm,
    parse_source, prepare_scalar_project, prepare_scalar_project_with_access, ScalarNamespaceBinding, ScalarPreparationInputs,
    ScalarSourceDeclarations, ScalarTargetLayout,
};
use wosy_syntax::{ByteSpan, SourceIdentity};

const LIBRARY: &str = r#"%%start
struct Reading { u32 meter; }
Reading(u32) capture = fn(value) {
    Reading item = { .meter = value; };
    item
};
u32(Reading) measure = fn(item) { item.meter };
%%end"#;

const USER: &str = r#"%%start
sensor = namespace meterkit "course.w";
sensor.Reading() relay = fn { sensor.capture(112) };
u32() trial = fn { sensor.measure(relay()) };
%%end"#;

const INVALID_USER: &str = r#"%%start
sensor = namespace meterkit "course.w";
bool() relay = fn { true };
u32() trial = fn { sensor.measure(relay()) };
%%end"#;

const CAPTURE: &str =
    "wosy_fn__6d657465726b6974__7372632f636f757273652e77__73616d706c652d7231__63617074757265";
const MEASURE: &str =
    "wosy_fn__6d657465726b6974__7372632f636f757273652e77__73616d706c652d7231__6d656173757265";
const RELAY: &str =
    "wosy_fn__776f726b62656e6368__7372632f73657373696f6e2e77__73616d706c652d7231__72656c6179";
const TRIAL: &str =
    "wosy_fn__776f726b62656e6368__7372632f73657373696f6e2e77__73616d706c652d7231__747269616c";
const STD_PRINT: &str =
    "wosy_fn__737464__7372632f626f6f7473747261702e77__73616d706c652d7231__7072696e74";

fn declarations(source: &SourceIdentity, text: &str) -> ScalarSourceDeclarations {
    let parsed = parse_source(source.clone(), text.into(), &[]);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
}

fn source(package: &str, path: &str) -> SourceIdentity {
    SourceIdentity::new(
        "lab".into(),
        package.into(),
        path.into(),
        "sample-r1".into(),
    )
}

fn namespace(binding: &str, target: &SourceIdentity) -> ScalarNamespaceBinding {
    ScalarNamespaceBinding {
        binding: binding.into(),
        target: target.clone(),
        span: ByteSpan::new(0, 0),
    }
}

#[test]
fn module_initializer_discards_only_owning_checked_scalar_results() {
    let root = source("checked_access_release", "src/main.w");
    let text = include_str!("../../../tests/fixtures/build/checked_access_release/project/src/discard_scalar_result.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&root, text), Vec::new())],
            vec![root.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap();
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        for module in [
            wosy_compiler::emit_scalar_build_single_module_llvm(&build).unwrap(),
            emit_scalar_build_project_llvm(&build).unwrap(),
        ] {
            let context = Context::create();
            let text = module.to_text();
            let ir = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                text.as_bytes(), "discarded checked scalar results",
            )).unwrap();
            ir.verify().unwrap();
            assert_eq!(direct_calls(&ir, "main").iter().filter(|name| *name == "__wosy_core_free").count(), 3);
            assert_eq!(text.lines().filter(|line| line.contains(" = and i1 ") && line.contains("%return_result_owned")).count(), 2);
        }
    }
}

fn call_targets(module: &Module<'_>, caller: &str) -> Vec<Option<String>> {
    module
        .get_function(caller)
        .unwrap()
        .get_basic_blocks()
        .into_iter()
        .flat_map(|block| block.get_instructions())
        .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call)
        .map(|instruction| {
            CallSiteValue::try_from(instruction)
                .unwrap()
                .get_called_fn_value()
                .map(|callee| callee.get_name().to_str().unwrap().to_owned())
        })
        .collect()
}

fn direct_calls(module: &Module<'_>, caller: &str) -> Vec<String> {
    call_targets(module, caller).into_iter()
        .map(|target| target.unwrap_or_else(|| panic!("unexpected indirect call in {caller}")))
        .collect()
}

#[test]
fn ordinary_library_calls_keep_their_typed_routes_without_test_models() {
    let user = source("workbench", "src/session.w");
    let library = source("meterkit", "src/course.w");

    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |user_text| {
            prepare_scalar_project(
                vec![
                    (
                        declarations(&user, user_text),
                        vec![namespace("sensor", &library)],
                    ),
                    (declarations(&library, LIBRARY), Vec::new()),
                ],
                vec![user.clone(), library.clone()],
                ScalarPreparationInputs { target_layout },
            )
        };
        let prepared =
            prepare(USER).unwrap_or_else(|e| panic!("{target_layout:?}: {:?}", e.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let partition = emit_scalar_build_project_llvm(&build).unwrap();
        for expected in [CAPTURE, MEASURE, RELAY, TRIAL] {
            assert_eq!(
                partition
                    .functions
                    .iter()
                    .filter(|fun| fun.name == expected)
                    .count(),
                1
            );
        }

        let context = Context::create();
        let ir = partition.to_text();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "ordinary-library");
        let module = context.create_module_from_ir(buffer).unwrap();
        assert_eq!(direct_calls(&module, RELAY), [CAPTURE]);
        assert_eq!(direct_calls(&module, TRIAL), [RELAY, MEASURE]);

        let Err(invalid) = prepare(INVALID_USER) else {
            panic!("{target_layout:?}: bool unexpectedly used as Reading");
        };
        assert!(
            invalid.diagnostics.iter().any(|diagnostic| {
                diagnostic.code == "B0003"
                    && diagnostic.message == "expression type does not match expected type"
            }),
            "{target_layout:?}: {:?}",
            invalid.diagnostics
        );
    }
}

#[test]
fn ordinary_stdlib_print_still_uses_its_declared_call() {
    assert_stdlib_print(
        "%%start\nstd = namespace std \"bootstrap.w\";\nstd.print(\"ordinary\");\n%%end",
        false,
    );
}

#[test]
fn stdlib_print_releases_formatted_owner_not_its_passive_iovec() {
    assert_stdlib_print(
        "%%start\nstd = namespace std \"bootstrap.w\";\nu64 n = 42;\nstd.print(std.format(n));\n%%end",
        true,
    );
}

fn assert_stdlib_print(text: &str, owning: bool) {
    let app = source("workbench", "src/run.w");
    let std = source("std", "src/bootstrap.w");
    let preview = source("std", "src/wasi/preview1.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(
            vec![
                (declarations(&app, text), vec![namespace("std", &std)]),
                (
                    declarations(&std, include_str!("../../../stdlib/src/bootstrap.w")),
                    vec![namespace("preview1", &preview)],
                ),
                (
                    declarations(
                        &preview,
                        include_str!("../../../stdlib/src/wasi/preview1.w"),
                    ),
                    Vec::new(),
                ),
            ],
            vec![app.clone(), std.clone(), preview.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        )
        .unwrap_or_else(|e| panic!("{target_layout:?}: {:?}", e.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let partition = emit_scalar_build_project_llvm(&build).unwrap();
        assert!(partition
            .functions
            .iter()
            .any(|function| function.name == STD_PRINT));
        let context = Context::create();
        let ir = partition.to_text();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "ordinary-stdlib");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        assert!(direct_calls(&module, "main")
            .iter()
            .any(|target| target == STD_PRINT));
        let print = module.get_function(STD_PRINT).unwrap();
        let frees: Vec<_> = print.get_basic_blocks().into_iter()
            .flat_map(|block| block.get_instructions())
            .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call
                && CallSiteValue::try_from(*instruction).unwrap().get_called_fn_value()
                    .is_some_and(|callee| callee.get_name().to_bytes() == b"__wosy_core_free"))
            .collect();
        if owning {
            let [free] = frees.as_slice() else {
                panic!("{target_layout:?}: expected one formal release");
            };
            assert_eq!(free.get_operand(0).unwrap().value(), print.get_last_param());
        } else {
            assert!(frees.is_empty());
        }
    }
}

fn function_with_suffix(module: &Module<'_>, name: &str) -> String {
    let suffix = format!(
        "__{}",
        name.bytes()
            .map(|byte| format!("{byte:02x}"))
            .collect::<String>()
    );
    let mut matches = module.get_functions().filter_map(|function| {
        let symbol = function.get_name().to_str().unwrap();
        symbol.ends_with(&suffix).then(|| symbol.to_owned())
    });
    let symbol = matches
        .next()
        .unwrap_or_else(|| panic!("missing function {name}"));
    assert!(matches.next().is_none(), "ambiguous function {name}");
    symbol
}

#[test]
fn same_scope_releases_two_independent_aggregate_receipts() {
    let app = source("workbench", "src/two_receipts.w");
    let text = r#"%%start
struct Reading { *?u8 data; u64 length; }
Reading(u64) make_reading = fn(length) {
    u8[length] backing;
    backing[0] = 19;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Reading reading_packet = { .data = data; .length = length; };
    reading_packet
};
u64(u64) drive = fn(length) {
    Reading left = make_reading(length);
    Reading right = make_reading(length);
    *Reading left_view = if (length == 0) { &right } else { &left };
    (*left_view).length + right.length
};
u64 result = drive(2);
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())],
            vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "two-receipts");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();

        let drive = module.get_function(&function_with_suffix(&module, "drive")).unwrap();
        let producer = module.get_function(&function_with_suffix(&module, "make_reading")).unwrap();
        let release = module.get_function("__wosy_core_free").unwrap();
        let mut received = Vec::new();
        let mut released = Vec::new();
        for instruction in drive.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
            if instruction.get_opcode() != InstructionOpcode::Call {
                continue;
            }
            let call = CallSiteValue::try_from(instruction).unwrap();
            match call.get_called_fn_value() {
                Some(callee) if callee == producer => received.push(call.try_as_basic_value().basic().unwrap()),
                Some(callee) if callee == release => released.push(instruction.get_operand(0).unwrap().value().unwrap()),
                _ => {}
            }
        }
        assert_eq!(received.len(), 2);
        assert_ne!(received[0], received[1]);
        received.reverse();
        assert_eq!(released, received, "{target_layout:?}");
    }
}

#[test]
fn nested_binding_and_assignment_rhs_keep_one_canonical_tree() {
    const DEPTH: usize = 48;
    let app = source("workbench", "src/deep_rhs.w");
    for assignment in [false, true] {
        let rhs = (0..DEPTH).fold("41".to_owned(), |rhs, index| {
            let initializer = if assignment {
                format!("u64 level{index} = 0; level{index} = {rhs};")
            } else {
                format!("u64 level{index} = {rhs};")
            };
            format!("if (flag) {{ {initializer} level{index} }} else {{ 41 }}")
        });
        let text = format!(
            "%%start\nu64(bool) probe = fn(flag) {{ {rhs} }};\nu64 answer = probe(true);\n%%end"
        );
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project(
                vec![(declarations(&app, &text), Vec::new())],
                vec![app.clone()],
                ScalarPreparationInputs { target_layout },
            ).unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
            let context = Context::create();
            let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "deep-rhs");
            let module = context.create_module_from_ir(buffer).unwrap();
            module.verify().unwrap();
            let function = module.get_function(&function_with_suffix(&module, "probe")).unwrap();
            let merges = function.get_basic_blocks().into_iter()
                .flat_map(|block| block.get_instructions())
                .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Phi)
                .count();
            assert_eq!(merges, DEPTH, "{target_layout:?}, assignment={assignment}");
        }
    }
}

#[test]
fn deeply_nested_aggregate_input_transfer_uses_each_authored_merge() {
    const DEPTH: usize = 80;
    let app = source("workbench", "src/deep_conditional_transfer.w");
    let fixture = include_str!("fixtures/conditional-aggregate-transfer.w");
    let nested = format!("{}result = accept_packet(packet);{}", "if (take) { ".repeat(DEPTH), " };".repeat(DEPTH));
    let text = fixture.replace("if (take) { result = accept_packet(packet); };", &nested);
    assert_ne!(fixture, text);
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, &text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|error| panic!("{target}: {error}")).to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        context.create_module_from_ir(buffer).unwrap().verify().unwrap();
        assert_eq!(
            ir.lines().filter(|line| line.contains("aggregate_receipt_active") && line.contains(" = phi i1 ")).count(),
            DEPTH, "{target}: one receipt guard per authored merge"
        );
    }
}

#[test]
fn conditional_aggregate_input_transfer_leaves_the_other_arm_owning() {
    let app = source("workbench", "src/conditional_aggregate_transfer.w");
    let text = include_str!("fixtures/conditional-aggregate-transfer.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())],
            vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();

        let drive = module.get_function(&function_with_suffix(&module, "drive")).unwrap();
        let producer = module.get_function(&function_with_suffix(&module, "make_packet")).unwrap();
        let consumer = module.get_function(&function_with_suffix(&module, "accept_packet")).unwrap();
        let release = module.get_function("__wosy_core_free").unwrap();
        let mut produced = None;
        let mut passed = None;
        let mut freed = None;
        let mut receipt_phi = None;
        let mut consumer_block = None;
        for block in drive.get_basic_blocks() {
            for instruction in block.get_instructions() {
                let printed = instruction.to_string();
                assert!(!printed.contains("aggregate_receipt_live"), "{target}: {printed}");
                if instruction.get_opcode() == InstructionOpcode::Phi
                    && printed.contains("aggregate_receipt_active")
                {
                    assert!(block.get_name().to_str().unwrap().starts_with("if.merge"));
                    assert!(receipt_phi.replace((instruction, block)).is_none());
                }
                if instruction.get_opcode() != InstructionOpcode::Call {
                    continue;
                }
                let call = CallSiteValue::try_from(instruction).unwrap();
                match call.get_called_fn_value() {
                    Some(callee) if callee == producer => {
                        assert!(produced.replace(call.try_as_basic_value().basic().unwrap()).is_none());
                    }
                    Some(callee) if callee == consumer => {
                        assert!(block.get_name().to_str().unwrap().starts_with("if.then"));
                        consumer_block = Some(block);
                        let base = instruction.get_operand(call.count_arguments() - 1).unwrap().value().unwrap();
                        assert!(passed.replace(base).is_none());
                    }
                    Some(callee) if callee == release => {
                        assert!(block.get_name().to_str().unwrap().starts_with("aggregate.receipt.release"));
                        let base = instruction.get_operand(0).unwrap().value().unwrap();
                        assert!(freed.replace(base).is_none());
                    }
                    _ => {}
                }
            }
        }
        let (instruction, merge) = receipt_phi.unwrap();
        let phi = inkwell::values::PhiValue::try_from(instruction).unwrap();
        assert_eq!(phi.count_incoming(), 2);
        let (keep, bypass) = phi.get_incoming(0).unwrap();
        let (moved, then_end) = phi.get_incoming(1).unwrap();
        assert_eq!(keep.into_int_value().get_zero_extended_constant(), Some(1));
        assert_eq!(moved.into_int_value().get_zero_extended_constant(), Some(0));
        assert_ne!(bypass, then_end);
        assert_eq!(Some(then_end), consumer_block);
        assert_eq!(bypass.get_terminator().unwrap().get_operand(1).unwrap().block(), Some(merge));
        assert_eq!(then_end.get_terminator().unwrap().get_operand(0).unwrap().block(), Some(merge));
        assert!(produced.is_some());
        assert_eq!(passed, produced, "{target}");
        assert_eq!(freed, produced, "{target}");
        let consumer_releases: Vec<_> = consumer.get_basic_blocks().into_iter()
            .flat_map(|block| block.get_instructions())
            .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call
                && CallSiteValue::try_from(*instruction).unwrap().get_called_fn_value() == Some(release))
            .collect();
        let [callee_release] = consumer_releases.as_slice() else {
            panic!("{target}: expected one terminal consumer release");
        };
        assert_eq!(callee_release.get_operand(0).unwrap().value(), consumer.get_last_param());

        if let Some(out) = std::env::var_os("WOSY_CONDITIONAL_AGGREGATE_IR_DIR") {
            let retain = function_with_suffix(&module, "retain_witness");
            let transfer = function_with_suffix(&module, "transfer_witness");
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            for (name, target) in [("retain", retain), ("transfer", transfer)] {
                witness.push_str(&format!(
                    "\ndefine i64 @wosy_conditional_{name}() {{\nentry:\n  %result = call i64 @{target}()\n  ret i64 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness).unwrap();
        }
    }
}

#[test]
fn conditional_aggregate_value_shares_arm_predicates_and_preserves_receipt_identity() {
    let app = source("workbench", "src/conditional_aggregate_value.w");
    let text = include_str!("fixtures/conditional-aggregate-value.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let emit = |text: &str| {
            let prepared = prepare_scalar_project(
                vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
                ScalarPreparationInputs { target_layout },
            ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
        };
        let ir = emit(text).unwrap();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let drive = module.get_function(&function_with_suffix(&module, "drive")).unwrap();
        let mut guarded = 0;
        let mut branches = 0;
        for block in drive.get_basic_blocks() {
            for instruction in block.get_instructions() {
                let row = instruction.to_string();
                if instruction.get_opcode() == InstructionOpcode::Phi && row.contains("aggregate_receipt_active") {
                    guarded += 1;
                    assert!(block.get_name().to_str().unwrap().starts_with("if.merge"));
                }
                if instruction.get_opcode() == InstructionOpcode::Br && row.contains("aggregate_receipt_active") {
                    branches += 1;
                }
                assert!(!row.contains("aggregate_receipt_live"));
            }
        }
        assert_eq!((guarded, branches), (2, 3), "{target}: {ir}");
        if let Some(out) = std::env::var_os("WOSY_VALUE_RECEIPT_IR_DIR") {
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            for (wrapper, source) in [("retain", "retain_witness"), ("transfer", "transfer_witness")] {
                let symbol = function_with_suffix(&module, source);
                witness.push_str(&format!(
                    "\ndefine i64 @wosy_conditional_{wrapper}() {{\nentry:\n  %result = call i64 @{symbol}()\n  ret i64 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness).unwrap();
        }
        // Exercise both contextual numeric emission and the canonical ordered tail,
        // which use different output paths than a plain scalar expression.
        let contextual = text.replace("    if (take)", "    u64 result = if (take)")
            .replace("    }\n};\nu64() retain_witness", "    };\n    result\n};\nu64() retain_witness");
        let ordered = text.replace("u64(u64, bool) drive", "(u64, bool)(u64, bool) drive")
            .replace("left + right\n", "left + right, true\n")
            .replace("        accept_packet(third)\n", "        accept_packet(third), false\n")
            .replace("fn { drive(2, false) }", "fn { u64 value, bool marker = drive(2, false); value }")
            .replace("fn { drive(2, true) }", "fn { u64 value, bool marker = drive(2, true); value }");
        for variant in [contextual, ordered] {
            let ir = emit(&variant).unwrap_or_else(|error| panic!("{target}: {error}\n{variant}"));
            let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
            context.create_module_from_ir(buffer).unwrap().verify().unwrap();
            assert_eq!(ir.lines().filter(|row| row.contains("aggregate_receipt_active")
                && row.contains(" = phi i1 ")).count(), 2, "{target}: {ir}");
        }
        // Either arm may enclose a nested receipt; upstream owners sharing only
        // the outer condition still have a different predicate from the nested move.
        for (needle, replacement, expected) in [
            ("u64 left = accept_packet(first);",
             "u64 left = if (take) { accept_packet(first) } else { length };", 4),
            ("accept_packet(third)", "if (take) { length } else { accept_packet(third) }", 3),
        ] {
            let variant = text.replace(needle, replacement);
            let ir = emit(&variant).unwrap_or_else(|error| panic!("{target}: {error}\n{variant}"));
            let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
            context.create_module_from_ir(buffer).unwrap().verify().unwrap();
            assert_eq!(ir.lines().filter(|row| row.contains("aggregate_receipt_active")
                && row.contains(" = phi i1 ")).count(), expected, "{target}: {ir}");
        }
    }
}

#[test]
fn sequential_aggregate_transfer_retires_exhaustive_receipts_without_a_guard() {
    let app = source("workbench", "src/sequential_aggregate_transfer.w");
    let text = include_str!("fixtures/sequential-aggregate-transfer.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();

        let drive = module.get_function(&function_with_suffix(&module, "drive")).unwrap();
        let producer = module.get_function(&function_with_suffix(&module, "make_packet")).unwrap();
        let consumer = module.get_function(&function_with_suffix(&module, "accept_packet")).unwrap();
        let release = module.get_function("__wosy_core_free").unwrap();
        let mut produced = Vec::new();
        let mut transferred = Vec::new();
        let mut released = Vec::new();
        let mut receipt_merges = Vec::new();
        let mut guarded_branches = 0;
        for block in drive.get_basic_blocks() {
            for instruction in block.get_instructions() {
                let row = instruction.to_string();
                assert!(!row.contains("aggregate_receipt_live"));
                if instruction.get_opcode() == InstructionOpcode::Phi && row.contains("aggregate_receipt_active") {
                    receipt_merges.push(block);
                }
                if instruction.get_opcode() == InstructionOpcode::Br && row.contains("aggregate_receipt_active") {
                    guarded_branches += 1;
                }
                if instruction.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(instruction).unwrap();
                let pointer = |slot| instruction.get_operand(slot).unwrap().value().unwrap();
                match call.get_called_fn_value() {
                    Some(callee) if callee == producer => produced.push(call.try_as_basic_value().basic().unwrap()),
                    Some(callee) if callee == consumer => transferred.push(pointer(call.count_arguments() - 1)),
                    Some(callee) if callee == release => released.push(pointer(0)),
                    _ => {}
                }
            }
        }
        let [first, preserved, second, exhaustive] = produced.as_slice() else {
            panic!("{target}: {ir}");
        };
        assert_eq!(transferred.len(), 4, "{target}: {ir}");
        for (receipt, uses) in [(first, 1), (preserved, 0), (second, 1), (exhaustive, 2)] {
            assert_eq!(transferred.iter().filter(|other| *other == receipt).count(), uses, "{target}: {ir}");
        }
        assert_eq!(released, [*second, *preserved, *first], "{target}: {ir}");
        assert_eq!(receipt_merges.len(), 2, "{target}: {ir}");
        assert_ne!(receipt_merges[0], receipt_merges[1], "{target}: {ir}");
        assert_eq!(guarded_branches, 2, "{target}: {ir}");
        if let Some(out) = std::env::var_os("WOSY_SEQUENTIAL_RECEIPT_IR_DIR") {
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["case_ff", "case_ft", "case_tf", "case_tt"] {
                let symbol = function_with_suffix(&module, name);
                witness.push_str(&format!(
                    "\ndefine i64 @wosy_{name}() {{\nentry:\n  %result = call i64 @{symbol}()\n  ret i64 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness).unwrap();
        }
    }
}

#[test]
fn nested_aggregate_transfer_shares_and_merges_path_receipts() {
    let app = source("workbench", "src/nested_aggregate_transfer.w");
    let text = include_str!("fixtures/nested-aggregate-transfer.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();

        let drive = module.get_function(&function_with_suffix(&module, "drive")).unwrap();
        let producer = module.get_function(&function_with_suffix(&module, "make_packet")).unwrap();
        let consumer = module.get_function(&function_with_suffix(&module, "accept_packet")).unwrap();
        let release = module.get_function("__wosy_core_free").unwrap();
        let mut produced = Vec::new();
        let mut transferred = Vec::new();
        let mut released = Vec::new();
        let mut receipt_merges = Vec::new();
        let mut guarded_branches = 0;
        for block in drive.get_basic_blocks() {
            for instruction in block.get_instructions() {
                let row = instruction.to_string();
                assert!(!row.contains("aggregate_receipt_live"));
                if instruction.get_opcode() == InstructionOpcode::Phi && row.contains("aggregate_receipt_active") {
                    receipt_merges.push(block);
                }
                if instruction.get_opcode() == InstructionOpcode::Br && row.contains("aggregate_receipt_active") {
                    guarded_branches += 1;
                }
                if instruction.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(instruction).unwrap();
                let pointer = |slot| instruction.get_operand(slot).unwrap().value().unwrap();
                match call.get_called_fn_value() {
                    Some(callee) if callee == producer => produced.push(call.try_as_basic_value().basic().unwrap()),
                    Some(callee) if callee == consumer => transferred.push(pointer(call.count_arguments() - 1)),
                    Some(callee) if callee == release => released.push(pointer(0)),
                    _ => {}
                }
            }
        }
        let [first, preserved, exhaustive, right, shared] = produced.as_slice() else {
            panic!("{target}: {ir}");
        };
        assert_eq!(transferred.len(), 6, "{target}: {ir}");
        for (receipt, uses) in [(first, 1), (preserved, 0), (exhaustive, 2), (right, 1), (shared, 2)] {
            assert_eq!(transferred.iter().filter(|other| *other == receipt).count(), uses, "{target}: {ir}");
        }
        assert_eq!(released, [*shared, *right, *exhaustive, *preserved, *first], "{target}: {ir}");
        assert_eq!(receipt_merges.len(), 7, "{target}: {ir}");
        assert_eq!(guarded_branches, 4, "{target}: {ir}");
        if let Some(out) = std::env::var_os("WOSY_NESTED_RECEIPT_IR_DIR") {
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["case_ff", "case_ft", "case_tf", "case_tt"] {
                let symbol = function_with_suffix(&module, name);
                witness.push_str(&format!(
                    "\ndefine i64 @wosy_{name}() {{\nentry:\n  %result = call i64 @{symbol}()\n  ret i64 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness).unwrap();
        }
    }
}

#[test]
fn lexical_aggregate_transfer_releases_at_the_exact_owner_scope() {
    let app = source("workbench", "src/lexical_aggregate_transfer.w");
    let text = include_str!("fixtures/lexical-aggregate-transfer.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();

        let drive = module.get_function(&function_with_suffix(&module, "drive")).unwrap();
        let blocks = drive.get_basic_blocks();
        let rows: Vec<_> = blocks.iter().flat_map(|block| block.get_instructions()).collect();
        let named_guards = |opcode| rows.iter().filter(|row|
            row.get_opcode() == opcode && row.to_string().contains("aggregate_receipt_active")
        ).count();
        // One plain-block guard, one left-child guard, one independent parent guard.
        // The right child's exhaustive merge requires no guard of its own.
        assert_eq!(named_guards(InstructionOpcode::Phi), 3, "{target}: {ir}");
        assert_eq!(named_guards(InstructionOpcode::Br), 3, "{target}: {ir}");
        assert!(!ir.contains("aggregate_receipt_live"));

        if let Some(out) = std::env::var_os("WOSY_LEXICAL_RECEIPT_IR_DIR") {
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["case_ff", "case_ft", "case_tf", "case_tt"] {
                let symbol = function_with_suffix(&module, name);
                witness.push_str(&format!(
                    "\ndefine i64 @wosy_{name}() {{\nentry:\n  %result = call i64 @{symbol}()\n  ret i64 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness).unwrap();
        }
    }
}

#[test]
fn conditional_formal_transfer_uses_original_hidden_base_in_recursive_frames() {
    let app = source("workbench", "src/conditional_formal_transfer.w");
    let text = include_str!("fixtures/conditional-formal-transfer.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let emit = |text: &str| {
            let prepared = prepare_scalar_project(
                vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
                ScalarPreparationInputs { target_layout },
            ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
        };
        let ir = emit(text).unwrap_or_else(|error| panic!("{target}: {error}"));
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let relay = module.get_function(&function_with_suffix(&module, "relay")).unwrap();
        let consumer = module.get_function(&function_with_suffix(&module, "accept_packet")).unwrap();
        let release = module.get_function("__wosy_core_free").unwrap();
        let rows: Vec<_> = relay.get_basic_blocks().into_iter()
            .flat_map(|block| block.get_instructions()).collect();
        let matching = |opcode, name: &str| rows.iter().filter(|row|
            row.get_opcode() == opcode && row.to_string().contains(name)
        ).count();
        assert_eq!(matching(InstructionOpcode::Phi, "aggregate_receipt_active"), 1, "{target}: {ir}");
        assert_eq!(matching(InstructionOpcode::Br, "aggregate_receipt_active"), 1, "{target}: {ir}");
        let uses = |callee, last_arg: bool| rows.iter().filter_map(|&row| {
            if row.get_opcode() != InstructionOpcode::Call { return None; }
            let call = CallSiteValue::try_from(row).unwrap();
            (call.get_called_fn_value() == Some(callee)).then(|| {
                let slot = if last_arg { call.count_arguments() - 1 } else { 0 };
                row.get_operand(slot).unwrap().value().unwrap()
            })
        }).collect::<Vec<_>>();
        assert_eq!(uses(consumer, true), [relay.get_last_param().unwrap()], "{target}: {ir}");
        assert_eq!(uses(release, false), [relay.get_last_param().unwrap()], "{target}: {ir}");
        assert_eq!(matching(InstructionOpcode::Alloca, "aggregate_receipt_active"), 0, "{target}: {ir}");

        if let Some(out) = std::env::var_os("WOSY_FORMAL_RECEIPT_IR_DIR") {
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["case_zero", "case_two", "case_three"] {
                let symbol = function_with_suffix(&module, name);
                witness.push_str(&format!(
                    "\ndefine i64 @wosy_{name}() {{\nentry:\n  %result = call i64 @{symbol}()\n  ret i64 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness).unwrap();
        }

        let exhaustive = text.replace(
            "if (take) { accept_packet(packet) } else { packet.length }",
            "if (take) { accept_packet(packet) } else { accept_packet(packet) }",
        );
        assert_ne!(exhaustive, text);
        let two_sinks = exhaustive.replace("u64(Packet, bool) relay",
            "u64(u64, Packet) alternative = fn(delta, packet) { packet.length + delta };\nu64(Packet, bool) relay")
            .replace("else { accept_packet(packet) }", "else { alternative(9, packet) }");
        let through_forwarder = exhaustive.replace("u64(Packet, bool) relay",
            "u64(Packet) forward = fn(packet) { accept_packet(packet) };\nu64(Packet, bool) relay")
            .replace("else { accept_packet(packet) }", "else { forward(packet) }");
        for (route, candidate) in [("exhaustive", &exhaustive), ("two-sinks", &two_sinks),
            ("through-forwarder", &through_forwarder)]
        {
            let ir = emit(candidate).unwrap_or_else(|error| panic!("{target}: {error}"));
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
            module.verify().unwrap();
            let relay = module.get_function(&function_with_suffix(&module, "relay")).unwrap();
            let consumer = module.get_function(&function_with_suffix(&module, "accept_packet")).unwrap();
            let second = match route {
                "two-sinks" => module.get_function(&function_with_suffix(&module, "alternative")).unwrap(),
                "through-forwarder" => module.get_function(&function_with_suffix(&module, "forward")).unwrap(),
                _ => consumer,
            };
            if route == "through-forwarder" {
                let mut forwarded = Vec::new();
                for row in second.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                    if row.get_opcode() != InstructionOpcode::Call { continue; }
                    let call = CallSiteValue::try_from(row).unwrap();
                    let callee = call.get_called_fn_value().unwrap();
                    if callee == consumer {
                        forwarded.push(row.get_operand(call.count_arguments() - 1).unwrap().value().unwrap());
                    } else {
                        assert!(callee.get_name().to_str().unwrap().starts_with("llvm.memmove."));
                    }
                }
                assert_eq!(forwarded, [second.get_last_param().unwrap()], "{target}: {ir}");
            }
            let rows: Vec<_> = relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()).collect();
            let mut transfers = Vec::new();
            let mut sinks = Vec::new();
            for row in rows {
                assert!(!row.to_string().contains("aggregate_receipt_active"), "{target}: {ir}");
                if row.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(row).unwrap();
                let callee = call.get_called_fn_value().expect("an exhaustive relay has no indirect calls");
                if callee != consumer && callee != second {
                    let name = callee.get_name().to_str().unwrap();
                    assert!(matches!(name, "llvm.memmove.p0.p0.i32" | "llvm.memmove.p0.p0.i64"),
                        "{target}: unexpected relay effect {name}");
                    assert_eq!(call.count_arguments(), 4);
                    let argument = |slot| row.get_operand(slot).unwrap().value().unwrap();
                    assert_eq!(argument(1), relay.get_first_param().unwrap(), "{target}: copy must read the descriptor");
                    assert_ne!(argument(0), relay.get_last_param().unwrap(), "{target}: copy must not write the original backing");
                    assert!(argument(2).into_int_value().get_zero_extended_constant().is_some_and(|size| size > 0));
                    assert_eq!(argument(3).into_int_value().get_zero_extended_constant(), Some(0));
                    continue;
                }
                let base = row.get_operand(call.count_arguments() - 1).unwrap().value().unwrap();
                assert_eq!(base, relay.get_last_param().unwrap(), "{target}: {ir}");
                if route == "two-sinks" && callee == second {
                    assert_eq!(call.count_arguments(), 3);
                    assert_eq!(row.get_operand(0).unwrap().value().unwrap().into_int_value()
                        .get_zero_extended_constant(), Some(9));
                }
                sinks.push(callee);
                transfers.push(row.get_parent().unwrap());
            }
            assert_eq!(transfers.len(), 2);
            assert_eq!(sinks.iter().filter(|&&value| value == consumer).count(), if second == consumer { 2 } else { 1 });
            assert!(sinks.contains(&second));
            assert_ne!(transfers[0], transfers[1], "{target}: transfers must be in opposite arms");
            if let Some(out) = std::env::var_os("WOSY_FORMAL_RECEIPT_IR_DIR") {
                let out = std::path::PathBuf::from(out).join(route);
                std::fs::create_dir_all(&out).unwrap();
                let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                for name in ["case_zero", "case_two", "case_three"] {
                    let symbol = function_with_suffix(&module, name);
                    witness.push_str(&format!("\ndefine i64 @wosy_{name}() {{\nentry:\n  %v = call i64 @{symbol}()\n  ret i64 %v\n}}\n"));
                }
                std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
            }
        }
        let cycle = through_forwarder.replace("forward = fn(packet) { accept_packet(packet) }",
            "forward = fn(packet) { forward(packet) }");
        assert_ne!(cycle, through_forwarder);
        assert!(emit(&cycle).expect_err("one grounded sibling cannot authorize the other sibling's cycle")
            .contains("aggregate owning formal transfer does not reach a proved release"));

        let assert_exhaustive = |source: &str, count| {
            let ir = emit(source).expect("every proved alternative may transfer its exact formal");
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
            module.verify().unwrap();
            let relay = module.get_function(&function_with_suffix(&module, "relay")).unwrap();
            let consumer = module.get_function(&function_with_suffix(&module, "accept_packet")).unwrap();
            let rows = relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions());
            let mut accepted = 0;
            for row in rows {
                assert!(!row.to_string().contains("aggregate_receipt_active"), "{target}: {row}");
                if row.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(row).unwrap();
                let Some(callee) = call.get_called_fn_value() else { continue; };
                assert_ne!(callee.get_name().to_str().unwrap(), "__wosy_core_free", "{target}: {row}");
                if callee == consumer {
                    assert_eq!(row.get_operand(call.count_arguments()-1).unwrap().value(), relay.get_last_param());
                    accepted += 1;
                }
            }
            assert_eq!(accepted, count, "{target}: {ir}");
        };
        let three = exhaustive.replace("else { accept_packet(packet) }",
            "else { if (packet.length == 0) { accept_packet(packet) } else { accept_packet(packet) } }");
        assert_ne!(three, exhaustive);
        assert_exhaustive(&three, 3);

        // A broad authored tree must preserve the same original formal at
        // every alternative, without one check or one free per source leaf.
        fn consuming_tree(low: u64, high: u64) -> String {
            if high - low == 1 {
                return "accept_packet(packet)".to_owned();
            }
            let split = (low + high) / 2;
            let left = consuming_tree(low, split);
            let right = consuming_tree(split, high);
            format!("if (packet.length < {split}) {{ {left} }} else {{ {right} }}")
        }
        let left = consuming_tree(0, 32);
        let right = consuming_tree(32, 64);
        let many = format!("if (take) {{ {left} }} else {{ {right} }}");
        assert_eq!(many.matches("accept_packet(packet)").count(), 64);
        let many = text.replace("if (take) { accept_packet(packet) } else { packet.length }", &many);
        assert_ne!(many, text);
        assert_exhaustive(&many, 64);

        // A local receipt taking the identical fork in this relay should
        // share the formal plan's certified CFG and emitted guard.
        let combined = text.replace(
            "if (take) { accept_packet(packet) } else { packet.length }",
            "Packet local = make_packet(2); if (take) { u64 added = accept_packet(local); u64 moved = accept_packet(packet); moved + added } else { packet.length }",
        );
        let combined = emit(&combined).unwrap_or_else(|error| panic!("{target}: {error}"));
        let buffer = MemoryBuffer::create_from_memory_range_copy(combined.as_bytes(), target);
        context.create_module_from_ir(buffer).unwrap().verify().unwrap();
        assert_eq!(combined.lines().filter(|row| row.contains("aggregate_receipt_active")
            && row.contains(" = phi i1 ")).count(), 1, "{target}: {combined}");
        assert_eq!(combined.lines().filter(|row| row.contains("br i1 %aggregate_receipt_active"))
            .count(), 2, "{target}: {combined}");

        let nonterminal = text
            .replace("u64(Packet, bool) relay", "u64(Packet) forward = fn(packet) { accept_packet(packet) };\nu64(Packet, bool) relay")
            .replace("if (take) { accept_packet(packet) }", "if (take) { forward(packet) }");
        let error = emit(&nonterminal).expect_err("a conditional formal relay requires a terminal destination");
        assert!(error.contains("aggregate owning formal conditional transfer"), "{target}: {error}");

        let unseeded = text.replace("relay(packet, take)", "accept_packet(packet)");
        let error = emit(&unseeded).expect_err("a relay without an owned incoming mode must fail closed");
        assert!(error.contains("aggregate owning formal conditional transfer"), "{target}: {error}");
    }
}

#[test]
fn aggregate_owner_recommit_preserves_the_original_base_across_ordinary_identity_calls() {
    let app = source("workbench", "src/aggregate_owner_recommit.w");
    let unary = include_str!("fixtures/aggregate-owner-recommit.w");
    let companions = unary
        .replace("Packet(Packet) first_identity = fn(packet) { packet };",
            "Packet(u64, Packet, bool) first_identity = fn(prefix, packet, toggle) { prefix; toggle; packet };")
        .replace("Packet(Packet) second_identity = fn(packet) { packet };",
            "Packet(bool, u64, Packet) second_identity = fn(toggle, suffix, packet) { toggle; suffix; packet };")
        .replace("first_identity(original)", "first_identity(length, original, true)")
        .replace("second_identity(middle)", "second_identity(take, 7, middle)");
    let wrappers = companions
        .replace("Packet(u64, Packet, bool) first_identity = fn(prefix, packet, toggle) { prefix; toggle; packet };",
            concat!(
                "Packet(bool, u64, Packet) identity_leaf = fn(toggle, suffix, packet) { toggle; suffix; packet };\n",
                "Packet(u64, Packet, bool) bridge = fn(prefix, packet, toggle) { identity_leaf(toggle, prefix, packet) };\n",
                "Packet(u64, Packet, bool) first_identity = fn(prefix, packet, toggle) { bridge(prefix, packet, toggle) };",
            ))
        .replace("Packet(bool, u64, Packet) second_identity = fn(toggle, suffix, packet) { toggle; suffix; packet };",
            "Packet(bool, u64, Packet) second_identity = fn(toggle, suffix, packet) { bridge(suffix, packet, toggle) };");
    assert_ne!(companions, wrappers);
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let emit = |text: &str| {
            let prepared = prepare_scalar_project(
                vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
                ScalarPreparationInputs { target_layout },
            ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
        };
        for (variant, text, slots, arities) in [
            ("unary", unary, [0, 0], [1, 1]),
            ("companions", companions.as_str(), [1, 2], [3, 3]),
            ("wrappers", wrappers.as_str(), [1, 2], [3, 3]),
        ] {
            let ir = emit(text).unwrap_or_else(|error| panic!("{variant}/{target}: {error}"));
            let context = Context::create();
            let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
            let module = context.create_module_from_ir(buffer).unwrap();
            module.verify().unwrap();
            let find = |name| module.get_function(&function_with_suffix(&module, name)).unwrap();
            let (drive, producer, consumer) = (find("drive"), find("make_packet"), find("accept_packet"));
            let (first, second) = (find("first_identity"), find("second_identity"));
            let release = module.get_function("__wosy_core_free").unwrap();
            for ((relay, slot), arity) in [first, second].into_iter().zip(slots).zip(arities) {
                assert_eq!(relay.count_params(), arity, "{target}: {ir}");
                assert!(matches!(relay.get_type().get_return_type(), Some(inkwell::types::BasicTypeEnum::PointerType(_))));
                let rows: Vec<_> = relay.get_basic_blocks().into_iter()
                    .flat_map(|block| block.get_instructions()).collect();
                let [return_row] = rows.as_slice() else { panic!("{target}: {ir}"); };
                assert_eq!(return_row.get_opcode(), InstructionOpcode::Return);
                assert_eq!(return_row.get_operand(0).unwrap().value(), relay.get_nth_param(slot));
            }
            let mut produced = Vec::new();
            let mut passed = Vec::new();
            let mut released = Vec::new();
            let mut relays = Vec::new();
            for row in drive.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                if row.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(row).unwrap();
                let argument = |slot| row.get_operand(slot).unwrap().value().unwrap();
                match call.get_called_fn_value() {
                    Some(callee) if callee == producer => produced.push(call.try_as_basic_value().basic().unwrap()),
                    Some(callee) if callee == consumer => passed.push(argument(call.count_arguments() - 1)),
                    Some(callee) if callee == release => released.push(argument(0)),
                    Some(callee) if callee == first || callee == second => {
                        assert_eq!(call.count_arguments(), arities[usize::from(callee == second)], "{target}: {ir}");
                        relays.push(callee);
                    }
                    _ => {}
                }
            }
            let [original, keeper, trailing] = produced.as_slice() else { panic!("{target}: {ir}"); };
            assert_eq!(relays, [first, second]);
            assert_eq!(passed, [*original]);
            assert_eq!(released, [*trailing, *keeper, *original]);

            if let Some(out) = std::env::var_os("WOSY_RECOMMIT_RECEIPT_IR_DIR") {
                let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                for (wrapper, name) in [("retain", "retain_witness"), ("transfer", "transfer_witness")] {
                    let symbol = function_with_suffix(&module, name);
                    witness.push_str(&format!(
                        "\ndefine i64 @wosy_{wrapper}() {{\nentry:\n  %result = call i64 @{symbol}()\n  ret i64 %result\n}}\n"
                    ));
                }
                let filename = if variant == "unary" { format!("{target}.ll") }
                    else { format!("{variant}-{target}.ll") };
                std::fs::write(std::path::PathBuf::from(out).join(filename), witness).unwrap();
            }

        }

        let replacement = unary.replace(
            "Packet(Packet) second_identity = fn(packet) { packet };",
            "Packet(Packet) second_identity = fn(packet) { Packet different = { .data = null; .length = packet.length; }; different };",
        );
        let error = emit(&replacement).expect_err("a different output cannot recommit the old owner");
        assert!(error.contains("aggregate owning input has no closed formal"), "{target}: {error}");
    }
}

#[test]
fn independent_conditioned_owners_keep_separate_receipts_at_one_exit() {
    let app = source("workbench", "src/independent_conditioned_owners.w");
    let factory_fixture = include_str!("fixtures/structured-local-choice.w");
    let (factory_source, _) = factory_fixture.split_once("u64(u64, bool) drive").unwrap();
    for (variant, primary_transfer, secondary_transfer, guarded, primary_return) in [
        ("release", false, false, false, false), ("transfer", true, false, false, false),
        ("transfer-secondary", false, true, false, false), ("transfer-both", true, true, false, false),
        ("guard-secondary", false, true, true, false), ("guard-secondary-transfer-primary", true, true, true, false),
        ("guard-secondary-return-primary", false, true, true, true),
        ("guard-primary-after-read", false, false, true, false),
        ("guard-primary-after-recommit", false, false, true, false),
        ("exhaustive-secondary", false, true, true, false),
    ] {
        let guard_primary = variant.starts_with("guard-primary-");
        let exhaustive = variant == "exhaustive-secondary";
        let migrate_primary = variant == "guard-primary-after-recommit";
        let mut text = factory_source.to_owned();
        if primary_transfer || secondary_transfer || guard_primary {
            text.push_str("u64(Packet) sink = fn(packet) { packet.length };\n");
        }
        if exhaustive {
            text.push_str("u64(u64, Packet) alternative_sink = fn(extra, packet) { packet.length + extra };\n");
        }
        if migrate_primary {
            text.push_str("Packet(Packet) relay = fn(packet) { packet };\n");
        }
        if guard_primary {
            text.push_str("u64(*Packet) read_amount = fn(view) { (*view).length };\n");
        }
        text.push_str(if primary_return { concat!(
            "Packet(Packet) relay = fn(packet) { packet };\n",
            "Packet(bool, bool, bool) shipment = fn(left, right, take) {\n",
        ) } else if guarded { "u64(bool, bool, bool) drive = fn(left, right, take) {\n" }
            else { "u64(bool, bool) drive = fn(left, right) {\n" });
        text.push_str(concat!(
            "    Packet first = if (left) { make_short(2) } else { make_long(3) };\n",
            "    Packet second = if (right) { make_short(7) } else { make_long(9) };\n",
            "    second.length;\n",
        ));
        if guard_primary {
            if migrate_primary {
                text.push_str("    Packet current = relay(first);\n");
            }
            let holder = if migrate_primary { "current" } else { "first" };
            text.push_str(&format!("    u64 saved = read_amount(&{holder});\n    if (take) {{ sink({holder}); }};\n"));
        } else if exhaustive {
            text.push_str("    if (take) { sink(second) } else { alternative_sink(1, second) };\n");
        } else if guarded { text.push_str("    if (take) { sink(second); };\n"); }
        else if secondary_transfer { text.push_str("    sink(second);\n"); }
        text.push_str(if primary_return { concat!(
            "    Packet outgoing = relay(first);\n",
            "    outgoing\n};\n",
            "u64(bool, bool, bool) drive = fn(left, right, take) {\n",
            "    Packet received = shipment(left, right, take);\n",
            "    received.length\n};\n",
        ) } else if guard_primary { "    saved\n};\n" }
            else if primary_transfer { "    sink(first)\n};\n" } else { "    first.length\n};\n" });
        let mut cases = Vec::new();
        for (case, left, right) in [("ff", "false", "false"), ("ft", "false", "true"), ("tf", "true", "false"), ("tt", "true", "true")] {
            if guarded {
                for (suffix, take) in [("keep", "false"), ("send", "true")] {
                    let case = format!("{case}_{suffix}");
                    text.push_str(&format!("u64() case_{case} = fn {{ drive({left}, {right}, {take}) }};\ncase_{case}();\n"));
                    cases.push(case);
                }
            } else {
                text.push_str(&format!("u64() case_{case} = fn {{ drive({left}, {right}) }};\ncase_{case}();\n"));
                cases.push(case.to_owned());
            }
        }
        text.push_str("%%end\n");
        for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
            for (route, project) in [("single", false), ("project", true)] {
                let prepared = prepare_scalar_project(vec![(declarations(&app, &text), vec![])],
                    vec![app.clone()], ScalarPreparationInputs { target_layout }).unwrap();
                let build = analyze_scalar_build(&prepared);
                assert!(build.diagnostics().is_empty(), "{variant}/{target}/{route}: {:?}", build.diagnostics());
                let ir = if project { emit_scalar_build_project_llvm(&build) }
                    else { wosy_compiler::emit_scalar_build_single_module_llvm(&build) }
                    .unwrap_or_else(|error| panic!("{variant}/{target}/{route}: {error}")).to_text();
                let context = Context::create();
                let module = context.create_module_from_ir(
                    MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
                module.verify().unwrap();
                let symbol = |name: &str| if project { function_with_suffix(&module, name) } else { name.to_owned() };
                let find = |name: &str| module.get_function(&symbol(name)).unwrap();
                let primary = find(if primary_return { "shipment" } else { "drive" });
                let relay = (primary_return || migrate_primary).then(|| find("relay"));
                let reader = guard_primary.then(|| find("read_amount"));
                let mut relay_calls = 0;
                let mut read_amounts = 0;
                let mut returned = None;
                let factories = [find("make_short"), find("make_long")];
                let sink = (primary_transfer || secondary_transfer || guard_primary).then(|| find("sink"));
                let alternative_sink = exhaustive.then(|| find("alternative_sink"));
                let mut alternative_passed = None;
                let free = module.get_function("__wosy_core_free").unwrap();
                let mut produced = [Vec::new(), Vec::new()];
                let mut merges = Vec::new();
                let mut released = Vec::new();
                let mut passed = Vec::new();
                let mut guards = Vec::new();
                for row in primary.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                    let arg = |slot| row.get_operand(slot).unwrap().value().unwrap();
                    if row.get_opcode() == InstructionOpcode::Phi && row.to_string().contains("phi ptr") {
                        let incoming = (0..row.get_num_operands()).filter_map(|n| row.get_operand(n)?.value()).collect::<Vec<_>>();
                        merges.push((inkwell::values::PhiValue::try_from(row).unwrap().as_basic_value(), incoming));
                    }
                    if row.get_opcode() == InstructionOpcode::Phi && row.to_string().contains("aggregate_receipt_active") {
                        let mut flags = (0..row.get_num_operands()).filter_map(|n| row.get_operand(n)?.value())
                            .map(|value| value.into_int_value().get_zero_extended_constant().unwrap()).collect::<Vec<_>>();
                        flags.sort_unstable();
                        guards.push(flags);
                    }
                    if primary_return && row.get_opcode() == InstructionOpcode::Return {
                        assert!(returned.replace(arg(0)).is_none());
                    }
                    let Ok(call) = CallSiteValue::try_from(row) else { continue };
                    let callee = call.get_called_fn_value().unwrap();
                    if factories.contains(&callee) {
                        let choice = usize::from(arg(0).into_int_value().get_zero_extended_constant().unwrap() >= 7);
                        produced[choice].push((call.try_as_basic_value().basic().unwrap(), arg(1)));
                    } else if Some(callee) == alternative_sink {
                        assert_eq!(call.count_arguments(), 3);
                        assert_eq!(arg(0).into_int_value().get_zero_extended_constant(), Some(1));
                        assert!(alternative_passed.replace(arg(2)).is_none());
                    } else if Some(callee) == sink {
                        assert_eq!(call.count_arguments(), 2);
                        assert!(!guard_primary || read_amounts == 1, "guarded handoff follows the author's certified read");
                        passed.push(arg(1));
                    } else if Some(callee) == reader {
                        assert_eq!(relay_calls, usize::from(migrate_primary));
                        assert_eq!(call.count_arguments(), 1);
                        read_amounts += 1;
                    } else if Some(callee) == relay {
                        assert_eq!(call.count_arguments(), 1);
                        relay_calls += 1;
                    } else if callee == free {
                        released.push(arg(0));
                    }
                }
                assert_eq!(merges.len(), 2);
                let chosen = produced.map(|arms| {
                    let [first, second] = arms.as_slice() else { panic!("{ir}") };
                    assert_ne!(first.0, second.0);
                    assert_eq!(first.1, second.1, "each choice uses one dedicated descriptor");
                    let [(phi, incoming)] = merges.iter().filter(|(_, incoming)|
                        incoming.contains(&first.0) && incoming.contains(&second.0)).collect::<Vec<_>>()[..]
                    else { panic!("{ir}") };
                    assert_eq!(incoming.len(), 2);
                    (*phi, first.1)
                });
                assert_ne!(chosen[0].0, chosen[1].0);
                assert_ne!(chosen[0].1, chosen[1].1);
                let expected_transfers = secondary_transfer.then_some(chosen[1].0).into_iter()
                    .chain((primary_transfer || guard_primary).then_some(chosen[0].0));
                assert!(passed.iter().copied().eq(expected_transfers), "only the named receipts transfer in source order");
                assert_eq!(guards, if guarded && !exhaustive { vec![vec![0, 1]] } else { vec![] });
                assert_eq!(alternative_passed, exhaustive.then_some(chosen[1].0));
                let expected_local = (!secondary_transfer || (guarded && !exhaustive)).then_some(chosen[1].0).into_iter()
                    .chain((!primary_transfer && !primary_return).then_some(chosen[0].0));
                assert!(released.iter().copied().eq(expected_local), "only retained original backings release locally");
                assert_eq!(relay_calls, usize::from(primary_return || migrate_primary));
                assert_eq!(read_amounts, usize::from(guard_primary));
                assert_eq!(returned, primary_return.then_some(chosen[0].0), "only the primary backing may be returned");
                if primary_return {
                    assert_eq!(primary.count_params(), 4, "one ordinary hidden result destination");
                    let mut received = None;
                    let mut caller_releases = Vec::new();
                    for row in find("drive").get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                        let Ok(call) = CallSiteValue::try_from(row) else { continue };
                        match call.get_called_fn_value() {
                            Some(callee) if callee == primary => {
                                assert!(received.replace(call.try_as_basic_value().basic().unwrap()).is_none());
                            }
                            Some(callee) if callee == free => caller_releases.push(row.get_operand(0).unwrap().value().unwrap()),
                            _ => {}
                        }
                    }
                    assert_eq!(caller_releases, [received.expect("one returned backing")]);
                }
                for sink in [sink, alternative_sink].into_iter().flatten() {
                    let releases: Vec<_> = sink.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                        .filter(|row| CallSiteValue::try_from(*row).ok().and_then(|call| call.get_called_fn_value()) == Some(free))
                        .map(|row| row.get_operand(0).unwrap().value().unwrap()).collect();
                    assert_eq!(releases, [sink.get_last_param().unwrap()]);
                }
                if let Some(out) = std::env::var_os("WOSY_INDEPENDENT_CHOICES_IR_DIR") {
                    let out = std::path::PathBuf::from(out).join(format!("{variant}-{route}"));
                    std::fs::create_dir_all(&out).unwrap();
                    let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                    for case in &cases {
                        witness.push_str(&format!("\ndefine i64 @wosy_case_{case}() {{\nentry:\n  %v = call i64 @{}()\n  ret i64 %v\n}}\n", symbol(&format!("case_{case}"))));
                    }
                    std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
                }
            }
        }
    }
}

#[test]
fn selected_recommitted_owner_returns_its_backing_to_the_caller() {
    let app = source("workbench", "src/selected_recommitted_return.w");
    let text = include_str!("fixtures/structured-local-choice.w")
        .replace("u64(u64, bool) drive = fn(depth, choose) {",
            "u64(*Packet) read_amount = fn(view) { (*view).length };\nPacket(Packet) relay = fn(packet) { packet };\nPacket(u64, bool) shipment = fn(depth, choose) {")
        .replace("    chosen.length\n};", concat!(
            "    read_amount(&chosen);\n",
            "    Packet returned = relay(chosen);\n",
            "    read_amount(&returned);\n",
            "    returned\n",
            "};\n",
            "u64(u64, bool) drive = fn(depth, choose) { Packet received = shipment(depth, choose); received.length };"));
    let with_siblings = text
        .replace("Packet(u64, bool) shipment", concat!(
            "Packet(u64) neighbor = fn(length) { u8[length] bytes; bytes[0] = 39; *?u8 data = null; ",
            "unsafe { data = &?bytes[0]; }; Packet packet = { .data = data; .length = length; }; packet };\n",
            "Packet(u64, bool) shipment"))
        .replace("    Packet returned = relay(chosen);",
            "    Packet older = neighbor(5);\n    older.length;\n    Packet returned = relay(chosen);")
        .replace("    returned\n};",
            "    Packet newer = neighbor(7);\n    newer.length;\n    returned\n};");
    assert_ne!(text, with_siblings);
    let recursive = with_siblings
        .replace("if (choose != (depth == 3)) { make_short(2) } else { make_long(2) }",
            "if (depth == 0) { if (choose) { make_short(2) } else { make_long(2) } } else { shipment(depth - 1, choose) }")
        .replace("drive(3, true)", "drive(3, false)");
    assert_ne!(recursive, with_siblings);
    let (_, bodies_and_caller) = recursive.split_once("Packet(u64, bool) shipment").unwrap();
    let (shipment_body, _) = bodies_and_caller.split_once("u64(u64, bool) drive").unwrap();
    let seed_choice = "if (depth == 0) { if (choose) { make_short(2) } else { make_long(2) } } else { shipment(depth - 1, choose) }";
    let alternate = shipment_body.replace(seed_choice,
        "if (depth == 0) { shipment(0, choose) } else { shipment(depth - 1, choose) }");
    assert_ne!(shipment_body, alternate);
    let mutual = recursive.replace("shipment(depth - 1, choose) }", "alternate(depth - 1, choose) }")
        .replace("u64(u64, bool) drive", &format!("Packet(u64, bool) alternate{alternate}u64(u64, bool) drive"));
    assert_ne!(recursive, mutual);
    for (variant, text) in [
        ("baseline", text.as_str()), ("siblings", with_siblings.as_str()),
        ("recursive", recursive.as_str()), ("mutual", mutual.as_str()),
    ] {
        for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
            for (route, project) in [("single", false), ("project", true)] {
                let prepared = prepare_scalar_project(
                    vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
                    ScalarPreparationInputs { target_layout },
                ).unwrap_or_else(|error| panic!("{variant}/{target}/{route}: {:?}", error.diagnostics));
                let build = analyze_scalar_build(&prepared);
                assert!(build.diagnostics().is_empty(), "{target}/{route}: {:?}", build.diagnostics());
                let ir = if project { emit_scalar_build_project_llvm(&build) }
                    else { wosy_compiler::emit_scalar_build_single_module_llvm(&build) }
                    .unwrap_or_else(|error| panic!("{variant}/{target}/{route}: {error}")).to_text();
                let context = Context::create();
                let module = context.create_module_from_ir(
                    MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
                module.verify().unwrap();
                let symbol = |name: &str| if project { function_with_suffix(&module, name) } else { name.to_owned() };
                let find = |name| module.get_function(&symbol(name)).unwrap();
                let (ship, drive, relay, reader, free) = (
                    find("shipment"), find("drive"), find("relay"), find("read_amount"),
                    module.get_function("__wosy_core_free").unwrap(),
                );
                let factories = [find("make_short"), find("make_long")];
                let sibling_factory = (variant != "baseline").then(|| find("neighbor"));
                let frames = match variant {
                    "mutual" => {
                        let alternate = find("alternate");
                        vec![(ship, Some(alternate), 2, 1), (alternate, Some(ship), 0, 2)]
                    }
                    "recursive" => vec![(ship, Some(ship), 2, 1)],
                    _ => vec![(ship, None, 2, 0)],
                };
                for (frame, recursive_target, local_leaves, recursive_leaves) in frames {
                    let mut recursive_returns = Vec::new();
                    let mut siblings = Vec::new();
                    let mut local_releases = Vec::new();
                    assert_eq!(frame.count_params(), 3, "{ir}");
                    assert_eq!(relay.count_params(), 1, "{ir}");
                    assert_eq!(drive.count_params(), 2, "{ir}");
                    let mut original = Vec::new();
                    let mut reads_and_handoff = Vec::new();
                    let mut returned = None;
                    let mut bases = Vec::new();
                    for row in frame.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                        if row.get_opcode() == InstructionOpcode::Phi && row.to_string().contains("phi ptr") {
                            let incoming = (0..row.get_num_operands()).filter_map(|n| row.get_operand(n)?.value()).collect::<Vec<_>>();
                            bases.push((inkwell::values::PhiValue::try_from(row).unwrap().as_basic_value(), incoming));
                        }
                        if row.get_opcode() == InstructionOpcode::Return {
                            assert!(returned.replace(row.get_operand(0).unwrap().value().unwrap()).is_none());
                            assert!(local_releases.iter().copied().eq(siblings.iter().rev().copied()),
                                "release only local siblings, in reverse birth order before returning");
                        }
                        let Ok(call) = CallSiteValue::try_from(row) else { continue };
                        let callee = call.get_called_fn_value().unwrap();
                        if callee == free {
                            local_releases.push(row.get_operand(0).unwrap().value().unwrap());
                        } else if Some(callee) == sibling_factory {
                            assert_eq!(reads_and_handoff.len(), if siblings.is_empty() { 1 } else { 3 });
                            siblings.push(call.try_as_basic_value().basic().unwrap());
                        } else if Some(callee) == recursive_target {
                            assert_eq!(call.count_arguments(), callee.count_params());
                            recursive_returns.push(call.try_as_basic_value().basic().unwrap());
                        } else if factories.contains(&callee) {
                            original.push(call.try_as_basic_value().basic().unwrap());
                        } else if callee == reader || callee == relay {
                            assert_eq!(call.count_arguments(), 1);
                            reads_and_handoff.push(callee);
                        }
                    }
                    assert_eq!(reads_and_handoff, [reader, relay, reader]);
                    assert_eq!(siblings.len(), if sibling_factory.is_some() { 2 } else { 0 });
                    assert_eq!(recursive_returns.len(), recursive_leaves);
                    assert_eq!(bases.len(), local_leaves + recursive_leaves - 1);
                    let selected = returned.expect("return the actual original-base phi");
                    assert!(!local_releases.contains(&selected), "the selected backing survives into the caller");
                    let mut pending = vec![selected];
                    let mut expanded = Vec::new();
                    let mut leaves = Vec::new();
                    while let Some(value) = pending.pop() {
                        assert!(!expanded.contains(&value), "same-frame receipt phis are acyclic");
                        expanded.push(value);
                        if let Some((_, incoming)) = bases.iter().find(|(phi, _)| *phi == value) {
                            assert_eq!(incoming.len(), 2);
                            pending.extend(incoming.iter().copied());
                        } else {
                            leaves.push(value);
                        }
                    }
                    assert_eq!(original.len(), local_leaves);
                    assert_eq!(leaves.len(), original.len() + recursive_returns.len());
                    assert!(original.iter().chain(&recursive_returns).all(|value| leaves.contains(value)));
                }
                let mut received = None;
                let mut released = Vec::new();
                for row in drive.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                    let Ok(call) = CallSiteValue::try_from(row) else { continue };
                    match call.get_called_fn_value() {
                        Some(target) if target == ship => assert!(received.replace(call.try_as_basic_value().basic().unwrap()).is_none()),
                        Some(target) if target == free => released.push(row.get_operand(0).unwrap().value().unwrap()),
                        _ => {}
                    }
                }
                assert_eq!(released, [received.expect("one received backing")], "caller releases the transferred original once");
                if let Some(out) = std::env::var_os("WOSY_SELECTED_RECOMMITTED_RETURN_IR_DIR") {
                    let out = std::path::PathBuf::from(out).join(route);
                    let out = if variant == "baseline" { out } else { out.join(variant) };
                    std::fs::create_dir_all(&out).unwrap();
                    let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                    for name in ["case_zero", "case_two", "case_three"] {
                        witness.push_str(&format!("\ndefine i64 @wosy_{name}() {{\nentry:\n  %v = call i64 @{}()\n  ret i64 %v\n}}\n", symbol(name)));
                    }
                    std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
                }
            }
        }
    }
}

#[test]
fn recommitted_wrapper_return_preserves_one_base_across_two_owning_returns() {
    let app = source("workbench", "src/recommitted_wrapper_return.w");
    let text = include_str!("fixtures/recommitted-wrapper-return.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let emit = |text: &str| {
            let prepared = prepare_scalar_project(
                vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
                ScalarPreparationInputs { target_layout },
            ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
        };
        let ir = emit(text).unwrap_or_else(|error| panic!("{target}: {error}"));
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let find = |name| module.get_function(&function_with_suffix(&module, name)).unwrap();
        let (make, inner, outer, drive) = (find("make_packet"), find("inner_owner"), find("outer_owner"), find("drive"));
        let (first, second, sink) = (find("first_identity"), find("second_identity"), find("accept_packet"));
        let free = module.get_function("__wosy_core_free").unwrap();
        let verify_wrapper = |wrapper: inkwell::values::FunctionValue<'_>, source, relay: inkwell::values::FunctionValue<'_>, independent: bool| {
            assert_eq!(wrapper.count_params(), 2, "{target}: {ir}");
            assert_eq!(relay.count_params(), 1, "{target}: {ir}");
            let mut produced = Vec::new();
            let mut released = Vec::new();
            let mut returned = None;
            for row in wrapper.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                if row.get_opcode() == InstructionOpcode::Return {
                    assert!(returned.replace(row.get_operand(0).unwrap().value().unwrap()).is_none());
                }
                if row.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(row).unwrap();
                match call.get_called_fn_value() {
                    Some(callee) if callee == source => produced.push(call.try_as_basic_value().basic().unwrap()),
                    Some(callee) if callee == free => released.push(row.get_operand(0).unwrap().value().unwrap()),
                    Some(callee) if callee == relay => assert_eq!(call.count_arguments(), 1),
                    _ => {}
                }
            }
            assert_eq!(produced.len(), if independent { 2 } else { 1 }, "{target}: {ir}");
            assert_eq!(returned, Some(produced[0]), "{target}: {ir}");
            assert_eq!(released, produced[1..], "{target}: {ir}");
        };
        verify_wrapper(inner, make, first, true);
        verify_wrapper(outer, inner, second, false);
        let mut owned = None;
        let mut passed = None;
        let mut releases = Vec::new();
        for row in drive.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
            if row.get_opcode() != InstructionOpcode::Call { continue; }
            let call = CallSiteValue::try_from(row).unwrap();
            let argument = |slot| row.get_operand(slot).unwrap().value().unwrap();
            match call.get_called_fn_value() {
                Some(callee) if callee == outer => owned = call.try_as_basic_value().basic(),
                Some(callee) if callee == sink => passed = Some(argument(call.count_arguments() - 1)),
                Some(callee) if callee == free => releases.push(argument(0)),
                _ => {}
            }
        }
        assert!(owned.is_some(), "{target}: {ir}");
        assert_eq!(passed, owned, "{target}: {ir}");
        assert_eq!(releases.last().copied(), owned, "{target}: {ir}");

        if let Some(out) = std::env::var_os("WOSY_RECOMMITTED_RETURN_IR_DIR") {
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            for (wrapper, name) in [("retain", "retain_witness"), ("transfer", "transfer_witness")] {
                let symbol = function_with_suffix(&module, name);
                witness.push_str(&format!(
                    "\ndefine i64 @wosy_{wrapper}() {{\nentry:\n  %result = call i64 @{symbol}()\n  ret i64 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness).unwrap();
        }

        let interrupted = text.replace("    read_amount(&moved);", "    length;");
        let error = emit(&interrupted).expect_err("an interrupted chain lacks a root handoff certificate");
        assert!(error.contains("recommitted aggregate return has no exact root binding"), "{target}: {error}");
    }
}

#[test]
fn deeply_nested_structured_owner_return_keeps_every_result_path() {
    const DEPTH: usize = 40;
    let app = source("workbench", "src/deep_structured_owner_return.w");
    let fixture = include_str!("fixtures/structured-owner-factory.w");
    let original = "if (choose) { make_packet(length) } else { make_alt(length) }";
    let wrap = |ungrounded: bool| {
        let nested = (0..DEPTH).fold(original.to_owned(), |value, index| {
            // The first wrapper is deepest after the fold. Its else is
            // reachable at length 1, through all enclosing tests.
            let fallback = if ungrounded && index == 0 { "no_seed" } else { "make_alt" };
            let threshold = index + 1;
            format!("if (length != {threshold}) {{ {value} }} else {{ {fallback}(length) }}")
        });
        let text = fixture.replace(original, &nested);
        assert_ne!(fixture, text);
        if ungrounded {
            text.replace("Packet(u64, u64, bool) factory",
                "Packet(u64) no_seed = fn(length) { no_seed(length) };\nPacket(u64, u64, bool) factory")
        } else {
            text
        }
    };
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let emit = |text: &str| {
            let prepared = prepare_scalar_project(
                vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
                ScalarPreparationInputs { target_layout },
            ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
        };
        let ir = emit(&wrap(false)).unwrap_or_else(|error| panic!("{target}: {error}"));
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let factory = module.get_function(&function_with_suffix(&module, "factory")).unwrap();
        let result_merges = factory.get_basic_blocks().into_iter()
            .flat_map(|block| block.get_instructions())
            .filter(|row| row.get_opcode() == InstructionOpcode::Phi && row.to_string().contains(" = phi ptr "))
            .count();
        assert_eq!(result_merges, DEPTH + 2, "{target}: each authored structured result merge");
        let error = emit(&wrap(true)).expect_err("a deep ungrounded owning leaf must still be rejected");
        assert!(error.contains("structured aggregate return is not closed on every result path"), "{target}: {error}");
    }
}

#[test]
fn structured_owner_factory_joins_grounded_recursive_results_in_caller_storage() {
    let app = source("workbench", "src/structured_owner_factory.w");
    let text = include_str!("fixtures/structured-owner-factory.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let emit = |text: &str| {
            let prepared = prepare_scalar_project(
                vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
                ScalarPreparationInputs { target_layout },
            ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
        };
        let ir = emit(text).unwrap_or_else(|error| panic!("{target}: {error}"));
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();

        let find = |name| module.get_function(&function_with_suffix(&module, name)).unwrap();
        let (factory, make, alternate) = (find("factory"), find("make_packet"), find("make_alt"));
        let free = module.get_function("__wosy_core_free").unwrap();
        assert_eq!(factory.count_params(), 4, "{target}: {ir}");
        let dest = factory.get_last_param().unwrap();
        let mut arms = Vec::new();
        let mut frame = None;
        let mut released = None;
        let mut result_phis = 0;
        for row in factory.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
            if row.get_opcode() == InstructionOpcode::Phi && row.to_string().contains(" = phi ptr ") {
                result_phis += 1;
            }
            if row.get_opcode() != InstructionOpcode::Call { continue; }
            let call = CallSiteValue::try_from(row).unwrap();
            let argument = |slot| row.get_operand(slot).unwrap().value().unwrap();
            match call.get_called_fn_value() {
                Some(callee) if [factory, make, alternate].contains(&callee) => {
                    if argument(call.count_arguments() - 1) == dest {
                        arms.push(callee);
                    } else {
                        assert_eq!(callee, make, "{target}: {ir}");
                        assert!(frame.replace(call.try_as_basic_value().basic().unwrap()).is_none());
                    }
                }
                Some(callee) if callee == free => assert!(released.replace(argument(0)).is_none()),
                _ => {}
            }
        }
        assert_eq!(arms.len(), 3, "{target}: {ir}");
        assert!([factory, make, alternate].into_iter().all(|callee| arms.contains(&callee)));
        assert_eq!(result_phis, 2, "{target}: {ir}");
        assert!(frame.is_some());
        assert_eq!(frame, released, "{target}: {ir}");

        if let Some(out) = std::env::var_os("WOSY_STRUCTURED_FACTORY_IR_DIR") {
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["case_zero", "case_two", "case_three"] {
                let symbol = function_with_suffix(&module, name);
                witness.push_str(&format!(
                    "\ndefine i64 @wosy_{name}() {{\nentry:\n  %result = call i64 @{symbol}()\n  ret i64 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness).unwrap();
        }

        let ungrounded = text.replace("Packet(u64, u64, bool) factory",
            "Packet(u64) no_seed = fn(length) { no_seed(length) };\nPacket(u64, u64, bool) factory")
            .replace("else { make_alt(length) }", "else { no_seed(length) }");
        let error = emit(&ungrounded).expect_err("an ungrounded leaf cannot discharge a total owner result");
        assert!(error.contains("structured aggregate return is not closed on every result path"), "{target}: {error}");
    }
}

#[test]
fn structured_named_terminal_moves_descriptor_and_keeps_original_backing() {
    let app = source("workbench", "src/structured_named_factory.w");
    let text = include_str!("fixtures/structured-named-factory.w");
    let mutual = text.replace("Packet incoming = factory(depth - 1, length, !choose);",
        "Packet incoming = peer(depth - 1, length, !choose);")
        .replace("u64(u64, bool) drive", "Packet(u64, u64, bool) peer = fn(depth, length, choose) {\n    Packet incoming = factory(depth, length, choose);\n    read_amount(&incoming.length);\n    Packet intermediate = incoming;\n    intermediate.length;\n    Packet selected = intermediate;\n    selected\n};\nu64(u64, bool) drive");
    let updated = text.replace("        selected\n", "        selected.length = 21;\n        selected\n");
    assert_ne!(updated, text);
    for (text, mutual, metadata) in [(text, false, false), (mutual.as_str(), true, false),
        (updated.as_str(), false, true)]
    {
        for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
            for project in [false, true] {
                let emit = |text: &str| {
                    let prepared = prepare_scalar_project(vec![(declarations(&app, text), vec![])],
                        vec![app.clone()], ScalarPreparationInputs { target_layout }).unwrap();
                    let build = analyze_scalar_build(&prepared);
                    assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
                    if project { emit_scalar_build_project_llvm(&build) }
                    else { wosy_compiler::emit_scalar_build_single_module_llvm(&build) }
                        .map(|module| module.to_text())
                };
                let ir = emit(text).unwrap_or_else(|e| panic!("{target}/{project}: {e}"));
                let context = Context::create();
                let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
                module.verify().unwrap();
                let symbol = |name: &str| if project { function_with_suffix(&module, name) } else { name.to_owned() };
                let factory = module.get_function(&symbol("factory")).unwrap();
                let recursive = module.get_function(&symbol(if mutual { "peer" } else { "factory" })).unwrap();
                if mutual {
                    let root_dest = recursive.get_last_param().unwrap();
                    let mut original_backing = None;
                    let mut copies = 0;
                    let mut returned = None;
                    for row in recursive.get_basic_blocks().into_iter().flat_map(|b| b.get_instructions()) {
                        let arg = |slot| row.get_operand(slot).unwrap().value().unwrap();
                        if row.get_opcode() == InstructionOpcode::Return {
                            returned = Some(arg(0));
                        }
                        if row.get_opcode() != InstructionOpcode::Call { continue; }
                        let call = CallSiteValue::try_from(row).unwrap();
                        let Some(callee) = call.get_called_fn_value() else { continue };
                        let name = callee.get_name().to_str().unwrap();
                        assert_ne!(name, "__wosy_core_free", "{target}/{project}: {ir}");
                        if callee == factory {
                            assert_ne!(arg(call.count_arguments()-1), root_dest);
                            assert!(original_backing.replace(call.try_as_basic_value().basic().unwrap()).is_none());
                        } else if name.starts_with("llvm.memmove.") && arg(0) == root_dest {
                            copies += 1;
                        }
                    }
                    assert!(original_backing.is_some() && original_backing == returned && copies == 1, "{target}/{project}: {ir}");
                }
                let alternate = module.get_function(&symbol("make_alt")).unwrap();
                let dest = factory.get_last_param().unwrap();
                let mut received = Vec::new();
                let mut copied = 0;
                let mut metadata_stores = 0;
                let mut released = Vec::new();
                let mut incoming = Vec::new();
                for row in factory.get_basic_blocks().into_iter().flat_map(|b| b.get_instructions()) {
                    if row.get_opcode() == InstructionOpcode::Store
                        && row.get_operand(0).and_then(|operand| operand.value()).filter(|value| value.is_int_value())
                            .and_then(|value| value.into_int_value().get_zero_extended_constant()) == Some(21)
                    {
                        metadata_stores += 1;
                    }
                    if row.get_opcode() == InstructionOpcode::Phi {
                        incoming.extend((0..row.get_num_operands()).filter_map(|n| row.get_operand(n)?.value()));
                    }
                    if row.get_opcode() != InstructionOpcode::Call { continue; }
                    let call = CallSiteValue::try_from(row).unwrap();
                    let Some(callee) = call.get_called_fn_value() else { continue };
                    let arg = |slot| row.get_operand(slot).unwrap().value().unwrap();
                    let name = callee.get_name().to_str().unwrap();
                    if callee == recursive || callee == alternate {
                        assert_ne!(arg(call.count_arguments()-1), dest);
                        received.push(call.try_as_basic_value().basic().unwrap());
                    } else if name.starts_with("llvm.memmove.") && arg(0) == dest {
                        copied += 1;
                    } else if name == "__wosy_core_free" {
                        released.push(arg(0));
                    }
                }
                assert_eq!(metadata_stores, usize::from(metadata), "{target}/{project}: {ir}");
                assert_eq!((received.len(), copied, released.len()), (2, 2, 1), "{target}/{project}: {ir}");
                for base in received {
                    assert!(incoming.contains(&base) && !released.contains(&base), "{target}/{project}: {ir}");
                }
                if let Some(out) = std::env::var_os("WOSY_NAMED_FACTORY_IR_DIR") {
                    let route = match (mutual, metadata, project) {
                        (_, true, true) => "named-metadata-project", (_, true, false) => "named-metadata-single",
                        (true, false, true) => "mutual-project", (true, false, false) => "mutual-single",
                        (false, false, true) => "project", (false, false, false) => "single",
                    };
                    let out = std::path::PathBuf::from(out).join(route);
                    std::fs::create_dir_all(&out).unwrap();
                    let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                    for name in ["case_zero", "case_two", "case_three"] {
                        witness.push_str(&format!("\ndefine i64 @wosy_{name}() {{\nentry:\n  %v = call i64 @{}()\n  ret i64 %v\n}}\n", symbol(name)));
                    }
                    std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
                }
                if mutual {
                    let indirect_root = text.replace("Packet intermediate = incoming;\n    intermediate.length;",
                        "Packet intermediate = incoming;\n    length;");
                    assert!(emit(&indirect_root).expect_err("alias is not the exact root binding")
                        .contains("aggregate forwarding has no exact root binding"));
                }
                if metadata {
                    let compound = text.replace("selected.length = 21;", "selected.length = length + 1;");
                    assert_ne!(compound, text);
                    assert!(emit(&compound).expect_err("a compound RHS is outside this exact store corridor")
                        .contains("structured aggregate return is not closed on every result path"));
                }
                let unrelated = text.replace("        intermediate.length;", "        frame.length;");
                assert_ne!(unrelated, text);
                assert!(emit(&unrelated).expect_err("another live descriptor cannot certify this observation corridor")
                    .contains("structured aggregate return is not closed on every result path"));
                let uncertified = text.replace("fn(value) { *value }", "fn(value) { u64 copy = *value; copy }");
                assert_ne!(uncertified, text);
                assert!(emit(&uncertified).expect_err("an uncertified call cannot borrow and forward the receipt")
                    .contains("aggregate owning receipt has an unproved checked loan"));
            }
        }
    }
}

#[test]
fn structured_recursive_base_can_transfer_its_branch_local_allocation() {
    let app = source("workbench", "src/structured_local_base.w");
    let original = include_str!("fixtures/structured-named-factory.w");
    let (_, rest) = original.split_once("Packet(u64) make_alt = fn(length) {").unwrap();
    let (local, _) = rest.split_once("\n};").unwrap();
    let before = original.split_once("Packet(u64) make_alt = fn(length) {").unwrap().0;
    let after = rest.split_once("\n};").unwrap().1;
    let text = format!("{before}{after}").replace("Packet selected = make_alt(length); selected", local);
    assert!(!text.contains("make_alt"));
    let all_local = include_str!("fixtures/structured-local-factory.w");
    let bind_result = |source: &str, first_condition: &str| {
        let bound = source.replacen(first_condition, &first_condition.replacen("if", "Packet chosen = if", 1), 1)
            .replacen("\n    }\n};\nu64(u64, bool) drive", "\n    };\n    chosen\n};\nu64(u64, bool) drive", 1);
        assert_eq!(bound.matches("Packet chosen = if").count(), 1);
        assert_eq!(bound.matches("\n    chosen\n").count(), 1);
        bound
    };
    let bound_recursive = bind_result(&text, "    if (depth == 0)");
    let bound_all_local = bind_result(all_local, "    if (choose");
    for (text, all_local, bound) in [(text.as_str(), false, false), (all_local, true, false),
        (bound_recursive.as_str(), false, true), (bound_all_local.as_str(), true, true)]
    {
        for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
            for project in [false, true] {
                let emit = |text: &str| {
                    let prepared = prepare_scalar_project(vec![(declarations(&app, text), vec![])],
                        vec![app.clone()], ScalarPreparationInputs { target_layout }).unwrap();
                    let build = analyze_scalar_build(&prepared);
                    assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
                    if project { emit_scalar_build_project_llvm(&build) }
                    else { wosy_compiler::emit_scalar_build_single_module_llvm(&build) }.map(|module| module.to_text())
                };
                let ir = emit(text).unwrap_or_else(|error| panic!("{target}/{project}: {error}"));
                let context = Context::create();
                let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
                module.verify().unwrap();
                let symbol = |name: &str| if project { function_with_suffix(&module, name) } else { name.to_owned() };
                let factory = module.get_function(&symbol("factory")).unwrap();
                let mut bases = Vec::new();
                let mut released = Vec::new();
                let mut merged = Vec::new();
                let mut committed = 0;
                for row in factory.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                    let arg = |slot| row.get_operand(slot).unwrap().value().unwrap();
                    if row.get_opcode() == InstructionOpcode::Phi {
                        merged.extend((0..row.get_num_operands()).filter_map(|n| row.get_operand(n)?.value()));
                    }
                    if row.get_opcode() != InstructionOpcode::Call { continue; }
                    let call = CallSiteValue::try_from(row).unwrap();
                    let Some(callee) = call.get_called_fn_value() else { continue };
                    assert!(!all_local || callee != factory, "all-local case must not use a recursive call");
                    match callee.get_name().to_str().unwrap() {
                        "__wosy_core_alloc" => bases.push(call.try_as_basic_value().basic().unwrap()),
                        "__wosy_core_free" => released.push(arg(0)),
                        name if name.starts_with("llvm.memmove.") && arg(0) == factory.get_last_param().unwrap() => committed += 1,
                        _ => {}
                    }
                }
                assert_eq!(bases.len(), if all_local { 2 } else { 1 }, "{target}/{project}: {ir}");
                assert_eq!(released.len(), if all_local { 0 } else { 1 }, "{target}/{project}: {ir}");
                assert!(bases.iter().all(|base| merged.contains(base) && !released.contains(base)));
                assert_eq!(committed, 2, "{target}/{project}: both named arms write the destination");
                let drive = module.get_function(&symbol("drive")).unwrap();
                let mut received = None;
                let mut caller_frees = Vec::new();
                for row in drive.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                    if row.get_opcode() != InstructionOpcode::Call { continue; }
                    let call = CallSiteValue::try_from(row).unwrap();
                    let Some(callee) = call.get_called_fn_value() else { continue };
                    if callee == factory {
                        assert!(received.replace(call.try_as_basic_value().basic().unwrap()).is_none());
                    } else if callee.get_name().to_str().unwrap() == "__wosy_core_free" {
                        caller_frees.push(row.get_operand(0).unwrap().value().unwrap());
                    }
                }
                assert_eq!(caller_frees, [received.expect("caller receives factory result")], "{target}/{project}: {ir}");
                if let Some(out) = std::env::var_os("WOSY_NAMED_FACTORY_IR_DIR") {
                    let route = match (all_local, project) {
                        (true, true) => "all-local-project", (true, false) => "all-local-single",
                        (false, true) => "local-project", (false, false) => "local-single",
                    };
                    let route = if bound { format!("bound-{route}") } else { route.to_owned() };
                    let out = std::path::PathBuf::from(out).join(route);
                    std::fs::create_dir_all(&out).unwrap();
                    let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                    for name in ["case_zero", "case_two", "case_three"] {
                        witness.push_str(&format!("\ndefine i64 @wosy_{name}() {{\nentry:\n  %v = call i64 @{}()\n  ret i64 %v\n}}\n", symbol(name)));
                    }
                    std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
                }
                if bound {
                    let interrupted = text.replace("\n    chosen\n", "\n    chosen.length;\n    chosen\n");
                    assert_ne!(interrupted, text);
                    assert!(emit(&interrupted).expect_err("the conditional binding must be immediately returned")
                        .contains("structured aggregate return is not closed on every result path"));
                }
                let plain = if all_local {
                    text.replacen("\n        packet\n",
                        "\n        Packet plain = { .data = null; .length = packet.length; };\n        plain\n", 1)
                } else {
                    text.replace(local, &local.replace("    packet",
                        "    Packet plain = { .data = null; .length = packet.length; };\n    plain"))
                };
                assert_ne!(plain, text);
                assert!(emit(&plain).expect_err("plain descriptor cannot claim the branch allocation")
                    .contains("structured aggregate return is not closed on every result path"));
            }
        }
    }
}

#[test]
fn lexical_conditional_owner_choice_releases_selected_original_after_read() {
    let app = source("workbench", "src/local_receipt_choice.w");
    let text = include_str!("fixtures/structured-local-choice.w");
    let consumed = text.replace("u64(u64, bool) drive", "u64(Packet) consume = fn(packet) { packet.length };\nu64(u64, bool) drive")
        .replace("    chosen.length", "    consume(chosen)");
    assert_ne!(consumed, text);
    let recommit = |source: &str, endpoint: &str| source
        .replace("u64(u64, bool) drive",
            "Packet(u64, Packet, bool) first_relay = fn(prefix, packet, toggle) { prefix; toggle; packet };\nPacket(Packet) last_relay = fn(packet) { packet };\nu64(u64, bool) drive")
        .replace(endpoint, &format!("Packet moved = first_relay(depth, chosen, choose);\n    Packet returned = last_relay(moved);\n    {}", endpoint.replace("chosen", "returned")));
    let recommitted_release = recommit(text, "chosen.length");
    let recommitted_consume = recommit(&consumed, "consume(chosen)");
    assert_ne!(recommitted_release, text);
    assert_ne!(recommitted_consume, consumed);
    let coexisting = |source: &str| source
        .replace("u64(u64, bool) drive",
            "Packet(u64) make_neighbor = fn(length) { u8[length] backing; backing[0] = 39; *?u8 data = null; unsafe { data = &?backing[0]; }; Packet packet = { .data = data; .length = length; }; packet };\nu64(u64, bool) drive")
        .replace("    Packet moved = first_relay",
            "    Packet neighbor = make_neighbor(7);\n    neighbor.length;\n    Packet moved = first_relay");
    let sibling_released = coexisting(&recommitted_release);
    let sibling_and_transferred = coexisting(&recommitted_consume);
    assert_ne!(sibling_released, recommitted_release);
    assert_ne!(sibling_and_transferred, recommitted_consume);
    let borrowed_then_consumed = consumed.replace("u64(Packet) consume",
        "u64(*u64) read_selected = fn(view) { *view };\nu64(Packet) consume")
        .replace("    consume(chosen)", "    read_selected(&chosen.length);\n    consume(chosen)");
    assert_ne!(borrowed_then_consumed, consumed);
    let saved_then_consumed = borrowed_then_consumed
        .replace("    read_selected(&chosen.length);\n    consume(chosen)",
            "    u64 observed = read_selected(&chosen.length);\n    consume(chosen) + observed")
        .replace("drive(0, false) }", "if (drive(0, false) == 24) { 12 } else { 0 } }")
        .replace("drive(2, true) }", "if (drive(2, true) == 4) { 2 } else { 0 } }")
        .replace("drive(3, true) }", "if (drive(3, true) == 24) { 12 } else { 0 } }");
    assert_ne!(saved_then_consumed, borrowed_then_consumed);
    let read_recommitted_release = recommitted_release
        .replace("u64(u64, bool) drive", "u64(*Packet) read_selected = fn(view) { (*view).length };\nu64(u64, bool) drive")
        .replace("    returned.length", "    read_selected(&returned)");
    let read_recommitted_consume = recommit(&saved_then_consumed, "u64 observed = read_selected(&chosen.length)")
        .replace("consume(chosen) + observed", "consume(returned) + observed");
    assert_ne!(read_recommitted_release, recommitted_release);
    assert_ne!(read_recommitted_consume, saved_then_consumed);
    let interleaved_release = read_recommitted_release
        .replace("    Packet moved = first_relay", "    u64 prior = read_selected(&chosen);\n    Packet moved = first_relay")
        .replace("    read_selected(&returned)", "    u64 subsequent = read_selected(&returned);\n    prior + subsequent")
        .replace("drive(0, false) }", "if (drive(0, false) == 24) { 12 } else { 0 } }")
        .replace("drive(2, true) }", "if (drive(2, true) == 4) { 2 } else { 0 } }")
        .replace("drive(3, true) }", "if (drive(3, true) == 24) { 12 } else { 0 } }");
    let interleaved_consume = read_recommitted_consume
        .replace("    Packet moved = first_relay", "    u64 prior = read_selected(&chosen.length);\n    Packet moved = first_relay")
        .replace("consume(returned) + observed", "consume(returned) + (prior + observed)")
        .replace("== 24", "== 36").replace("== 4) { 2", "== 6) { 2");
    assert_ne!(interleaved_release, read_recommitted_release);
    assert_ne!(interleaved_consume, read_recommitted_consume);
    let forwarding = |consume: &str| saved_then_consumed.replace(
        "u64(Packet) consume = fn(packet) { packet.length };",
        &format!("u64(Packet) terminal = fn(packet) {{ packet.length }};\n\
                  u64(Packet) forward = fn(packet) {{ terminal(packet) }};\n\
                  u64(Packet) consume = fn(packet) {{ {consume} }};"),
    );
    let through_calls = forwarding("forward(packet)");
    let through_arms = forwarding("if (packet.length == 2) { terminal(packet) } else { forward(packet) }");
    assert_ne!(through_calls, saved_then_consumed);
    assert_ne!(through_arms, saved_then_consumed);
    let middle_slot = saved_then_consumed.replace(
        "u64(Packet) consume = fn(packet) { packet.length };",
        "u64(u64, Packet, u64) terminal = fn(left, packet, right) { packet.length + left + right };\n\
         u64(u64, Packet, u64) forward = fn(left, packet, right) { terminal(left, packet, right) };\n\
         u64(u64, Packet, u64) consume = fn(left, packet, right) { forward(left, packet, right) };",
    ).replace("consume(chosen) + observed", "consume(1, chosen, 2) + observed")
        .replace("== 24", "== 27").replace("== 4) { 2", "== 7) { 2");
    assert_ne!(middle_slot, saved_then_consumed);
    let nested_relays = middle_slot.replace(
        "u64(u64, Packet, u64) consume = fn(left, packet, right) { forward(left, packet, right) };",
        "u64(u64, Packet, u64) dispatch = fn(left, packet, right) {\n\
            if (left == 1) { terminal(left, packet, right) } else { forward(left, packet, right) }\n\
         };\n\
         u64(Packet) consume = fn(packet) {\n\
            if (packet.length == 2) { dispatch(1, packet, 2) } else { dispatch(2, packet, 1) }\n\
         };",
    ).replace("consume(1, chosen, 2)", "consume(chosen)");
    assert_ne!(nested_relays, middle_slot);
    let multiple_then_consumed = saved_then_consumed
        .replace("u64(*u64) read_selected", "u64(*Packet) read_whole = fn(view) { (*view).length };\nu64(*u64) read_selected")
        .replace("    u64 observed = read_selected", "    read_whole(&chosen);\n    u64 observed = read_selected");
    assert_ne!(multiple_then_consumed, saved_then_consumed);
    let saved_then_released = multiple_then_consumed
        .replace("u64(Packet) consume = fn(packet) { packet.length };\n", "")
        .replace("consume(chosen) + observed", "observed")
        .replace("if (drive(0, false) == 24) { 12 } else { 0 }", "drive(0, false)")
        .replace("if (drive(2, true) == 4) { 2 } else { 0 }", "drive(2, true)")
        .replace("if (drive(3, true) == 24) { 12 } else { 0 }", "drive(3, true)");
    assert_ne!(saved_then_released, multiple_then_consumed);
    let computed_then_released = saved_then_released
        .replace("    observed\n", "    (observed + 3) * 2\n")
        .replace("drive(0, false) }", "if (drive(0, false) == 30) { 12 } else { 0 } }")
        .replace("drive(2, true) }", "if (drive(2, true) == 10) { 2 } else { 0 } }")
        .replace("drive(3, true) }", "if (drive(3, true) == 30) { 12 } else { 0 } }");
    assert_ne!(computed_then_released, saved_then_released);
    let updated_then_consumed = saved_then_consumed
        .replace("    u64 observed = read_selected", "    chosen.length = 5;\n    u64 observed = read_selected")
        .replace("== 24", "== 10").replace("== 4) { 2", "== 10) { 2");
    assert_ne!(updated_then_consumed, saved_then_consumed);
    let temporary = consumed.replace("    Packet chosen = if", "    consume(if")
        .replace("else { make_long(2) };\n    consume(chosen)", "else { make_long(2) })");
    assert_ne!(temporary, consumed);
    assert!(!temporary.contains("chosen"));
    let borrowed = text.replace("u64(u64, bool) drive", "u64(*u64) read_selected = fn(view) { *view };\nu64(u64, bool) drive")
        .replace("    chosen.length", "    read_selected(&chosen.length)");
    let named_borrow = text.replace("u64(u64, bool) drive", "u64(*Packet) read_selected = fn(view) { (*view).length };\nu64(u64, bool) drive")
        .replace("    chosen.length", "    *Packet view = &chosen;\n    read_selected(view)");
    assert_ne!(borrowed, text);
    assert_ne!(named_borrow, text);
    let nested = |source: &str| {
        let (_, long) = source.split_once("Packet(u64) make_long = fn(length) {").unwrap();
        let (body, _) = long.split_once("\n};").unwrap();
        let additional = format!("Packet(u64) make_later = fn(length) {{{body}\n}};\nu64(u64, bool) drive");
        let changed = source.replacen("u64(u64, bool) drive", &additional, 1).replacen(
            "else { make_long(2) }", "else { if (depth == 0) { make_long(2) } else { make_later(2) } }", 1);
        assert_eq!(changed.matches("make_later").count(), 2);
        changed
    };
    let nested_temporary = nested(&temporary);
    let nested_borrow = nested(&named_borrow);
    for (text, use_site) in [(text, "choice"), (consumed.as_str(), "consume"),
        (temporary.as_str(), "consume-temporary"), (borrowed.as_str(), "borrow"),
        (recommitted_release.as_str(), "release-after-recommit"),
        (recommitted_consume.as_str(), "consume-after-recommit"),
        (sibling_released.as_str(), "release-with-sibling-recommit"),
        (sibling_and_transferred.as_str(), "consume-with-sibling-recommit"),
        (read_recommitted_release.as_str(), "release-after-read-recommit"),
        (read_recommitted_consume.as_str(), "consume-after-read-recommit"),
        (interleaved_release.as_str(), "release-interleaved-read-recommit"),
        (interleaved_consume.as_str(), "consume-interleaved-read-recommit"),
        (borrowed_then_consumed.as_str(), "consume-after-borrow"),
        (saved_then_consumed.as_str(), "consume-after-saved-borrow"),
        (through_calls.as_str(), "consume-after-forwarded-borrow"),
        (through_arms.as_str(), "consume-after-exhaustive-borrow"),
        (middle_slot.as_str(), "consume-through-middle-slot"),
        (nested_relays.as_str(), "consume-through-exhaustive-relays"),
        (multiple_then_consumed.as_str(), "consume-after-multiple-borrows"),
        (saved_then_released.as_str(), "release-after-saved-borrows"),
        (computed_then_released.as_str(), "release-after-scalar-continuation"),
        (updated_then_consumed.as_str(), "consume-after-metadata-write"),
        (named_borrow.as_str(), "named-borrow"), (nested_temporary.as_str(), "nested-consume-temporary"),
        (nested_borrow.as_str(), "nested-named-borrow")]
    {
        let nested = use_site.starts_with("nested-");
        let base_use = use_site.strip_prefix("nested-").unwrap_or(use_site);
        let consuming = base_use.starts_with("consume");
        let recommitting = base_use.ends_with("-recommit");
        let sibling = base_use.contains("-with-sibling-");
        let reading_recommit = base_use.ends_with("-read-recommit");
        let interleaved = base_use.contains("-interleaved-");
        let releases_saved = matches!(base_use, "release-after-saved-borrows" | "release-after-scalar-continuation");
        let multiple = releases_saved || base_use == "consume-after-multiple-borrows";
        let updates_metadata = base_use == "consume-after-metadata-write";
        let exhaustive = base_use == "consume-after-exhaustive-borrow";
        let middle_slot = base_use == "consume-through-middle-slot";
        let nested_relays = base_use == "consume-through-exhaustive-relays";
        let forwarding = exhaustive || middle_slot || nested_relays || base_use == "consume-after-forwarded-borrow";
        let borrowing = reading_recommit || multiple || updates_metadata || forwarding
            || matches!(base_use, "borrow" | "named-borrow" | "consume-after-borrow" | "consume-after-saved-borrow");
        for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
            for project in [false, true] {
                let emit = |text: &str| {
                    let prepared = prepare_scalar_project(vec![(declarations(&app, text), vec![])],
                        vec![app.clone()], ScalarPreparationInputs { target_layout }).unwrap();
                    let build = analyze_scalar_build(&prepared);
                    assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
                    if project { emit_scalar_build_project_llvm(&build) }
                    else { wosy_compiler::emit_scalar_build_single_module_llvm(&build) }.map(|module| module.to_text())
                };
                let ir = emit(text).unwrap_or_else(|error| panic!("{use_site}/{target}/{project}: {error}"));
                let context = Context::create();
                let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
                module.verify().unwrap();
                let symbol = |name: &str| if project { function_with_suffix(&module, name) } else { name.to_owned() };
                let find = |name| module.get_function(&symbol(name)).unwrap();
                let drive = find("drive");
                assert_eq!(drive.count_params(), 2, "lexical choice introduces no hidden result ABI");
                let mut producers = vec![find("make_short"), find("make_long")];
                if nested { producers.push(find("make_later")); }
                let consumer = consuming.then(|| find("consume"));
                let sibling_factory = sibling.then(|| find("make_neighbor"));
                let mut sibling_receipt = None;
                let relays = recommitting.then(|| [find("first_relay"), find("last_relay")]);
                if let Some([first, last]) = relays {
                    for (relay, slot) in [(first, 1), (last, 0)] {
                        let rows: Vec<_> = relay.get_basic_blocks().into_iter()
                            .flat_map(|block| block.get_instructions()).collect();
                        let [returned] = rows.as_slice() else { panic!("{ir}") };
                        assert_eq!(returned.get_opcode(), InstructionOpcode::Return);
                        assert_eq!(returned.get_operand(0).unwrap().value(), relay.get_nth_param(slot));
                    }
                }
                let mut recommitted = Vec::new();
                let reader = borrowing.then(|| find("read_selected"));
                let whole_reader = multiple.then(|| find("read_whole"));
                let mut expected_readers = whole_reader.into_iter()
                    .chain(reader.filter(|_| interleaved)).chain(reader);
                let mut reader_seen = false;
                let mut transfers = Vec::new();
                let mut writes = Vec::new();
                let mut merges = Vec::new();
                let mut reads = Vec::new();
                let mut released = Vec::new();
                for row in drive.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                    let arg = |slot| row.get_operand(slot).unwrap().value().unwrap();
                    if row.get_opcode() == InstructionOpcode::Phi && row.to_string().contains("phi ptr") {
                        let incoming = (0..row.get_num_operands()).filter_map(|n| row.get_operand(n)?.value()).collect::<Vec<_>>();
                        merges.push((inkwell::values::PhiValue::try_from(row).unwrap().as_basic_value(), incoming));
                    }
                    if row.get_opcode() == InstructionOpcode::GetElementPtr {
                        reads.push(arg(0));
                    }
                    if row.get_opcode() != InstructionOpcode::Call { continue; }
                    let call = CallSiteValue::try_from(row).unwrap();
                    let Some(callee) = call.get_called_fn_value() else { continue };
                    if producers.contains(&callee) {
                        writes.push((callee, arg(call.count_arguments() - 1), call.try_as_basic_value().basic().unwrap()));
                    } else if Some(callee) == sibling_factory {
                        let base = call.try_as_basic_value().basic().unwrap();
                        assert!(sibling_receipt.replace(base).is_none());
                        assert!(recommitted.is_empty(), "sibling is born before receipt migration");
                    } else if relays.is_some_and(|relays| relays.contains(&callee)) {
                        assert_eq!(call.count_arguments(), if Some(callee) == relays.map(|[first, _]| first) { 3 } else { 1 });
                        recommitted.push(callee);
                    } else if Some(callee) == consumer {
                        assert!(!recommitting || recommitted.len() == 2, "both identity returns precede terminal transfer");
                        assert!(!borrowing || reader_seen, "the certified read precedes sole owner transfer");
                        if middle_slot {
                            assert_eq!(call.count_arguments(), 4);
                            assert_eq!(arg(0).into_int_value().get_zero_extended_constant(), Some(1));
                            assert_eq!(arg(2).into_int_value().get_zero_extended_constant(), Some(2));
                            transfers.push((arg(1), arg(3)));
                        } else {
                            assert_eq!(call.count_arguments(), 2);
                            transfers.push((arg(0), arg(1)));
                        }
                    } else if Some(callee) == reader || Some(callee) == whole_reader {
                        assert_eq!(expected_readers.next(), Some(callee), "every authored loan is observed in order");
                        if recommitting {
                            let expected_relays = if interleaved && !reader_seen { 0 } else { 2 };
                            assert_eq!(recommitted.len(), expected_relays, "each read must be on its exact side of the relay chain");
                        }
                        assert_eq!(call.count_arguments(), 1, "a reader never receives the owning sidecar");
                        assert_eq!(arg(0).into_int_value().get_type().get_bit_width(), target_layout.pointer_size as u32 * 8);
                        reader_seen = Some(callee) == reader;
                    } else if callee.get_name().to_str().unwrap() == "__wosy_core_free" {
                        assert!(!recommitting || recommitted.len() == 2, "both identity returns precede lexical release");
                        assert!(!borrowing || reader_seen, "the shared loan must end before release");
                        released.push(arg(0));
                    }
                }
                assert!(recommitted.iter().copied().eq(relays.into_iter().flatten()), "emit the exact relay chain once");
                assert!(expected_readers.next().is_none(), "all authored observations must be emitted");
                assert_eq!(writes.len(), producers.len(), "one call per exact leaf");
                let descriptor = writes[0].1;
                assert!(writes.iter().all(|&(_, slot, _)| slot == descriptor), "all arms share descriptor storage");
                assert!(producers.iter().all(|producer| writes.iter().any(|(callee, _, _)| callee == producer)));
                let selected = if consuming { transfers.first().expect("owner transfer").1 }
                    else { *released.last().expect("lexical release") };
                assert_ne!(selected, descriptor, "descriptor and backing must remain distinct");
                assert_eq!(sibling_receipt.is_some(), sibling);
                assert_ne!(sibling_receipt, Some(selected), "sibling and selected receipts are independent");
                assert_eq!(merges.len(), producers.len() - 1);
                let mut pending = vec![selected];
                let mut leaf_bases = Vec::new();
                let mut seen = Vec::new();
                while let Some(value) = pending.pop() {
                    assert!(!seen.contains(&value), "backing phi tree must be acyclic");
                    seen.push(value);
                    if let Some((_, incoming)) = merges.iter().find(|(phi, _)| *phi == value) {
                        assert_eq!(incoming.len(), 2);
                        pending.extend(incoming.iter().copied());
                    } else {
                        leaf_bases.push(value);
                    }
                }
                assert_eq!(leaf_bases.len(), writes.len());
                assert!(writes.iter().all(|&(_, _, base)| leaf_bases.contains(&base)));
                if let Some(consumer) = consumer {
                    if borrowing {
                        assert!(reader_seen);
                        if !recommitting {
                            assert!(reads.contains(&descriptor), "the read must borrow the descriptor handed to consumer");
                        }
                    }
                    assert!(released.iter().copied().eq(sibling_receipt),
                        "the caller releases only the coexisting receipt when the selected owner transfers");
                    if recommitting {
                        assert_eq!(transfers.len(), 1, "only the final receipt may transfer");
                        assert_ne!(transfers[0].0, selected, "the returned descriptor remains distinct from its backing");
                    } else {
                        assert_eq!(transfers, [(descriptor, selected)], "pass the descriptor and its independent backing");
                    }
                    let frees = |function: inkwell::values::FunctionValue<'_>| function.get_basic_blocks()
                        .into_iter().flat_map(|block| block.get_instructions()).filter(|row| {
                            let Ok(call) = CallSiteValue::try_from(*row) else { return false };
                            let Some(target) = call.get_called_fn_value() else { return false };
                            if target.get_name().to_str().unwrap() != "__wosy_core_free" { return false; }
                            assert_eq!(row.get_operand(0).unwrap().value().unwrap(), function.get_last_param().unwrap());
                            true
                        }).count();
                    if forwarding {
                        let middle = find("forward");
                        let terminal = find("terminal");
                        let dispatch = nested_relays.then(|| find("dispatch"));
                        let forwarded = |function: inkwell::values::FunctionValue<'_>| {
                            let mut targets = Vec::new();
                            for row in function.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                                if row.get_opcode() != InstructionOpcode::Call { continue; }
                                let call = CallSiteValue::try_from(row).unwrap();
                                let target = call.get_called_fn_value().unwrap();
                                if target == middle || target == terminal || Some(target) == dispatch {
                                    assert_eq!(call.count_arguments(), if middle_slot || nested_relays { 4 } else { 2 });
                                    assert_eq!(row.get_operand(call.count_arguments() - 1).unwrap().value().unwrap(),
                                        function.get_last_param().unwrap());
                                    targets.push(if target == middle { "forward" }
                                        else if target == terminal { "terminal" } else { "dispatch" });
                                } else {
                                    assert!(matches!(target.get_name().to_str().unwrap(),
                                        "llvm.memmove.p0.p0.i32" | "llvm.memmove.p0.p0.i64"));
                                }
                            }
                            targets
                        };
                        assert_eq!(frees(consumer), 0);
                        assert_eq!(frees(middle), 0);
                        assert_eq!(frees(terminal), 1);
                        assert_eq!(forwarded(middle), ["terminal"]);
                        if let Some(dispatch) = dispatch {
                            assert_eq!(frees(dispatch), 0);
                            assert_eq!(forwarded(consumer), ["dispatch", "dispatch"]);
                            assert_eq!(forwarded(dispatch), ["terminal", "forward"]);
                        } else {
                            assert_eq!(forwarded(consumer), if exhaustive { vec!["terminal", "forward"] } else { vec!["forward"] });
                        }
                    } else {
                        assert_eq!(frees(consumer), 1);
                    }
                } else {
                    if borrowing {
                        assert!(reader_seen);
                        if base_use == "borrow" || releases_saved {
                            assert!(reads.contains(&descriptor), "field loan must borrow from the joined descriptor slot");
                        }
                    } else if recommitting {
                        assert!(!reads.is_empty(), "observe the recommitted descriptor");
                    } else {
                        assert!(reads.contains(&descriptor), "final field observation must use that slot");
                    }
                    let ordered = sibling_receipt.into_iter().chain([selected]);
                    assert!(released.iter().copied().eq(ordered), "release original backings in reverse birth order");
                }
                if let Some(out) = std::env::var_os("WOSY_NAMED_FACTORY_IR_DIR") {
                    let route = if project { "project" } else { "single" };
                    let out = std::path::PathBuf::from(out).join(format!("lexical-{use_site}-{route}"));
                    std::fs::create_dir_all(&out).unwrap();
                    let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                    for name in ["case_zero", "case_two", "case_three"] {
                        witness.push_str(&format!("\ndefine i64 @wosy_{name}() {{\nentry:\n  %v = call i64 @{}()\n  ret i64 %v\n}}\n", symbol(name)));
                    }
                    std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
                }
                if consuming {
                    if borrowing {
                        let uncertified = text.replace("{ *view }", "{ u64 observed = *view; observed }");
                        assert_ne!(uncertified, text);
                        assert!(emit(&uncertified).expect_err("the pre-transfer loan needs exact nonescape authority")
                            .contains("aggregate owning call has no proved endpoint"));
                    }
                    if middle_slot {
                        let opaque = text.replace("u64(u64, Packet, u64) terminal",
                            "u64(u64) companion = fn(value) { value };\nu64(u64, Packet, u64) terminal")
                            .replace("consume(1, chosen, 2)", "consume(companion(1), chosen, 2)");
                        assert_ne!(opaque, text);
                        assert!(emit(&opaque).expect_err("nontrivial companion effects are outside the transfer corridor")
                            .contains("aggregate owning call has no proved endpoint"));
                    }
                    if updates_metadata {
                        let wrong_target = text.replace("chosen.length = 5;", "chosen.data = null;");
                        assert_ne!(wrong_target, text);
                        assert!(emit(&wrong_target).expect_err("backing address rewrites cannot preserve the owning corridor")
                            .contains("aggregate owning call has no proved endpoint"));
                    }
                    if base_use == "consume-after-saved-borrow" {
                        let wrong_suffix = text.replace("consume(chosen) + observed", "consume(chosen) - observed");
                        assert_ne!(wrong_suffix, text);
                        assert!(emit(&wrong_suffix).expect_err("only the exact ordinary scalar suffix is in this corridor")
                            .contains("aggregate owning call has no proved endpoint"));
                    }
                    if multiple {
                        let invalid_first = text.replace("{ (*view).length }", "{ u64 local = (*view).length; local }");
                        assert_ne!(invalid_first, text);
                        assert!(emit(&invalid_first).expect_err("all pre-transfer loans require exact authority")
                            .contains("aggregate owning call has no proved endpoint"));
                        let excess = text.replace("    read_whole(&chosen);",
                            &"    read_whole(&chosen);\n".repeat(3));
                        assert_ne!(excess, text);
                        let excess = emit(&excess).expect("certified observations have no fixed count limit");
                        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(excess.as_bytes(), target)).unwrap();
                        module.verify().unwrap();
                        let selected = module.get_function(&symbol("drive")).unwrap();
                        let calls: Vec<_> = selected.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                            .filter(|row| row.get_opcode() == InstructionOpcode::Call)
                            .filter_map(|row| CallSiteValue::try_from(row).ok()?.get_called_fn_value()).collect();
                        let whole = symbol("read_whole");
                        let consume = symbol("consume");
                        let end = calls.iter().position(|callee| callee.get_name().to_str().ok() == Some(&consume)).unwrap();
                        assert_eq!(calls[..end].iter().filter(|callee| callee.get_name().to_str().ok() == Some(&whole)).count(), 3);
                        assert!(!calls[end..].iter().any(|callee| callee.get_name().to_str().ok() == Some(&whole)));
                    }
                    if use_site == "consume" {
                        let cycle = text.replace("u64(Packet) consume = fn(packet) { packet.length };",
                            "u64(Packet) terminal = fn(packet) { consume(packet) };\nu64(Packet) consume = fn(packet) { terminal(packet) };");
                        assert_ne!(cycle, text);
                        assert!(emit(&cycle).expect_err("the joined owner must ground in a terminal release")
                            .contains("aggregate owning formal transfer does not reach a proved release"));
                    }
                } else if borrowing {
                    if releases_saved {
                        let result = if base_use == "release-after-scalar-continuation" {
                            "    (observed + 3) * 2\n"
                        } else { "    observed\n" };
                        let wrong = text.replace(result, "    chosen.length + observed\n");
                        assert_ne!(wrong, text);
                        assert!(emit(&wrong).expect_err("only the exact saved scalar survives the selected owner")
                            .contains("aggregate owning call has no proved endpoint"));
                    }
                    let uncertified = text.replace("{ *view }", "{ u64 seen = *view; seen }")
                        .replace("{ (*view).length }", "{ u64 seen = (*view).length; seen }");
                    assert_ne!(uncertified, text);
                    assert!(emit(&uncertified).expect_err("only a certified noescape reader may borrow the joined owner")
                        .contains("aggregate owning call has no proved endpoint"));
                } else {
                    let holder = if recommitting { "returned" } else { "chosen" };
                    let extra = text.replace(&format!("    {holder}.length\n"),
                        &format!("    u64 observed = {holder}.length;\n    observed\n"));
                    assert_ne!(extra, text);
                    assert!(emit(&extra).expect_err("the extra binding is outside the exact observation-and-release corridor")
                        .contains("aggregate owning call has no proved endpoint"));
                    fn choice_tree(low: u64, high: u64) -> String {
                        if high - low == 1 { return "make_long(2)".to_owned(); }
                        let split = (low + high) / 2;
                        let low = choice_tree(low, split);
                        let high = choice_tree(split, high);
                        format!("if (depth < {split}) {{ {low} }} else {{ {high} }}")
                    }
                    if !recommitting {
                        let many = text.replace("else { make_long(2) }", &format!("else {{ {} }}", choice_tree(0, 32)));
                        assert_eq!(many.matches("make_long(2)").count(), 32);
                        let many = emit(&many).expect("the number of compatible owning leaves is not a proof limit");
                        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(many.as_bytes(), target)).unwrap();
                        module.verify().unwrap();
                        let selected = module.get_function(&symbol("drive")).unwrap();
                        let instructions = selected.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions());
                        let mut owners = 0;
                        let mut frees = 0;
                        for row in instructions.filter(|row| row.get_opcode() == InstructionOpcode::Call) {
                            let Some(callee) = CallSiteValue::try_from(row).unwrap().get_called_fn_value() else { continue; };
                            let name = callee.get_name().to_str().unwrap();
                            if name == symbol("make_short") || name == symbol("make_long") { owners += 1; }
                            if name == "__wosy_core_free" { frees += 1; }
                        }
                        assert_eq!((owners, frees), (33, 1), "{target}: every leaf reaches the single selected cleanup");
                    }
                }
            }
        }
    }
}

#[test]
fn d0024_recursive_ownership_preserves_live_holders_and_carried_owner() {
    let app = source("workbench", "src/d0024_recursive_ownership.w");
    let text = include_str!("fixtures/d0024-recursive-ownership.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|error| panic!("{target}: {error}")).to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let frame = function_with_suffix(&module, "frame");
        let reader = function_with_suffix(&module, "read_selected");
        let carry = function_with_suffix(&module, "carry");
        let witness = function_with_suffix(&module, "carry_witness");
        let frame_calls = direct_calls(&module, &frame);
        assert!(frame_calls.contains(&frame) && frame_calls.contains(&reader), "{target}: {ir}");
        let frame_fn = module.get_function(&frame).unwrap();
        let allocation_call = frame_fn.get_basic_blocks().into_iter()
            .flat_map(|block| block.get_instructions())
            .filter(|row| row.get_opcode() == InstructionOpcode::Call)
            .map(|row| CallSiteValue::try_from(row).unwrap())
            .find(|call| call.get_called_fn_value().unwrap().get_name().to_bytes() == b"__wosy_core_alloc")
            .expect("frame allocation");
        let original_frame = allocation_call.try_as_basic_value().basic().unwrap();
        let mut checked_order = false;
        for block in frame_fn.get_basic_blocks() {
            let mut stage = 0;
            for row in block.get_instructions().filter(|row| row.get_opcode() == InstructionOpcode::Call) {
                let call = CallSiteValue::try_from(row).unwrap();
                let callee = call.get_called_fn_value().unwrap();
                match callee.get_name().to_str().unwrap() {
                    name if name == frame => { assert_eq!(stage, 0, "{target}: {ir}"); stage = 1; }
                    name if name == reader => { assert_eq!(stage, 1, "{target}: {ir}"); stage = 2; }
                    "__wosy_core_free" => {
                        assert_eq!(stage, 2, "{target}: {ir}");
                        assert_eq!(row.get_operand(0).unwrap().value(), Some(original_frame), "{target}: {ir}");
                        checked_order = true;
                    }
                    _ => {}
                }
            }
        }
        assert!(checked_order, "{target}: {ir}");
        let owned_calls = |name: &str, runtime: &str| direct_calls(&module, name).iter()
            .filter(|call| call.as_str() == runtime).count();
        for runtime in ["__wosy_core_alloc", "__wosy_core_free"] {
            assert_eq!(owned_calls(&frame, runtime), 1, "{target}: {ir}");
            assert_eq!(owned_calls(&carry, runtime), 0, "{target}: {ir}");
            assert_eq!(owned_calls(&witness, runtime), 1, "{target}: {ir}");
        }
        assert!(direct_calls(&module, &carry).contains(&carry), "{target}: {ir}");
        assert!(direct_calls(&module, &witness).contains(&carry), "{target}: {ir}");

        if let Some(out) = std::env::var_os("WOSY_D0024_OWNERSHIP_IR_DIR") {
            let mut ir = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["frame_zero", "frame_two", "frame_three", "carry_zero", "carry_two", "carry_three"] {
                let symbol = function_with_suffix(&module, name);
                ir.push_str(&format!(
                    "\ndefine i8 @wosy_{name}() {{\nentry:\n  %result = call i8 @{symbol}()\n  ret i8 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), ir).unwrap();
        }
    }
}

#[test]
fn selected_holder_ends_before_two_independent_owner_recommits() {
    let app = source("workbench", "src/paired_array_handoff.w");
    let text = include_str!("fixtures/paired-array-handoff.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|error| panic!("{target}: {error}")).to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();

        let drive = function_with_suffix(&module, "drive");
        let descend = function_with_suffix(&module, "descend");
        let reader = function_with_suffix(&module, "read_selected");
        let carry = function_with_suffix(&module, "carry");
        let calls = direct_calls(&module, &drive);
        let selected: Vec<_> = calls.iter().filter(|name| [descend.as_str(), reader.as_str(), carry.as_str()]
            .contains(&name.as_str())).map(String::as_str).collect();
        assert_eq!(selected, [descend.as_str(), reader.as_str(), carry.as_str(), carry.as_str()], "{target}: {ir}");
        for runtime in ["__wosy_core_alloc", "__wosy_core_free"] {
            assert_eq!(calls.iter().filter(|name| name.as_str() == runtime).count(), 2, "{target}: {ir}");
            assert!(!direct_calls(&module, &carry).iter().any(|name| name == runtime));
        }
        assert!(direct_calls(&module, &descend).contains(&descend), "{target}: {ir}");
        assert!(direct_calls(&module, &carry).contains(&carry), "{target}: {ir}");

        if let Some(out) = std::env::var_os("WOSY_PAIRED_HANDOFF_IR_DIR") {
            let mut ir = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["choose_left", "choose_right"] {
                let symbol = function_with_suffix(&module, name);
                ir.push_str(&format!(
                    "\ndefine i8 @wosy_{name}() {{\nentry:\n  %result = call i8 @{symbol}()\n  ret i8 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), ir).unwrap();
        }
    }
}

#[test]
fn projected_recursive_holder_retires_only_the_replaced_lane() {
    let app = source("workbench", "src/projected_recursive_holder.w");
    let text = include_str!("fixtures/projected-recursive-holder.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|error| panic!("{target}: {error}")).to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let frame = function_with_suffix(&module, "frame");
        let reader = function_with_suffix(&module, "read_selected");
        let calls = direct_calls(&module, &frame);
        let selected: Vec<_> = calls.iter().map(String::as_str).filter(|name|
            [frame.as_str(), reader.as_str(), "__wosy_core_alloc", "__wosy_core_free"].contains(name)
        ).collect();
        assert_eq!(selected, ["__wosy_core_alloc", frame.as_str(), reader.as_str(),
            reader.as_str(), "__wosy_core_free"], "{target}: {ir}");

        if let Some(out) = std::env::var_os("WOSY_PROJECTED_HOLDER_IR_DIR") {
            let mut ir = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["frame_zero", "frame_two", "frame_three"] {
                let symbol = function_with_suffix(&module, name);
                ir.push_str(&format!(
                    "\ndefine i8 @wosy_{name}() {{\nentry:\n  %result = call i8 @{symbol}()\n  ret i8 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), ir).unwrap();
        }
    }
}

#[test]
fn recursive_fallible_owner_keeps_successful_ancestors_until_their_actual_exit() {
    let app = source("workbench", "src/recursive_fallible_owner.w");
    let text = include_str!("fixtures/recursive-fallible-owner.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|error| panic!("{target}: {error}")).to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let frame = module.get_function(&function_with_suffix(&module, "frame")).unwrap();
        let alloc = module.get_function("__wosy_core_alloc").unwrap();
        let free = module.get_function("__wosy_release_proven_owner").unwrap();
        let mut allocation = None;
        let mut release = None;
        let mut recurses = false;
        for block in frame.get_basic_blocks() {
            for row in block.get_instructions().filter(|row| row.get_opcode() == InstructionOpcode::Call) {
                let call = CallSiteValue::try_from(row).unwrap();
                match call.get_called_fn_value() {
                    Some(callee) if callee == alloc => assert!(allocation.replace(call.try_as_basic_value().basic().unwrap()).is_none()),
                    Some(callee) if callee == free => {
                        assert!(block.get_name().to_str().unwrap().starts_with("fallible.release"));
                        assert!(release.replace(row.get_operand(0).unwrap().value().unwrap()).is_none());
                    }
                    Some(callee) if callee == frame => recurses = true,
                    _ => panic!("{target}: unexpected call in fallible frame: {row}"),
                }
            }
        }
        assert!(allocation.is_some() && recurses, "{target}: {ir}");
        assert_eq!(allocation, release, "{target}: {ir}");

        if let Some(out) = std::env::var_os("WOSY_RECURSIVE_FALLIBLE_IR_DIR") {
            let mut ir = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["no_allocation", "three_frames"] {
                let symbol = function_with_suffix(&module, name);
                ir.push_str(&format!(
                    "\ndefine i64 @wosy_{name}() {{\nentry:\n  %result = call i64 @{symbol}()\n  ret i64 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), ir).unwrap();
        }
    }
}

#[test]
fn local_callable_replacement_selects_only_proved_ordinary_scalar_targets() {
    let app = source("workbench", "src/local_callable_replacement.w");
    let text = include_str!("fixtures/local-callable-replacement.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let emit = |text: &str| {
            let prepared = prepare_scalar_project(
                vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
                ScalarPreparationInputs { target_layout },
            ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
        };
        let ir = emit(text).unwrap_or_else(|error| panic!("{target}: {error}"));
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let apply = module.get_function(&function_with_suffix(&module, "apply")).unwrap();
        let mut calls = 0;
        let mut writes = 0;
        for row in apply.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
            match row.get_opcode() {
                InstructionOpcode::Call => {
                    let call = CallSiteValue::try_from(row).unwrap();
                    assert!(call.get_called_fn_value().is_none(), "{target}: {ir}");
                    assert_eq!(call.count_arguments(), 1);
                    calls += 1;
                }
                InstructionOpcode::Store if row.to_string().contains("store ptr @wosy_fn__") => writes += 1,
                _ => {}
            }
        }
        assert_eq!((calls, writes), (2, 2), "{target}: {ir}");
        if let Some(out) = std::env::var_os("WOSY_LOCAL_CALLABLE_IR_DIR") {
            let mut ir = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["keep", "replace"] {
                let symbol = function_with_suffix(&module, name);
                ir.push_str(&format!(
                    "\ndefine i32 @wosy_{name}() {{\nentry:\n  %result = call i32 @{symbol}()\n  ret i32 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), ir).unwrap();
        }

        let effectful = text.replace("i32(i32) add_nine", "i32 observed_delta = 9;\ni32(i32) add_nine")
            .replace("input + 9", "input + observed_delta");
        let error = emit(&effectful).expect_err("an unclosed call target may not be stored");
        assert!(error.contains("local callable slot requires a proved direct scalar target"), "{target}: {error}");
    }
}

#[test]
fn checked_scalar_reader_keeps_received_owner_live() {
    let app = source("workbench", "src/receipt_field_reader.w");
    let text = include_str!("fixtures/receipt-field-reader.w");
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        for project in [false, true] {
            let emit = |text: &str| {
                let prepared = prepare_scalar_project(vec![(declarations(&app, text), vec![])],
                    vec![app.clone()], ScalarPreparationInputs { target_layout }).unwrap();
                let build = analyze_scalar_build(&prepared);
                assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
                if project { emit_scalar_build_project_llvm(&build) }
                else { wosy_compiler::emit_scalar_build_single_module_llvm(&build) }
                    .map(|module| module.to_text())
            };
            let context = Context::create();
            let immediate = text.replace("    *u64 view = &packet.length;\n    read_length(view)", "    read_length(&packet.length)");
            assert_ne!(immediate, text);
            let symbol = |module: &Module<'_>, name: &str| {
                if project { function_with_suffix(module, name) } else { name.to_owned() }
            };
            let inline_named = text.replace("    read_length(view)", "    *view + 1");
            assert_ne!(inline_named, text);
            let metadata = text.replace("    *u64 view = &packet.length;",
                "    packet.length = 9;\n    *u64 view = &packet.length;");
            assert_ne!(metadata, text);
            for (text, route) in [(text, "named"), (&immediate, "immediate"),
                (&inline_named, "inline-named"), (&metadata, "metadata")]
            {
                let inline = route.starts_with("inline-");
                let ir = emit(text).unwrap_or_else(|error| panic!("{target}/{project}: {error}"));
                let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
                module.verify().unwrap();
                let drive = module.get_function(&symbol(&module, "drive")).unwrap();
                let mut seen = Vec::new();
                let mut owner = None;
                for row in drive.get_basic_blocks().into_iter().flat_map(|b| b.get_instructions()) {
                    if inline && row.get_opcode() == InstructionOpcode::Load
                        && seen == ["allocate"] && row.to_string().contains("load i64,")
                    {
                        seen.push("read");
                    }
                    if route == "metadata" && row.get_opcode() == InstructionOpcode::Store
                        && row.get_operand(0).and_then(|operand| operand.value())
                            .filter(|value| value.is_int_value())
                            .and_then(|value| value.into_int_value().get_zero_extended_constant()) == Some(9)
                    {
                        seen.push("write");
                    }
                    if row.get_opcode() != InstructionOpcode::Call { continue; }
                    let call = CallSiteValue::try_from(row).unwrap();
                    let Some(callee) = call.get_called_fn_value() else { continue };
                    let name = callee.get_name().to_str().unwrap();
                    if name == symbol(&module, "make_packet") {
                        owner = call.try_as_basic_value().basic();
                        seen.push("allocate");
                    } else if name == symbol(&module, "read_length") {
                        assert!(!inline);
                        assert_eq!(call.count_arguments(), 1);
                        seen.push("read");
                    } else if name == "__wosy_core_free" {
                        assert!(owner.is_some());
                        assert_eq!(row.get_operand(0).unwrap().value(), owner);
                        seen.push("release");
                    }
                }
                let expected = if route == "metadata" { vec!["allocate", "write", "read", "release"] }
                    else { vec!["allocate", "read", "release"] };
                assert_eq!(seen, expected, "{target}/{project}: {ir}");
                if let Some(out) = std::env::var_os("WOSY_RECEIPT_FIELD_IR_DIR") {
                    let base = if project { "project" } else { "single" };
                    let out = std::path::PathBuf::from(out).join(
                        if route == "named" { base.to_owned() } else { format!("{route}-{base}") });
                    std::fs::create_dir_all(&out).unwrap();
                    let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                    witness.push_str(&format!("\ndefine i64 @wosy_field_witness() {{\nentry:\n  %v = call i64 @{}()\n  ret i64 %v\n}}\n", symbol(&module, "field_witness")));
                    std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
                }
                if !inline {
                    let uncertified = text.replace("{ *view + 1 }", "{ u64 observed = *view; observed + 1 }");
                    assert!(emit(&uncertified).expect_err("signature alone cannot certify a checked reader")
                        .contains("aggregate owning receipt has an unproved checked loan"));
                }
                if route == "metadata" {
                    let overwrites_backing_view = text.replace("    packet.length = 9;", "    packet.data = null;");
                    assert!(emit(&overwrites_backing_view).expect_err("a store to the backing field is not scalar metadata")
                        .contains("aggregate transfer has unsupported use"));
                    let overlap = text.replace("    packet.length = 9;\n    *u64 view = &packet.length;",
                        "    *u64 view = &packet.length;\n    packet.length = 9;");
                    assert_ne!(overlap, text);
                    let prepared = prepare_scalar_project(vec![(declarations(&app, &overlap), vec![])],
                        vec![app.clone()], ScalarPreparationInputs { target_layout }).unwrap();
                    let checked = analyze_scalar_build(&prepared);
                    assert!(checked.diagnostics().iter().any(|error| error.labels.iter()
                        .any(|label| label.message == "origin of conflicting place or loan")), "{target}: {:?}", checked.diagnostics());
                }
            }
            for width in [8, 64] {
                let unrelated: String = (0..width).map(|i| format!("    Packet other_{i} = make_packet(length);\n")).collect();
                let reads: String = (0..width).map(|i| format!("    total = total + other_{i}.length;\n")).collect();
                let wide = text.replace("    *u64 view = &packet.length;\n    read_length(view)", &format!(
                    "{unrelated}    *u64 view = &packet.length;\n    u64 total = read_length(view);\n    *Packet whole = &packet;\n    total = total + (*whole).length;\n{reads}    total"));
                assert_ne!(wide, text);
                let wide = emit(&wide).unwrap_or_else(|error| panic!("{target}/{project}/{width}: {error}"));
                let verified = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(wide.as_bytes(), target)).unwrap();
                verified.verify().unwrap();
                let drive = verified.get_function(&symbol(&verified, "drive")).unwrap();
                let (mut owned, mut released) = (Vec::new(), Vec::new());
                let mut called = false;
                let mut post_call_loads = 0;
                for row in drive.get_basic_blocks().into_iter().flat_map(|b| b.get_instructions()) {
                    if called && released.is_empty() && row.get_opcode() == InstructionOpcode::Load {
                        post_call_loads += 1;
                    }
                    if row.get_opcode() != InstructionOpcode::Call { continue; }
                    let call = CallSiteValue::try_from(row).unwrap();
                    let Some(callee) = call.get_called_fn_value() else { continue };
                    let name = callee.get_name().to_str().unwrap();
                    if name == symbol(&verified, "make_packet") {
                        assert!(!called);
                        owned.push(call.try_as_basic_value().basic().unwrap());
                    } else if name == symbol(&verified, "read_length") {
                        assert!(!called);
                        called = true;
                    } else if name == "__wosy_core_free" {
                        assert!(called);
                        released.push(row.get_operand(0).unwrap().value().unwrap());
                    }
                }
                assert_eq!(owned.len(), width + 1);
                assert!(post_call_loads > width, "{target}/{project}/{width}: missing field observations after reader");
                owned.reverse();
                assert_eq!(released, owned, "{target}/{project}/{width}: released wrong backing");
            }

        }
    }
}

#[test]
fn imported_checked_reader_requires_exact_source_and_declaration() {
    let app = source("workbench", "src/receipt_field_import.w");
    let imported = source("workbench", "src/reader.w");
    let decoy = source("workbench", "src/decoy.w");
    let base = include_str!("fixtures/receipt-field-reader.w");
    let direct = "u64(*u64) read_length = fn(view) { *view + 1 };";
    let approved = format!("%%start\n{direct}\n%%end");
    // Same declaration name, byte offset and signature as the real target.
    let uncertified = approved.replace("{ *view + 1 }", "{ u64 seen = *view; seen + 1 }");
    let base = base.replace("%%start", "%%start\nreader = namespace workbench \"src/reader.w\";")
        .replace(direct, "").replace("read_length(view)", "reader.read_length(view)");
    let immediate = base.replace("    *u64 view = &packet.length;\n    reader.read_length(view)",
        "    reader.read_length(&packet.length)");
    assert_ne!(immediate, base);
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        for (shape, main) in [("named", &base), ("immediate", &immediate)] {
            let emit = |reader_text: &str| {
                let root = declarations(&app, main);
                let namespace = root.namespaces().next().unwrap();
                let bindings = vec![ScalarNamespaceBinding { binding: namespace.binding.clone(),
                    target: imported.clone(), span: namespace.span }];
                let prepared = prepare_scalar_project(vec![(root, bindings),
                    (declarations(&imported, reader_text), vec![]), (declarations(&decoy, &approved), vec![])],
                    vec![app.clone(), imported.clone(), decoy.clone()], ScalarPreparationInputs { target_layout }).unwrap();
                let build = analyze_scalar_build(&prepared);
                assert!(build.diagnostics().is_empty(), "{target}/{shape}: {:?}", build.diagnostics());
                emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
            };
            let ir = emit(&approved).unwrap_or_else(|error| panic!("{target}/{shape}: {error}"));
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
            module.verify().unwrap();
            let drive = module.get_function(&function_with_suffix(&module, "drive")).unwrap();
            let mut seen = Vec::new();
            let mut backing = None;
            for row in drive.get_basic_blocks().into_iter().flat_map(|b| b.get_instructions()) {
                if row.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(row).unwrap();
                let Some(callee) = call.get_called_fn_value() else { continue };
                let name = callee.get_name().to_str().unwrap();
                if name.ends_with("__6d616b655f7061636b6574") {
                    backing = call.try_as_basic_value().basic();
                    seen.push("allocate");
                } else if name.ends_with("__726561645f6c656e677468") {
                    assert!(name.contains("__7372632f7265616465722e77__"), "{name}");
                    seen.push("read");
                } else if name == "__wosy_core_free" {
                    assert!(backing.is_some());
                    assert_eq!(row.get_operand(0).unwrap().value(), backing);
                    seen.push("release");
                }
            }
            assert_eq!(seen, ["allocate", "read", "release"], "{target}/{shape}: {ir}");
            if let Some(out) = std::env::var_os("WOSY_RECEIPT_FIELD_IR_DIR") {
                let out = std::path::PathBuf::from(out).join(format!("imported-{shape}"));
                std::fs::create_dir_all(&out).unwrap();
                let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                witness.push_str(&format!("\ndefine i64 @wosy_field_witness() {{\nentry:\n  %v = call i64 @{}()\n  ret i64 %v\n}}\n", function_with_suffix(&module, "field_witness")));
                std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
            }
            assert!(emit(&uncertified).expect_err("another source's reader cannot seal this call")
                .contains("aggregate owning receipt has an unproved checked loan"));
        }
    }
}

#[test]
fn direct_scalar_descriptor_reader_preserves_backing_without_slot_authority() {
    let app = source("workbench", "src/receipt_descriptor.w");
    let imported = source("workbench", "src/reader.w");
    let base = include_str!("fixtures/receipt-field-reader.w");
    let record = "struct Packet { *?u8 data; u64 length; }";
    let direct = "u64(*Packet) read_length = fn(view) { (*view).length };";
    let fallback = "u64(*Packet) read_length = fn(view) { u64 seen = (*view).length; seen };";
    let base = base.replace("u64(*u64) read_length = fn(view) { *view + 1 };", direct)
        .replace("*u64 view = &packet.length;", "*Packet view = &packet;")
        .replace("    read_length(view)", "    read_length(view) + 1");
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        for (route, immediate) in ["single", "project", "import"].into_iter()
            .flat_map(|route| [(route, false), (route, true)])
        {
            let external = route == "import";
            let emit = |reader: &str, slot: bool| {
                let reader_text = format!("%%start\n{record}\n{reader}\n%%end");
                let main = if external {
                    base.replace("%%start", "%%start\nreader = namespace workbench \"src/reader.w\";")
                        .replace(record, "").replace(direct, "")
                        .replace("Packet", "reader.Packet").replace("read_length(view)", "reader.read_length(view)")
                } else if slot {
                    base.replace(direct, reader).replace("    read_length(view)",
                        "    u64(*Packet) slot = read_length;\n    slot(view)")
                } else {
                    base.replace(direct, reader)
                };
                let main = if immediate {
                    let named = if external { "*reader.Packet" } else { "*Packet" };
                    let rewritten = main.replace(&format!("    {named} view = &packet;\n"), "")
                        .replace("read_length(view)", "read_length(&packet)");
                    assert_ne!(rewritten, main);
                    rewritten
                } else {
                    main
                };
                let root = declarations(&app, &main);
                let (rows, sources) = if external {
                    let namespace = root.namespaces().next().unwrap();
                    let bindings = vec![ScalarNamespaceBinding { binding: namespace.binding.clone(),
                        target: imported.clone(), span: namespace.span }];
                    (vec![(root, bindings), (declarations(&imported, &reader_text), vec![])],
                        vec![app.clone(), imported.clone()])
                } else {
                    (vec![(root, vec![])], vec![app.clone()])
                };
                let prepared = prepare_scalar_project(rows, sources, ScalarPreparationInputs { target_layout }).unwrap();
                let build = analyze_scalar_build(&prepared);
                if !build.diagnostics().is_empty() { return Err(format!("{:?}", build.diagnostics())); }
                if route == "single" { wosy_compiler::emit_scalar_build_single_module_llvm(&build) }
                else { emit_scalar_build_project_llvm(&build) }.map(|module| module.to_text())
            };
            let ir = emit(direct, false).unwrap_or_else(|error| panic!("{target}/{route}: {error}"));
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
            module.verify().unwrap();
            let symbol = |name: &str| if route == "single" { name.to_owned() } else { function_with_suffix(&module, name) };
            let drive = module.get_function(&symbol("drive")).unwrap();
            let mut seen = Vec::new();
            let mut original = None;
            for row in drive.get_basic_blocks().into_iter().flat_map(|b| b.get_instructions()) {
                if row.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(row).unwrap();
                let Some(callee) = call.get_called_fn_value() else { continue };
                let name = callee.get_name().to_str().unwrap();
                if name == symbol("make_packet") {
                    original = call.try_as_basic_value().basic();
                    seen.push("allocate");
                } else if name == symbol("read_length") {
                    assert_eq!(call.count_arguments(), 1);
                    seen.push("read");
                } else if name == "__wosy_core_free" {
                    assert!(original.is_some());
                    assert_eq!(row.get_operand(0).unwrap().value(), original);
                    seen.push("release");
                }
            }
            assert_eq!(seen, ["allocate", "read", "release"], "{target}/{route}: {ir}");
            assert!(emit(fallback, false).expect_err("signature alone cannot authorize a descriptor loan")
                .contains("aggregate owning receipt has an unproved checked loan"));
            if !external && !immediate {
                let error = emit(direct, true).expect_err("direct descriptor reader certificate cannot authorize a slot");
                assert!(error.contains("aggregate owning receipt has an unproved checked loan")
                    || error.contains("local callable slot requires a proved direct scalar target"), "{error}");
            }
            if let Some(out) = std::env::var_os("WOSY_RECEIPT_FIELD_IR_DIR") {
                let shape = if immediate { "-immediate" } else { "" };
                let out = std::path::PathBuf::from(out).join(format!("descriptor-{route}{shape}"));
                std::fs::create_dir_all(&out).unwrap();
                let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                witness.push_str(&format!("\ndefine i64 @wosy_field_witness() {{\nentry:\n  %v = call i64 @{}()\n  ret i64 %v\n}}\n", symbol("field_witness")));
                std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
            }
        }
    }
}

#[test]
fn local_checked_reader_preserves_the_selected_loan_through_recursion() {
    let app = source("workbench", "src/local_checked_reader.w");
    let text = include_str!("fixtures/local-checked-reader.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepare = |text: &str| prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let emit = |text: &str| {
            let prepared = prepare(text);
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
        };
        let ir = emit(text).unwrap_or_else(|error| panic!("{target}: {error}"));
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let frame = module.get_function(&function_with_suffix(&module, "frame")).unwrap();
        let alloc = module.get_function("__wosy_core_alloc").unwrap();
        let free = module.get_function("__wosy_core_free").unwrap();
        let mut found = Vec::new();
        let mut allocated = None;
        let mut freed = None;
        let mut writes = 0;
        for row in frame.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
            if row.get_opcode() == InstructionOpcode::Store && row.to_string().contains("store ptr @wosy_fn__") {
                writes += 1;
            }
            if row.get_opcode() != InstructionOpcode::Call { continue; }
            let call = CallSiteValue::try_from(row).unwrap();
            match call.get_called_fn_value() {
                Some(callee) if callee == alloc => {
                    assert!(allocated.replace(call.try_as_basic_value().basic().unwrap()).is_none());
                    found.push("allocate");
                }
                Some(callee) if callee == frame => found.push("descend"),
                Some(callee) if callee == free => {
                    assert!(freed.replace(row.get_operand(0).unwrap().value().unwrap()).is_none());
                    found.push("release");
                }
                None => {
                    assert_eq!(call.count_arguments(), 1, "{target}: {ir}");
                    let argument = row.get_operand(0).unwrap().value().unwrap().into_int_value();
                    assert_eq!(argument.get_type().get_bit_width(), if target == "native64" { 64 } else { 32 });
                    found.push("checked read");
                }
                _ => {}
            }
        }
        assert_eq!(found, ["allocate", "descend", "checked read", "release"], "{target}: {ir}");
        assert_eq!(writes, 2, "{target}: {ir}");
        assert_eq!(allocated, freed, "{target}: {ir}");

        if let Some(out) = std::env::var_os("WOSY_LOCAL_CHECKED_READER_IR_DIR") {
            let mut ir = ir.replace("@main(", "@wosy_authored_main(");
            for name in ["frame_zero", "frame_two", "frame_three", "joined_left", "joined_right"] {
                let symbol = function_with_suffix(&module, name);
                ir.push_str(&format!(
                    "\ndefine i8 @wosy_{name}() {{\nentry:\n  %result = call i8 @{symbol}()\n  ret i8 %result\n}}\n"
                ));
            }
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), ir).unwrap();
        }

        let effectful = text.replace("u8(*u8) read_bonus", "u8 extra = 1;\nu8(*u8) read_bonus")
            .replace("*reader + 1", "*reader + extra");
        let requires_family = |text: &str| {
            let prepared = prepare(text);
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.code == "B0003"
                && diagnostic.message == "local shared callable family has no closed checked-read authority"),
                "{target}: expected closed-family diagnostic, got {:?}", build.diagnostics());
        };
        requires_family(&effectful);
        let unknown_replacement = text.replacen(
            "        if (choose) { read_slot = read_bonus; };",
            "        u8(*u8) unknown = read_bonus; if (choose) { read_slot = unknown; };",
            1,
        );
        requires_family(&unknown_replacement);

        let conflict = text.replace("        u8 observed = read_slot(selected);\n        bytes[0] = tag + 20;",
            "        bytes[0] = tag + 20;\n        u8 observed = read_slot(selected);");
        let prepared = prepare(&conflict);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.code == "B0003"),
            "{target}: expected a Build loan conflict, got {:?}", build.diagnostics());
    }
}

#[test]
fn runtime_array_recommit_keeps_the_owner_until_its_real_end() {
    let recursive = r#"
(u8[], u64)(u8[], u64, u64) carry = fn(bytes, depth, count) {
    if (depth != 0) {
        u64 one = 1;
        bytes, count = carry(bytes, depth - one, count);
    };
    bytes, count
};
"#;
    let changed = r#"
(u8[], u64)(u8[], u64, u64) carry = fn(previous, depth, count) {
    u8[depth] replacement;
    replacement[0] = previous[0];
    replacement, count
};
"#;
    let owning_struct = r#"
struct Reading { *?u8 data; u64 length; }
Reading(u64) make_reading = fn(length) {
    u8[length] backing;
    backing[0] = 19;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Reading reading_packet = { .data = data; .length = length; };
    reading_packet
};
"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (name, carry, companion, expected_before) in [
            ("array_only", recursive, false, 0),
            ("beside_struct", recursive, true, 0),
            ("changed_base", changed, false, 1),
        ] {
            let user = source("workbench", "src/recommit.w");
            let text = format!(
                r#"%%start
{carry}
{}
u8(u64) drive = fn(length) {{
    u8[length] bytes;
    bytes[0] = 17;
    u64 count = 1;
    bytes, count = carry(bytes, length, count);
    u8 observed = bytes[0];
    {}
    observed
}};
u8 result = drive(2);
%%end"#,
                if companion { owning_struct } else { "" },
                if companion {
                    "Reading reading = make_reading(length); if (reading.length == count) { observed = 1; };"
                } else {
                    "if (count == length) { observed = 1; };"
                },
            );
            let prepared = prepare_scalar_project(
                vec![(declarations(&user, &text), Vec::new())],
                vec![user.clone()],
                ScalarPreparationInputs { target_layout },
            )
            .unwrap_or_else(|error| panic!("{name} {target_layout:?}: {:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(
                build.diagnostics().is_empty(),
                "{name} {target_layout:?}: {:?}",
                build.diagnostics()
            );
            let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
            let context = Context::create();
            let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), name);
            let module = context.create_module_from_ir(buffer).unwrap();
            module.verify().unwrap();
            let drive_symbol = function_with_suffix(&module, "drive");
            let carry_symbol = function_with_suffix(&module, "carry");
            let drive = ir.split_once(&format!("define i8 @{drive_symbol}(")).unwrap().1;
            let drive = drive.split_once("
}").unwrap().0;
            let (prior, post) = drive.split_once(&format!("@{carry_symbol}(")).unwrap();
            assert!(prior.contains("call ptr @__wosy_core_alloc"), "{name}: {drive}");
            let (before_use, after_use) = post.split_once("load i8, ptr %array_element").unwrap();
            let free = "call void @__wosy_core_free";
            assert!(!prior.contains(free), "{name}: {drive}");
            // The receipt's decision block dominates the read, but its release
            // blocks may be printed *after* that read by LLVM.
            let route = "br i1 %array_owner_has_backing";
            assert_eq!(before_use.matches(route).count(), expected_before, "{name}: {drive}");
            assert_eq!(after_use.matches(route).count(), 1, "{name}: {drive}");
            assert_eq!(drive.matches(free).count(), expected_before + if companion { 2 } else { 1 }, "{name}: {drive}");
            assert_eq!(drive.matches("call void %array_release_code").count(), expected_before + 1, "{name}: {drive}");
            assert_eq!(drive.matches("call void %array_drop_view").count(), expected_before + 1, "{name}: {drive}");
        }
    }
}

#[test]
fn recursive_runtime_array_retains_each_local_owner_through_child_return() {
    let text = r#"%%start
u8(u64, u8) recursive_owner = fn(depth, tag) {
    if (depth == 0) {
        tag
    } else {
        u8[depth] bytes;
        bytes[0] = tag;
        u64 step = 1;
        u8 tag_step = 1;
        u8 nested = recursive_owner(depth - step, tag - tag_step);
        nested + bytes[0]
    }
};
u8 observed = recursive_owner(3, 3);
%%end"#;
    let user = source("workbench", "src/recursive_owner.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&user, text), Vec::new())],
            vec![user.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let owner = function_with_suffix(&module, "recursive_owner");
        let calls = direct_calls(&module, &owner);
        assert!(calls.contains(&owner), "{target}: no recursive call: {calls:?}");
        assert_eq!(calls.iter().filter(|name| *name == "__wosy_core_alloc").count(), 1, "{target}");
        assert_eq!(calls.iter().filter(|name| *name == "__wosy_core_free").count(), 1, "{target}");
        if let Some(out) = std::env::var_os("WOSY_RECURSIVE_OWNER_IR_DIR") {
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            witness.push_str(&format!(
                "\ndefine i8 @wosy_recursive_owner_witness(i64 %depth, i8 %tag) {{\nentry:\n  %result = call i8 @{owner}(i64 %depth, i8 %tag)\n  ret i8 %result\n}}\n"
            ));
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness)
                .unwrap();
        }
    }
}

#[test]
fn recursive_runtime_array_replacement_returns_the_new_owner_to_the_final_receiver() {
    let text = include_str!("fixtures/recursive-replacement.w");
    let user = source("workbench", "src/recursive_replacement.w");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&user, text), Vec::new())],
            vec![user.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target);
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let receive = function_with_suffix(&module, "recursive_replacement");
        let descend = function_with_suffix(&module, "recursive_return");
        let replace = function_with_suffix(&module, "replace_owner");
        let calls = direct_calls(&module, &descend);
        assert!(calls.contains(&descend) && calls.contains(&replace), "{target}: {calls:?}");

        let free = "call void @__wosy_core_free";
        let replacement_body = ir.lines().find(|line| line.starts_with("define ")
            && line.contains(&format!("@{replace}("))).and_then(|header| ir.split_once(header))
            .expect("replacement definition").1
            .split_once("\n}").unwrap().0;
        let (before_copy, _) = replacement_body.split_once("load i8, ptr %array_element")
            .expect("replacement reads original");
        assert!(before_copy.contains("call ptr @__wosy_core_alloc"), "{replacement_body}");
        assert!(!replacement_body.contains(free), "{replacement_body}");
        let receiver_body = ir.split_once(&format!("define i8 @{receive}(")).unwrap().1
            .split_once("\n}").unwrap().0;
        let (before_transfer, after_transfer) = receiver_body.split_once(&format!("@{descend}(")).unwrap();
        let (_, after_use) = after_transfer.split_once("load i8, ptr %array_element")
            .expect("outer receiver uses replacement");
        assert!(!before_transfer.contains(free), "{receiver_body}");
        assert_eq!(after_use.matches(free).count(), 1, "{receiver_body}");

        if let Some(out) = std::env::var_os("WOSY_RECURSIVE_REPLACEMENT_IR_DIR") {
            let mut witness = ir.replace("@main(", "@wosy_authored_main(");
            witness.push_str(&format!(
                "\ndefine i8 @wosy_recursive_replacement_witness(i64 %depth, i64 %original_length, i64 %replacement_length) {{\nentry:\n  %result = call i8 @{receive}(i64 %depth, i64 %original_length, i64 %replacement_length)\n  ret i8 %result\n}}\n"
            ));
            std::fs::write(std::path::PathBuf::from(out).join(format!("{target}.ll")), witness)
                .unwrap();
        }
    }
}

#[test]
fn runtime_array_read_line_graph_emits_the_actual_stdlib_ranges() {
    let app = source("wasi_read_into", "src/main.w");
    let std = source("std", "src/bootstrap.w");
    let preview = source("std", "src/wasi/preview1.w");
    let text = include_str!("../../../tests/fixtures/build/wasi_read_into/project/src/read_line_lf.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(
            vec![
                (declarations(&app, text), vec![namespace("std", &std)]),
                (
                    declarations(&std, include_str!("../../../stdlib/src/bootstrap.w")),
                    vec![namespace("preview1", &preview)],
                ),
                (
                    declarations(&preview, include_str!("../../../stdlib/src/wasi/preview1.w")),
                    Vec::new(),
                ),
            ],
            vec![app.clone(), std.clone(), preview.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        )
        .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(
            build.diagnostics().is_empty(),
            "{target_layout:?}: {:?}",
            build.diagnostics()
        );
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "read-line");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let lookup = |name| function_with_suffix(&module, name);
        let read = lookup("read_line");
        let allocated = lookup("_read_line_allocated");
        let discard = lookup("_read_line_discard_continue");
        let step = lookup("_read_line_discard_step");
        // This scalar recurrence has no checked access. Its one ordinary
        // call must feed an actual back-edge rather than a recursive call.
        assert_eq!(direct_calls(&module, &discard), [step.clone()]);
        let blocks = module.get_function(&discard).unwrap().get_basic_blocks();
        let named_block = |name: &[u8]| {
            blocks
                .iter()
                .copied()
                .find(|block| block.get_name().to_bytes() == name)
                .unwrap_or_else(|| panic!("{target_layout:?}: missing block {name:?}"))
        };
        let header = named_block(b"self_tail.header");
        let backedge = named_block(b"self_tail.then").get_terminator().unwrap();
        assert_eq!(backedge.get_opcode(), InstructionOpcode::Br);
        assert_eq!(backedge.get_operand(0).unwrap().block(), Some(header));

        // The actual checked accesses must use the release module and the
        // original borrowed descriptor, not a derived or local count.
        let null = module.get_function(&lookup("check_non_null_address")).unwrap();
        let bounds = module.get_function(&lookup("check_index_in_extent")).unwrap();
        for helper in [null, bounds] {
            assert_eq!(
                direct_calls(&module, helper.get_name().to_str().unwrap()),
                ["__wosy_core_system_panic"],
            );
        }
        for (name, memory) in [
            ("_read_line_load_byte", InstructionOpcode::Load),
            ("_read_line_store_byte", InstructionOpcode::Store),
        ] {
            let function = module.get_function(&lookup(name)).unwrap();
            let descriptor = function.get_first_param().unwrap();
            let instructions: Vec<_> = function.get_first_basic_block().unwrap()
                .get_instructions().collect();
            let extract = |slot| instructions.iter().copied().find(|row| {
                row.get_opcode() == InstructionOpcode::ExtractValue
                    && row.get_indices() == [slot]
                    && row.get_operand(0).unwrap().value() == Some(descriptor)
            }).unwrap();
            let call_position = |callee| instructions.iter().position(|row| {
                row.get_opcode() == InstructionOpcode::Call
                    && CallSiteValue::try_from(*row).unwrap().get_called_fn_value() == Some(callee)
            }).unwrap();
            let null_position = call_position(null);
            let bounds_position = call_position(bounds);
            let element = instructions.iter().position(|row| row.get_opcode() == InstructionOpcode::GetElementPtr)
                .unwrap();
            assert!(null_position < bounds_position && bounds_position < element);
            fn operand<'ctx>(
                row: inkwell::values::InstructionValue<'ctx>,
                position: u32,
            ) -> inkwell::values::BasicValueEnum<'ctx> {
                row.get_operand(position).unwrap().value().unwrap()
            }
            assert_eq!(operand(instructions[null_position], 0).as_instruction_value(), Some(extract(0)));
            assert_eq!(operand(instructions[bounds_position], 1).as_instruction_value(), Some(extract(1)));
            let index = operand(instructions[bounds_position], 0).into_int_value();
            assert_eq!(index.get_type().get_bit_width(), 64);
            let address_index = operand(instructions[element], 1);
            if target_layout == ScalarTargetLayout::WASM32 {
                let truncate = address_index.as_instruction_value().unwrap();
                assert_eq!(truncate.get_opcode(), InstructionOpcode::Trunc);
                assert_eq!(operand(truncate, 0), index.as_basic_value_enum());
                assert!(bounds_position < instructions.iter().position(|row| *row == truncate).unwrap());
            } else {
                assert_eq!(address_index, index.as_basic_value_enum());
            }
            let memory_pointer = u32::from(memory == InstructionOpcode::Store);
            assert!(instructions[element + 1..].iter().any(|row| row.get_opcode() == memory
                && operand(*row, memory_pointer).as_instruction_value() == Some(instructions[element])));
        }
        // Allocator callbacks can appear in the emitted cleanup blocks. The
        // recursive calls themselves must remain direct and may not allocate
        // or release the backing they return.
        let calls = call_targets(&module, &allocated).into_iter().flatten().collect::<Vec<_>>();
        assert!(call_targets(&module, "main").into_iter().flatten().any(|call| call == read));
        assert!(call_targets(&module, &read).into_iter().flatten().any(|call| call == allocated));
        assert!(calls.contains(&discard));
        for (range, step) in [
            ("_read_line_allocated_range", "_read_line_allocated_step"),
            ("_read_line_utf8_range", "_read_line_utf8_step"),
        ] {
            let range = lookup(range);
            let step = lookup(step);
            assert!(calls.contains(&range));
            let range_calls = call_targets(&module, &range);
            assert_eq!(range_calls.iter().flatten().filter(|call| *call == &range).count(), 2);
            assert_eq!(range_calls.iter().flatten().filter(|call| *call == &step).count(), 1);
            for symbol in [range, step] {
                let function = module.get_function(&symbol).unwrap();
                let calls = call_targets(&module, &symbol);
                assert!(!calls.iter().flatten().any(|call| call == "__wosy_core_alloc"));
                // The generic cleanup route is emitted, but must not release the
                // owner returned by a recursive range/step. Its backing must be
                // tested only after the exact descriptor slot has been cleared.
                use inkwell::values::AnyValue;
                let ir = function.print_to_string().to_string();
                assert_eq!(calls.iter().flatten().filter(|call| *call == "__wosy_core_free").count(), 1, "{ir}");
                assert_eq!(calls.iter().filter(|call| call.is_none()).count(), 2, "{ir}");
                let (before, after) = ir.split_once("%runtime_array_owner = load { ptr, i64, ptr, ptr, ptr }, ptr ").unwrap();
                let (slot, _) = after.split_once(',').unwrap();
                let current_block = before.rsplit_once("\n\n").unwrap().1;
                let cleared = format!("store {{ ptr, i64, ptr, ptr, ptr }} zeroinitializer, ptr {slot},");
                let (_, after_clear) = current_block.split_once(&cleared).unwrap();
                assert!(!after_clear.lines().any(|line| line.contains(" call ") || line.trim().starts_with("store ")), "{ir}");
                assert!(after.contains("icmp ne ptr %runtime_array_owner_data, null"), "{ir}");
                assert!(after.contains("br i1 %runtime_array_owner_is_live, label %release.live"), "{ir}");
            }
        }
    }
}

#[test]
fn closed_initializer_owner_stays_in_its_conditional_branch() {
    let app = source("workbench", "src/conditional_receipt.w");
    let text = r#"%%start
struct Packet { *?u8 data; u64 length; }
Packet(u64) make_packet = fn(length) {
    u8[length] backing;
    backing[0] = 19;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Packet packet = { .data = data; .length = length; };
    packet
};
u64(Packet) accept_packet = fn(incoming) { incoming.length };
bool enabled = true;
if (enabled) {
    if (enabled) { accept_packet(make_packet(2)); };
};
if (false) { accept_packet(make_packet(3)); };
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| {
            prepare_scalar_project(
                vec![(declarations(&app, text), Vec::new())],
                vec![app.clone()],
                ScalarPreparationInputs { target_layout },
            )
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics))
        };
        let prepared = prepare(text);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "conditional-receipt");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();

        let producer = module.get_function(&function_with_suffix(&module, "make_packet")).unwrap();
        let consumer = module.get_function(&function_with_suffix(&module, "accept_packet")).unwrap();
        let release = module.get_function("__wosy_core_free").unwrap();
        let mut pairs = 0;
        for block in module.get_function("main").unwrap().get_basic_blocks() {
            let calls: Vec<_> = block.get_instructions()
                .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call)
                .map(|instruction| (instruction, CallSiteValue::try_from(instruction).unwrap()))
                .filter(|(_, call)| matches!(call.get_called_fn_value(), Some(fun)
                    if fun == producer || fun == consumer || fun == release))
                .collect();
            if calls.is_empty() {
                continue;
            }
            assert!(block.get_name().to_str().unwrap().starts_with("if.then"));
            let [(_, make), (accept_instruction, accept)] = calls.as_slice() else {
                panic!("{target_layout:?}: unpaired conditional transfer");
            };
            assert_eq!(make.get_called_fn_value(), Some(producer));
            assert_eq!(accept.get_called_fn_value(), Some(consumer));
            let returned_base = make.try_as_basic_value().basic().unwrap();
            let passed_base = accept_instruction.get_operand(accept.count_arguments() - 1)
                .unwrap().value().unwrap();
            assert_eq!(returned_base, passed_base);
            pairs += 1;
        }
        assert_eq!(pairs, 2);
        let releases: Vec<_> = consumer.get_basic_blocks().into_iter()
            .flat_map(|block| block.get_instructions())
            .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call)
            .filter(|instruction| CallSiteValue::try_from(*instruction).unwrap().get_called_fn_value()
                == Some(release))
            .collect();
        let [free] = releases.as_slice() else {
            panic!("{target_layout:?}: expected one terminal release");
        };
        assert_eq!(free.get_operand(0).unwrap().value(), consumer.get_last_param());

        let unproved = text.replace(
            "if (false) { accept_packet(make_packet(3)); };",
            "if (accept_packet(make_packet(3)) == 3) { accept_packet(make_packet(4)); };",
        );
        let prepared = prepare(&unproved);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let failure = emit_scalar_build_project_llvm(&build).err().expect("unproved condition emitted");
        assert!(failure.contains("aggregate owning initializer receiver is not supported"), "{failure}");
    }
}

#[test]
fn selected_recommit_mixed_result_keeps_saved_scalar_and_original_backing() {
    let app = source("workbench", "src/selected_recommit_mixed.w");
    let factories = include_str!("fixtures/structured-local-choice.w");
    let (factories, _) = factories.split_once("u64(u64, bool) drive").unwrap();
    for (order, owner, output, values, receive) in [
        ("owner-first", 0, "(Packet, u64)", "moved, saved", "Packet received, u64 saved"),
        ("scalar-first", 1, "(u64, Packet)", "saved, moved", "u64 saved, Packet received"),
    ] {
        let text = format!("{factories}
Packet(u64) neighbor = fn(length) {{
    u8[length] bytes; bytes[0] = 39;
    *?u8 data = null;
    unsafe {{ data = &?bytes[0]; }};
    Packet packet = {{ .data = data; .length = length; }};
    packet
}};
Packet(Packet) relay = fn(packet) {{ packet }};
u64(*Packet) amount = fn(view) {{ (*view).length }};
{output}(bool) shipment = fn(take) {{
    Packet selected = if (take) {{ make_short(2) }} else {{ make_long(2) }};
    Packet sibling = neighbor(7);
    sibling.length;
    Packet moved = relay(selected);
    u64 saved = amount(&moved);
    {values}
}};
u64(bool) driver = fn(take) {{
    {receive} = shipment(take);
    received.length + saved
}};
u64() short_case = fn {{ driver(true) }};
u64() long_case = fn {{ driver(false) }};
short_case();
long_case();
%%end");
        for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
            for (route, project) in [("single", false), ("project", true)] {
                let prepared = prepare_scalar_project(vec![(declarations(&app, &text), vec![])],
                    vec![app.clone()], ScalarPreparationInputs { target_layout }).unwrap();
                let build = analyze_scalar_build(&prepared);
                assert!(build.diagnostics().is_empty(), "{order}/{target}/{route}: {:?}", build.diagnostics());
                let ir = if project { emit_scalar_build_project_llvm(&build) }
                    else { wosy_compiler::emit_scalar_build_single_module_llvm(&build) }
                    .unwrap_or_else(|error| panic!("{order}/{target}/{route}: {error}")).to_text();
                let context = Context::create();
                let module = context.create_module_from_ir(
                    MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
                module.verify().unwrap();
                let symbol = |name: &str| if project { function_with_suffix(&module, name) } else { name.to_owned() };
                let find = |name: &str| module.get_function(&symbol(name)).unwrap();
                let (ship, driver, neighbor, release, reader) = (find("shipment"), find("driver"), find("neighbor"),
                    module.get_function("__wosy_core_free").unwrap(), find("amount"));
                let mut sibling = None;
                let mut releases = Vec::new();
                let mut base = None;
                let mut transported = [None; 2];
                let mut reader_value = None;
                let mut stores = Vec::new();
                for row in ship.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                    if row.get_opcode() == InstructionOpcode::Phi && row.to_string().contains("phi ptr") {
                        assert!(base.replace(inkwell::values::PhiValue::try_from(row).unwrap().as_basic_value()).is_none());
                    }
                    if row.get_opcode() == InstructionOpcode::Store {
                        stores.push((row.get_operand(0).unwrap().value().unwrap(),
                            row.get_operand(1).unwrap().value().unwrap()));
                    }
                    if row.get_opcode() == InstructionOpcode::Return {
                        assert!(reader_value.is_some());
                        let mut pair = row.get_operand(0).unwrap().value().unwrap();
                        while let Some(insert) = pair.as_instruction_value().filter(|inst|
                            inst.get_opcode() == InstructionOpcode::InsertValue)
                        {
                            let indices = insert.get_indices();
                            let [lane] = indices.as_slice() else { panic!("expected one ordered lane: {ir}") };
                            let lane = *lane as usize;
                            assert!(lane < transported.len());
                            if transported[lane].is_none() {
                                // Walk newest to oldest; the original descriptor
                                // insertion may be superseded by its backing.
                                transported[lane] = insert.get_operand(1).unwrap().value();
                            }
                            pair = insert.get_operand(0).unwrap().value().unwrap();
                        }
                    }
                    let Ok(call) = CallSiteValue::try_from(row) else { continue };
                    match call.get_called_fn_value() {
                        Some(target) if target == neighbor => assert!(sibling.replace(call.try_as_basic_value().basic().unwrap()).is_none()),
                        Some(target) if target == release => releases.push(row.get_operand(0).unwrap().value().unwrap()),
                        Some(target) if target == reader =>
                            assert!(reader_value.replace(call.try_as_basic_value().basic().unwrap()).is_none()),
                        _ => {}
                    }
                }
                assert_eq!(transported[owner], base);
                assert!(base.is_some());
                let scalar = transported[1 - owner].expect("one ordinary transported scalar");
                assert_eq!(scalar.into_int_value().get_type().get_bit_width(), 64);
                let read = reader_value.expect("one certified scalar read");
                if scalar != read {
                    let load = scalar.as_instruction_value().expect("saved scalar read instruction");
                    assert_eq!(load.get_opcode(), InstructionOpcode::Load);
                    let address = load.get_operand(0).unwrap().value().unwrap();
                    assert!(stores.iter().filter(|(_, slot)| *slot == address).map(|(value, _)| *value).eq([read]),
                        "the scalar lane must read the exact slot written by the certified reader");
                }
                assert_ne!(sibling, base);
                assert_eq!(releases, [sibling.expect("one independent local sibling")]);
                let mut pair = None;
                let mut released = None;
                let mut caller_scalar = None;
                for row in driver.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                    if row.get_opcode() == InstructionOpcode::ExtractValue && row.get_indices() == [(1 - owner) as u32] {
                        let mut from = row.get_operand(0).unwrap().value().unwrap();
                        // Caller materialization may install the descriptor in
                        // the owner lane before unpacking the untouched scalar.
                        while let Some(insert) = from.as_instruction_value().filter(|inst|
                            inst.get_opcode() == InstructionOpcode::InsertValue && inst.get_indices() == [owner as u32])
                        {
                            from = insert.get_operand(0).unwrap().value().unwrap();
                        }
                        if Some(from) == pair {
                            assert!(caller_scalar.replace(row).is_none());
                        }
                    }
                    let Ok(call) = CallSiteValue::try_from(row) else { continue };
                    match call.get_called_fn_value() {
                        Some(target) if target == ship => assert!(pair.replace(call.try_as_basic_value().basic().unwrap()).is_none()),
                        Some(target) if target == release => assert!(released.replace(row.get_operand(0).unwrap().value().unwrap()).is_none()),
                        _ => {}
                    }
                }
                let extracted = released.expect("one caller release").as_instruction_value().unwrap();
                assert_eq!(extracted.get_opcode(), InstructionOpcode::ExtractValue);
                assert_eq!(extracted.get_indices(), [owner as u32]);
                assert_eq!(extracted.get_operand(0).unwrap().value(), pair);
                assert_eq!(caller_scalar.expect("ordinary result extracted independently")
                    .get_type().into_int_type().get_bit_width(), 64);
                if let Some(out) = std::env::var_os("WOSY_MIXED_SELECTED_IR_DIR") {
                    let out = std::path::PathBuf::from(out).join(format!("{order}-{route}"));
                    std::fs::create_dir_all(&out).unwrap();
                    let mut witness = ir.replace("@main(", "@wosy_authored_main(");
                    for case in ["short_case", "long_case"] {
                        witness.push_str(&format!("\ndefine i64 @wosy_{case}() {{\nentry:\n  %v = call i64 @{}()\n  ret i64 %v\n}}\n", symbol(case)));
                    }
                    std::fs::write(out.join(format!("{target}.ll")), witness).unwrap();
                }
            }
        }
    }
}

#[test]
fn mixed_owned_struct_result_has_separate_base_and_scalar_lanes() {
    let app = source("workbench", "src/mixed_owned_struct.w");
    let text = r#"%%start
struct Packet { *?u8 data; u64 length; }
(Packet, u32)(u64) make_packet = fn(length) {
    u8[length] backing;
    backing[0] = 19;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Packet packet = { .data = data; .length = length; };
    packet, 37
};
Packet plain_descriptor = { .data = null; .length = 3; };
(Packet, u32)() plain_packet = fn { plain_descriptor, 11 };
u64() consume_packet = fn {
    Packet packet, u32 marker = make_packet(2);
    Packet ordinary, u32 bonus = plain_packet();
    ordinary.length = 5;
    u8 byte = unsafe { core.load<u8>(packet.data) };
    ordinary.length + core.int_extend<u64>(byte) + core.int_extend<u64>(marker) + core.int_extend<u64>(bonus)
};
u64 result = consume_packet();
if (result != 72) { core.system_panic(); };
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())],
            vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:#?}", build.diagnostics());
        let text = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(text.as_bytes(), "mixed-owner");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let producer = function_with_suffix(&module, "make_packet");
        let consumer = function_with_suffix(&module, "consume_packet");
        let plain = function_with_suffix(&module, "plain_packet");
        use inkwell::values::AnyValue;
        let producer = module.get_function(&producer).unwrap();
        let caller = module.get_function(&consumer).unwrap();
        let definition = producer.print_to_string().to_string();
        let plain_definition = module.get_function(&plain).unwrap().print_to_string().to_string();
        assert!(!plain_definition.contains("alloca"), "{plain_definition}");
        let plain_global_suffix = format!("__{}", b"global_plain_descriptor".iter()
            .map(|byte| format!("{byte:02x}")).collect::<String>());
        assert!(plain_definition.contains(&plain_global_suffix), "{plain_definition}");
        assert!(plain_definition.contains("ret { ptr, i32 }"), "{plain_definition}");
        let call = caller.print_to_string().to_string();
        assert!(definition.contains("define internal { ptr, i32 }"), "{definition}");
        assert!(definition.contains("ret { ptr, i32 }"), "{definition}");
        assert!(!definition.contains("call void @__wosy_core_free"), "{definition}");
        assert_eq!(call.matches(&format!("call {{ ptr, i32 }} @{}(", producer.get_name().to_str().unwrap())).count(), 1, "{call}");
        assert!(call.contains(&format!("call {{ ptr, i32 }} @{plain}()")), "{call}");
        assert!(call.contains("extractvalue { ptr, i32 } %aggregate_original_base, 0"), "{call}");
        assert!(call.contains("extractvalue { ptr, i32 } %aggregate_values, 1"), "{call}");
        assert_eq!(call.matches("call void @__wosy_core_free").count(), 1, "{call}");
        assert!(call.contains("call void @__wosy_core_free(ptr %aggregate_base)"), "{call}");
        let release = call.find("call void @__wosy_core_free").unwrap();
        assert!(call[..release].contains("store i64 5"), "{call}");
        assert!(call[..release].contains("load i8"), "{call}");
        assert!(call[..release].contains("add i64"), "{call}");
        assert!(call[release..].contains("ret i64"), "{call}");
    }
}

#[test]
fn mixed_reversed_result_forwards_ordinary_scalar_and_owns_exact_second_lane() {
    let app = source("workbench", "src/reversed_owned_struct.w");
    let text = r#"%%start
struct Packet { *?u8 data; u64 length; }
(u32, Packet)(u64) make_packet = fn(length) {
    u8[length] backing;
    backing[0] = 19;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Packet packet = { .data = data; .length = length; };
    37, packet
};
(u32, Packet)(u64) relay_packet = fn(length) {
    u32 marker, Packet packet = make_packet(length);
    marker, packet
};
u64() consume_packet = fn {
    u32 marker, Packet packet = relay_packet(2);
    u8 byte = unsafe { core.load<u8>(packet.data) };
    packet.length + core.int_extend<u64>(byte) + core.int_extend<u64>(marker)
};
u64 result = consume_packet();
if (result != 58) { core.system_panic(); };
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())],
            vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:#?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "reversed-owner");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let producer = function_with_suffix(&module, "make_packet");
        let relay = function_with_suffix(&module, "relay_packet");
        let caller = function_with_suffix(&module, "consume_packet");
        let producer_body = module.get_function(&producer).unwrap().print_to_string().to_string();
        let relay_fn = module.get_function(&relay).unwrap();
        let relay_body = relay_fn.print_to_string().to_string();
        let relay_instructions = relay_fn.get_basic_blocks().into_iter()
            .flat_map(|block| block.get_instructions()).collect::<Vec<_>>();
        let mut relay_calls = relay_instructions.iter().copied().filter(|inst| inst.get_opcode() == InstructionOpcode::Call);
        let call = relay_calls.next().expect("relay must call the producer");
        assert!(relay_calls.next().is_none(), "{relay_body}");
        assert_eq!(CallSiteValue::try_from(call).unwrap().get_called_fn_value(), module.get_function(&producer));
        assert_eq!(call.get_operand(1).unwrap().value(), relay_fn.get_last_param());
        let returned = relay_instructions.iter().find(|inst| inst.get_opcode() == InstructionOpcode::Return).unwrap();
        assert_eq!(returned.get_operand(0).unwrap().value(), CallSiteValue::try_from(call).unwrap().try_as_basic_value().basic());
        assert!(!relay_body.contains("extractvalue") && !relay_body.contains("insertvalue"), "{relay_body}");
        let caller_body = module.get_function(&caller).unwrap().print_to_string().to_string();
        assert!(producer_body.contains("ret { i32, ptr }"), "{producer_body}");
        assert!(!producer_body.contains("call void @__wosy_core_free"), "{producer_body}");
        assert_eq!(caller_body.matches(&format!("call {{ i32, ptr }} @{relay}(")).count(), 1, "{caller_body}");
        assert!(caller_body.contains("extractvalue { i32, ptr } %aggregate_original_base, 1"), "{caller_body}");
        assert!(caller_body.contains("extractvalue { i32, ptr } %aggregate_values, 0"), "{caller_body}");
        assert_eq!(caller_body.matches("call void @__wosy_core_free").count(), 1, "{caller_body}");
        let release = caller_body.find("call void @__wosy_core_free(ptr %aggregate_base)").expect("exact owner release");
        assert!(caller_body[..release].contains("load i8"), "{caller_body}");

        let wrong_lanes = text.replace("u32 marker, Packet packet = relay_packet(2)", "Packet packet, u32 marker = relay_packet(2)");
        assert!(prepare_scalar_project(
            vec![(declarations(&app, &wrong_lanes), Vec::new())],
            vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).is_err());
    }
}

#[test]
fn mixed_reversed_result_joins_scalar_writes_without_changing_the_owner() {
    let app = source("workbench", "src/reversed_owned_join.w");
    let text = r#"%%start
struct Packet { *?u8 data; u64 length; }
(u32, Packet)(u64, bool) make_packet = fn(length, choose_other) {
    u8[length] backing;
    backing[0] = 19;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Packet packet = { .data = data; .length = length; };
    u32 marker = 37;
    if (choose_other) { marker = 43; };
    marker, packet
};
u64(bool) consume_packet = fn(choose_other) {
    u32 marker, Packet packet = make_packet(2, choose_other);
    u8 byte = unsafe { core.load<u8>(packet.data) };
    packet.length + core.int_extend<u64>(byte) + core.int_extend<u64>(marker)
};
u64 primary = consume_packet(false);
u64 alternate = consume_packet(true);
if (primary != 58 || alternate != 64) { core.system_panic(); };
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())],
            vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:#?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "reversed-owner-join");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let producer = function_with_suffix(&module, "make_packet");
        let consumer = function_with_suffix(&module, "consume_packet");
        let producer_ir = module.get_function(&producer).unwrap().print_to_string().to_string();
        let consumer_ir = module.get_function(&consumer).unwrap().print_to_string().to_string();
        assert!(producer_ir.contains("br i1 ") && producer_ir.contains("ret { i32, ptr }"), "{producer_ir}");
        assert!(!producer_ir.contains("call void @__wosy_core_free"), "{producer_ir}");
        assert_eq!(consumer_ir.matches(&format!("call {{ i32, ptr }} @{producer}(")).count(), 1, "{consumer_ir}");
        assert!(consumer_ir.contains("extractvalue { i32, ptr } %aggregate_original_base, 1"), "{consumer_ir}");
        assert_eq!(consumer_ir.matches("call void @__wosy_core_free").count(), 1, "{consumer_ir}");
        let release = consumer_ir.find("call void @__wosy_core_free(ptr %aggregate_base)").expect("exact owner release");
        assert!(consumer_ir[..release].contains("load i8"), "{consumer_ir}");
    }
}

#[test]
fn mixed_owned_struct_forwarder_transports_original_receipts_without_copying() {
    let app = source("workbench", "src/mixed_owner_forward.w");
    let text = r#"%%start
struct Packet { *?u8 data; u64 length; }
(Packet, u32)(u64, u8, u32) forward_packet = fn(length, value, marker) {
    Packet packet, u32 status = relay_packet(length, value, marker);
    packet, status
};
(Packet, u32)(u64, u8, u32) make_packet = fn(length, value, marker) {
    u8[length] backing;
    backing[0] = value;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Packet packet = { .data = data; .length = length; };
    packet, marker
};
(Packet, u32)(u64, u8, u32) relay_packet = fn(length, value, marker) {
    Packet packet, u32 status = make_packet(length, value, marker);
    packet, status
};
Packet shared_packet = { .data = null; .length = 5; };
(Packet, u32)() ordinary_packet = fn { shared_packet, 7 };
u64() receive_packets = fn {
    Packet first, u32 first_status = relay_packet(2, 19, 37);
    Packet second, u32 second_status = forward_packet(3, 41, 43);
    Packet plain, u32 plain_status = ordinary_packet();
    u8 first_byte = unsafe { core.load<u8>(first.data) };
    u8 second_byte = unsafe { core.load<u8>(second.data) };
    core.int_extend<u64>(first_byte) + core.int_extend<u64>(second_byte) + core.int_extend<u64>(first_status) + core.int_extend<u64>(second_status) + plain.length + core.int_extend<u64>(plain_status)
};
u64 result = receive_packets();
if (result != 152) { core.system_panic(); };
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())],
            vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:#?}", build.diagnostics());
        let text = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(text.as_bytes(), "mixed-forward");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let producer = function_with_suffix(&module, "make_packet");
        let relay = function_with_suffix(&module, "relay_packet");
        let forward = function_with_suffix(&module, "forward_packet");
        let receiver = function_with_suffix(&module, "receive_packets");
        let plain = function_with_suffix(&module, "ordinary_packet");
        let (producer, relay, forward) = (
            module.get_function(&producer).unwrap(),
            module.get_function(&relay).unwrap(),
            module.get_function(&forward).unwrap(),
        );
        let caller = module.get_function(&receiver).unwrap();
        fn calls<'ctx>(function: inkwell::values::FunctionValue<'ctx>)
            -> Vec<(inkwell::values::InstructionValue<'ctx>, CallSiteValue<'ctx>)>
        {
            function.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .filter(|inst| inst.get_opcode() == InstructionOpcode::Call)
                .filter_map(|inst| CallSiteValue::try_from(inst).ok().map(|call| (inst, call))).collect()
        }
        use inkwell::values::AnyValue;
        for (wrapper, callee) in [(relay, producer), (forward, relay)] {
            let wrapper_calls = calls(wrapper);
            let [(inst, forwarded)] = wrapper_calls.as_slice() else { panic!("wrapper must only call its selected callee") };
            assert_eq!(forwarded.get_called_fn_value(), Some(callee));
            assert_eq!(inst.get_operand(3).unwrap().value(), wrapper.get_last_param());
            let relay_ir = wrapper.print_to_string().to_string();
            assert!(relay_ir.contains("define internal { ptr, i32 }"), "{relay_ir}");
            assert!(relay_ir.contains("ret { ptr, i32 } %aggregate_original_base"), "{relay_ir}");
            assert!(!relay_ir.contains("memcpy") && !relay_ir.contains("__wosy_core_free"), "{relay_ir}");
            assert!(!relay_ir.contains("extractvalue") && !relay_ir.contains("insertvalue"), "{relay_ir}");
        }
        let caller_calls = calls(caller);
        let receipts = caller_calls.iter().filter(|(_, call)|
            call.get_called_fn_value().is_some_and(|callee| callee == relay || callee == forward)).collect::<Vec<_>>();
        let [(first_inst, first), (second_inst, second)] = receipts.as_slice() else { panic!("two receiver destinations required") };
        assert_eq!(first.get_called_fn_value(), Some(relay));
        assert_eq!(second.get_called_fn_value(), Some(forward));
        assert_ne!(first_inst.get_operand(3).unwrap().value(), second_inst.get_operand(3).unwrap().value());
        let first_base = first.try_as_basic_value().basic().unwrap();
        let second_base = second.try_as_basic_value().basic().unwrap();
        let releases = caller_calls.iter()
            .filter(|(_, call)| call.get_called_fn_value() == module.get_function("__wosy_core_free"))
            .collect::<Vec<_>>();
        let [(release_first, _), (release_second, _)] = releases.as_slice() else { panic!("two obligations required") };
        fn base_from<'ctx>(release: &inkwell::values::InstructionValue<'ctx>) -> inkwell::values::InstructionValue<'ctx> {
            use inkwell::values::BasicValue;
            release.get_operand(0).unwrap().value().unwrap().as_instruction_value().unwrap()
        }
        let (one, two) = (base_from(release_first), base_from(release_second));
        assert_eq!(one.get_opcode(), InstructionOpcode::ExtractValue);
        assert_eq!(two.get_opcode(), InstructionOpcode::ExtractValue);
        let released = [one.get_operand(0).unwrap().value(), two.get_operand(0).unwrap().value()];
        assert!(released.contains(&Some(first_base)) && released.contains(&Some(second_base)));
        let caller_ir = caller.print_to_string().to_string();
        assert!(caller_ir.contains(&format!("call {{ ptr, i32 }} @{plain}()")), "{caller_ir}");
        fn descriptor_byte_source<'ctx>(
            load: inkwell::values::InstructionValue<'ctx>,
        ) -> Option<(inkwell::values::BasicValueEnum<'ctx>, inkwell::values::BasicValueEnum<'ctx>)> {
            fn through<'ctx>(
                operand: inkwell::values::BasicValueEnum<'ctx>, opcode: InstructionOpcode,
            ) -> Option<inkwell::values::InstructionValue<'ctx>> {
                use inkwell::values::BasicValue;
                let instruction = operand.as_instruction_value()?;
                (instruction.get_opcode() == opcode).then_some(instruction)
            }
            if load.get_opcode() != InstructionOpcode::Load
                || !load.print_to_string().to_string().contains("load i8,")
            {
                return None;
            }
            let address = through(load.get_operand(0)?.value()?, InstructionOpcode::IntToPtr)?;
            let field_load = through(address.get_operand(0)?.value()?, InstructionOpcode::Load)?;
            let field = through(field_load.get_operand(0)?.value()?, InstructionOpcode::GetElementPtr)?;
            let offset = field.get_operand(1)?.value()?.into_int_value();
            if offset.get_zero_extended_constant()? != 0 { return None; }
            let descriptor = through(field.get_operand(0)?.value()?, InstructionOpcode::ExtractValue)?;
            let result = through(descriptor.get_operand(0)?.value()?, InstructionOpcode::InsertValue)?;
            Some((result.get_operand(0)?.value()?, result.get_operand(1)?.value()?))
        }
        let observed = caller.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
            .take_while(|instruction| instruction != release_first)
            .filter_map(descriptor_byte_source).collect::<Vec<_>>();
        assert_eq!(observed, [
            (first_base, first_inst.get_operand(3).unwrap().value().unwrap()),
            (second_base, second_inst.get_operand(3).unwrap().value().unwrap()),
        ], "{caller_ir}");
    }
}

#[test]
fn grouped_scalar_descriptor_assignment_preserves_checked_owner_routes() {
    let text = r#"%%start
struct copy Packet { i32 value; }

(*Packet, i32)(i32) manufacture = fn(input) {
	Packet packet = { .value = input; };
	&packet, 3
};
(*Packet, i32)() absent = fn { null, 5 };
(*Packet, i32)(*Packet, bool) choose_packet = fn(other, fresh) {
	Packet packet = { .value = 9; };
	if (fresh) { &packet, 5 } else { other, 6 }
};
i32(i32) use_fresh = fn(input) {
	*Packet received = null;
	i32 marker = 0;
	received, marker = manufacture(input);
	if (received != null) { (*received).value + marker } else { 0 }
};
i32() use_null = fn {
	*Packet received = null;
	i32 marker = 0;
	received, marker = absent();
	marker
};
i32(*Packet, bool) use_mixed = fn(other, fresh) {
	*Packet received = null;
	i32 marker = 0;
	received, marker = choose_packet(other, fresh);
	if (received != null) { (*received).value + marker } else { marker }
};
i32(i32) use_declared = fn(input) {
	*Packet received, i32 marker = manufacture(input);
	if (received != null) { (*received).value + marker } else { 0 }
};
i32(i32) use_reassigned = fn(input) {
	*Packet received = null;
	i32 marker = 0;
	received, marker = manufacture(input);
	received, marker = manufacture(input);
	marker
};
i32(i32) use_address = fn(input) {
	*Packet received = null;
	i32 marker = 0;
	received, marker = manufacture(input);
	if (received != null) { unsafe { &?*received; }; };
	marker
};
i32(*Packet) look = fn(value) { if (value != null) { (*value).value } else { 0 } };
i32(i32) use_opaque = fn(input) {
	*Packet received = null;
	i32 marker = 0;
	received, marker = manufacture(input);
	look(received) + marker
};
%%end"#;

    let app = source("grouped_descriptor", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())],
            vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:#?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "grouped-descriptor");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();

        let render = |name| {
            let symbol = function_with_suffix(&module, name);
            use inkwell::values::AnyValue;
            module.get_function(&symbol).unwrap().print_to_string().to_string()
        };
        let producer = function_with_suffix(&module, "manufacture");
        let allocate = direct_calls(&module, &producer);
        assert_eq!(allocate.iter().filter(|name| *name == "__wosy_core_alloc").count(), 1);
        for caller in ["use_fresh", "use_mixed", "use_declared"] {
            let ir = render(caller);
            let free = ir.find("call void @__wosy_core_free").expect("missing lexical descriptor release");
            assert_eq!(ir.matches("call void @__wosy_core_free").count(), 1, "{ir}");
            assert!(ir[..free].contains("load i32"), "{ir}");
            assert!(ir[free..].contains("ret i32"), "{ir}");
            assert!(ir[..free].contains("return_result_owner"), "{ir}");
            if caller == "use_mixed" {
                assert!(ir[..free].contains("%returned_owner_receipt"), "{ir}");
                assert!(ir[..free].contains("%returned_is_owned = extractvalue"), "{ir}");
                assert!(ir[..free].contains("return_result_owned"), "{ir}");
            }
        }
        for caller in ["use_null", "use_reassigned", "use_address", "use_opaque"] {
            let ir = render(caller);
            assert!(!ir.contains("call void @__wosy_core_free"), "{caller}: {ir}");
        }
    }
}

#[test]
fn private_checked_pair_tracks_an_original_backing_without_loading_the_descriptor_field() {
    let positive = r#"%%start
struct Packet { *?u8 data; u64 length; }
(*Packet, bool)(u64, bool) make_checked = fn(count, flag) {
	u8[count] bytes;
	if (flag) {
		*?u8 data = null;
		unsafe { data = &?bytes[0]; };
		Packet packet = { .data = data; .length = count; };
		&packet, true
	} else {
		*?u8 data = null;
		unsafe { data = &?bytes[0]; };
		Packet packet = { .data = data; .length = count; };
		&packet, false
	}
};
i32(u64, bool) inspect_checked = fn(count, flag) {
	*Packet received = null;
	bool status = false;
	received, status = make_checked(count, flag);
	if (received != null && status) { 1 } else { 0 }
};
%%end"#;
    let unproved = positive.replace("if (received != null && status) { 1 } else { 0 }",
        "if (received != null && status) { if ((*received).data != null) { 1 } else { 2 } } else { 0 }");
    let passive = positive.replace("i32(u64, bool) inspect_checked", r#"u8(Packet) read_payload = fn(input) {
        u8 byte = 0;
        if (input.data != null) { unsafe { byte = core.load<u8>(input.data); }; };
        byte
    };
    reader = overload { u8(Packet) => fn(input) { read_payload(input) }; };
    i32(u64, bool) inspect_checked"#)
        .replace("if (received != null && status) { 1 } else { 0 }", r#"*?u8 content = null;
        if (received != null) { content = (*received).data; };
        Packet carrier = { .data = content; .length = count; };
        u8 byte = reader(carrier);
        if (status && byte == 0) { 1 } else { 0 }"#);
    let projecting_length = passive.replace(
        "if (received != null) { content = (*received).data; };",
        "u64 size = 0; if (received != null) { content = (*received).data; size = (*received).length; };")
        .replace(".data = content; .length = count;", ".data = content; .length = size;");
    let repeated_projection = projecting_length.replace("size = (*received).length;",
        "size = (*received).length; size = (*received).length;");
    let checked_reader = projecting_length
        .replace("u8(Packet) read_payload", "*u8(Packet) read_payload")
        .replace("        byte\n    };", "        if (byte == 0) { &byte } else { null }\n    };")
        .replace("u8(Packet) => fn(input)", "*u8(Packet) => fn(input)")
        .replace("u8 byte = reader(carrier);", r#"*u8 value = reader(carrier);
        u8 byte = 0;
        if (value != null) { byte = *value; };"#);
    let unsupported_guard = checked_reader.replace("if (value != null) { byte = *value; };",
        "if (!(value == null)) { byte = *value; };");
    let overwritten_reader = checked_reader.replace("u8 byte = 0;\n        if (value != null)",
        "value = null; u8 byte = 0;\n        if (value != null)");
    let consuming = passive.replace("byte = core.load<u8>(input.data);",
        "byte = core.load<u8>(input.data); core.free(input.data, core.global_region());");
    let nonreturning = passive.replace("byte = core.load<u8>(input.data);",
        "byte = core.load<u8>(input.data); if (byte == 9) { core.system_panic(); };");
    let length_call = passive
        .replace("u8(Packet) read_payload", "u64() scratch_length = fn { core.int_extend<u64>(1) };\nu8(Packet) read_payload")
        .replace("u8 byte = 0;", "u8[scratch_length()] scratch; if (false) { scratch[0]; }; u8 byte = 0;");
    let ambiguous_alias = passive.replace("Packet carrier =",
        "content = null; Packet carrier =");
    let module_sink = positive.replace("i32(u64, bool) inspect_checked", "*Packet escaped = null;\ni32(u64, bool) inspect_checked")
        .replace("if (received != null && status)", "escaped = received;\n\tif (received != null && status)");
    let qualified_sink = positive.replace("struct Packet", "imported = namespace package \"values.w\";\nstruct Packet")
        .replace("if (received != null && status)", "imported.value = 4;\n\tif (received != null && status)");
    let pure_recommit = positive.replace("(*Packet, bool)(u64, bool) make_checked",
        "u8[](u8[], bool) preserve = fn(buffer, flag) { flag; buffer };\n(*Packet, bool)(u64, bool) make_checked")
        .replace("u8[count] bytes;", "u8[count] bytes;\n\tbytes = preserve(bytes, flag);");
    let observable_recommit = pure_recommit.replace("u8[](u8[], bool) preserve = fn(buffer, flag) { flag; buffer };",
        "bool escaped = false;\nu8[](u8[], bool) preserve = fn(buffer, flag) { escaped = flag; buffer };");
    let recursive_recommit = positive.replace("(*Packet, bool)(u64, bool) make_checked", r#"enum Validation { valid; invalid; }
(u8[], Validation)(u8[], u64, Validation) check_byte = fn(buffer, index, status) {
    u8 byte = buffer[index];
    if (byte == 255) { status = Validation::invalid; };
    buffer, status
};
(u8[], Validation)(u8[], u64, u64, Validation) check_range = fn(buffer, low, high, status) {
    u64 one = core.int_extend<u64>(1);
    if (low < high) {
        u64 count = high - low;
        if (count == one) {
            buffer, status = check_byte(buffer, low, status);
        } else {
            u64 two = core.int_extend<u64>(2);
            u64 middle = low + count / two;
            buffer, status = check_range(buffer, low, middle, status);
            buffer, status = check_range(buffer, middle, high, status);
        };
    };
    buffer, status
};
(*Packet, bool)(u64, bool) make_checked"#)
        .replace("u8[count] bytes;", "u8[count] bytes; u64 zero = 0; Validation result = Validation::valid; bytes, result = check_range(bytes, zero, count, result);");
    let recursive_nonlocal = recursive_recommit
        .replace("(u8[], Validation)(u8[], u64, Validation) check_byte", "u8 observed = 0;\n(u8[], Validation)(u8[], u64, Validation) check_byte")
        .replace("u8 byte = buffer[index];", "u8 byte = buffer[index]; observed = byte;");
    let nullable_backing = positive.replace(
        "unsafe { data = &?bytes[0]; };",
        "if (count != 0) { unsafe { data = &?bytes[0]; }; };",
    );
    let null_field_live_base = positive.replace("unsafe { data = &?bytes[0]; };", "")
        .replace("u8[count] bytes;", "u8[count] bytes; if (count != 0) { bytes[0]; };");
    let aliased_nullable = nullable_backing.replace(
        "Packet packet = { .data = data; .length = count; };",
        "*?u8 alias = data; Packet packet = { .data = alias; .length = count; };",
    );
    let nullable_descriptor = nullable_backing.replace(
        "else {\n\t\t*?u8 data = null;\n\t\tif (count != 0) { unsafe { data = &?bytes[0]; }; };\n\t\tPacket packet = { .data = data; .length = count; };\n\t\t&packet, false\n\t}",
        "else { null, false }");
    let mixed_descriptor = pure_recommit.replace("&packet, false", "null, false")
        .replace(
            "else {\n\t\t*?u8 data = null;\n\t\tunsafe { data = &?bytes[0]; };\n\t\tPacket packet = { .data = data; .length = count; };\n\t\tnull, false\n\t}",
            "else { null, false }",
        );
    let competing_mixed = mixed_descriptor.replace("u8[count] bytes;", "u8[count] bytes; u8[count] other; if (count != 0) { other[0]; };");
    let missing_failure_receipt = mixed_descriptor.replace("bytes = preserve(bytes, flag);", "");
    let competing_formal = mixed_descriptor
        .replace("(*Packet, bool)(u64, bool) make_checked = fn(count, flag)",
            "(*Packet, bool)(u64, bool, u8[]) make_checked = fn(count, flag, unused)")
        .replace("make_checked = fn(count, flag, unused) {", "make_checked = fn(count, flag, unused) { if (false) { unused[0]; };")
        .replace("i32(u64, bool) inspect_checked = fn(count, flag)",
            "i32(u64, bool, u8[]) inspect_checked = fn(count, flag, buffer)")
        .replace("make_checked(count, flag)", "make_checked(count, flag, buffer)");
    let wrap = |text: &str| text.replace("received, status = make_checked(count, flag);",
        "received, status = pass_checked(count, flag);")
        .replace("i32(u64, bool) inspect_checked", "(*Packet, bool)(u64, bool) pass_checked = fn(count, flag) {\n\t*Packet forwarded, bool marker = make_checked(count, flag);\n\tforwarded, marker\n};\ni32(u64, bool) inspect_checked");
    let wrapper = wrap(&mixed_descriptor);
    let wrapper_passive = wrap(&projecting_length);
    let wrapper_checked_reader = wrap(&checked_reader);
    let wrapper_consuming = wrap(&consuming);
    let wrapper_aliased = wrapper.replace("forwarded, marker\n};", "*Packet moved = forwarded; moved, marker\n};");
    let wrapper_overwritten = wrapper.replace("forwarded, marker\n};", "forwarded = null; forwarded, marker\n};");
    let wrapper_two_callers = wrapper.replace("%%end", "i32(u64, bool) other = fn(count, flag) { *Packet received, bool status = pass_checked(count, flag); if (received != null && status) { 3 } else { 0 } };\n%%end");
    let app = source("private_checked_backing", "src/main.w");
    let values = source("package", "src/values.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (variant, (text, expected_transport, qualified)) in [
            (positive, true, false), (unproved.as_str(), false, false),
            (passive.as_str(), true, false), (projecting_length.as_str(), true, false),
            (repeated_projection.as_str(), false, false), (consuming.as_str(), false, false),
            (checked_reader.as_str(), true, false), (unsupported_guard.as_str(), false, false),
            (overwritten_reader.as_str(), false, false),
            (ambiguous_alias.as_str(), false, false), (nonreturning.as_str(), false, false),
            (length_call.as_str(), false, false),
            (module_sink.as_str(), false, false), (qualified_sink.as_str(), false, true),
            (pure_recommit.as_str(), true, false), (observable_recommit.as_str(), false, false),
            (recursive_recommit.as_str(), true, false), (recursive_nonlocal.as_str(), false, false),
            (nullable_backing.as_str(), true, false), (null_field_live_base.as_str(), true, false),
            (aliased_nullable.as_str(), false, false), (nullable_descriptor.as_str(), false, false),
            (mixed_descriptor.as_str(), true, false), (competing_mixed.as_str(), false, false),
            (missing_failure_receipt.as_str(), false, false), (competing_formal.as_str(), false, false),
            (wrapper.as_str(), true, false), (wrapper_aliased.as_str(), false, false),
            (wrapper_overwritten.as_str(), false, false), (wrapper_two_callers.as_str(), false, false),
            (wrapper_passive.as_str(), true, false), (wrapper_checked_reader.as_str(), true, false),
            (wrapper_consuming.as_str(), false, false),
        ].into_iter().enumerate() {
            let (inputs, order) = if qualified {
                (vec![(declarations(&app, text), vec![namespace("imported", &values)]),
                    (declarations(&values, "%%start\nu16 value = 0;\n%%end"), Vec::new())],
                    vec![app.clone(), values.clone()])
            } else {
                (vec![(declarations(&app, text), Vec::new())], vec![app.clone()])
            };
            let prepared = prepare_scalar_project_with_access(
                inputs,
                order,
                ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            let llvm = emit_scalar_build_project_llvm(&build)
                .unwrap_or_else(|error| panic!("{target_layout:?}, variant {variant}: {error}"))
                .to_text();
            let context = Context::create();
            let buffer = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "private-checked-backing");
            let module = context.create_module_from_ir(buffer).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let producer = module.get_function(&function_with_suffix(&module, "make_checked")).unwrap();
            let consumer = module.get_function(&function_with_suffix(&module, "inspect_checked")).unwrap();
            let consumer_ir = consumer.print_to_string().to_string();
            if text.contains("pass_checked") {
                let wrapper = module.get_function(&function_with_suffix(&module, "pass_checked")).unwrap();
                let wrapper_ir = wrapper.print_to_string().to_string();
                if expected_transport {
                    assert_eq!(wrapper.get_linkage(), inkwell::module::Linkage::Internal);
                    let original_slot = wrapper.get_nth_param(wrapper.count_params() - 1).unwrap().print_to_string().to_string();
                    let calls = wrapper_ir.lines().filter(|line| line.contains("checked_backing_call = call")).collect::<Vec<_>>();
                    assert_eq!(calls.len(), 1, "{wrapper_ir}");
                    assert!(calls[0].contains(&format!("{})", original_slot.trim())), "{wrapper_ir}");
                    assert!(!wrapper_ir.contains("checked_backing_out"), "{wrapper_ir}");
                    assert!(!wrapper_ir.contains("checked_backing_base"), "{wrapper_ir}");
                    assert!(!wrapper_ir.contains("@__wosy_core_free"), "{wrapper_ir}");
                } else {
                    assert_ne!(wrapper.get_linkage(), inkwell::module::Linkage::Internal);
                    assert!(!wrapper_ir.contains("checked_backing_call"), "{wrapper_ir}");
                }
            }
            if expected_transport {
                let producer_ir = producer.print_to_string().to_string();
                assert_eq!(producer.count_params(), 3, "{target_layout:?}: {text}\n{producer_ir}");
                assert_eq!(producer.get_linkage(), inkwell::module::Linkage::Internal);
                let mixed = text == mixed_descriptor || text == wrapper.as_str();
                let allocation = module.get_function("__wosy_core_alloc").unwrap();
                let instructions = || producer.get_basic_blocks().into_iter()
                    .flat_map(|block| block.get_instructions());
                let mut allocations = instructions().filter_map(|instruction| {
                    if instruction.get_opcode() != InstructionOpcode::Call {
                        return None;
                    }
                    let call = CallSiteValue::try_from(instruction).unwrap();
                    if call.get_called_fn_value() != Some(allocation)
                        || instruction.get_operand(1)?.value()?.into_int_value()
                            .get_zero_extended_constant() != Some(1)
                    {
                        return None;
                    }
                    call.try_as_basic_value().basic()
                });
                let original_base = allocations.next().expect("original byte array allocation");
                assert!(allocations.next().is_none(), "{producer_ir}");
                let output_slot = producer.get_last_param().expect("hidden backing result");
                let mut originals = 0;
                let mut nulls = 0;
                let mut original_receipt = None;
                for store in instructions().filter(|instruction| {
                    instruction.get_opcode() == InstructionOpcode::Store
                        && instruction.get_operand(1).unwrap().value() == Some(output_slot)
                }) {
                    use inkwell::values::BasicValue;
                    let value = store.get_operand(0).unwrap().value().expect("published backing");
                    let receipt = value.into_struct_value();
                    if receipt == receipt.get_type().const_zero() {
                        nulls += 1;
                        continue;
                    }
                    // The hidden receipt carries the original data address
                    // together with extent and allocator information. Walk
                    // its SSA insertions, not the user's returned record.
                    let mut current = value;
                    let data = loop {
                        let insertion = current.as_instruction_value().expect("authored backing receipt");
                        assert_eq!(insertion.get_opcode(), InstructionOpcode::InsertValue, "{producer_ir}");
                        let indices = insertion.get_indices();
                        let [index] = indices.as_slice() else {
                            panic!("non-flat backing receipt: {producer_ir}");
                        };
                        if *index == 0 {
                            break insertion.get_operand(1).unwrap().value().unwrap();
                        }
                        current = insertion.get_operand(0).unwrap().value().unwrap();
                    };
                    assert_eq!(data, original_base, "{producer_ir}");
                    assert!(original_receipt.replace(value).is_none_or(|previous| previous == value), "{producer_ir}");
                    originals += 1;
                }
                assert_eq!((originals, nulls), if mixed { (1, 1) } else { (2, 0) }, "{producer_ir}");
                assert_eq!(producer_ir.matches("call void @__wosy_core_free").count(), usize::from(mixed), "{producer_ir}");
                if mixed {
                    use inkwell::values::BasicValue;
                    let retire = instructions().find(|instruction| {
                        instruction.get_opcode() == InstructionOpcode::Call
                            && CallSiteValue::try_from(*instruction).unwrap().get_called_fn_value()
                                == module.get_function("__wosy_core_free")
                    }).unwrap();
                    let pointer = retire.get_operand(0).unwrap().value().unwrap();
                    let backing = pointer.as_instruction_value().unwrap();
                    assert_eq!(backing.get_opcode(), InstructionOpcode::ExtractValue, "{producer_ir}");
                    assert_eq!(backing.get_indices(), vec![0], "{producer_ir}");
                    assert_eq!(backing.get_operand(0).unwrap().value(), original_receipt, "{producer_ir}");
                    assert!(consumer_ir.contains("icmp ne ptr %checked_backing_base, null"), "{consumer_ir}");
                }
                let expected_releases = if text == checked_reader || text == wrapper_checked_reader { 3 } else { 2 };
                assert_eq!(consumer_ir.matches("call void @__wosy_core_free").count(), expected_releases, "{consumer_ir}");
                assert_eq!(consumer_ir.matches("call void @__wosy_core_free(ptr %checked_backing_base)").count(), 1, "{consumer_ir}");
            } else {
                assert_eq!(producer.count_params(), if text == competing_formal.as_str() { 3 } else { 2 });
                assert!(!consumer_ir.contains("checked_backing_call"), "{consumer_ir}");
            }
        }
    }
}

#[test]
fn literal_left_float_comparison_uses_typed_operand_in_unit_condition() {
    for ty in ["f32", "f64"] {
        for comparison in ["b <= 1.0", "1.0 >= b"] {
            let authored = format!(
                "%%start\nu64 seen = 0;\nunit({ty},{ty}) probe = fn(a,b) {{ \
                    if (a >= 1.0 && {comparison}) {{ seen = 1; }}; }};\n\
                    probe(2.0,0.5);\nu64 copy = seen;\n%%end"
            );
            for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
                let identity = source("app", "src/main.w");
                let prepared = prepare_scalar_project(
                    vec![(declarations(&identity, &authored), Vec::new())],
                    vec![identity],
                    ScalarPreparationInputs { target_layout },
                )
                .unwrap_or_else(|failure| panic!("{ty} {comparison}: {:?}", failure.diagnostics));
                let build = analyze_scalar_build(&prepared);
                assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
                emit_scalar_build_project_llvm(&build).expect("conditional IR must verify");
            }
        }
    }
}

#[test]
fn closed_scalar_startup_produces_value_and_validity_but_keeps_addressable_calls() {
    let user = source("workbench", "src/parse_result.w");
    let library = source("parsekit", "src/library.w");
    let code = r#"%%start
*u8(bool) make = fn(present) {
    u8 value = 7;
    *u8 result = null;
    if (present) { result = &value; };
    result
};
*u8(bool) forward = fn(present) { make(present) };
unit(*u8) inspect_address = fn(value) { value; };
%%end"#;
    let startup = r#"%%start
parsekit = namespace parsekit "library.w";
*u8 read_only = parsekit.forward(true);
bool exists = read_only != null;
u8 observed = if (read_only != null) { *read_only } else { 0 };
*u8 addressable = parsekit.forward(true);
parsekit.inspect_address(addressable);
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![
                (declarations(&user, startup), vec![namespace("parsekit", &library)]),
                (declarations(&library, code), Vec::new()),
            ],
            vec![user.clone(), library.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let ctx = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "nullable-scalar");
        let module = ctx.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let producer = function_with_suffix(&module, "make");
        let forwarder = function_with_suffix(&module, "forward");
        let producer_value = format!("{producer}__scalar_value");
        let forwarder_value = format!("{forwarder}__scalar_value");
        for name in [&producer_value, &forwarder_value] {
            let entry = module.get_function(name).unwrap_or_else(|| panic!("missing private value entry {name}"));
            assert_eq!(entry.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(entry.get_type().get_return_type().unwrap().into_struct_type().count_fields(), 2);
            assert!(!call_targets(&module, name).iter().flatten().any(|target| target == "__wosy_core_alloc"), "{ir}");
        }
        assert!(direct_calls(&module, &forwarder_value).contains(&producer_value));
        let calls = direct_calls(&module, "main");
        assert_eq!(calls.iter().filter(|callee| *callee == &forwarder_value).count(), 1);
        assert_eq!(calls.iter().filter(|callee| *callee == &forwarder).count(), 1);
        assert!(direct_calls(&module, &producer).iter().any(|target| target == "__wosy_core_alloc"));
    }
}

#[test]
fn distinct_checked_backings_cross_independent_forwarding_chains() {
    let module_text = |suffix: &str, depth: usize| {
        let tag = suffix.to_ascii_lowercase();
        let mut text = format!(r#"
struct Packet{suffix} {{ *?u8 data; u64 length; }}
(*Packet{suffix}, bool)(u64, bool) make_{tag} = fn(count, flag) {{
    u8[count] bytes;
    if (flag) {{
        *?u8 data = null; unsafe {{ data = &?bytes[0]; }};
        Packet{suffix} packet = {{ .data = data; .length = count; }};
        &packet, true
    }} else {{
        *?u8 data = null; unsafe {{ data = &?bytes[0]; }};
        Packet{suffix} packet = {{ .data = data; .length = count; }};
        &packet, false
    }}
}};
"#);
        let mut previous = format!("make_{tag}");
        for index in 0..depth {
            let next = format!("relay_{tag}_{index}");
            text.push_str(&format!(r#"
(*Packet{suffix}, bool)(u64, bool) {next} = fn(count, flag) {{
    *Packet{suffix} value, bool status = {previous}(count, flag);
    value, status
}};
"#));
            previous = next;
        }
        text.push_str(&format!(r#"
i32(u64, bool) inspect_{tag} = fn(count, flag) {{
    *Packet{suffix} value = null; bool status = false;
    value, status = {previous}(count, flag);
    if (value != null && status) {{ 1 }} else {{ 0 }}
}};
(*Packet{suffix}, bool)(u64, bool) relay_{tag}_side = fn(count, flag) {{
    *Packet{suffix} value, bool status = {previous}(count, flag);
    value, status
}};
i32(u64, bool) inspect_{tag}_other = fn(count, flag) {{
    *Packet{suffix} value = null; bool status = false;
    value, status = relay_{tag}_side(count, flag);
    if (value != null && status) {{ 1 }} else {{ 0 }}
}};
"#));
        text
    };
    let first = module_text("Alpha", 14);
    let second = module_text("Beta", 2);
    let src = source("checked_backing_cohorts", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for escaped in [false, true] {
            let alias = if escaped {
                r#"*PacketAlpha leaked = null;
                i32(u64, bool) observe_other = fn(count, flag) {
                    *PacketAlpha value, bool status = relay_alpha_13(count, flag);
                    leaked = value; status; 0
                };"#
            } else { "" };
            let authored = format!("%%start
{first}
{second}
{alias}
%%end");
            let candidate = prepare_scalar_project_with_access(
                vec![(declarations(&src, &authored), Vec::new())], vec![src.clone()],
                ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
            let build = analyze_scalar_build(&candidate);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            let llvm = emit_scalar_build_project_llvm(&build)
                .unwrap_or_else(|error| panic!("{target_layout:?}, escaped={escaped}: {error}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(
                MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "independent checked backing cohorts"),
            ).unwrap();
            module.verify().unwrap();
            use inkwell::{module::Linkage, values::AnyValue};
            for (name, depth, admitted) in [("alpha", 14, !escaped), ("beta", 2, true)] {
                let function = |symbol: String| module.get_function(&function_with_suffix(&module, &symbol)).unwrap();
                let make = function(format!("make_{name}"));
                assert_eq!(make.count_params(), if admitted { 3 } else { 2 });
                assert_eq!(make.get_linkage() == Linkage::Internal, admitted);
                for sink in [format!("inspect_{name}"), format!("inspect_{name}_other")] {
                    let sink_ir = function(sink).print_to_string().to_string();
                    assert_eq!(sink_ir.matches("call void @__wosy_core_free(ptr %checked_backing_base)").count(), usize::from(admitted));
                }
                for ordinal in (0..depth).map(|index| index.to_string()).chain(std::iter::once("side".to_owned())) {
                    let relay = function(format!("relay_{name}_{ordinal}"));
                    let body = relay.print_to_string().to_string();
                    assert_eq!(relay.get_linkage() == Linkage::Internal, admitted);
                    assert_eq!(relay.count_params(), if admitted { 3 } else { 2 });
                    assert_eq!(body.matches("checked_backing_call = call").count(), usize::from(admitted));
                    assert!(!body.contains("call void @__wosy_core_free"));
                }
            }
            if !escaped {
                if let Some(output) = std::env::var_os("WOSY_DEV4_CHECKED_COHORTS_IR_DIR") {
                    let alpha = function_with_suffix(&module, "inspect_alpha");
                    let beta = function_with_suffix(&module, "inspect_beta");
                    let alpha_other = function_with_suffix(&module, "inspect_alpha_other");
                    let beta_other = function_with_suffix(&module, "inspect_beta_other");
                    let adapter = format!(r#"
define i32 @wosy_select_checked_backing(i32 %which, i64 %count, i32 %flag) {{
    %predicate = icmp ne i32 %flag, 0
    switch i32 %which, label %beta_other [
      i32 0, label %alpha
      i32 1, label %alpha_other
      i32 2, label %beta
    ]
alpha:
    %a = call i32 @{alpha}(i64 %count, i1 %predicate)
    ret i32 %a
alpha_other:
    %aa = call i32 @{alpha_other}(i64 %count, i1 %predicate)
    ret i32 %aa
beta:
    %b = call i32 @{beta}(i64 %count, i1 %predicate)
    ret i32 %b
beta_other:
    %bb = call i32 @{beta_other}(i64 %count, i1 %predicate)
    ret i32 %bb
}}
"#);
                    let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                    let ir = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                    std::fs::write(std::path::PathBuf::from(output).join(format!("{layout}-checked-backing-cohorts.ll")),
                        format!("{ir}{adapter}")).unwrap();
                }
            }
        }
    }
}

#[test]
fn checked_reference_return_keeps_the_original_projected_backing() {
    let authored = include_str!("fixtures/projected-owner-returned-reference.w");
    let source_text = {
        let mut wrappers = String::new();
        let mut previous = "_make".to_owned();
        for depth in 0..13 {
            let name = format!("_carry{depth}");
            wrappers.push_str(&format!("*u64(u64,u64) {name} = fn(count,index) {{ {previous}(count,index) }};\n"));
            previous = name;
        }
        authored.replace("u64(u64,u64) observe", &format!("{wrappers}u64(u64,u64) observe"))
            .replace("*u64 result = _make(count,index);", &format!("*u64 result = {previous}(count,index);"))
            .replace("%%end", r#"
u64(u64,u64) direct = fn(count,index) {
    *u64 result = _make(count,index);
    if (result == null) { 0 } else { *result }
};
%%end"#)
    };
    verify_projected_checked_result(&source_text, 13);
}

#[test]
fn checked_reference_return_preserves_a_detached_projected_allocation() {
    let source_text = include_str!("fixtures/projected-owner-returned-reference.w").replace(
        "&envelope.values[index]", "u64[] detached = envelope.values;\n    &detached[index]",
    );
    verify_projected_checked_result(&source_text, 0);
}

#[test]
fn checked_projected_reference_coexists_with_an_independent_owning_struct_result() {
    let source_text = include_str!("fixtures/projected-owner-returned-reference.w").replace("%%end", r#"
struct Reading { *?u8 data; u64 length; }
Reading(u64) make_reading = fn(length) {
    u8[length] backing;
    backing[0] = 19;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Reading reading_packet = { .data = data; .length = length; };
    reading_packet
};
u64(u64) drive = fn(length) {
    Reading left = make_reading(length);
    Reading right = make_reading(length);
    *Reading left_view = if (length == 0) { &right } else { &left };
    (*left_view).length + right.length
};
u64 top_result = drive(2);
%%end"#);
    verify_projected_checked_result(&source_text, 0);
}

#[test]
fn checked_projected_reference_retires_only_unescaped_indexed_siblings() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-reference.w");
    verify_indexed_checked_result(source_text, false);
}

#[test]
fn checked_projected_reference_selects_an_authored_local_backing_at_the_return_join() {
    let base = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("u64(u64) factory", "u64(u64) alternate_factory = fn(index) { index + 100 };\nu64(u64) factory")
        .replace("sibling = [factory;", "sibling = [alternate_factory;");
    let left = "&root[0].tips[0].payload[index]";
    let right = "&root[0].tips[1].payload[index]";
    let direct = base.replace(left, &format!("if (index == 0) {{ {left} }} else {{ {right} }}"));
    verify_indexed_checked_result_artifact(&direct, false, "direct-join-");
    let nested = base.replace(left, &format!(
        "if (index == 0) {{ {left} }} else {{ if (index == 1) {{ {right} }} else {{ {left} }} }}"));
    verify_indexed_checked_result_artifact(&nested, false, "direct-join-nested-");
}

#[test]
fn checked_projected_reference_null_arm_keeps_all_originals_for_local_cleanup() {
    let source = include_str!("fixtures/projected-owner-returned-indexed-reference.w");
    let leaf = "&root[0].tips[0].payload[index]";
    let source = source.replace(leaf, &format!("if (index == count) {{ null }} else {{ {leaf} }}"));
    verify_indexed_checked_result_artifact(&source, false, "direct-join-null-");
    let trap = source.replace("if (result == null) { 0 } else { *result }", "*result");
    assert_ne!(trap, source);
    verify_indexed_checked_result_artifact(&trap, false, "direct-join-null-trap-");
}

#[test]
fn checked_projected_reference_that_allocates_only_in_the_nonnull_arm() {
    let source = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("_make = fn(count,index) {
", "_make = fn(count,index) {
    if (index == count) { null } else {
")
        .replace("&root[0].tips[0].payload[index]
", "&root[0].tips[0].payload[index]
    }
");
    verify_indexed_checked_result_artifact(&source, false, "arm-local-null-");
}

#[test]
fn checked_projected_reference_nested_choice_ends_at_its_actual_enclosing_owner_scope() {
    let base = include_str!("fixtures/projected-owner-returned-indexed-reference.w");
    let input = base
        .replace("u64(u64) factory", "u64(u64) alternate_factory = fn(index) { index + 100 };\nu64(u64) factory")
        .replace("sibling = [factory;", "sibling = [alternate_factory;")
        .replace("_make = fn(count,index) {\n", "_make = fn(count,index) {\n    if (index == count) { null } else {\n")
        .replace("&root[0].tips[0].payload[index]\n",
            "if (index == 0) { &root[0].tips[0].payload[index] } else { &root[0].tips[1].payload[index] }\n    }\n");
    verify_indexed_checked_result_artifact(&input, false, "arm-local-null-nested-");
}

#[test]
fn checked_projected_reference_cleans_distinct_lexical_owner_trees_in_both_arms() {
    let base = include_str!("fixtures/projected-owner-returned-indexed-reference.w");
    let (head, body) = base.split_once("_make = fn(count,index) {\n").unwrap();
    let (body, tail) = body.split_once("\n};\nu64(u64,u64) observe").unwrap();
    let other = body.replace("selected = [factory;", "selected = [alternate_factory;");
    let expanded = format!(
        "{head}_make = fn(count,index) {{\n    if (index == 0) {{ {body} }} else {{ {other} }}\n}};\nu64(u64,u64) observe{tail}")
        .replace("u64(u64) factory", "u64(u64) alternate_factory = fn(index) { index + 100 };\nu64(u64) factory");
    verify_indexed_checked_result_artifact(&expanded, false, "arm-local-choices-");
}

#[test]
fn checked_projected_reference_seals_only_its_exact_authored_overload_arm() {
    let source = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make = fn(count,index)",
            "_make = overload { u64() => fn() { 73 }; *u64(u64,u64) => fn(count,index)")
        .replace("&root[0].tips[0].payload[index]\n};", "&root[0].tips[0].payload[index]\n};\n};\nu64 scalar_initializer = _make();")
        .replace("%%end", "u64() sibling_call = fn() { _make() };\n%%end");
    verify_indexed_checked_result_artifact(&source, false, "checked-overload-");
    let receiver = source.replace("u64(u64,u64) observe = fn(count,index)",
        "_inspect = overload { u64() => fn() { 17 }; u64(u64,u64) => fn(count,index)")
        .replace("u64() sibling_call", "};\nu64(u64,u64) observe = fn(count,index) { _inspect(count,index) };\nu64() sibling_call");
    verify_indexed_checked_result_artifact(&receiver, false, "checked-overload-receiver-");
}

#[test]
fn checked_projected_reference_uses_actual_generic_result_instances() {
    let source = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make = fn(count,index) {",
            "generic T;\n*u64(u64,u64,T) _make = fn(count,index,tag) {\n    T exact = tag;\n    exact;")
        .replace("_make(count,index)", "_make<u8>(count,index,7)")
        .replace("%%end", r#"u64(u64,u64) observe_bool = fn(count,index) {
    *u64 result = _make<bool>(count,index,true);
    if (result == null) { 0 } else { *result }
};
%%end"#);
    verify_indexed_checked_result_artifact(&source, false, "checked-generic-");
    let leaf = "&root[0].tips[0].payload[index]";
    let nullable = source.replace(leaf, &format!("if (index == count) {{ null }} else {{ {leaf} }}"));
    verify_indexed_checked_result_artifact(&nullable, false, "checked-generic-null-");
    let forwarded = nullable.replace("_make<u8>(count,index,7)", "_forward8(count,index)")
        .replace("_make<bool>(count,index,true)", "_forward_bool(count,index)")
        .replace("%%end", r#"*u64(u64,u64) _first8 = fn(count,index) { _make<u8>(count,index,7) };
*u64(u64,u64) _first_bool = fn(count,index) { _make<bool>(count,index,true) };
*u64(u64,u64) _forward8 = fn(count,index) { _first8(count,index) };
*u64(u64,u64) _forward_bool = fn(count,index) { _first_bool(count,index) };
%%end"#);
    verify_indexed_checked_result_artifact(&forwarded, false, "checked-generic-null-forward-");
}

#[test]
fn checked_projected_reference_seals_each_real_exclusive_generic_instance() {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make = fn(count,index) {",
            "generic T;\n*!u64(u64,u64,T) _make = fn(count,index,tag) {\n    T exact = tag;\n    exact;")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]")
        .replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
            "*!u64 result = _first8(count,index); *result = 37; *result")
        .replace("%%end", r#"*!u64(u64,u64) _first8 = fn(count,index) { _make<u8>(count,index,7) };
*!u64(u64,u64) _first16 = fn(count,index) { _make<u16>(count,index,300) };
u64(u64,u64) observe16 = fn(count,index) {
    *!u64 result = _first16(count,index);
    *result = 39;
    *result
};
%%end"#);
    let source = source("checked-generic-exclusive", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 2);
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "exact exclusive checked generic instances")).unwrap();
        module.verify().unwrap();
        let observe8 = function_with_suffix(&module, "observe");
        let observe16 = function_with_suffix(&module, "observe16");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observe8}(i64 %count, i64 %index)
    ret i64 %result
}}
define i64 @wosy_checked_projected_observe16(i64 %count, i64 %index) {{
    %result = call i64 @{observe16}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-generic-exclusive.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        let escaped = text.replace("_first16", "first16");
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &escaped), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("public relay negative must reach typed ownership: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(!build.diagnostics().is_empty() || emit_scalar_build_project_llvm(&build).is_err(),
            "{target_layout:?}: escaping one instance may not be borrowed from the valid u8 cohort");
    }
}

#[test]
fn checked_projected_reference_seals_actual_generic_unbound_and_nested_uses() {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make = fn(count,index) {",
            "generic T;\n*u64(u64,u64,T) _make = fn(count,index,tag) {\n    T exact = tag;\n    exact;")
        .replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
            "_make<u8>(count,index,7); u64 before = 0; if (count != 0) { *u64 early = _make<u16>(count+1,index,300); before = *early; }; *(_make<u8>(count+2,index,7)) + before");
    let optional = text.replace("&root[0].tips[0].payload[index]",
        "if (index == count) { null } else { &root[0].tips[0].payload[index] }");
    let source = source("checked-generic-unbound-nested", "src/main.w");
    for (nullable, text) in [(false, text.as_str()), (true, optional.as_str())] {
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            let relevant = ir.lines().filter(|line| line.contains("checked_backing_call") && line.contains(" = call ")
                || line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).collect::<Vec<_>>();
            assert_eq!(relevant.len(), 6, "{relevant:?}");
            if !nullable {
                assert!(relevant.chunks_exact(2).all(|pair| pair[0].contains(" = call ") && pair[1].contains("@__wosy_core_free")), "{relevant:?}");
            }
            assert_eq!(relevant.iter().filter(|line| line.contains("@__wosy_core_free")).count(), 3);
            assert_eq!(ir.contains("checked_projected_present"), nullable, "exact optional owner retirement");
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "exact generic discarded, nested and immediate receivers")).unwrap();
            module.verify().unwrap();
            let observer = function_with_suffix(&module, "observe");
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
    "#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-generic-unbound-nested{}.ll", if nullable { "-null" } else { "" })),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
    }
}

#[test]
fn checked_projected_reference_joins_actual_generic_variants_at_private_return() {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make = fn(count,index) {",
            "generic T;\n*!u64(u64,u64,T) _make = fn(count,index,tag) {\n    T exact = tag;\n    exact;")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]")
        .replace("u64(u64,u64) observe", r#"*!u64(u64,u64) _relay = fn(count,index) {
    if (index == 0) { _make<u8>(count,index,7) } else { _make<u16>(count+1,index,300) }
};
u64(u64,u64) observe"#)
        .replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
            "*!u64 result = _relay(count,index); *result = 37; *result");
    let trapping = text.replace("&!root[0].tips[0].payload[index]",
        "if (index == count) { null } else { &!root[0].tips[0].payload[index] }");
    let optional = trapping.replace("*result = 37; *result", "if (result == null) { 0 } else { *result = 37; *result }");
    let lexical = |source: &str| source.replace("{ _make<u8>(count,index,7) }",
        "{ *!u64 original = _make<u8>(count,index,7); *!u64 moved = original; moved }")
        .replace("{ _make<u16>(count+1,index,300) }",
            "{ *!u64 original = _make<u16>(count+1,index,300); *!u64 moved = original; moved }");
    let lexical_exact = lexical(&text);
    let lexical_nullable = lexical(&optional);
    let lexical_shared = lexical_exact.replace("*!u64", "*u64").replace("&!root", "&root")
        .replace("_make<u16>(count+1,index,300)", "_make<u16>(count,index,300)")
        .replace("*result = 37; *result", "*result");
    let source = source("checked-generic-joined-return", "src/main.w");
    for (suffix, source_text) in [("", &text), ("-null", &optional), ("-trap", &trapping),
        ("-lexical", &lexical_exact), ("-lexical-null", &lexical_nullable), ("-lexical-shared", &lexical_shared)] {
        let nullable = matches!(suffix, "-null" | "-trap" | "-lexical-null");
        let text = source_text.as_str();
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
            let prepared = prepare(&text).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}/{suffix}: {failure}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "exact generic variant join at private return")).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let relay = module.get_function(&function_with_suffix(&module, "_relay")).unwrap();
            let relay_ir = relay.print_to_string().to_string();
            assert_eq!(relay.count_params(), 3);
            assert_eq!(relay_ir.lines().filter(|line| line.contains("checked_backing_call") && line.contains(" = call ")).count(), 2);
            assert!(!relay_ir.contains("@__wosy_core_free") && !relay_ir.contains("@__wosy_core_alloc"));
            assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
            assert_eq!(ir.contains("checked_projected_present"), nullable);
            let observer = function_with_suffix(&module, "observe");
            if suffix == "-trap" {
                let checked = function_with_suffix(&module, "check_non_null_address");
                let caller = module.get_function(&observer).unwrap().print_to_string().to_string();
                let guard = caller.find(&format!("call void @{checked}(")).expect("linked D-0033 null guard");
                let write = caller.find(", ptr %deref").expect("actual checked scalar store");
                assert!(guard < write);
            }
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
    "#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-generic-joined-return{suffix}.ll")),
                    format!("{ir}{adapter}")).unwrap();
            }
            let escaped = prepare(&text.replace("_relay", "relay"))
                .unwrap_or_else(|failure| panic!("public relay negative must reach typed analysis: {:?}", failure.diagnostics));
            let built = analyze_scalar_build(&escaped);
            assert!(!built.diagnostics().is_empty() || emit_scalar_build_project_llvm(&built).is_err(),
                "unclosed public branch cannot forward its private physical owner");
            if suffix == "-lexical" {
                let stale = text.replacen("*!u64 moved = original; moved", "*!u64 moved = original; *original; moved", 1);
                let stale = prepare(&stale).unwrap_or_else(|failure|
                    panic!("moved name negative should reach typed reference analysis: {:?}", failure.diagnostics));
                assert!(!analyze_scalar_build(&stale).diagnostics().is_empty(),
                    "an exclusive branch-local handle cannot be read after moving it");
            }
        }
    }
}

#[test]
fn checked_projected_reference_seals_two_independent_concrete_recipes_at_one_join() {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-reference.w");
    let (prelude, tail) = fixture.split_once("*u64(u64,u64) _make").unwrap();
    let (body, observer) = tail.split_once("u64(u64,u64) observe").unwrap();
    let generic_body = body.replace("= fn(count,index) {", "= fn(count,index,tag) {\n    T exact = tag;\n    exact;")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]");
    let nullable_second = generic_body.replace("&!root[0].tips[0].payload[index]",
        "if (index == count) { null } else { &!root[0].tips[0].payload[index] }");
    let observer = observer.replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
        "*!u64 result = _relay(count,index); if (result == null) { 0 } else { *result = 37; *result }");
    let relay = "*!u64(u64,u64) _relay = fn(count,index) { if (index == 0) { _make<u8>(count,index,7) } else { _second<u16>(count+1,index,300) } };";
    let compose = |second: &str| format!(
        "{prelude}generic T;\n*!u64(u64,u64,T) _make{generic_body}generic T;\n*!u64(u64,u64,T) _second{second}{relay}u64(u64,u64) observe{observer}");
    let text = compose(&nullable_second);
    let invalid = compose(&nullable_second.replace("tips[0].payload[index]", "tips[2].payload[index]"));
    let source = source("checked-generic-independent-joined-return", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        let prepared = prepare(&text).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        assert!(ir.contains("checked_projected_present"));
        assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "joined return from separate exact generic producers")).unwrap();
        module.verify().unwrap();
        let observer = function_with_suffix(&module, "observe");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-generic-independent-joined-return.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        if let Ok(prepared) = prepare(&invalid) {
            let built = analyze_scalar_build(&prepared);
            assert!(!built.diagnostics().is_empty() || emit_scalar_build_project_llvm(&built).is_err(),
                "a sibling recipe with the same type cannot substitute for the missing original");
        }
    }
}

#[test]
fn checked_projected_reference_seals_a_monomorphic_and_concrete_generic_producer_at_one_join() {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-reference.w");
    let (prelude, tail) = fixture.split_once("*u64(u64,u64) _make").unwrap();
    let (body, observer) = tail.split_once("u64(u64,u64) observe").unwrap();
    let generic_body = body.replace("= fn(count,index) {", "= fn(count,index,tag) {\n    T exact = tag;\n    exact;")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]");
    let monomorphic = body.replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]");
    let nullable_second = generic_body.replace("&!root[0].tips[0].payload[index]",
        "if (index == count) { null } else { &!root[0].tips[0].payload[index] }");
    let observer = observer.replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
        "*!u64 result = _relay(count,index); if (result == null) { 0 } else { *result = 37; *result }");
    let relay = "*!u64(u64,u64) _relay = fn(count,index) { if (index == 0) { _make(count,index) } else { _second<u16>(count+1,index,300) } };";
    let compose = |second: &str| format!(
        "{prelude}*!u64(u64,u64) _make{monomorphic}generic T;\n*!u64(u64,u64,T) _second{second}{relay}u64(u64,u64) observe{observer}");
    let text = compose(&nullable_second);
    let invalid = compose(&nullable_second.replace("tips[0].payload[index]", "tips[2].payload[index]"));
    let source = source("checked-mixed-independent-joined-return", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        let prepared = prepare(&text).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        assert!(ir.contains("checked_projected_present"));
        assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "joined return from independently authenticated ordinary and generic producers")).unwrap();
        module.verify().unwrap();
        let observer = function_with_suffix(&module, "observe");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-mixed-independent-joined-return.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        if let Ok(prepared) = prepare(&invalid) {
            let built = analyze_scalar_build(&prepared);
            assert!(!built.diagnostics().is_empty() || emit_scalar_build_project_llvm(&built).is_err(),
                "a sibling recipe with the same type cannot substitute for the missing original");
        }
    }
}

#[test]
fn checked_projected_reference_seals_two_independent_monomorphic_producers_at_one_join() {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-reference.w");
    let (prelude, tail) = fixture.split_once("*u64(u64,u64) _make").unwrap();
    let (body, observer) = tail.split_once("u64(u64,u64) observe").unwrap();
    let generic_body = body.replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]");
    let nullable_second = generic_body.replace("&!root[0].tips[0].payload[index]",
        "if (index == count) { null } else { &!root[0].tips[0].payload[index] }");
    let observer = observer.replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
        "*!u64 result = _relay(count,index); if (result == null) { 0 } else { *result = 37; *result }");
    let relay = "*!u64(u64,u64) _relay = fn(count,index) { if (index == 0) { _make(count,index) } else { _second(count+1,index) } };";
    let compose = |second: &str| format!(
        "{prelude}*!u64(u64,u64) _make{generic_body}*!u64(u64,u64) _second{second}{relay}u64(u64,u64) observe{observer}");
    let text = compose(&nullable_second);
    let invalid = compose(&nullable_second.replace("tips[0].payload[index]", "tips[2].payload[index]"));
    let source = source("checked-monomorphic-independent-joined-return", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        let prepared = prepare(&text).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        assert!(ir.contains("checked_projected_present"));
        assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "joined return from separate exact monomorphic producers")).unwrap();
        module.verify().unwrap();
        let observer = function_with_suffix(&module, "observe");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-monomorphic-independent-joined-return.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        if let Ok(prepared) = prepare(&invalid) {
            let built = analyze_scalar_build(&prepared);
            assert!(!built.diagnostics().is_empty() || emit_scalar_build_project_llvm(&built).is_err(),
                "a sibling recipe with the same type cannot substitute for the missing original");
        }
    }
}

#[test]
fn checked_projected_reference_keeps_all_concrete_relay_leaves_without_a_branch_cutoff() {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-reference.w");
    let (prelude, tail) = fixture.split_once("*u64(u64,u64) _make").unwrap();
    let (body, observer) = tail.split_once("u64(u64,u64) observe").unwrap();
    let generic_body = body.replace("= fn(count,index) {", "= fn(count,index,tag) {\n    T exact = tag;\n    exact;");
    fn branches(first: usize, end: usize) -> String {
        if end == first + 1 { return format!("_recipe{first}<bool>(count+{first},0,true)"); }
        let middle = first + (end-first)/2;
        format!("if (index < {middle}) {{ {} }} else {{ {} }}", branches(first,middle), branches(middle,end))
    }
    let number = 17;
    let mut text = prelude.to_owned();
    for recipe in 0..number {
        text.push_str(&format!("generic T;\n*u64(u64,u64,T) _recipe{recipe}{generic_body}"));
    }
    text.push_str(&format!("*u64(u64,u64) _selected = fn(count,index) {{ {} }};\n", branches(0,number)));
    text.push_str("u64(u64,u64) observe");
    text.push_str(&observer.replace("_make(count,index)", "_selected(count,index)"));
    let source = source("checked-generic-many-exact-leaves", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "complete exact generic branch family")).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let selected = module.get_function(&function_with_suffix(&module, "_selected")).unwrap();
        assert_eq!(selected.count_params(), 3);
        let body = selected.print_to_string().to_string();
        assert_eq!(body.lines().filter(|line| line.contains("checked_backing_call") && line.contains(" = call ")).count(), number);
        assert!(!body.contains("@__wosy_core_alloc") && !body.contains("@__wosy_core_free"));
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let observe = function_with_suffix(&module, "observe");
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observe}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-generic-many-exact-leaves.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
    }
}

#[test]
fn checked_projected_reference_preserves_one_original_through_grounded_recursive_relay() {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make", "*!u64(u64,u64) _make")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]")
        .replace("u64(u64,u64) observe", r#"*!u64(u64,u64,u64) _relay = fn(count,index,remaining) {
    if (remaining == 0) { _make(count,index) } else { _relay(count,index,remaining-1) }
};
u64(u64,u64) observe"#)
        .replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
            "*!u64 result = _relay(count,index,64+count+index); *result = 37; *result");
    let mutual = text.replace("_relay(count,index,remaining-1)", "_again(count,index,remaining-1)")
        .replace("u64(u64,u64) observe",
            "*!u64(u64,u64,u64) _again = fn(count,index,remaining) { _relay(count,index,remaining) };\nu64(u64,u64) observe");
    let nullable = text.replace("&!root[0].tips[0].payload[index]",
        "if (index == count) { null } else { &!root[0].tips[0].payload[index] }")
        .replace("*result = 37; *result", "if (result == null) { 0 } else { *result = 37; *result }");
    let source = source("checked-grounded-recursive-relay", "src/main.w");
    for (suffix, text) in [("", &text), ("-mutual", &mutual), ("-null", &nullable)] {
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "grounded recursive relay keeps actual projected ownership")).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let relay = module.get_function(&function_with_suffix(&module, "_relay")).unwrap();
            assert_eq!(relay.count_params(), 4);
            let body = relay.print_to_string().to_string();
            assert_eq!(body.lines().filter(|line| line.contains("checked_backing_call") && line.contains(" = call ")).count(), 2);
            assert!(!body.contains("@__wosy_core_alloc") && !body.contains("@__wosy_core_free"));
            if suffix == "-mutual" {
                let mutual_ir = module.get_function(&function_with_suffix(&module, "_again")).unwrap();
                assert_eq!(mutual_ir.count_params(), 4);
                let body = mutual_ir.print_to_string().to_string();
                assert_eq!(body.lines().filter(|line| line.contains("checked_backing_call") && line.contains(" = call ")).count(), 1);
                assert!(!body.contains("@__wosy_core_alloc") && !body.contains("@__wosy_core_free"));
            }
            assert_eq!(ir.contains("checked_projected_present"), suffix == "-null");
            let observer = function_with_suffix(&module, "observe");
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
    "#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-grounded-recursive-relay{suffix}.ll")),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
    }
}

#[test]
fn checked_projected_reference_preserves_one_concrete_generic_original_through_grounded_recursive_relays() {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make = fn(count,index) {",
            "generic T;\n*!u64(u64,u64,T) _make = fn(count,index,tag) {\n    T exact = tag;\n    exact;")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]")
        .replace("u64(u64,u64) observe", r#"*!u64(u64,u64,u64) _relay = fn(count,index,remaining) {
    if (remaining == 0) { _make<bool>(count,index,true) } else { _relay(count,index,remaining-1) }
};
u64(u64,u64) observe"#)
        .replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
            "*!u64 result = _relay(count,index,64+count+index); *result = 37; *result");
    let mutual = text.replace("_relay(count,index,remaining-1)", "_again(count,index,remaining-1)")
        .replace("u64(u64,u64) observe",
            "*!u64(u64,u64,u64) _again = fn(count,index,remaining) { _relay(count,index,remaining) };\nu64(u64,u64) observe");
    let nullable = text.replace("&!root[0].tips[0].payload[index]",
        "if (index == count) { null } else { &!root[0].tips[0].payload[index] }")
        .replace("*result = 37; *result", "if (result == null) { 0 } else { *result = 37; *result }");
    let two = mutual.replace("_make<bool>(count,index,true)",
        "if (index == 0) { _make<bool>(count,index,true) } else { _make<u16>(count+1,index,300) }");
    let source = source("checked-grounded-concrete-recursive-relay", "src/main.w");
    for (suffix, text) in [("", &text), ("-mutual", &mutual), ("-null", &nullable), ("-two", &two)] {
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "grounded recursive relay keeps actual projected ownership")).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let relay = module.get_function(&function_with_suffix(&module, "_relay")).unwrap();
            assert_eq!(relay.count_params(), 4);
            let body = relay.print_to_string().to_string();
            assert_eq!(body.lines().filter(|line| line.contains("checked_backing_call") && line.contains(" = call ")).count(), if suffix == "-two" { 3 } else { 2 });
            assert!(!body.contains("@__wosy_core_alloc") && !body.contains("@__wosy_core_free"));
            if matches!(suffix, "-mutual" | "-two") {
                let mutual_ir = module.get_function(&function_with_suffix(&module, "_again")).unwrap();
                assert_eq!(mutual_ir.count_params(), 4);
                let body = mutual_ir.print_to_string().to_string();
                assert_eq!(body.lines().filter(|line| line.contains("checked_backing_call") && line.contains(" = call ")).count(), 1);
                assert!(!body.contains("@__wosy_core_alloc") && !body.contains("@__wosy_core_free"));
            }
            assert_eq!(ir.contains("checked_projected_present"), suffix == "-null");
            let observer = function_with_suffix(&module, "observe");
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
    "#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-grounded-concrete-recursive-relay{suffix}.ll")),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
    }
}

fn authored_inline_checked_table() -> String {
    include_str!("fixtures/projected-owner-inline-tree.w")
        .replace("\r\n", "\n")
        .replace("Branch[](u64)", "*u64(u64)")
        .replace("        root\n", "        &root[0].tips[0].payload[0]\n")
        .replace("    Branch[] incoming = selected(count);\n    *(u64[]) first = &incoming[0].tips[0].payload;\n    *(u64[]) second = &incoming[0].tips[1].payload;\n    (*first)[0] + (*second)[0]",
            "    *u64 chosen = selected(count);\n    if (chosen == null) { 0 } else { *chosen }")
}

fn nullable_inline_checked_table(text: &str) -> String {
    text.replacen("slots = [fn(count) {\n", "slots = [fn(count) {\n        if (count == 0) { null } else {\n", 1)
        .replacen("    }, fn(count)", "        }\n    }, fn(count)", 1)
}

#[test]
fn checked_projected_reference_forwards_a_selected_anonymous_original_to_its_caller() {
    let text = authored_inline_checked_table()
        .replace("u64(u64,u64) observe = fn(count,selector)", "*u64(u64,u64) _choose = fn(count,selector)")
        .replace("    *u64(u64) selected = slots[selector];\n    *u64 chosen = selected(count);\n    if (chosen == null) { 0 } else { *chosen }",
            "    slots[selector](count)")
        .replace("%%end", "u64(u64,u64) observe = fn(count,selector) { *u64 result = _choose(count,selector); *result };\n%%end");
    let relayed = text.replace("*u64 result = _choose(count,selector);", "*u64 result = _later(count,selector);")
        .replace("u64(u64,u64) observe",
            "*u64(u64,u64) _later = fn(count,selector) { _choose(count,selector) };\nu64(u64,u64) observe");
    let optional = nullable_inline_checked_table(&relayed).replace("; *result };", "; if (result == null) { 0 } else { *result } };");
    let exclusive = relayed.replace("*u64(", "*!u64(").replace("*u64 result", "*!u64 result")
        .replace("&root[0].tips[0].payload[0]", "&!root[0].tips[0].payload[0]")
        .replace("; *result };", "; *result = 37; *result };");
    let lexical = relayed.replace("    slots[selector](count)\n",
        "    *u64 held = slots[selector](count); *u64 next = held; next\n");
    let lexical_exclusive = exclusive.replace("    slots[selector](count)\n",
        "    *!u64 held = slots[selector](count); *!u64 next = held; next\n");
    let branch = relayed.replace("    slots[selector](count)",
        "    if (selector == 0) { slots[0](count) } else { slots[selector](count+1) }");
    let branch_null = nullable_inline_checked_table(&branch).replace("; *result };", "; if (result == null) { 0 } else { *result } };");
    let branch_exclusive = exclusive.replace("    slots[selector](count)", r#"    if (selector == 0) {
        *!u64 first = slots[0](count); *!u64 moved = first; moved
    } else {
        *!u64 first = slots[selector](count+1); *!u64 moved = first; moved
    }"#);
    let direct = r#"
*u64(u64) _direct = fn(count) {
    Branch[count+1] root;
    Leaf[count+2] leaves;
    u64[] selected = [second_factory; count+1];
    u64[] sibling = [first_factory; count+3];
    leaves[0].payload = selected;
    leaves[1].payload = sibling;
    root[0].tips = leaves;
    &root[0].tips[0].payload[0]
};
%%end"#;
    let mixed = relayed.replace("    slots[selector](count)",
        "    if (selector == 0) { slots[0](count) } else { _direct(count+1) }").replace("%%end", direct);
    let mixed_nullable = nullable_inline_checked_table(&mixed).replace("; *result };",
        "; if (result == null) { 0 } else { *result } };");
    let mixed_named_nullable = mixed
        .replace("_direct = fn(count) {", "_direct = fn(count) { if (count == 1) { null } else {")
        .replace("    &root[0].tips[0].payload[0]\n};\n%%end", "    &root[0].tips[0].payload[0]\n} };\n%%end")
        .replace("; *result };", "; if (result == null) { 0 } else { *result } };");
    let mixed_exclusive = mixed.replace("*u64(", "*!u64(").replace("*u64 result", "*!u64 result")
        .replace("&root[0].tips[0].payload[0]", "&!root[0].tips[0].payload[0]")
        .replace("; *result };", "; *result = 37; *result };");
    let mixed_sibling = mixed.replace("%%end", r#"u64(u64) observe_sibling = fn(count) {
    *u64 value = _direct(count+1);
    *value
};
%%end"#);
    let mixed_sibling_discard = mixed_sibling.replace("*u64 value = _direct(count+1);\n    *value", "_direct(count+1);\n    20");
    let mixed_sibling_immediate = mixed_sibling.replace("*u64 value = _direct(count+1);\n    *value", "*(_direct(count+1))");
    let mixed_sibling_peers = mixed_sibling
        .replace("*u64 value = _direct(count+1);", "*u64 value = _peer2(count+1);")
        .replace("%%end", r#"*u64(u64) _peer1 = fn(count) { *u64 held = _direct(count); *u64 alias = held; alias };
*u64(u64) _peer2 = fn(count) { _peer1(count) };
%%end"#);
    let mixed_sibling_peers_null = mixed_sibling_peers
        .replace("_direct = fn(count) {", "_direct = fn(count) { if (count == 1) { null } else {")
        .replace("    &root[0].tips[0].payload[0]\n};\nu64(u64) observe_sibling", "    &root[0].tips[0].payload[0]\n} };\nu64(u64) observe_sibling")
        .replace("; *result };", "; if (result == null) { 0 } else { *result } };")
        .replace("    *value\n};", "    if (value == null) { 0 } else { *value }\n};");
    let mixed_overload = mixed
        .replace("if (selector == 0) { slots[0](count) } else { _direct(count+1) }",
            "u64 next_count = count+1; if (selector == 0) { slots[0](count) } else { _direct(next_count) }")
        .replace("*u64(u64) _direct = fn(count) {", "_direct = overload { u64() => fn() { 73 }; *u64(u64) => fn(count) {")
        .replace("    &root[0].tips[0].payload[0]\n};\n%%end",
            "    &root[0].tips[0].payload[0]\n}; };\nu64() observe_scalar = fn() { _direct() };\n%%end");
    let mixed_passive_copy = mixed
        .replace("struct Leaf", "struct copy Tag { u64 delta; u64[2] markers; }\nstruct Leaf")
        .replace("*u64(u64,u64) _choose = fn(count,selector)", "*u64(u64,u64,Tag) _choose = fn(count,selector,tag)")
        .replace("_direct(count+1)", "_direct(count+tag.delta,tag)")
        .replace("{ _choose(count,selector) }",
            "{ Tag tag = { .delta = 1; .markers = [17,19]; }; _choose(count,selector,tag) }")
        .replace("*u64(u64) _direct = fn(count) {\n    Branch[count+1]",
            "*u64(u64,Tag) _direct = fn(count,tag) {\n    tag.markers[0];\n    Branch[count+1]");
    let mixed_passive_copy_peers = mixed_passive_copy
        .replace("%%end", r#"*u64(u64,Tag) _peer1 = fn(count,tag) { *u64 first = _direct(count,tag); *u64 next = first; next };
*u64(u64,Tag) _peer2 = fn(count,tag) { tag.markers[0]; _peer1(count,tag) };
u64(u64) observe_sibling = fn(count) {
    Tag tag = { .delta = 1; .markers = [17,19]; };
    *u64 held = _peer2(count+tag.delta,tag);
    *held
};
%%end"#);
    let mixed_passive_copy_peer_return = mixed_passive_copy_peers
        .replace("_direct(count+tag.delta,tag)", "_peer2(count+tag.delta,tag)");
    let mixed_passive_copy_peer_return_null = mixed_passive_copy_peer_return
        .replace("_direct = fn(count,tag) {", "_direct = fn(count,tag) { if (count == 1) { null } else {")
        .replace("    &root[0].tips[0].payload[0]\n};\n*u64(u64,Tag) _peer1",
            "    &root[0].tips[0].payload[0]\n} };\n*u64(u64,Tag) _peer1")
        .replace("; *result };", "; if (result == null) { 0 } else { *result } };")
        .replace("    *held\n};", "    if (held == null) { 0 } else { *held }\n};");
    let (_, passive_source_with_peers) = mixed_passive_copy_peer_return.split_once("*u64(u64,Tag) _direct").unwrap();
    let (passive_source, _) = passive_source_with_peers.split_once("*u64(u64,Tag) _peer1").unwrap();
    let mixed_passive_copy_peer_choice = mixed_passive_copy_peer_return
        .replace("tag.markers[0]; _peer1(count,tag)", "tag.markers[0]; if (count <= 4) { _peer1(count,tag) } else { _alt(count,tag) }")
        .replace("%%end", &format!("*u64(u64,Tag) _alt{}%%end", passive_source.replace("tag.markers[0]", "tag.markers[1]")));
    let mixed_passive_copy_peer_choice_null = mixed_passive_copy_peer_choice
        .replace("if (count <= 4) { _peer1(count,tag) } else { _alt(count,tag) }",
            "if (count > 4) { _peer1(count,tag) } else { _alt(count,tag) }")
        .replace("_alt = fn(count,tag) {", "_alt = fn(count,tag) { if (count == 1) { null } else {")
        .replace("    &root[0].tips[0].payload[0]\n};\n%%end",
            "    &root[0].tips[0].payload[0]\n} };\n%%end")
        .replace("; *result };", "; if (result == null) { 0 } else { *result } };")
        .replace("    *held\n};", "    if (held == null) { 0 } else { *held }\n};");
    let mixed_passive_relay_absence = mixed_passive_copy_peer_return
        .replace("tag.markers[0]; _peer1(count,tag)", "tag.markers[0]; if (count == 1) { null } else { _peer1(count,tag) }")
        .replace("; *result };", "; if (result == null) { 0 } else { *result } };")
        .replace("    *held\n};", "    if (held == null) { 0 } else { *held }\n};");
    let mixed_passive_root_absence = mixed_passive_copy
        .replace("else { _direct(count+tag.delta,tag) }",
            "else { if (count == 0) { null } else { _direct(count+tag.delta,tag) } }")
        .replace("; *result };", "; if (result == null) { 0 } else { *result } };");
    let (before_choose, choose_tail) = mixed.split_once("*u64(u64,u64) _choose").unwrap();
    let (choose_body, remaining) = choose_tail.split_once("*u64(u64,u64) _later").unwrap();
    let two_mixed = format!("{before_choose}*u64(u64,u64) _choose{choose_body}*u64(u64,u64) _other{choose_body}*u64(u64,u64) _later{remaining}")
        .replace("%%end", r#"u64(u64,u64) observe_other = fn(count,selector) {
    *u64 result = _other(count,selector);
    *result
};
%%end"#);
    let two_mixed_nullable = two_mixed
        .replace("_direct = fn(count) {", "_direct = fn(count) { if (count == 1) { null } else {")
        .replace("    &root[0].tips[0].payload[0]\n};\nu64(u64,u64) observe_other",
            "    &root[0].tips[0].payload[0]\n} };\nu64(u64,u64) observe_other")
        .replace("; *result };", "; if (result == null) { 0 } else { *result } };")
        .replace("    *result\n};", "    if (result == null) { 0 } else { *result }\n};");
    let source = source("checked-anonymous-result-forward", "src/main.w");
    for (suffix, text) in [("", &text), ("-relayed", &relayed), ("-null", &optional), ("-exclusive", &exclusive),
        ("-lexical", &lexical), ("-lexical-exclusive", &lexical_exclusive),
        ("-conditional", &branch), ("-conditional-null", &branch_null), ("-conditional-exclusive", &branch_exclusive),
        ("-mixed", &mixed), ("-mixed-null", &mixed_nullable), ("-mixed-named-null", &mixed_named_nullable), ("-mixed-exclusive", &mixed_exclusive), ("-mixed-sibling", &mixed_sibling),
        ("-mixed-sibling-discard", &mixed_sibling_discard), ("-mixed-sibling-immediate", &mixed_sibling_immediate),
        ("-mixed-sibling-peers", &mixed_sibling_peers), ("-mixed-sibling-peers-null", &mixed_sibling_peers_null),
        ("-mixed-overload", &mixed_overload), ("-mixed-passive-copy", &mixed_passive_copy),
        ("-mixed-passive-copy-peers", &mixed_passive_copy_peers),
        ("-mixed-passive-copy-peers-return", &mixed_passive_copy_peer_return),
        ("-mixed-passive-copy-peers-return-null", &mixed_passive_copy_peer_return_null),
        ("-mixed-passive-copy-peers-return-choice", &mixed_passive_copy_peer_choice),
        ("-mixed-passive-copy-peers-return-choice-null", &mixed_passive_copy_peer_choice_null),
        ("-mixed-passive-copy-peers-return-relay-null", &mixed_passive_relay_absence),
        ("-mixed-passive-copy-root-null", &mixed_passive_root_absence), ("-mixed-two-roots", &two_mixed), ("-mixed-two-roots-null", &two_mixed_nullable)] {
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}/{suffix}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "exact selected anonymous result forwarding")).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let relay = module.get_function(&function_with_suffix(&module, "_choose")).unwrap();
            assert_eq!(relay.count_params(), if suffix.starts_with("-mixed-passive-copy") { 4 } else { 3 });
            let body = relay.print_to_string().to_string();
            assert_eq!(body.lines().filter(|line| line.contains("inline_checked_backing_call") && line.contains(" = call ")).count(), if suffix.contains("-conditional") { 2 } else { 1 });
            assert!(!body.contains("@__wosy_core_alloc") && !body.contains("@__wosy_core_free"));
            if suffix.starts_with("-mixed") {
                let mut direct = relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                    .filter(|instruction| instruction.get_name().is_some_and(|name|
                        name.to_bytes().starts_with(b"checked_backing_call")))
                    .filter_map(|instruction| CallSiteValue::try_from(instruction).ok()?.get_called_fn_value());
                let producer = direct.next().expect("named leaf and anonymous leaf must use the same output ABI");
                assert!(direct.next().is_none());
                assert_eq!(producer.count_params(), if suffix.starts_with("-mixed-passive-copy") { 3 } else { 2 });
                if suffix.starts_with("-mixed-passive-copy") {
                    assert!(relay.get_nth_param(2).unwrap().is_pointer_value());
                    assert!(producer.get_nth_param(1).unwrap().is_pointer_value());
                    let producer_ir = producer.print_to_string().to_string();
                    for (ir, field) in [(&body, "%delta"), (&producer_ir, "%markers")] {
                        assert!(ir.contains("alloca [24 x i8]") && ir.contains(field) && ir.contains("@llvm.memmove"), "{ir}");
                    }
                    assert!(producer.get_nth_param(2).unwrap().is_pointer_value(), "the output original has its own hidden slot");
                }
                if suffix.starts_with("-mixed-two-roots") {
                    let other = module.get_function(&function_with_suffix(&module, "_other")).unwrap();
                    let actual = other.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                        .filter(|row| row.get_name().is_some_and(|name| name.to_bytes().starts_with(b"checked_backing_call")))
                        .find_map(|row| CallSiteValue::try_from(row).ok()?.get_called_fn_value());
                    assert_eq!(actual, Some(producer), "both wrappers use exactly the same compiled declared original");
                }
                if suffix == "-mixed-overload" {
                    let observer = module.get_function(&function_with_suffix(&module, "observe_scalar")).unwrap();
                    let sibling = observer.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                        .find_map(|row| CallSiteValue::try_from(row).ok()?.get_called_fn_value()).unwrap();
                    assert_ne!(producer, sibling);
                    assert_eq!(sibling.count_params(), 0);
                    assert!(sibling.print_to_string().to_string().contains("ret i64 73"));
                }
            }
            if suffix.starts_with("-mixed-two-roots") {
                let other = module.get_function(&function_with_suffix(&module, "_other")).unwrap();
                assert_eq!(other.count_params(), 3);
                let other_ir = other.print_to_string().to_string();
                assert!(other_ir.contains("inline_checked_backing_call") && other_ir.contains("%checked_backing_call = call"), "{other_ir}");
            }
            if suffix == "-mixed-passive-copy-root-null" {
                assert_eq!(body.lines().filter(|line| line.contains("store ptr null, ptr %0")).count(), 1, "{body}");
            }
            if suffix.ends_with("-peers-return-relay-null") {
                let peer = module.get_function(&function_with_suffix(&module, "_peer2")).unwrap();
                let ir = peer.print_to_string().to_string();
                assert_eq!(ir.lines().filter(|line| line.contains("store ptr null, ptr %0")).count(), 1, "{ir}");
                assert_eq!(ir.lines().filter(|line| line.contains("checked_backing_call = call")).count(), 1, "{ir}");
            }
            if suffix.contains("-peers-return-choice") {
                let relay = module.get_function(&function_with_suffix(&module, "_peer2")).unwrap();
                let callees = relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                    .filter(|instruction| instruction.get_name().is_some_and(|name|
                        name.to_bytes().starts_with(b"checked_backing_call")))
                    .filter_map(|instruction| CallSiteValue::try_from(instruction).ok()?.get_called_fn_value())
                    .collect::<Vec<_>>();
                assert_eq!(callees.len(), 2);
                for name in ["_peer1", "_alt"] {
                    assert!(callees.contains(&module.get_function(&function_with_suffix(&module, name)).unwrap()));
                }
            }
            if suffix.contains("-peers") {
                for name in ["_peer1", "_peer2"] {
                    let peer = module.get_function(&function_with_suffix(&module, name)).unwrap();
                    let ir = peer.print_to_string().to_string();
                    assert_eq!(peer.count_params(), if suffix.starts_with("-mixed-passive-copy") { 3 } else { 2 });
                    assert!(ir.contains("checked_backing_call = call") && !ir.contains("alloca ptr")
                        && !ir.contains("@__wosy_core_alloc") && !ir.contains("@__wosy_core_free"), "{ir}");
                }
            }
            assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(),
                if suffix.starts_with("-mixed-sibling") || suffix.starts_with("-mixed-passive-copy-peers") || suffix.starts_with("-mixed-two-roots") { 2 } else { 1 });
            let observer = function_with_suffix(&module, "observe");
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
    "#);
                let dir = std::path::PathBuf::from(dir);
                let verify_scalar = if suffix == "-mixed-overload" {
                    let ordinary = function_with_suffix(&module, "observe_scalar");
                    format!("\ndefine i64 @wosy_checked_ordinary_overload() {{\n  %value = call i64 @{ordinary}()\n  ret i64 %value\n}}\n")
                } else { String::new() };
                std::fs::write(dir.join(format!("{layout}-checked-anonymous-result-forward{suffix}.ll")),
                    format!("{ir}{adapter}{verify_scalar}")).unwrap();
                if suffix.starts_with("-mixed-two-roots") {
                    let other = function_with_suffix(&module, "observe_other");
                    let actual = adapter.replace(&format!("@{observer}("), &format!("@{other}("));
                    assert_ne!(adapter, actual);
                    std::fs::write(dir.join(format!("{layout}-checked-anonymous-result-forward{suffix}-other.ll")),
                        format!("{ir}{actual}")).unwrap();
                }
                if suffix.starts_with("-mixed-sibling") || suffix.starts_with("-mixed-passive-copy-peers") {
                    let sibling = function_with_suffix(&module, "observe_sibling");
                    let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
 entry:
    %left = icmp eq i64 %selector, 0
    br i1 %left, label %mixed, label %ordinary
 mixed:
    %by_table = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %by_table
 ordinary:
    %by_name = call i64 @{sibling}(i64 %count)
    ret i64 %by_name
}}
"#);
                    std::fs::write(dir.join(format!("{layout}-checked-anonymous-result-forward{suffix}-actual.ll")),
                        format!("{ir}{adapter}")).unwrap();
                }
            }
            if suffix.starts_with("-mixed-two-roots") {
                let escaped = text.replace("_other", "other");
                let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &escaped), Vec::new())],
                    vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                    .unwrap_or_else(|failure| panic!("escaping alternate wrapper must reach reference analysis: {:?}", failure.diagnostics));
                let built = analyze_scalar_build(&prepared);
                assert!(!built.diagnostics().is_empty() || emit_scalar_build_project_llvm(&built).is_err(),
                    "an unresolved mixed caller cannot share another wrapper's sealed physical backing");
            }
            if suffix.ends_with("-peers-return-choice") {
                let doubled = text.replace("tag.markers[0]; if (count <= 4) { _peer1(count,tag) } else { _alt(count,tag) }",
                    "*u64 first = _peer1(count,tag); *u64 second = _alt(count,tag); if (count <= 4) { first } else { second }");
                assert_ne!(&doubled, text);
                let attempted = prepare_scalar_project_with_access(vec![(declarations(&source, &doubled), Vec::new())],
                    vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
                if let Ok(prepared) = attempted {
                    let build = analyze_scalar_build(&prepared);
                    assert!(!build.diagnostics().is_empty() || emit_scalar_build_project_llvm(&build).is_err(),
                        "two executed origins cannot share one caller-owned forwarding slot");
                }
            }
            if suffix.starts_with("-mixed-passive-copy-peers-return") {
                let escaped = text.replace("_peer2", "peer2");
                let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &escaped), Vec::new())],
                    vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                    .unwrap_or_else(|failure| panic!("public peer must reach reference analysis: {:?}", failure.diagnostics));
                let built = analyze_scalar_build(&prepared);
                assert!(!built.diagnostics().is_empty() || emit_scalar_build_project_llvm(&built).is_err(),
                    "a returned peer cannot use the physical source's hidden output when it escapes the private route");
            }
            if suffix.starts_with("-mixed-passive-copy") {
                let noncopy = text.replace("struct copy Tag", "struct Tag");
                assert_ne!(noncopy, *text);
                let unsafe_plan = prepare_scalar_project_with_access(vec![(declarations(&source, &noncopy), Vec::new())],
                    vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
                if let Ok(prepared) = unsafe_plan {
                    let build = analyze_scalar_build(&prepared);
                    assert!(!build.diagnostics().is_empty() || emit_scalar_build_project_llvm(&build).is_err(),
                        "a NonCopy argument cannot borrow the passive boundary proof");
                }
            }
            if suffix == "-mixed" {
                let escaped = text.replace("_direct", "direct");
                let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &escaped), Vec::new())],
                    vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                    .unwrap_or_else(|failure| panic!("public direct alternative must reach checked analysis: {:?}", failure.diagnostics));
                let built = analyze_scalar_build(&prepared);
                assert!(!built.diagnostics().is_empty() || emit_scalar_build_project_llvm(&built).is_err(),
                    "a private selected anonymous origin cannot authorize an unclosed direct branch");
            }
            let public = text.replace("_choose", "choose");
            if let Ok(prepared) = prepare_scalar_project_with_access(vec![(declarations(&source, &public), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            {
                let build = analyze_scalar_build(&prepared);
                assert!(!build.diagnostics().is_empty() || emit_scalar_build_project_llvm(&build).is_err(),
                    "a returned local allocation cannot change an unclosed callable ABI");
            }
        }
    }
}

#[test]
fn checked_projected_mixed_return_keeps_the_original_from_a_consumed_named_formal() {
    let text = authored_inline_checked_table()
        .replace("u64(u64,u64) observe = fn(count,selector)", "*u64(u64,u64) _choose = fn(count,selector)")
        .replace("    *u64(u64) selected = slots[selector];\n    *u64 chosen = selected(count);\n    if (chosen == null) { 0 } else { *chosen }",
            r#"    if (selector == 0) { slots[0](count) } else {
        Branch[] source = _owned_make(count+1);
        _owned_extract(source)
    }"#)
        .replace("%%end", r#"
Branch[](u64) _owned_make = fn(count) {
    Branch[count+1] root;
    Leaf[count+2] leaves;
    u64[] selected = [second_factory; count+1];
    u64[] sibling = [first_factory; count+3];
    leaves[0].payload = selected;
    leaves[1].payload = sibling;
    root[0].tips = leaves;
    root
};
*u64(Branch[]) _owned_extract = fn(incoming) {
    &incoming[0].tips[0].payload[0]
};
u64(u64,u64) observe = fn(count,selector) { *u64 result = _choose(count,selector); *result };
%%end"#);
    let nullable = text.replace("else {\n        Branch[] source", "else { if (count == 0) { null } else {\n        Branch[] source")
        .replace("_owned_extract(source)\n    }", "_owned_extract(source)\n    } }")
        .replace("; *result };", "; if (result == null) { 0 } else { *result } };");
    assert_ne!(nullable, text);
    let exclusive = |text: &str| text.replace("*u64(", "*!u64(").replace("*u64 result", "*!u64 result")
        .replace("&root[0].tips[0].payload[0]", "&!root[0].tips[0].payload[0]")
        .replace("&incoming[0].tips[0].payload[0]", "&!incoming[0].tips[0].payload[0]")
        .replace("; *result };", "; *result = 37; *result };")
        .replace("else { *result }", "else { *result = 37; *result }");
    let exclusive_required = exclusive(&text);
    let exclusive_nullable = exclusive(&nullable);
    let shared_child = "u64 before = 0; if (count != 0) { *u64 view = &*result; before = *view; }; *result = 37; *result + before - before";
    let exclusive_reborrow = exclusive_required.replace("*result = 37; *result", shared_child);
    let exclusive_reborrow_nullable = exclusive_nullable.replace("*result = 37; *result", shared_child);
    let source = source("checked-anonymous-result-mixed-owning-input", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        for (optional, mode, text) in [(false, "", &text), (true, "", &nullable),
            (false, "-exclusive", &exclusive_required), (true, "-exclusive", &exclusive_nullable),
            (false, "-exclusive-reborrow", &exclusive_reborrow), (true, "-exclusive-reborrow", &exclusive_reborrow_nullable)] {
            let prepared = prepare(text).unwrap_or_else(|failure| panic!("{target_layout:?} prepare: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?} analysis: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?} emission: {failure}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "exact original from a consumed formal in a mixed return")).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let caller = module.get_function(&function_with_suffix(&module, "_choose")).unwrap();
            let consume = module.get_function(&function_with_suffix(&module, "_owned_extract")).unwrap();
            assert_eq!(caller.count_params(), 3);
            assert_eq!(consume.count_params(), 3, "named output companion is distinct from owning input's sidecar");
            let named = caller.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .filter(|row| row.get_name().is_some_and(|name| name.to_bytes().starts_with(b"checked_backing_call")))
                .find_map(|row| CallSiteValue::try_from(row).ok()?.get_called_fn_value());
            assert_eq!(named, Some(consume));
            let caller_body = caller.print_to_string().to_string();
            assert!(caller_body.contains("inline_checked_backing_call"), "{caller_body}");
            assert_eq!(caller_body.contains("store ptr null, ptr %0"), optional);
            let observer = function_with_suffix(&module, "observe");
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let null = if optional { "-null" } else { "" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-anonymous-result-mixed-owning-input{mode}{null}.ll")),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
        let conflict = exclusive_required.replace("*result = 37; *result", "*u64 view = &*result; *result = 37; *view");
        let prepared = prepare(&conflict).unwrap_or_else(|failure| panic!("expected actual overlapping loan: {:?}", failure.diagnostics));
        let blocked = analyze_scalar_build(&prepared);
        assert!(blocked.diagnostics().iter().any(|diagnostic| diagnostic.message.contains("unavailable place")
            && diagnostic.labels.iter().any(|label| &conflict[label.span.range.start as usize..label.span.range.end as usize] == "&*result")),
            "{target_layout:?} lost shared-child conflict: {:?}", blocked.diagnostics());
        for invalid in [
            text.replace("_owned_extract", "owned_extract"),
            text.replace("        _owned_extract(source)", "        *u64 first = _owned_extract(source); if (first == null) { first } else { _owned_extract(source) }"),
        ] {
            assert_ne!(invalid, text);
            if let Ok(prepared) = prepare(&invalid) {
                let build = analyze_scalar_build(&prepared);
                assert!(!build.diagnostics().is_empty() || emit_scalar_build_project_llvm(&build).is_err(),
                    "{target_layout:?} accepted an unclosed or repeated owning input");
            }
        }
    }
}

#[test]
fn checked_projected_mixed_return_joins_tree_input_concrete_recipe_and_inline_owner() {
    let text = authored_inline_checked_table()
        .replace("u64(u64,u64) observe = fn(count,selector)", "*u64(u64,u64) _choose = fn(count,selector)")
        .replace("    *u64(u64) selected = slots[selector];\n    *u64 chosen = selected(count);\n    if (chosen == null) { 0 } else { *chosen }",
            r#"    if (selector == 0) { slots[0](count) } else {
        Branch[] source = _owned_make(count+1);
        _owned_extract(source)
    }"#)
        .replace("%%end", r#"
Branch[](u64) _owned_make = fn(count) {
    Branch[count+1] root;
    Leaf[count+2] leaves;
    u64[] selected = [second_factory; count+1];
    u64[] sibling = [first_factory; count+3];
    leaves[0].payload = selected;
    leaves[1].payload = sibling;
    root[0].tips = leaves;
    root
};
*u64(Branch[]) _owned_extract = fn(incoming) {
    &incoming[0].tips[0].payload[0]
};
u64(u64,u64) observe = fn(count,selector) { *u64 result = _choose(count,selector); *result };
%%end"#);
    let text = text.replace("    if (selector == 0) { slots[0](count) } else {",
        "    if (selector == 0) { slots[0](count) } else { if (selector == 1) {")
        .replace("_owned_extract(source)\n    }", "_owned_extract(source)\n    } else { _generic<u16>(count+2,300) } }")
        .replace("%%end", r#"
generic T;
*u64(u64,T) _generic = fn(count,tag) {
    T exact = tag;
    exact;
    Branch[count+1] root;
    Leaf[count+2] leaves;
    u64[] selected = [second_factory; count+1];
    u64[] sibling = [first_factory; count+3];
    leaves[0].payload = selected;
    leaves[1].payload = sibling;
    root[0].tips = leaves;
    &root[0].tips[0].payload[1]
};
%%end"#);
    let nullable = nullable_inline_checked_table(&text)
        .replace("if (selector == 1) {\n        Branch[] source", "if (selector == 1) { if (count == 0) { null } else {\n        Branch[] source")
        .replace("_owned_extract(source)\n    } else", "_owned_extract(source)\n    } } else")
        .replace("    exact;\n    Branch", "    exact;\n    if (count == 2) { null } else {\n    Branch")
        .replace("    &root[0].tips[0].payload[1]\n};\n%%end", "    &root[0].tips[0].payload[1]\n    }\n};\n%%end")
        .replace("; *result };", "; if (result == null) { 0 } else { *result } };");
    let exclusive = |text: &str| text.replace("*u64(", "*!u64(").replace("*u64 result", "*!u64 result")
        .replace("&root[0].tips[0].payload[", "&!root[0].tips[0].payload[")
        .replace("&incoming[0].tips[0].payload[0]", "&!incoming[0].tips[0].payload[0]")
        .replace("; *result };", "; *result = 37; *result };")
        .replace("else { *result }", "else { *result = 37; *result }");
    let exclusive_required = exclusive(&text);
    let exclusive_nullable = exclusive(&nullable);
    let source = source("checked-anonymous-result-mixed-three-protocols", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        for (suffix, text) in [("", &text), ("-null", &nullable), ("-exclusive", &exclusive_required), ("-exclusive-null", &exclusive_nullable)] {
            let prepared = prepare(text).unwrap_or_else(|failure| panic!("{target_layout:?}/{suffix} prepare: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}/{suffix} analysis: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}/{suffix} emission: {failure}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "actual tree receipt, concrete generic receipt, and selected anonymous receipt")).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let caller = module.get_function(&function_with_suffix(&module, "_choose")).unwrap();
            let consume = module.get_function(&function_with_suffix(&module, "_owned_extract")).unwrap();
            let named = caller.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .filter(|row| row.get_name().is_some_and(|name| name.to_bytes().starts_with(b"checked_backing_call")))
                .filter_map(|row| CallSiteValue::try_from(row).ok()?.get_called_fn_value()).collect::<Vec<_>>();
            assert_eq!(named.len(), 2);
            assert!(named.contains(&consume));
            let generic = named.iter().find(|&&callee| callee != consume).unwrap();
            assert_eq!(generic.get_nth_param(1).unwrap().into_int_value().get_type().get_bit_width(), 16);
            assert!(caller.print_to_string().to_string().contains("inline_checked_backing_call"));
            assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let observer = function_with_suffix(&module, "observe");
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-anonymous-result-mixed-three-protocols{suffix}.ll")),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
        for escaped in [text.replace("_owned_extract", "owned_extract"), text.replace("_generic", "generic_public")] {
            let prepared = prepare(&escaped)
                .unwrap_or_else(|failure| panic!("escape must reach checked analysis: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(!build.diagnostics().is_empty() || emit_scalar_build_project_llvm(&build).is_err(),
                "one complete route cannot authorize another producer outside the private scope");
        }
    }
}

#[test]
fn checked_projected_mixed_return_uses_both_actual_named_generic_instances_and_inline_backing() {
    let text = authored_inline_checked_table()
        .replace("u64(u64,u64) observe = fn(count,selector)", "*u64(u64,u64) _choose = fn(count,selector)")
        .replace("    *u64(u64) selected = slots[selector];\n    *u64 chosen = selected(count);\n    if (chosen == null) { 0 } else { *chosen }",
            r#"    if (selector == 0) { slots[0](count) } else { if (selector == 1) {
        _generic<u8>(count+1,7)
    } else {
        _generic<u16>(count+2,300)
    } }"#)
        .replace("%%end", r#"
generic T;
*u64(u64,T) _generic = fn(count,tag) {
    T exact = tag;
    exact;
    Branch[count+1] root;
    Leaf[count+2] leaves;
    u64[] selected = [second_factory; count+1];
    u64[] sibling = [first_factory; count+3];
    leaves[0].payload = selected;
    leaves[1].payload = sibling;
    root[0].tips = leaves;
    &root[0].tips[0].payload[1]
};
u64(u64,u64) observe = fn(count,selector) { *u64 result = _choose(count,selector); if (result == null) { 0 } else { *result } };
%%end"#);
    let absent_named_late = text.replace("    &root[0].tips[0].payload[1]\n};\nu64(u64,u64) observe",
        "    if (count == 1) { null } else { &root[0].tips[0].payload[1] }\n};\nu64(u64,u64) observe");
    let absent_named = text.replace("    exact;\n    Branch", "    exact;\n    if (count == 1) { null } else {\n    Branch")
        .replace("    &root[0].tips[0].payload[1]\n};\nu64(u64,u64) observe",
            "    &root[0].tips[0].payload[1]\n    }\n};\nu64(u64,u64) observe");
    let absent_inline = nullable_inline_checked_table(&text);
    assert_ne!(text, absent_named);
    assert_ne!(text, absent_inline);
    let source = source("checked-anonymous-result-mixed-generic-instances", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        for (kind, text) in [("", &text), ("-named-null", &absent_named),
            ("-named-null-late", &absent_named_late), ("-inline-null", &absent_inline)] {
            let prepared = prepare(text).unwrap_or_else(|failure| panic!("{target_layout:?}/{kind}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}/{kind}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}/{kind}: {failure}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "two concrete generic receipts and one selected anonymous receipt")).unwrap();
            module.verify().unwrap();
            let caller = module.get_function(&function_with_suffix(&module, "_choose")).unwrap();
            let mut selected = caller.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .filter(|row| row.get_name().is_some_and(|name| name.to_bytes().starts_with(b"checked_backing_call")))
                .filter_map(|row| CallSiteValue::try_from(row).ok()?.get_called_fn_value());
            let width = |callee: inkwell::values::FunctionValue<'_>| {
                assert_eq!(callee.count_params(), 3);
                assert!(callee.get_nth_param(2).unwrap().is_pointer_value());
                callee.get_nth_param(1).unwrap().into_int_value().get_type().get_bit_width()
            };
            let mut widths = [width(selected.next().unwrap()), width(selected.next().unwrap())];
            widths.sort();
            assert_eq!(widths, [8, 16]);
            assert!(selected.next().is_none());
            assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let observer = function_with_suffix(&module, "observe");
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-anonymous-result-mixed-generic-instances{kind}.ll")),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
        let public = text.replace("_choose", "choose");
        let prepared = prepare(&public).unwrap_or_else(|failure| panic!("escaping mixed candidate must reach typed analysis: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(!build.diagnostics().is_empty() || emit_scalar_build_project_llvm(&build).is_err(),
            "independently qualified generic receipts cannot authorize an escaping mixed wrapper");
    }
}

#[test]
fn nullable_local_write_requires_the_guard_of_its_current_holder() {
    let source = source("guarded-exclusive-local", "src/main.w");
    let program = include_str!("fixtures/guarded-exclusive-local.w");
    let guard = "if (out != null) { *out = 31; };";
    let reversed = program.replace(guard, "if (null == out) { a = 17; } else { *out = 31; };");
    let ended = program.replace("*out = 31;", "*u64 view = &*out; u64 prior = *view; *out = prior + 14;");
    let conjunction = program.replace("out != null", "out != null && flag == 1");
    let disjunction = program.replace(guard, "if (flag == 0 || null == out) { a = 17; } else { *out = 31; };");
    let helper = program.replace("u64(u64) observe", "bool(bool) _invert = fn(value) { !value };\nu64(u64) observe");
    let relayed = helper.replace("out != null", "_invert(out == null)");
    let nested = helper.replace("out != null", "_invert(_invert(out != null))");
    let tail = helper.replace("if (out != null) { *out = 31; };\n    a",
        "if (_invert(out != null)) { a } else { *out = 31; a }");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked())).unwrap();
        let joined = include_str!("fixtures/guarded-exclusive-relay-joins.w");
        for text in [program, &reversed, &conjunction, &disjunction, &ended, &relayed, &nested, &tail, joined] {
            let prepared = prepare(text);
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).unwrap();
        }
        for invalid in [
            helper.replace("out != null", "_invert(out != null)"),
            helper.replace("out != null", "_invert(flag == 0)"),
            relayed.replace("*out = 31;", "*u64 view = &*out; *out = 31; u64 prior = *view; if (prior == 0) { core.system_panic(); };"),
            relayed.replace("!value", "value || !value"),
        ] {
            let prepared = prepare(&invalid);
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.code == "B0003"
                && diagnostic.labels.iter().any(|label| invalid[label.span.range.start as usize..label.span.range.end as usize]
                    .trim_start_matches('*') == "out")), "{target_layout:?}: {:?}", build.diagnostics());
        }
        for (replacement, token) in [
            ("if (out != null) { *u64 view = &*out; *out = 31; u64 seen = *view; if (seen == 0) { core.system_panic(); }; };", "out"),
            ("if (out != null || flag == 0) { *out = 31; };", "out"),
            ("if (out != null) { *!u64 next = out; *next = 31; *out = 42; };", "out"),
            ("*out = 31;", "out"),
            ("u64 b = 22; *!u64 other = &!b; if (other != null) { *out = 31; };", "out"),
            ("if (out != null) { out = null; *out = 31; };", "out"),
            ("if (out != null) { a = 99; *out = 31; };", "a"),
            ("if (out != null) { *out = 22; }; *out = 31;", "out"),
        ] {
            let text = program.replace(guard, replacement);
            let prepared = prepare(&text);
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.labels.iter().any(|label|
                text[label.span.range.start as usize..label.span.range.end as usize].trim_start_matches('*') == token)),
                "{target_layout:?}, {replacement}: {:?}", build.diagnostics());
        }
    }
}

#[test]
fn checked_field_initializer_preserves_exclusive_provenance() {
    let source = source("checked-field-initializer", "src/main.w");
    let program = r#"%%start
struct Holder { *!u64 value; *!u64 sibling; }
*!u64(*!u64,u64) _relay = fn(input,count) {
    Holder holder = { .value = if (count == 0) { null } else { input }; .sibling = null; };
    holder.value
};
u64(u64) observe = fn(count) {
    u64 n = 71; *!u64 out = _relay(&!n,count);
    if (out != null) { *out = 37; }; n
};
%%end"#;
    let nested = program.replace("struct Holder { *!u64 value;", "struct Inner { *!u64 value; }\nstruct Holder { Inner inner;")
        .replace(".value = if", ".inner = { .value = if")
        .replace("else { input }; .sibling", "else { input }; }; .sibling")
        .replace("holder.value", "holder.inner.value");
    let whole = include_str!("fixtures/borrowed-nested-struct-return.w");
    let allocated = include_str!("fixtures/projected-owner-nullable-relay.w")
        .replace("*!u64(*!u64,u64) _relay", "struct Holder { *!u64 value; *!u64 sibling; }\n*!u64(*!u64,u64) _relay")
        .replace("else { _choose(input,count,0) }",
            "else { Holder h = { .value = _choose(input,count,0); .sibling = null; }; h.value }");
    assert!(allocated.contains("h.value"));
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked())).unwrap();
        for text in [program, &nested, &allocated, whole] {
            let prepared = prepare(text);
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).unwrap();
        }
        let twice = whole.replace("if (flag == 0) { whole.child.value }",
            "*!u64 taken = whole.child.value; *taken = 41; if (flag == 0) { whole.child.value }");
        let prepared = prepare(&twice);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.labels.iter().any(|label|
            &twice[label.span.range.start as usize..label.span.range.end as usize] == "whole.child.value")));
        for text in [program.replace(".sibling = null", ".sibling = input"),
            program.replace("    holder.value", "    *input = 19; holder.value")] {
            let prepared = prepare(&text);
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.labels.iter().any(|label|
                text[label.span.range.start as usize..label.span.range.end as usize].trim() == "input")),
                "{target_layout:?}: {:?}", build.diagnostics());
        }
    }
}

#[test]
fn checked_projected_mixed_return_distinguishes_caller_loan_from_fresh_allocation() {
    let text = authored_inline_checked_table()
        .replace("u64(u64,u64) observe = fn(count,selector)", "*u64(*u64,u64,u64) _choose = fn(input,count,selector)")
        .replace("    *u64(u64) selected = slots[selector];\n    *u64 chosen = selected(count);\n    if (chosen == null) { 0 } else { *chosen }",
            "    if (selector == 0) { slots[0](count) } else { input }")
        .replace("%%end", r#"
u64(u64,u64) observe = fn(count,selector) {
    u64 original = 71;
    *u64 result = _choose(&original,count,selector);
    *result
};
%%end"#);
    let null = nullable_inline_checked_table(&text).replace("    *result\n};",
        "    if (result == null) { 0 } else { *result }\n};");
    assert_ne!(text, null);
    let relays = |text: &str| text.replace("_choose(&original,count,selector)", "_second(count,selector,&original)")
        .replace("%%end", r#"
*u64(u64,*u64,u64) _first = fn(count,input,selector) {
    *u64 held = _choose(input,count,selector);
    *u64 alias = held;
    alias
};
*u64(u64,u64,*u64) _second = fn(count,selector,input) { _first(count,input,selector) };
%%end"#);
    let peer = relays(&text);
    let peer_null = relays(&null);
    let multi = |text: &str| text.replace("*u64(*u64,u64,u64) _choose = fn(input,count,selector)",
            "*u64(*u64,*u64,u64,u64) _choose = fn(input,other,count,selector)")
        .replace("else { input }", "else { if (selector == 1) { input } else { other } }")
        .replace("    *u64 result = _second(count,selector,&original);",
            "    u64 second = 83; *u64 result = _second(count,selector,&second,&original);")
        .replace("*u64(u64,*u64,u64) _first = fn(count,input,selector)",
            "*u64(u64,*u64,*u64,u64) _first = fn(count,input,other,selector)")
        .replace("_choose(input,count,selector)", "_choose(input,other,count,selector)")
        .replace("*u64(u64,u64,*u64) _second = fn(count,selector,input) { _first(count,input,selector) }",
            "*u64(u64,u64,*u64,*u64) _second = fn(count,selector,other,input) { _first(count,input,other,selector) }");
    let peer_multi = multi(&peer);
    let peer_multi_null = multi(&peer_null);
    let discard = peer_multi_null
        .replace("*u64 result = _second(count,selector,&second,&original);", "_second(count,selector,&second,&original);")
        .replace("    if (result == null) { 0 } else { *result }", "    79");
    let exclusive = |text: &str| text.replace("*u64", "*!u64")
        .replace("&root[0].tips[0].payload[0]", "&!root[0].tips[0].payload[0]")
        .replace("&original", "&!original").replace("&second", "&!second")
        .replace("    *result\n};", "    *result = 37; *result\n};")
        .replace("else { *result }", "else { *result = 37; *result }");
    let exclusive_direct = exclusive(&text).replace("*result = 37; *result",
        "*result = 37; u64 seen = *result; seen + 100 * original");
    let exclusive_index = exclusive_direct
        .replace("u64 original = 71;", "u64[2] original = [71,83];")
        .replace("&!original,count", "&!original[0],count")
        .replace("    *result = 37;", "    original[1] = 91; *result = 37;")
        .replace("100 * original", "100 * original[0] + 10000 * original[1]");
    let exclusive_index_moved = exclusive_index
        .replace("    original[1] = 91;", "    *!u64 moved = result; original[1] = 91;")
        .replace("*result = 37; u64 seen = *result", "*moved = 37; u64 seen = *moved");
    let exclusive_index_joined = exclusive_index_moved.replace(
        "*!u64 moved = result;",
        "*!u64 moved = if (selector == 0) { *!u64 local = result; local } else { result };");
    let exclusive_nested_join = exclusive_index_joined.replace("else { result };",
        "else { if (selector == 1) { result } else { result } };");
    let exclusive_disjoint_join = exclusive_index_joined
        .replace("else { result };", "else { &!original[1] };")
        .replace("original[1] = 91;", "");
    let exclusive_disjoint_discard = exclusive_disjoint_join
        .replace("_choose(&!original[0],count,selector)", "_choose(&!original[0],count,0)");
    let exclusive_disjoint_move = exclusive_disjoint_join.replace("*moved = 37; u64 seen = *moved",
        "*!u64 again = moved; *again = 37; u64 seen = *again");
    let exclusive_disjoint_reborrow = exclusive_disjoint_join.replace("*moved = 37; u64 seen = *moved",
        "*u64 view = &*moved; u64 prior = *view; *moved = 37; u64 seen = *moved + prior");
    let exclusive_independent_join = exclusive_disjoint_join
        .replace("_choose(&!original[0],count,selector);",
            "_choose(&!original[0],count,0); *!u64 other = _choose(&!original[1],count,0);")
        .replace("else { &!original[1] };", "else { other };");
    let exclusive_independent_nested = exclusive_independent_join.replace("else { other };",
        "else { if (selector == 1) { other } else { result } };");
    let exclusive_independent_nullable = nullable_inline_checked_table(&exclusive_independent_join)
        .replace("*moved = 37; u64 seen = *moved",
            "u64 seen = if (moved == null) { 0 } else { *moved = 37; *moved }");
    let exclusive_independent_absent = exclusive_independent_join
        .replace("slots[0](count)", "if (count == 0) { null } else { slots[0](count) }")
        .replace("*moved = 37; u64 seen = *moved",
            "u64 seen = if (moved == null) { 0 } else { *moved = 37; *moved }");
    let exclusive_independent_discard = exclusive_independent_join
        .replace("*!u64 moved = if", "if")
        .replace("*moved = 37; u64 seen = *moved;", "")
        .replace("seen + 100 * original[0]", "100 * original[0]");
    let exclusive_field_join = exclusive_index_joined
        .replace("struct Leaf", "struct Slots { u64[2] data; u64 sentinel; }\nstruct Leaf")
        .replace("u64[2] original = [71,83];", "Slots original = { .data = [71,83]; .sentinel = 0; };")
        .replace("original[", "original.data[")
        .replace("original.data[1] = 91;", "original.data[1] = 91; original.sentinel = 1;")
        .replace("10000 * original.data[1]", "10000 * original.data[1] + original.sentinel");
    let exclusive_join_relay = exclusive_index_joined.replace("_choose(&!original[0],count,selector)",
        "_joined_relay(&!original[0],count,selector)").replace("%%end", r#"
*!u64(*!u64,u64,u64) _joined_relay = fn(input,count,selector) {
    *!u64 result = _choose(input,count,selector);
    if (selector == 0) { *!u64 local = result; local } else { result }
};
%%end"#);
    let absent_relay = exclusive_independent_absent.replace("_choose(&!original", "_relay(&!original")
        .replace("%%end", r#"
*!u64(*!u64,u64,u64) _relay = fn(input,count,selector) {
    if (count == 0) { null } else { _choose(input,count,selector) }
};
%%end"#);
    let absent_relay_discard = absent_relay.replace("*!u64 moved = if", "if")
        .replace("u64 seen = if (moved == null) { 0 } else { *moved = 37; *moved };", "")
        .replace("seen + 100 * original[0]", "100 * original[0]");
    let exclusive_multiple = exclusive(&peer_multi_null).replace(
        "if (result == null) { 0 } else { *result = 37; *result }",
        "u64 seen = if (result == null) { 0 } else { *result = 37; *result }; seen + 100 * original + 10000 * second");
    let source = source("checked-anonymous-result-mixed-caller-loan", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        for (suffix, text) in [("", &text), ("-null", &null), ("-relays", &peer), ("-relays-null", &peer_null),
            ("-relays-multi", &peer_multi), ("-relays-multi-null", &peer_multi_null),
            ("-relays-multi-discard-null", &discard), ("-exclusive", &exclusive_direct),
            ("-exclusive-index", &exclusive_index), ("-exclusive-index-moved", &exclusive_index_moved),
            ("-exclusive-index-joined", &exclusive_index_joined),
            ("-exclusive-nested-join", &exclusive_nested_join), ("-exclusive-field-join", &exclusive_field_join),
            ("-exclusive-disjoint-join", &exclusive_disjoint_join),
            ("-exclusive-disjoint-discard", &exclusive_disjoint_discard),
            ("-exclusive-disjoint-move", &exclusive_disjoint_move),
            ("-exclusive-disjoint-reborrow", &exclusive_disjoint_reborrow),
            ("-exclusive-independent-join", &exclusive_independent_join),
            ("-exclusive-independent-nested", &exclusive_independent_nested),
            ("-exclusive-independent-nullable", &exclusive_independent_nullable),
            ("-exclusive-independent-absent", &exclusive_independent_absent),
            ("-exclusive-independent-absent-relay", &absent_relay),
            ("-exclusive-independent-absent-relay-discard", &absent_relay_discard),
            ("-exclusive-independent-discard", &exclusive_independent_discard),
            ("-exclusive-join-relay", &exclusive_join_relay),
            ("-relays-multi-exclusive-null", &exclusive_multiple)] {
            let prepared = prepare(text).unwrap_or_else(|failure| panic!("{target_layout:?}/{suffix}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}/{suffix}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}/{suffix}: {failure}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "actual caller loan and selected fresh allocation")).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let wrapper = module.get_function(&function_with_suffix(&module, "_choose")).unwrap();
            let multiple = suffix.contains("-multi");
            assert_eq!(wrapper.count_params(), if multiple { 5 } else { 4 }, "one physical companion, no legacy dynamic owner slot");
            assert_eq!(wrapper.print_to_string().to_string().lines().filter(|line| line.contains("store ptr null, ptr %0")).count(),
                if multiple || suffix.starts_with("-exclusive-independent-absent") { 2 } else { 1 });
            if suffix.starts_with("-relays") {
                for name in ["_first", "_second"] {
                    let relay = module.get_function(&function_with_suffix(&module, name)).unwrap();
                    assert_eq!(relay.count_params(), if multiple { 5 } else { 4 });
                    let body = relay.print_to_string().to_string();
                    assert!(body.contains("checked_backing_call") && !body.contains("alloca ptr")
                        && !body.contains("@__wosy_core_free") && !body.contains("checked_return_owner_"), "{body}");
                }
            }
            let observer = function_with_suffix(&module, "observe");
            let observed = module.get_function(&observer).unwrap().print_to_string().to_string();
            assert!(observed.contains("checked_projected_present") && !observed.contains("checked_return_owner_"));
            if suffix.starts_with("-exclusive-disjoint") {
                assert_eq!(observed.matches("call void @__wosy_core_free").count(), 1, "{observed}");
            }
            if suffix.starts_with("-exclusive-independent") {
                assert_eq!(observed.matches("call void @__wosy_core_free").count(), 2, "{observed}");
            }
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-anonymous-result-mixed-caller-loan{suffix}.ll")),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
        let live_shared = exclusive_direct.replace("*result = 37; u64 seen = *result; seen + 100 * original",
            "*u64 child = &*result; *result = 37; *child");
        assert_ne!(live_shared, exclusive_direct);
        let prepared = prepare(&live_shared).unwrap_or_else(|failure| panic!("typed shared child: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.labels.iter().any(|label|
            &live_shared[label.span.range.start as usize..label.span.range.end as usize] == "&*result")),
            "{target_layout:?} lost the live shared child of the exclusive selected result: {:?}", build.diagnostics());
        let overlapping_index = exclusive_index_moved.replace("original[1] = 91", "original[0] = 91");
        let prepared = prepare(&overlapping_index).unwrap_or_else(|failure| panic!("typed overlapping index: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.labels.iter().any(|label|
            &overlapping_index[label.span.range.start as usize..label.span.range.end as usize] == "&!original[0]")),
            "{target_layout:?} lost the exclusive element loan after moving the mixed result: {:?}", build.diagnostics());
        let overlapping_join = exclusive_index_joined.replace("original[1] = 91", "original[0] = 91");
        let prepared = prepare(&overlapping_join).unwrap_or_else(|failure| panic!("typed overlapping join: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.labels.iter().any(|label|
            &overlapping_join[label.span.range.start as usize..label.span.range.end as usize] == "&!original[0]")),
            "{target_layout:?} lost the exclusive element loan after the join: {:?}", build.diagnostics());
        let live_join_child = exclusive_disjoint_reborrow.replace("u64 prior = *view; *moved = 37;",
            "*moved = 37; u64 prior = *view;");
        let prepared = prepare(&live_join_child).unwrap_or_else(|failure| panic!("typed joined shared child: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.labels.iter().any(|label|
            live_join_child[label.span.range.start as usize..label.span.range.end as usize].trim() == "&*moved")),
            "{target_layout:?} lost the shared child of the joined reference: {:?}", build.diagnostics());
        let different = exclusive_index_joined.replace("else { result };", "else { &!original[1] };");
        let partial = different.replace("original[1] = 91;", "if (selector == 0) { *result = 91; };");
        let use_after_discard = exclusive_independent_discard.replace("100 * original[0]", "*result + 100 * original[0]");
        let use_after_nullable_join = exclusive_independent_absent
            .replace("seen + 100 * original[0]", "*other + seen + 100 * original[0]");
        let use_after_relay_discard = absent_relay_discard.replace("100 * original[0]", "*other + 100 * original[0]");
        for (case, text, loan) in [("use after nullable relay discard", &use_after_relay_discard, "other"), ("use after nullable join", &use_after_nullable_join, "other"), ("different backing", &different, "&!original[1]"),
            ("partial move", &partial, "result"), ("use after discard", &use_after_discard, "result")] {
            let prepared = prepare(text).unwrap_or_else(|failure| panic!("{case}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.labels.iter().any(|label|
                text[label.span.range.start as usize..label.span.range.end as usize].trim() == loan)),
                "{target_layout:?} lost the conflict for {case}: {:?}", build.diagnostics());
        }
        let escaped = peer_multi.replace("_first", "first_relay");
        let prepared = prepare(&escaped).unwrap_or_else(|failure| panic!("public relay must reach typed flow: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(!build.diagnostics().is_empty() || emit_scalar_build_project_llvm(&build).is_err(),
            "the exact closed original protocol cannot change a public caller's ABI");
        let conflict = text.replace("    *result\n};", "    original = 73; *result\n};");
        assert_ne!(text, conflict);
        let prepared = prepare(&conflict).unwrap_or_else(|failure| panic!("actual caller loan conflict: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.labels.iter().any(|label|
            &conflict[label.span.range.start as usize..label.span.range.end as usize] == "&original")),
            "{target_layout:?} lost the caller's loan conflict: {:?}", build.diagnostics());
    }
}

#[test]
fn checked_projected_reference_from_selected_anonymous_callable_keeps_its_actual_backing() {
    let text = authored_inline_checked_table();
    let nullable = nullable_inline_checked_table(&text);
    assert_ne!(nullable, text);
    for (nullable, text) in [(false, text.as_str()), (true, nullable.as_str())] {
        let source = source("checked_projected_inline_family", "src/main.w");
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let emitter = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}"));
            let ir = emitter.to_text();
            let ctx = Context::create();
            let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "anonymous selected checked result");
            let module = ctx.create_module_from_ir(buffer).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let observer = function_with_suffix(&module, "observe");
            let caller = module.get_function(&observer).unwrap().print_to_string().to_string();
            assert_eq!(caller.matches("inline_checked_backing_call = call").count(), 1, "{caller}");
            assert_eq!(caller.matches("call void @__wosy_core_free(ptr %inline_checked_backing_base)").count(), 1, "{caller}");
            assert_eq!(caller.contains("icmp ne ptr %inline_checked_backing_base, null"), nullable, "{caller}");
            let arms = module.get_functions().filter(|function|
                function.get_name().to_str().unwrap().starts_with("__wosy_private_inline_array_")).collect::<Vec<_>>();
            assert_eq!(arms.len(), 2);
            for arm in arms {
                assert_eq!(arm.count_params(), 2);
                assert_eq!(arm.get_linkage(), inkwell::module::Linkage::Private);
                assert_eq!(arm.print_to_string().to_string().matches("call void @__wosy_core_free(").count(), 3);
            }
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-inline-checked{}.ll", if nullable { "-null" } else { "" })),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
    }
    // Adding an opaque lexical snapshot use breaks the private table ABI
    // census before any lowering can mistake it for an ordinary callable.
    let unclosed = text.replace("    *u64 chosen = selected(count);",
        "    *u64(u64) copied = selected;\n    *u64 chosen = selected(count);");
    assert_ne!(unclosed, text);
    let source = source("checked_projected_inline_family_unclosed", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = prepare_scalar_project_with_access(vec![(declarations(&source, &unclosed), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        assert!(prepare.is_err(), "unclosed inline checked table unexpectedly prepared");
    }
}

#[test]
fn checked_projected_reference_indexes_all_receivers_of_one_closed_anonymous_table() {
    for count in [2, 32] {
        let mut first = String::new();
        for n in 0..count-1 {
            first.push_str(&format!("    *u64 early{n} = selected(count + {n});\n    *early{n};\n"));
        }
        first.push_str(&format!("    *u64 chosen = selected(count + {});", count - 1));
        let text = authored_inline_checked_table().replace("    *u64 chosen = selected(count);", &first);
        let source = source("checked_projected_inline_family_many_receivers", "src/main.w");
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let llvm = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            assert_eq!(llvm.lines().filter(|line| line.contains("inline_checked_backing_call") && line.contains(" = call ")).count(), count);
            assert_eq!(llvm.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %inline_checked_backing_base")).count(), count);
            if count == 2 {
                if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                    let context = Context::create();
                    let parsed = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                        llvm.as_bytes(), "selected anonymous calls with separate receipts")).unwrap();
                    parsed.verify().unwrap();
                    let observer = function_with_suffix(&parsed, "observe");
                    let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                    let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                    let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                    std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-inline-checked-two.ll")),
                        format!("{llvm}{adapter}")).unwrap();
                }
            }
        }
    }
}

#[test]
fn checked_projected_reference_from_selected_anonymous_callable_retires_at_nested_exit() {
    let text = authored_inline_checked_table().replace("    *u64 chosen = selected(count);",
        "    if (count != 0) { *u64 early = selected(count); *early; };\n    *u64 chosen = selected(count + 1);");
    let source = source("checked_projected_inline_family_nested_receiver", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        let relevant = ir.lines().filter(|line| line.contains("inline_checked_backing_call") && line.contains(" = call ")
            || line.contains("call void @__wosy_core_free(ptr %inline_checked_backing_base")).collect::<Vec<_>>();
        assert_eq!(relevant.len(), 4);
        assert!(relevant[0].contains(" = call ") && relevant[1].contains("@__wosy_core_free")
            && relevant[2].contains(" = call ") && relevant[3].contains("@__wosy_core_free"), "{relevant:?}");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "nested exit for exact selected anonymous backing")).unwrap();
            module.verify().unwrap();
            let observer = function_with_suffix(&module, "observe");
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-inline-checked-nested-exit.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        let escaped = text.replace("if (count != 0) { *u64 early = selected(count); *early; };",
            "*u64 outside = null; if (count != 0) { *u64 early = selected(count); outside = early; };")
            .replace("    *u64 chosen = selected(count + 1);\n", "")
            .replace("if (chosen == null) { 0 } else { *chosen }", "if (outside == null) { 0 } else { *outside }");
        let escaped = prepare_scalar_project_with_access(vec![(declarations(&source, &escaped), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("negative must reach reference analysis: {target_layout:?}: {:?}", failure.diagnostics));
        let escaped = analyze_scalar_build(&escaped);
        assert!(!escaped.diagnostics().is_empty() || emit_scalar_build_project_llvm(&escaped).is_err(),
            "anonymous checked reference with nested backing escaped lexical exit");
    }
}

#[test]
fn checked_projected_reference_survives_closed_lexical_aliases_of_selected_anonymous_output() {
    let text = authored_inline_checked_table().replace("if (chosen == null) { 0 } else { *chosen }",
        "*u64 view = chosen; *u64 again = view; if (again == null) { 0 } else { *again }");
    let optional = nullable_inline_checked_table(&text);
    for (nullable, text) in [(false, text.as_str()), (true, optional.as_str())] {
        let source = source("checked_projected_inline_family_local_alias", "src/main.w");
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %inline_checked_backing_base")).count(), 1);
            assert_eq!(ir.contains("icmp ne ptr %inline_checked_backing_base, null"), nullable);
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let context = Context::create();
                let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                    ir.as_bytes(), "same checked original through lexical alias copies")).unwrap();
                module.verify().unwrap();
                let observer = function_with_suffix(&module, "observe");
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-inline-checked-alias{}.ll", if nullable { "-null" } else { "" })),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
    }
}

#[test]
fn checked_projected_reference_returns_from_direct_indexed_anonymous_call() {
    let text = authored_inline_checked_table().replace("    *u64(u64) selected = slots[selector];\n", "")
        .replace("chosen = selected(count);", "chosen = slots[selector](count);");
    let optional = nullable_inline_checked_table(&text);
    for (nullable, text) in [(false, text.as_str()), (true, optional.as_str())] {
        let source = source("checked_projected_inline_family_direct_index", "src/main.w");
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %inline_checked_backing_base")).count(), 1);
            assert_eq!(ir.contains("icmp ne ptr %inline_checked_backing_base, null"), nullable);
            assert!(ir.contains("inline_checked_indexed_callee"));
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "direct selected anonymous checked backing")).unwrap();
            module.verify().unwrap();
            let observer = function_with_suffix(&module, "observe");
            let extent = function_with_suffix(&module, "check_index_in_extent");
            use inkwell::values::AnyValue;
            let body = module.get_function(&observer).unwrap().print_to_string().to_string();
            assert!(body.contains(&format!("call void @{extent}(")), "{body}");
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-inline-checked-direct{}.ll",
                    if nullable { "-null" } else { "" })), format!("{ir}{adapter}")).unwrap();
            }
        }
    }
    let mutated = text.replace("    *u64 chosen = slots[selector](count);",
        "    slots[0] = slots[1];\n    *u64 chosen = slots[selector](count);");
    let source = source("checked_projected_direct_index_changed_table", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &mutated), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        // Typed preparation is common to Check and Build, and must not run ownership.
        let prepared = prepared.unwrap_or_else(|failure| panic!(
            "ownership witness must reach Build for {target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.code == "B0003"
            && diagnostic.message.contains("unclosed use")),
            "{target_layout:?}: {:?}", build.diagnostics());
    }
}

#[test]
fn checked_projected_reference_retires_discard_before_next_anonymous_call() {
    let text = authored_inline_checked_table().replace("    *u64(u64) selected = slots[selector];\n", "")
        .replace("    *u64 chosen = selected(count);", "    slots[selector](count + 1);\n    *u64 chosen = slots[selector](count + 2);");
    let optional = nullable_inline_checked_table(&text)
        .replace("    slots[selector](count + 1);", "    slots[selector](count);")
        .replace("chosen = slots[selector](count + 2);", "chosen = slots[selector](count + 1);");
    for (nullable, text) in [(false, text.as_str()), (true, optional.as_str())] {
        let source = source("checked_projected_inline_family_discard", "src/main.w");
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            let relevant = ir.lines().filter(|line| line.contains("inline_checked_backing_call") && line.contains(" = call ")
                || line.contains("call void @__wosy_core_free(ptr %inline_checked_backing_base")).collect::<Vec<_>>();
            assert_eq!(relevant.len(), 4);
            assert!(relevant[0].contains(" = call ") && relevant[1].contains("@__wosy_core_free")
                && relevant[2].contains(" = call ") && relevant[3].contains("@__wosy_core_free"), "{relevant:?}");
            assert_eq!(ir.matches("icmp ne ptr %inline_checked_backing_base").count(), if nullable { 2 } else { 0 });
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let context = Context::create();
                let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                    ir.as_bytes(), "discarded and consumed anonymous checked originals")).unwrap();
                module.verify().unwrap();
                let observer = function_with_suffix(&module, "observe");
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-inline-checked-discard{}.ll",
                    if nullable { "-null" } else { "" })), format!("{ir}{adapter}")).unwrap();
            }
        }
    }
}

#[test]
fn checked_projected_reference_retires_an_immediate_anonymous_result_after_read() {
    let text = authored_inline_checked_table().replace("    *u64(u64) selected = slots[selector];\n", "")
        .replace("    *u64 chosen = selected(count);\n    if (chosen == null) { 0 } else { *chosen }",
            "    *(slots[selector](count))");
    let optional = nullable_inline_checked_table(&text);
    for (nullable, text) in [(false, text.as_str()), (true, optional.as_str())] {
        let source = source("checked_projected_inline_family_immediate", "src/main.w");
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %inline_checked_backing_base")).count(), 1);
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "immediate checked read of anonymous original")).unwrap();
            module.verify().unwrap();
            let observer = function_with_suffix(&module, "observe");
            let null_helper = function_with_suffix(&module, "check_non_null_address");
            use inkwell::values::AnyValue;
            let caller = module.get_function(&observer).unwrap().print_to_string().to_string();
            let guard = caller.find(&format!("call void @{null_helper}(")).expect("linked checked null guard");
            let read = caller.find(" = load i64, ptr %deref").or_else(|| caller.find("%place = load i64"))
                .expect("ordinary integral value load");
            let release = caller.find("call void @__wosy_core_free(ptr %inline_checked_backing_base").unwrap();
            assert!(guard < read && read < release, "{caller}");
            assert_eq!(caller.contains("icmp ne ptr %inline_checked_backing_base, null"), nullable);
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-inline-checked-immediate{}.ll",
                    if nullable { "-null" } else { "" })), format!("{ir}{adapter}")).unwrap();
            }
        }
    }
}

#[test]
fn checked_projected_reference_preserves_exclusive_anonymous_backing_through_write() {
    let text = authored_inline_checked_table().replace("    *u64(u64) selected = slots[selector];\n", "")
        .replace("*u64(u64)[2]", "*!u64(u64)[2]")
        .replace("&root[0].tips[0].payload[0]", "&!root[0].tips[0].payload[0]")
        .replace("*u64 chosen = selected(count);", "*!u64 chosen = slots[selector](count);")
        .replace("if (chosen == null) { 0 } else { *chosen }", "*chosen = 37; *chosen");
    let trap = nullable_inline_checked_table(&text);
    let optional = trap.replace("*chosen = 37; *chosen",
        "if (chosen == null) { 0 } else { *chosen = 37; *chosen }");
    for (nullable, suffix, text) in [(false, "", text.as_str()), (true, "-null", optional.as_str()),
        (true, "-null-trap", trap.as_str())] {
        let source = source("checked_projected_inline_family_mutable", "src/main.w");
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %inline_checked_backing_base")).count(), 1);
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "exclusive checked anonymous result")).unwrap();
            module.verify().unwrap();
            let observer = function_with_suffix(&module, "observe");
            use inkwell::values::AnyValue;
            let caller = module.get_function(&observer).unwrap().print_to_string().to_string();
            let write = caller.match_indices("store i64 ").find_map(|(at, _)| {
                caller[at..].lines().next().is_some_and(|line| line.contains("ptr %deref")).then_some(at)
            }).expect("exact authored exclusive write");
            let release = caller.find("call void @__wosy_core_free(ptr %inline_checked_backing_base").unwrap();
            let null_helper = function_with_suffix(&module, "check_non_null_address");
            let guard = caller.find(&format!("call void @{null_helper}(")).expect("linked checked null guard");
            assert!(guard < write && write < release, "{caller}");
            assert_eq!(caller.contains("icmp ne ptr %inline_checked_backing_base, null"), nullable);
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-inline-checked-exclusive{suffix}.ll")), format!("{ir}{adapter}")).unwrap();
            }
        }
    }
    let overlapping = text.replacen("&!root[0].tips[0].payload[0]", r#"*(Branch[]) shared = &root;
        *!u64 exclusive = &!root[0].tips[0].payload[0];
        shared;
        *exclusive;
        &!root[0].tips[0].payload[0]"#, 1);
    let overlap_source = source("checked_projected_inline_family_exclusive_overlap", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&overlap_source, &overlapping), Vec::new())],
            vec![overlap_source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        // Typed preparation is common to Check and Build, and must not run ownership.
        let prepared = prepared.unwrap_or_else(|failure| panic!(
            "ownership witness must reach Build for {target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.code == "B0003"
            && diagnostic.message.contains("unavailable place")
            && diagnostic.labels.iter().any(|label| &overlapping[label.span.range.start as usize..label.span.range.end as usize] == "&root")),
            "{target_layout:?}: {:?}", build.diagnostics());
    }
    let stale_holder = text.replace("*chosen = 37; *chosen", "*!u64 moved = chosen; *chosen = 37; *moved");
    let source = source("checked_projected_inline_family_exclusive_move", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &stale_holder), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("negative must reach reference analysis: {target_layout:?}: {:?}", failure.diagnostics));
        let built = analyze_scalar_build(&prepared);
        assert!(built.diagnostics().iter().any(|diagnostic| diagnostic.message.contains("unavailable place")),
            "{target_layout:?}: {:?}", built.diagnostics());
    }
}

#[test]
fn checked_projected_reference_resumes_exclusive_anonymous_holder_after_shared_reborrow() {
    let sequence = "u64 before = 0; if (count != 0) { *u64 shared = &*chosen; before = *shared; }; *chosen = 37; *chosen + before";
    let text = authored_inline_checked_table().replace("    *u64(u64) selected = slots[selector];\n", "")
        .replace("*u64(u64)[2]", "*!u64(u64)[2]")
        .replace("&root[0].tips[0].payload[0]", "&!root[0].tips[0].payload[0]")
        .replace("*u64 chosen = selected(count);", "*!u64 chosen = slots[selector](count);")
        .replace("if (chosen == null) { 0 } else { *chosen }",
            sequence);
    let optional = nullable_inline_checked_table(&text).replace(sequence, &format!("if (chosen == null) {{ 0 }} else {{ {sequence} }}"));
    for (nullable, text) in [(false, text.as_str()), (true, optional.as_str())] {
        let source = source("checked_projected_exclusive_inline_reborrow", "src/main.w");
        for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
                vec![source.clone()], ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
                .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
            assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %inline_checked_backing_base")).count(), 1);
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
                ir.as_bytes(), "shared reborrow then exclusive write from exact anonymous origin")).unwrap();
            module.verify().unwrap();
            let observer = function_with_suffix(&module, "observe");
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selector) {{
    %result = call i64 @{observer}(i64 %count, i64 %selector)
    ret i64 %result
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-inline-checked-exclusive-reborrow{}.ll",
                    if nullable { "-null" } else { "" })), format!("{ir}{adapter}")).unwrap();
            }
        }
    }
    let overlap = text.replace(sequence,
        "*u64 shared = &*chosen; *chosen = 37; *shared");
    let source = source("checked_projected_exclusive_inline_reborrow_conflict", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &overlap), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("negative must reach reference analysis: {target_layout:?}: {:?}", failure.diagnostics));
        let built = analyze_scalar_build(&prepared);
        assert!(built.diagnostics().iter().any(|diagnostic| diagnostic.message.contains("unavailable place")
            && diagnostic.labels.iter().any(|label| &overlap[label.span.range.start as usize..label.span.range.end as usize] == "&*chosen")),
            "{target_layout:?}: {:?}", built.diagnostics());
    }
}

fn check_named_exclusive_projected_receiver(relays: usize, lexical: bool, artifact: &str) {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make", "*!u64(u64,u64) _make")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]")
        .replace("*u64 result = _make", "*!u64 result = _make")
        .replace("if (result == null) { 0 } else { *result }", "*result = 37; *result");
    let mut receivers = String::new();
    let mut producer = "_make".to_owned();
    for relay in 0..relays {
        let name = format!("_relay{relay}");
        let body = if lexical {
            format!("*!u64 first = {producer}(count,index); *!u64 next = first; *!u64 last = next; last")
        } else {
            format!("{producer}(count,index)")
        };
        receivers.push_str(&format!("*!u64(u64,u64) {name} = fn(count,index) {{ {body} }};\n"));
        producer = name;
    }
    let text = text.replace("u64(u64,u64) observe", &format!("{receivers}u64(u64,u64) observe"))
        .replace("*!u64 result = _make", &format!("*!u64 result = {producer}"));
    let source = source(artifact, "src/main.w");
    let escaped = text.replace(&producer, producer.trim_start_matches('_'));
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "exact named exclusive checked producer")).unwrap();
        module.verify().unwrap();
        let observer = function_with_suffix(&module, "observe");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-{artifact}.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        let result = prepare_scalar_project_with_access(vec![(declarations(&source, &escaped), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        match result {
            Err(failure) => assert!(!failure.diagnostics.is_empty()),
            Ok(prepared) => {
                let build = analyze_scalar_build(&prepared);
                assert!(!build.diagnostics().is_empty() || emit_scalar_build_project_llvm(&build).is_err(),
                    "{target_layout:?}: public producer or relay cannot acquire the private receipt ABI");
            }
        }
    }
}


#[test]
fn checked_projected_reference_preserves_exclusive_backing_of_exact_named_producer() {
    check_named_exclusive_projected_receiver(0, false, "named-checked-exclusive");
}

#[test]
fn checked_projected_reference_preserves_exclusive_backing_of_exact_named_relay() {
    check_named_exclusive_projected_receiver(3, false, "named-relay-checked-exclusive");
}

#[test]
fn checked_projected_reference_preserves_original_through_named_lexical_relays() {
    check_named_exclusive_projected_receiver(3, true, "named-lexical-relay-checked-exclusive");
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64 result = _make(count,index);", "*u64 result = _lexical(count,index);")
        .replace("%%end", r#"*u64(u64,u64) _lexical = fn(count,index) {
    *u64 first = _make(count,index);
    *u64 copy = first;
    *u64 last = copy;
    last
};
%%end"#);
    verify_indexed_checked_result_artifact(&text, false, "named-lexical-relay-checked-shared-");
}

#[test]
fn checked_projected_reference_keeps_exact_exclusive_overload_arm() {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make = fn(count,index)",
            "_make = overload { u64() => fn() { 73 }; *!u64(u64,u64) => fn(count,index)")
        .replace("&root[0].tips[0].payload[index]\n};",
            "&!root[0].tips[0].payload[index]\n};\n};\nu64 scalar_initializer = _make();")
        .replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
            "*!u64 result = _make(count,index); *result = 37; *result");
    let source = source("checked-exclusive-overload", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "exclusive authored overload arm")).unwrap();
        module.verify().unwrap();
        let observer = function_with_suffix(&module, "observe");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-checked-exclusive-overload.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
    }
}

#[test]
fn checked_projected_reference_keeps_same_backing_for_exact_named_shared_copies() {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("    if (result == null) { 0 } else { *result }",
            "    *u64 local = result; *u64 again = local; if (again == null) { 0 } else { *again }");
    verify_indexed_checked_result_artifact(&text, false, "named-checked-shared-copies-");
}

#[test]
fn checked_projected_reference_resumes_named_mutable_result_only_after_shared_child_ends() {
    let base = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make", "*!u64(u64,u64) _make")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]")
        .replace("*u64 result = _make", "*!u64 result = _make");
    let text = base.replace("if (result == null) { 0 } else { *result }",
        "u64 before = 0; if (count != 0) { *u64 view = &*result; before = *view; }; *result = 37; *result + before");
    let conflict = base.replace("if (result == null) { 0 } else { *result }",
        "*u64 view = &*result; *result = 37; *view");
    let source = source("named-exclusive-shared-child", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        let prepared = prepare(&text).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "named exclusive result and scoped shared reborrow")).unwrap();
        module.verify().unwrap();
        let observer = function_with_suffix(&module, "observe");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-named-exclusive-shared-child.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        let prepared = prepare(&conflict).unwrap_or_else(|failure| panic!("negative must reach typed flow: {:?}", failure.diagnostics));
        let rejected = analyze_scalar_build(&prepared);
        assert!(rejected.diagnostics().iter().any(|diagnostic| diagnostic.message.contains("unavailable place")
            && diagnostic.labels.iter().any(|label| &conflict[label.span.range.start as usize..label.span.range.end as usize] == "&*result")),
            "{target_layout:?}: expected conflict with the exact projected child: {:?}", rejected.diagnostics());
    }
}

#[test]
fn checked_projected_reference_moves_the_exclusive_local_holder_without_releasing_original() {
    let base = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make", "*!u64(u64,u64) _make")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]")
        .replace("*u64 result = _make", "*!u64 result = _make");
    let text = base.replace("if (result == null) { 0 } else { *result }",
        "*!u64 moved = result; u64 before = 0; if (count != 0) { *u64 view = &*moved; before = *view; }; *!u64 last = moved; *last = 37; *last + before");
    let conflict = base.replace("if (result == null) { 0 } else { *result }",
        "*!u64 moved = result; *moved = 37; *result + *moved");
    let source = source("named-exclusive-holder-move", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        let prepared = prepare(&text).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        assert_eq!(ir.lines().filter(|line| line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).count(), 1);
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "exclusive selected result moved between local names")).unwrap();
        module.verify().unwrap();
        let observer = function_with_suffix(&module, "observe");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-named-exclusive-holder-move.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        let prepared = prepare(&conflict).unwrap_or_else(|failure| panic!("negative must reach typed flow: {:?}", failure.diagnostics));
        let rejected = analyze_scalar_build(&prepared);
        assert!(!rejected.diagnostics().is_empty(), "{target_layout:?}: prior exclusive holder is moved");
    }
}

#[test]
fn checked_projected_reference_retires_named_backing_at_owned_nested_scope() {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64(u64,u64) _make", "*!u64(u64,u64) _make")
        .replace("&root[0].tips[0].payload[index]", "&!root[0].tips[0].payload[index]")
        .replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
            "u64 prior = 0;\n    if (count != 0) { *!u64 early = _make(count,index); *early = 37; prior = *early; };\n    *!u64 result = _make(count+1,index); *result = 39; *result + prior");
    let escaped = text.replace("u64 prior = 0;", "*!u64 outside = null;")
        .replace("prior = *early;", "outside = early;")
        .replace("*result + prior", "*result + *outside");
    let source = source("named-nested-checked", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project_with_access(vec![(declarations(&source, text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()));
        let prepared = prepare(&text).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        let relevant = ir.lines().filter(|line| line.contains("checked_backing_call") && line.contains(" = call ")
            || line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).collect::<Vec<_>>();
        assert_eq!(relevant.len(), 4, "{relevant:?}");
        assert!(relevant[0].contains(" = call ") && relevant[1].contains("@__wosy_core_free")
            && relevant[2].contains(" = call ") && relevant[3].contains("@__wosy_core_free"), "{relevant:?}");
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "named checked nested receiver")).unwrap();
        module.verify().unwrap();
        let observer = function_with_suffix(&module, "observe");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-named-nested-checked.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        let escaped = prepare(&escaped).unwrap_or_else(|failure| panic!("negative must reach typed flow: {:?}", failure.diagnostics));
        let rejected = analyze_scalar_build(&escaped);
        assert!(!rejected.diagnostics().is_empty() || emit_scalar_build_project_llvm(&rejected).is_err(),
            "a named projected receipt cannot escape its nested cleanup");
    }
}

#[test]
fn checked_projected_reference_retires_named_discard_and_immediate_read() {
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("*u64 result = _make(count,index);\n    if (result == null) { 0 } else { *result }",
            "_make(count,index); *(_make(count+1,index))");
    let source = source("named-immediate-checked", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(vec![(declarations(&source, &text), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|failure| panic!("{target_layout:?}: {failure}")).to_text();
        let relevant = ir.lines().filter(|line| line.contains("checked_backing_call") && line.contains(" = call ")
            || line.contains("call void @__wosy_core_free(ptr %checked_backing_base")).collect::<Vec<_>>();
        assert_eq!(relevant.len(), 4, "{relevant:?}");
        assert!(relevant[0].contains(" = call ") && relevant[1].contains("@__wosy_core_free")
            && relevant[2].contains(" = call ") && relevant[3].contains("@__wosy_core_free"), "{relevant:?}");
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(
            ir.as_bytes(), "named checked discard and immediate read")).unwrap();
        module.verify().unwrap();
        let observer = function_with_suffix(&module, "observe");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %result = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-named-immediate-checked.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
    }
}

#[test]
fn checked_projected_reference_returns_an_interior_copy_row_field() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("struct Leaf { u64[] payload; }",
            "struct copy Sample { u64 guard; u64 value; }\nstruct Leaf { Sample[] payload; }")
        .replace("u64[] selected = [factory; count];", "Sample[count] selected;\n    selected[count-1].value = 41;")
        .replace("u64[] sibling = [factory; sibling_count];", "Sample[sibling_count] sibling;")
        .replace("tips[0].payload[index]", "tips[0].payload[index].value");
    verify_indexed_checked_result_artifact(&source_text, false, "member-");
}

#[test]
fn checked_projected_reference_accepts_authored_native_rows_above_u32_without_allocating() {
    let mut rows = "struct copy Whole0 { u64 leaf; }\n".to_owned();
    for depth in 1..=29 {
        let child = depth - 1;
        rows.push_str(&format!("struct copy Whole{depth} {{ Whole{child} left; Whole{child} right; }}\n"));
    }
    rows.push_str("struct copy WideSample { Whole29 prefix; u64 value; }\nstruct Leaf { WideSample[] payload; }");
    let text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("struct Leaf { u64[] payload; }", &rows)
        .replace("u64[] selected = [factory; count];", "WideSample[count] selected;\n    selected[count-1].value = 41;")
        .replace("u64[] sibling = [factory; sibling_count];", "WideSample[sibling_count] sibling;")
        .replace("tips[0].payload[index]", "tips[0].payload[index].value");
    let src = source("wide_native_projected_reference", "src/main.w");
    let compile = |target_layout| {
        let prepared = prepare_scalar_project_with_access(
            vec![(declarations(&src, &text), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()))
            .map_err(|failure| format!("{:?}", failure.diagnostics))?;
        let build = analyze_scalar_build(&prepared);
        if !build.diagnostics().is_empty() { return Err(format!("{:?}", build.diagnostics())); }
        emit_scalar_build_project_llvm(&build).map(|module| module.to_text())
    };
    let llvm = compile(ScalarTargetLayout::NATIVE64).expect("Valid Native64 row, no runtime allocation in this test");
    assert!(llvm.contains("[4294967304 x i8]"), "exact Native64 physical stride");
    assert!(llvm.contains("i64 4294967296"), "member beyond the old u32 narrowing");
    let context = Context::create();
    let buffer = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "wide Native64 projected reference");
    context.create_module_from_ir(buffer).unwrap().verify().unwrap();
    assert!(compile(ScalarTargetLayout::WASM32).is_err(), "unrepresentable Wasm32 physical row");
}

#[test]
fn checked_projected_reference_preserves_a_consumed_formals_original_member_backing() {
    verify_consumed_formal_member_result(0, false, None);
}

#[test]
fn checked_projected_reference_preserves_original_member_through_owning_formal_relays() {
    verify_consumed_formal_member_result(2, false, None);
}

#[test]
fn checked_projected_reference_tracks_distinct_original_member_backings_at_relay_join() {
    verify_consumed_formal_member_result(2, true, None);
}

#[test]
fn checked_projected_reference_joins_exact_owned_formal_member_addresses_directly() {
    verify_consumed_formal_member_result(0, true, None);
    verify_consumed_formal_member_result(0, true, Some(true));
}

#[test]
fn checked_projected_reference_survives_sibling_retirement_but_not_its_own() {
    verify_consumed_formal_member_result(0, false, Some(false));
    verify_consumed_formal_member_result(2, false, Some(true));
}

#[test]
fn checked_projected_reference_null_owned_formal_return_survives_private_relays() {
    verify_consumed_formal_member_modes(2, false, None, true);
}

fn verify_consumed_formal_member_result(relays: usize, conditional: bool, retirement: Option<bool>) {
    verify_consumed_formal_member_modes(relays, conditional, retirement, false);
}

fn verify_consumed_formal_member_modes(relays: usize, conditional: bool, retirement: Option<bool>, nullable: bool) {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("struct Leaf { u64[] payload; }",
            "struct copy Sample { u64 guard; u64 value; }\nstruct Leaf { Sample[] payload; }")
        .replace("u64[] selected = [factory; count];", "Sample[count] selected;\n    selected[count-1].value = 41;")
        .replace("u64[] sibling = [factory; sibling_count];", "Sample[sibling_count] sibling;")
        .replace("*u64(u64,u64) _make = fn(count,index)", "Branch[](u64) _build = fn(count)")
        .replace("&root[0].tips[0].payload[index]", "root")
        .replace("u64(u64,u64) observe", r#"*u64(Branch[],u64) _extract = fn(incoming,index) {
    &incoming[0].tips[0].payload[index].value
};
u64(u64,u64) observe"#)
        .replace("*u64 result = _make(count,index);", "Branch[] original = _build(count);\n    *u64 result = _extract(original,index);");
    let retire = "unsafe { core.free(&incoming[0].tips[1].payload); };";
    let original = "&incoming[0].tips[0].payload[index].value";
    let direct_conditional = conditional && relays == 0;
    let fixture = match retirement {
        Some(false) => fixture.replace(original, &format!("{retire}\n    {original}")),
        Some(true) if !direct_conditional => fixture.replace(original, &format!("if (index == 0) {{ {retire} }};\n    {original}")),
        _ => fixture,
    };
    let alternate = "&incoming[0].tips[1].payload[index].value";
    let fixture = if direct_conditional {
        let first_retire = if retirement == Some(true) { retire } else { "" };
        fixture.replace(original, &format!(
            "if (index == 0) {{ {first_retire} {original} }} else {{ {alternate} }}"))
    } else if nullable {
        fixture.replace(original, &format!("if (index == 0) {{ null }} else {{ {original} }}"))
    } else { fixture };
    let mut declarations_for_relays = String::new();
    if conditional && !direct_conditional {
        declarations_for_relays.push_str(r#"
*u64(Branch[],u64) _extract_alt = fn(incoming,index) {
    &incoming[0].tips[1].payload[index].value
};
"#);
    }
    let mut last = "_extract".to_owned();
    for relay in 0..relays {
        let current = format!("_relay_{relay}");
        let terminal = if conditional && relay + 1 == relays {
            format!("if (index == 0) {{ {last}(incoming,index) }} else {{ _extract_alt(incoming,index) }}")
        } else { format!("{last}(incoming,index)") };
        declarations_for_relays.push_str(&format!(r#"
*u64(Branch[],u64) {current} = fn(incoming,index) {{ {terminal} }};
"#));
        last = current;
    }
    let fixture = fixture.replace("u64(u64,u64) observe", &format!("{declarations_for_relays}u64(u64,u64) observe"))
        .replace("_extract(original,index)", &format!("{last}(original,index)"));
    let artifact = match retirement {
        Some(true) if direct_conditional => "direct-branch-retire-",
        Some(false) => "retire-",
        Some(true) => "retire-branch-",
        None if nullable => "null-",
        None if direct_conditional => "direct-branch-",
        None if conditional => "branch-",
        None if relays != 0 => "relay-",
        None => "",
    };
    let src = source("checked_owned_formal_member_return", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(
            vec![(declarations(&src, &fixture), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .unwrap_or_else(|cause| panic!("{target_layout:?}: {cause}")).to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "checked formal carries original member backing");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let target_name = function_with_suffix(&module, "_extract");
        let caller_name = function_with_suffix(&module, "observe");
        let target = module.get_function(&target_name).unwrap();
        let caller = module.get_function(&caller_name).unwrap();
        assert_eq!(target.count_params(), 4, "authored root/index + independent tree input/result backing");
        let target_ir = target.print_to_string().to_string();
        assert_eq!(target_ir.matches("call void @__wosy_core_free(").count(),
            3 + usize::from(retirement.is_some()) + usize::from(direct_conditional || nullable), "{target_ir}");
        for relay in 0..relays {
            let wrapper = module.get_function(&function_with_suffix(&module, &format!("_relay_{relay}"))).unwrap();
            assert_eq!(wrapper.count_params(), 4, "exact incoming tree and forwarded result sidecars");
            let ir = wrapper.print_to_string().to_string();
            assert!(!ir.contains("call void @__wosy_core_free(") && !ir.contains("checked_backing_out"), "{ir}");
            assert_eq!(ir.lines().filter(|line| line.contains(" = call ") && line.contains("checked_backing_call")).count(), if conditional && relay + 1 == relays { 2 } else { 1 },
                "each authored leaf must write the original caller's same output sidecar");
        }
        assert_eq!(caller.print_to_string().to_string().matches("call void @__wosy_core_free(ptr %checked_backing_base)").count(), 1);
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %value = call i64 @{caller_name}(i64 %count, i64 %index)
    ret i64 %value
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(
                format!("{layout}-projected-indexed-formal-member-{artifact}checked-return.ll")), format!("{llvm}{adapter}")).unwrap();
        }
        let mut rejected = vec![
            fixture.replace("tips[0].payload[index].value", "tips[2].payload[index].value"),
            fixture.replace(&format!("*u64 result = {last}(original,index);"),
                &format!("*u64 result = {last}(original,index);\n    core.free(&original);")),
        ];
        if direct_conditional {
            rejected.push(fixture.replace("tips[1].payload[index].value", "tips[2].payload[index].value"));
            if retirement == Some(true) {
                rejected.push(fixture.replace(&format!("else {{ {alternate} }}"),
                    &format!("else {{ {retire} {alternate} }}")));
            }
        }
        if retirement.is_some() {
            rejected.push(fixture.replace(retire, "unsafe { core.free(&incoming[0].tips[0].payload); };"));
            rejected.push(fixture.replace(retire, "unsafe { core.free(&incoming[0].tips); };"));
        }
        for rejected in rejected {
            assert_ne!(rejected, fixture);
            let invalid = prepare_scalar_project_with_access(
                vec![(declarations(&src, &rejected), Vec::new())], vec![src.clone()],
                ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            );
            if let Ok(invalid) = invalid {
                let invalid = analyze_scalar_build(&invalid);
                assert!(!invalid.diagnostics().is_empty(),
                    "{target_layout:?} deferred an unsupported incoming result custody to LLVM");
            }
        }
    }
}

#[test]
fn checked_projected_reference_escapes_the_reaching_branch_owner() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-reference.w")
        .replace("u64(u64) factory", "u64(u64) other = fn(index) { index + 100 };\nu64(u64) factory")
        .replace("    u64[] selected = [factory; count];\n", "")
        .replace("    leaves[0].payload = selected;", r#"
    if (count == 1) {
        u64[] selected = [other; count];
        leaves[0].payload = selected;
    } else {
        u64[] selected = [factory; count];
        leaves[0].payload = selected;
    };
"#);
    verify_indexed_checked_result(&source_text, true);
}

#[test]
fn returning_an_indexed_tree_keeps_the_entire_owner_and_retires_it_in_the_caller() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    verify_entire_indexed_tree_result(source_text, "");
}

#[test]
fn indexed_tree_receipts_are_distinct_across_independent_calls_in_one_scope() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("Branch[] incoming = _build(count);", "Branch[] incoming = _build(count);\n    Branch[] other = _build(count + 1);")
        .replace("(*first)[index] + (*second)[0]", r#"*(u64[]) third = &other[0].tips[0].payload;
    (*first)[index] + (*second)[0] + (*third)[0]"#);
    verify_entire_indexed_tree_result(&source_text, "-multi");
}

#[test]
fn indexed_tree_return_preserves_optional_child_retirement_without_authorizing_its_read() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("    u64 sibling_count = count + 3;\n    u64[] sibling = [factory; sibling_count];\n", "")
        .replace("    leaves[1].payload = sibling;", r#"
    if (count != 1) {
        u64 sibling_count = count + 3;
        u64[] sibling = [factory; sibling_count];
        leaves[1].payload = sibling;
    } else {};
"#)
        .replace("    *(u64[]) second = &incoming[0].tips[1].payload;\n", "")
        .replace("(*first)[index] + (*second)[0]", "(*first)[index]");
    verify_entire_indexed_tree_result(&source_text, "-optional");
}

#[test]
fn indexed_tree_result_maps_stable_row_to_its_exact_caller_argument() {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("Branch[](u64) _build = fn(count)", "Branch[](u64,u64) _build = fn(count,row)")
        .replace("root[0].tips", "root[row].tips");
    for (argument, check) in [("index", "-stable"), ("1", "-literal")] {
        let source_text = fixture.replace("_build(count)", &format!("_build(count,{argument})"))
            .replace("incoming[0].tips", &format!("incoming[{argument}].tips"));
        verify_entire_indexed_tree_result(&source_text, check);
    }
}

#[test]
fn indexed_tree_private_relays_forward_the_same_sidecar_without_intermediate_ownership() {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("Branch[](u64) _build = fn(count)", "Branch[](u64,u64) _build = fn(count,row)")
        .replace("root[0].tips", "root[row].tips")
        .replace("    u64 sibling_count = count + 3;\n    u64[] sibling = [factory; sibling_count];\n", "")
        .replace("    leaves[1].payload = sibling;", r#"
    if (count != 1) {
        u64 sibling_count = count + 3;
        u64[] sibling = [factory; sibling_count];
        leaves[1].payload = sibling;
    } else {};
"#)
        .replace("    *(u64[]) second = &incoming[0].tips[1].payload;\n", "")
        .replace("(*first)[index] + (*second)[0]", "(*first)[index]")
        .replace("incoming[0].tips", "incoming[index].tips");
    let mut wrappers = String::new();
    for depth in 0..13 {
        let upstream = if depth == 0 { "_build(count,selection)".to_owned() }
            else { format!("_tree_relay{}(selection,count)", depth - 1) };
        wrappers.push_str(&format!("Branch[](u64,u64) _tree_relay{depth} = fn(selection,count) {{ {upstream} }};\n"));
    }
    let source_text = fixture.replace("u64(u64,u64) observe", &format!("{wrappers}u64(u64,u64) observe"))
        .replace("_build(count);", "_tree_relay12(index,count);");
    verify_entire_indexed_tree_result(&source_text, "-forward");
}

#[test]
fn indexed_tree_lexical_relay_keeps_the_same_sidecar_and_backing() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("u64(u64,u64) observe", r#"
Branch[](u64) _lexical = fn(count) {
    Branch[] initial = _build(count);
    Branch[] second = initial;
    Branch[] third = second;
    third
};
u64(u64,u64) observe"#)
        .replace("Branch[] incoming = _build(count);", "Branch[] incoming = _lexical(count);");
    verify_entire_indexed_tree_result(&source_text, "-lexical-forward");
}

#[test]
fn indexed_tree_owning_formal_receives_the_original_caller_sidecar() {
    let original = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let fixture = original.replace("u64(u64,u64) observe = fn(count,index) {
    Branch[] incoming = _build(count);",
            "u64(Branch[],u64) _read = fn(incoming,index) {")
        .replace("%%end", r#"u64(u64,u64) observe = fn(count,index) {
    Branch[] incoming = _build(count);
    _read(incoming,index)
};
%%end"#);
    verify_entire_indexed_tree_result(&fixture, "-formal-handoff");
    let moved = fixture.replace("_read(incoming,index)", "Branch[] moved = incoming;
    _read(moved,index)")
        .replace("Branch[](u64) _build = fn(count)", "Branch[](u64,u64) _build = fn(count,row)")
        .replace("root[0].tips", "root[row].tips")
        .replace("_build(count);", "_build(count,index);")
        .replace("incoming[0].tips", "incoming[index].tips");
    verify_entire_indexed_tree_result(&moved, "-formal-stable-handoff");
    let prior_read = fixture.replace("_read(incoming,index)", r#"*(u64[]) before = &incoming[0].tips[0].payload;
    u64 previous = (*before)[index];
    _read(incoming,previous - 10)"#);
    verify_entire_indexed_tree_result(&prior_read, "-formal-prior-read-handoff");
    let moved_formal = fixture
        .replace("fn(incoming,index) {", "fn(incoming,index) {
    Branch[] moved = incoming;")
        .replace("incoming[0].tips", "moved[0].tips");
    verify_entire_indexed_tree_result(&moved_formal, "-formal-relayed-handoff");

    let multiple = fixture.replace("u64(Branch[],u64) _read = fn(incoming,index)",
        "u64(Branch[],u64,Branch[]) _read = fn(incoming,index,other)")
        .replace("second = &incoming[0].tips", "second = &other[0].tips")
        .replace("_read(incoming,index)", "Branch[] separate = _build(count+1);
    _read(incoming,index,separate)");
    verify_entire_indexed_tree_result(&multiple, "-multi-formal-handoff");

    let start = fixture.find("Branch[](u64) _build").unwrap();
    let end = fixture.find("u64(Branch[],u64) _read").unwrap();
    let other = fixture[start..end].replace("_build", "_other")
        .replace("[factory; ", "[other_factory; ");
    let callers = format!("{}u64(u64) other_factory = fn(index) {{ index + 40 }};
{other}{}",
        &fixture[..end], &fixture[end..]).replace("%%end", r#"u64(u64,u64) alternate = fn(count,index) {
    Branch[] incoming = _other(count);
    _read(incoming,index)
};
%%end"#);
    verify_entire_indexed_tree_result(&callers, "-formal-shared-callee-handoff");
}

#[test]
fn indexed_tree_handoff_forwards_original_receipts_through_private_owning_formals() {
    let original = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let mut fixture = original.replace("u64(u64,u64) observe = fn(count,index) {\n    Branch[] incoming = _build(count);",
        "u64(Branch[],u64) _read = fn(incoming,index) {");
    let mut suffix = String::new();
    // Several owned handoffs are independently checked. A middle formal
    // moves to a new binding before forwarding its original sidecar.
    for hop in 0..16 {
        let next = if hop == 0 { "_read".to_owned() } else { format!("_hop{}",hop-1) };
        suffix.push_str(&format!("u64(Branch[],u64) _hop{hop} = fn(owner,index) {{ Branch[] moved = owner; {next}(moved,index) }};\n"));
    }
    suffix.push_str("u64(u64,u64) observe = fn(count,index) { Branch[] from = _build(count); _hop15(from,index) };\n%%end");
    fixture = fixture.replace("%%end", &suffix);
    let src = source("projected_indexed_tree_formal_chain", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let build = |fixture| {
            let prepared = prepare_scalar_project_with_access(
                vec![(declarations(&src, fixture), Vec::new())], vec![src.clone()],
                ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            ).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
            emit_scalar_build_project_llvm(&build).unwrap().to_text()
        };
        let llvm = build(&fixture);
        let nonterminal = fixture.replace("Branch[] moved = owner; _hop7(moved,index)",
            "Branch[] moved = owner; u64 value = _hop7(moved,index); value + 2");
        let nonterminal_llvm = build(&nonterminal);

        let duplicate = fixture.replace("_hop14(moved,index)", "_double(moved,index,moved)")
            .replace("%%end", r#"u64(Branch[],u64,Branch[]) _double = fn(left,index,right) {
    *(u64[]) first = &left[0].tips[0].payload;
    *(u64[]) second = &right[0].tips[1].payload;
    (*first)[index] + (*second)[0]
};
%%end"#);
        let diagnostics = match prepare_scalar_project_with_access(
            vec![(declarations(&src, &duplicate), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ) {
            Ok(prepared) => analyze_scalar_build(&prepared).diagnostics().to_vec(),
            Err(failure) => failure.diagnostics.clone(),
        };
        assert!(!diagnostics.is_empty(), "{target_layout:?} accepted duplicate consumption of one owning formal");

        let context = Context::create();
        let mem = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "owning handoff chain");
        let module = context.create_module_from_ir(mem).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        for hop in 0..16 {
            let relay = module.get_function(&function_with_suffix(&module, &format!("_hop{hop}"))).unwrap();
            assert_eq!(relay.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(relay.count_params(), 3);
            let ir = relay.print_to_string().to_string();
            assert!(!ir.contains("__wosy_core_free") && !ir.contains("__wosy_core_alloc"), "{ir}");
            let call = relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .find(|point| point.get_opcode() == InstructionOpcode::Call).unwrap();
            assert_eq!(call.get_operand(2).unwrap().value(), relay.get_last_param(), "{ir}");
        }
        let terminal = module.get_function(&function_with_suffix(&module, "_read")).unwrap().print_to_string().to_string();
        assert_eq!(terminal.matches("call void @__wosy_core_free(").count(), 4, "{terminal}");

        let retired = fixture
            .replace("    *(u64[]) second = &incoming[0].tips[1].payload;\n", "")
            .replace("(*first)[index] + (*second)[0]", "(*first)[index]")
            .replace("Branch[] moved = owner; _hop7(moved,index)",
                "Branch[] moved = owner; if (index != 0) { unsafe { core.free(&moved[0].tips[1].payload); }; } else {}; _hop7(moved,index)");
        let retired_llvm = build(&retired);
        let retired_mem = MemoryBuffer::create_from_memory_range_copy(retired_llvm.as_bytes(), "retired middle formal");
        let retired_module = context.create_module_from_ir(retired_mem).unwrap();
        retired_module.verify().unwrap();
        let retired_step = retired_module.get_function(&function_with_suffix(&retired_module, "_hop8")).unwrap()
            .print_to_string().to_string();
        assert!(retired_step.contains("tree_handoff_retained_child"), "{retired_step}");
        assert_eq!(retired_step.matches("call void @__wosy_core_free(").count(), 1, "{retired_step}");
        let retired_terminal = retired_module.get_function(&function_with_suffix(&retired_module, "_read")).unwrap()
            .print_to_string().to_string();
        assert!(retired_terminal.contains("tree_received_live"), "{retired_terminal}");
        assert_eq!(retired_terminal.matches("call void @__wosy_core_free(").count(), 4, "{retired_terminal}");
        if let Some(path) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::NATIVE64 { "native64" } else { "wasm32" };
            let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let observer = function_with_suffix(&module, "observe");
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %value = call i64 @{observer}(i64 %count, i64 %index)
    ret i64 %value
}}
"#);
            std::fs::write(std::path::Path::new(&path).join(format!("projected-formal-chain-{layout}.ll")),
                format!("{llvm}{adapter}")).unwrap();
            let llvm = nonterminal_llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            std::fs::write(std::path::Path::new(&path).join(format!("projected-formal-chain-nonterminal-{layout}.ll")),
                format!("{llvm}{adapter}")).unwrap();
            let llvm = retired_llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            std::fs::write(std::path::Path::new(&path).join(format!("projected-formal-chain-retired-{layout}.ll")),
                format!("{llvm}{adapter}")).unwrap();
        }
    }
}

#[test]
fn indexed_tree_handoff_shared_formal_admits_sparse_actual_protocols() {
    let original = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let (declarations_and_first, _) = original.split_once("u64(u64,u64) observe").unwrap();
    let (_, producer) = declarations_and_first.split_once("Branch[](u64) _build").unwrap();
    let other = producer.replace("leaves[1].payload", "leaves[2].payload")
        .replace("count + 3", "count + 4").replace("[factory;", "[alternate_factory;");
    let footer = r#"u64(Branch[],u64) _read = fn(tree,index) {
    *(u64[]) first = &tree[0].tips[0].payload;
    (*first)[index]
};
u64(u64,u64) observe_a = fn(count,index) {
    Branch[] owner = _build(count);
    _read(owner,index)
};
u64(u64,u64) observe_b = fn(count,index) {
    Branch[] owner = _alternate(count);
    _read(owner,index)
};
u64(u64,u64) observe_both = fn(count,index) {
    Branch[] first = _build(count);
    Branch[] second = _alternate(count);
    u64 left = _read(first,index);
    u64 right = _read(second,index);
    left + right
};
u64(u64,u64) observe_branch = fn(count,index) {
    if (index == 0) {
        Branch[] primary = _build(count);
        _read(primary,index)
    } else {
        Branch[] alternate = _alternate(count);
        _read(alternate,index)
    }
};
u64(u64,u64) observe_exclusive = fn(count,index) {
    Branch[] owner = _build(count);
    if (index == 0) {
        _read(owner,index)
    } else {
        _read(owner,index) + 2
    }
};
u64(u64,u64) observe_optional = fn(count,index) {
    Branch[] owner = _build(count);
    if (index == 0) {
        _read(owner,index)
    } else {
        *(u64[]) retained = &owner[0].tips[0].payload;
        (*retained)[index] + 40
    }
};
u64(u64,u64) observe_explicit = fn(count,index) {
    Branch[] directly_owned = _build(count);
    if (index == 0) {
        _read(directly_owned,index)
    } else {
        unsafe { core.free(&directly_owned); };
        index + 70
    }
};
u64(Branch[],u64) _carry_sparse = fn(owned,index) { _read(owned,index) };
u64(u64,u64) observe_sparse_relay = fn(count,index) {
    if (index == 0) {
        Branch[] short = _build(count);
        _carry_sparse(short,index)
    } else {
        Branch[] long = _alternate(count);
        _carry_sparse(long,index)
    }
};
%%end"#;
    let fixture = format!("{declarations_and_first}u64(u64) alternate_factory = fn(index) {{ index + 29 }};\nBranch[](u64) _alternate{other}{footer}");
    let src = source("projected_indexed_tree_sparse_formal", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(
            vec![(declarations(&src, &fixture), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let mem = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "sparse owned formal");
        let module = context.create_module_from_ir(mem).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let read = module.get_function(&function_with_suffix(&module, "_read")).unwrap();
        let body = read.print_to_string().to_string();
        assert_eq!(read.count_params(), 3);
        assert_eq!(body.matches("call void @__wosy_core_free(").count(), 5, "{body}");
        assert!(body.contains("tree_received_live"), "{body}");
        let observer_a = function_with_suffix(&module, "observe_a");
        let observer_b = function_with_suffix(&module, "observe_b");
        let observer_both = function_with_suffix(&module, "observe_both");
        let both = module.get_function(&observer_both).unwrap();
        let calls: Vec<_> = both.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()).filter(|instruction|
            CallSiteValue::try_from(*instruction).ok().and_then(|site| site.get_called_fn_value()) == Some(read)).collect();
        let [first, second] = calls.as_slice() else { panic!("exact private callee must handle two owning occurrences"); };
        assert_ne!(first.get_operand(2).unwrap().value(), second.get_operand(2).unwrap().value());
        let observer_branch = function_with_suffix(&module, "observe_branch");
        let observer_optional = function_with_suffix(&module, "observe_optional");
        let optional = module.get_function(&observer_optional).unwrap().print_to_string().to_string();
        assert!(optional.contains("indexed_root_cleanup") && optional.contains("tree_received_root_live"), "{optional}");
        assert_eq!(optional.matches("call void @__wosy_core_free(").count(), 4, "{optional}");
        let observer_explicit = function_with_suffix(&module, "observe_explicit");
        let explicit = module.get_function(&observer_explicit).unwrap().print_to_string().to_string();
        assert!(explicit.contains("indexed_root_cleanup"), "{explicit}");
        let observer_sparse_relay = function_with_suffix(&module, "observe_sparse_relay");
        let sparse = module.get_function(&function_with_suffix(&module, "_carry_sparse")).unwrap();
        assert_eq!(sparse.get_linkage(), inkwell::module::Linkage::Internal);
        assert_eq!(sparse.count_params(), 3);
        let sparse_ir = sparse.print_to_string().to_string();
        assert!(!sparse_ir.contains("__wosy_core_free") && !sparse_ir.contains("__wosy_core_alloc"), "{sparse_ir}");
        let observer_exclusive = function_with_suffix(&module, "observe_exclusive");
        for name in [&observer_a, &observer_b, &observer_both, &observer_branch, &observer_exclusive] {
            let output = module.get_function(name).unwrap().print_to_string().to_string();
            assert!(output.contains("tree_handoff_liveness"), "{output}");
            assert!(!output.contains("call void @__wosy_core_free("), "{output}");
        }

        let absence = fixture.replace("&tree[0].tips[0].payload", "&tree[0].tips[1].payload");
        let repeat = fixture.replace(r#"    if (index == 0) {
        _read(owner,index)
    } else {
        _read(owner,index) + 2
    }"#, r#"    u64 result = if (index == 0) {
        _read(owner,index)
    } else {
        _read(owner,index) + 2
    };
    result + _read(owner,index)"#);
        let stale_optional = fixture.replace(r#"    if (index == 0) {
        _read(owner,index)
    } else {
        *(u64[]) retained = &owner[0].tips[0].payload;
        (*retained)[index] + 40
    }"#, r#"    u64 value = if (index == 0) {
        _read(owner,index)
    } else {
        index + 50
    };
    *(u64[]) invalid = &owner[0].tips[0].payload;
    value + (*invalid)[index]"#);
        let explicit_then_transfer = fixture.replace("        index + 70",
            "        _read(directly_owned,index) + 70");
        for (label, invalid) in [("read a child absent in a real input", absence),
            ("consume the root again after either exclusive handoff", repeat),
            ("read an owner after a join where it might have moved", stale_optional),
            ("consume the same allocation after explicit retirement", explicit_then_transfer)] {
            let result = match prepare_scalar_project_with_access(
                vec![(declarations(&src, &invalid), Vec::new())], vec![src.clone()],
                ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            ) {
                Ok(prepared) => analyze_scalar_build(&prepared).diagnostics().to_vec(),
                Err(failure) => failure.diagnostics.clone(),
            };
            assert!(!result.is_empty(), "{target_layout:?} let the common callee {label}");
        }

        if let Some(path) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::NATIVE64 { "native64" } else { "wasm32" };
            let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index, i64 %which) {{
entry:
    %use_relay = icmp eq i64 %which, 7
    br i1 %use_relay, label %relay, label %try_explicit
relay:
    %through = call i64 @{observer_sparse_relay}(i64 %count, i64 %index)
    ret i64 %through
try_explicit:
    %use_explicit = icmp eq i64 %which, 6
    br i1 %use_explicit, label %explicit, label %try_optional
explicit:
    %retired = call i64 @{observer_explicit}(i64 %count, i64 %index)
    ret i64 %retired
try_optional:
    %use_optional = icmp eq i64 %which, 5
    br i1 %use_optional, label %optional, label %choose
optional:
    %maybe = call i64 @{observer_optional}(i64 %count, i64 %index)
    ret i64 %maybe
choose:
    %use_exclusive = icmp eq i64 %which, 4
    br i1 %use_exclusive, label %exclusive, label %distinct
exclusive:
    %value = call i64 @{observer_exclusive}(i64 %count, i64 %index)
    ret i64 %value
distinct:
    %use_branch = icmp eq i64 %which, 3
    br i1 %use_branch, label %scoped, label %straight
scoped:
    %choice = call i64 @{observer_branch}(i64 %count, i64 %index)
    ret i64 %choice
straight:
    %both = icmp eq i64 %which, 2
    br i1 %both, label %combined, label %single
combined:
    %sum = call i64 @{observer_both}(i64 %count, i64 %index)
    ret i64 %sum
single:
    %select = icmp ne i64 %which, 0
    br i1 %select, label %alternate, label %primary
primary:
    %first = call i64 @{observer_a}(i64 %count, i64 %index)
    ret i64 %first
alternate:
    %second = call i64 @{observer_b}(i64 %count, i64 %index)
    ret i64 %second
}}
"#);
            std::fs::write(std::path::Path::new(&path).join(format!("projected-formal-sparse-{layout}.ll")),
                format!("{llvm}{adapter}")).unwrap();
        }
    }
}

#[test]
fn indexed_tree_handoff_preserves_previously_retired_child_state() {
    let input = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let source_text = input.replace("u64(u64,u64) observe = fn(count,index) {", r#"u64(Branch[],u64) _read = fn(incoming,index) {
    *(u64[]) first = &incoming[0].tips[0].payload;
    (*first)[index]
};
u64(u64,u64) observe = fn(count,index) {"#)
        .replace("    *(u64[]) first = &incoming[0].tips[0].payload;
    *(u64[]) second = &incoming[0].tips[1].payload;
    (*first)[index] + (*second)[0]",
                 "    unsafe { core.free(&incoming[0].tips[1].payload); };
    _read(incoming,index)");
    let src = source("projected_indexed_tree_retired_handoff", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for variant in ["mandatory", "conditional", "cohort", "subtree"] {
            let conditional = variant != "mandatory";
            let mut fixture = if conditional {
                source_text.replace("    unsafe { core.free(&incoming[0].tips[1].payload); };",
                    "    if (index != 0) { unsafe { core.free(&incoming[0].tips[1].payload); }; } else {};")
            } else { source_text.clone() };
            if variant == "cohort" {
                fixture = fixture.replace("%%end", r#"u64(u64,u64) observe_clean = fn(count,index) {
    Branch[] incoming = _build(count);
    _read(incoming,index)
};
%%end"#);
            }
            if variant == "subtree" {
                fixture = fixture.replace("    root[0].tips = leaves;", r#"    root[0].tips = leaves;
    Leaf[count + 1] other;
    u64 alternate_count = count + 4;
    u64[] alternate = [factory; alternate_count];
    other[0].payload = alternate;
    root[1].tips = other;"#)
                    .replace("core.free(&incoming[0].tips[1].payload)", "core.free(&incoming[1].tips)");
            }
            let prepare = |fixture| prepare_scalar_project_with_access(
                vec![(declarations(&src, fixture), Vec::new())], vec![src.clone()],
                ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
            let actual = prepare(&fixture);
            let build = analyze_scalar_build(&actual);
            assert!(build.diagnostics().is_empty(), "{target_layout:?} {conditional}: {:?}", build.diagnostics());
            let llvm = emit_scalar_build_project_llvm(&build)
                .unwrap_or_else(|error| panic!("{target_layout:?} {conditional}: {error}")).to_text();
            let context = Context::create();
            let memory = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "retired child handoff");
            let module = context.create_module_from_ir(memory).unwrap();
            module.verify().unwrap();
            use inkwell::values::AnyValue;
            let receiver = module.get_function(&function_with_suffix(&module, "_read")).unwrap();
            assert_eq!(receiver.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(receiver.count_params(), 3);
            let body = receiver.print_to_string().to_string();
            assert!(body.contains("tree_received_live") && !body.contains("@__wosy_core_alloc("), "{body}");
            let caller_name = function_with_suffix(&module, "observe");
            let caller = module.get_function(&caller_name).unwrap().print_to_string().to_string();
            assert!(caller.contains("tree_handoff_liveness") && caller.contains("tree_handoff_retained_child"), "{caller}");
            assert_eq!(caller.matches("call void @__wosy_core_free(").count(),
                if variant == "subtree" { 2 } else { 1 }, "{caller}");
            let clean = if variant == "cohort" {
                let name = function_with_suffix(&module, "observe_clean");
                let ir = module.get_function(&name).unwrap().print_to_string().to_string();
                assert!(ir.contains("tree_handoff_liveness") && !ir.contains("@__wosy_core_free("), "{ir}");
                assert!(!ir.contains("tree_handoff_retained_child"), "{ir}");
                Some(name)
            } else { None };
            if let Some(path) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::NATIVE64 { "native64" } else { "wasm32" };
                let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let mut adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %value = call i64 @{caller_name}(i64 %count, i64 %index)
    ret i64 %value
}}
"#);
                if let Some(clean) = clean {
                    adapter.push_str(&format!(r#"
define i64 @wosy_checked_projected_observe_clean(i64 %count, i64 %index) {{
    %value = call i64 @{clean}(i64 %count, i64 %index)
    ret i64 %value
}}
"#));
                }
                std::fs::write(std::path::Path::new(&path).join(format!("indexed-tree-retired-handoff-{variant}-{layout}.ll")),
                    format!("{llvm}{adapter}")).unwrap();
            }
            let wrong = fixture.replace("first = &incoming[0].tips[0].payload",
                if variant == "subtree" { "first = &incoming[1].tips[0].payload" }
                else { "first = &incoming[0].tips[1].payload" });
            let invalid = prepare(&wrong);
            let checked = analyze_scalar_build(&invalid);
            assert!(checked.diagnostics().iter().any(|diagnostic| diagnostic.code == "B0003"),
                "{target_layout:?} {conditional}: {:?}", checked.diagnostics());
            assert!(emit_scalar_build_project_llvm(&checked).is_err());
        }
    }
}

#[test]
fn indexed_tree_inline_callable_family_transfers_each_selected_original() {
    verify_inline_tree_family(false);
}

#[test]
fn indexed_tree_inline_families_share_actual_formal_row_identity() {
    verify_inline_tree_family(true);
}

fn verify_inline_tree_family(formal_rows: bool) {
    let fixture = include_str!("fixtures/projected-owner-inline-tree.w");
    let shifted;
    let fixture = if formal_rows {
        shifted = fixture.replace("Branch[](u64)", "Branch[](u64,u64)")
            .replace("fn(count)", "fn(count,row)")
            .replace("root[0].tips = leaves", "root[row].tips = leaves")
            .replace("selected(count)", "selected(count,selector)")
            .replace("incoming[0].tips", "incoming[selector].tips");
        shifted.as_str()
    } else { fixture };
    let src = source("projected_indexed_tree_inline_owner", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text| prepare_scalar_project_with_access(
            vec![(declarations(&src, text), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        );
        let prepared = prepare(fixture).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .unwrap_or_else(|error| panic!("{target_layout:?}: {error}")).to_text();
        let context = Context::create();
        let memory = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "inline indexed tree family");
        let module = context.create_module_from_ir(memory).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let arms: Vec<_> = module.get_functions().filter(|function|
            function.get_name().to_str().unwrap().starts_with("__wosy_private_inline_array_")).collect();
        assert_eq!(arms.len(), 2);
        for arm in arms {
            assert_eq!(arm.get_linkage(), inkwell::module::Linkage::Private);
            assert_eq!(arm.count_params(), if formal_rows { 3 } else { 2 });
            assert!(arm.get_last_param().unwrap().is_pointer_value());
            let ir = arm.print_to_string().to_string();
            assert!(ir.contains("tree_backing") && !ir.contains("@__wosy_core_free("), "{ir}");
            assert_eq!(ir.matches("call ptr @__wosy_core_alloc(").count(), 4, "{ir}");
        }
        let observer_name = function_with_suffix(&module, "observe");
        let observer = module.get_function(&observer_name).unwrap().print_to_string().to_string();
        assert!(observer.contains("call ptr %inline_tree_callee") && observer.contains("tree_received_record"), "{observer}");
        assert_eq!(observer.matches("call void @__wosy_core_free(").count(), 4, "{observer}");
        assert!(!observer.contains("@__wosy_core_alloc("), "{observer}");
        if let Some(path) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::NATIVE64 { "native64" } else { "wasm32" };
            let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selection) {{
    %value = call i64 @{observer_name}(i64 %count, i64 %selection)
    ret i64 %value
}}
"#);
            std::fs::write(std::path::Path::new(&path).join(format!("indexed-tree-inline{}-{layout}.ll", if formal_rows { "-stable" } else { "" })),
                format!("{llvm}{adapter}")).unwrap();
        }
        let different = fixture.replacen("leaves[1].payload = sibling", "leaves[2].payload = sibling", 1);
        let wrong = if formal_rows {
            fixture.replace("second = &incoming[selector].tips[1].payload", "second = &incoming[0].tips[1].payload")
        } else {
            fixture.replace("second = &incoming[0].tips[1].payload", "second = &incoming[0].tips[2].payload")
        };
        let declaration = if formal_rows { "    Branch[](u64,u64) selected =" } else { "    Branch[](u64) selected =" };
        let escape = fixture.replace(declaration, &format!("    slots;
{declaration}"));
        for invalid in [&different, &wrong, &escape] {
            match prepare(invalid) {
                Ok(prepared) => {
                    let build = analyze_scalar_build(&prepared);
                    assert!(build.diagnostics().iter().any(|d| d.code == "B0003"), "{:?}", build.diagnostics());
                    assert!(emit_scalar_build_project_llvm(&build).is_err());
                }
                Err(errors) => assert!(errors.diagnostics.iter().any(|d| d.code == "B0003"), "{:?}", errors.diagnostics),
            }
        }
    }
}

#[test]
fn indexed_tree_inline_optional_alternatives_retire_only_the_actual_children() {
    let base = include_str!("fixtures/projected-owner-inline-tree.w");
    let fixture = base.replacen("leaves[1].payload = sibling", "leaves[2].payload = sibling", 1)
        .replace("    *(u64[]) second = &incoming[0].tips[1].payload;
", "")
        .replace("(*first)[0] + (*second)[0]", "(*first)[0]");
    let src = source("projected_indexed_tree_inline_optional", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(
            vec![(declarations(&src, &fixture), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .unwrap_or_else(|error| panic!("{target_layout:?}: {error}")).to_text();
        let context = Context::create();
        let memory = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "optional inline receipt inventory");
        let module = context.create_module_from_ir(memory).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let arms: Vec<_> = module.get_functions().filter(|function|
            function.get_name().to_str().unwrap().starts_with("__wosy_private_inline_array_")).collect();
        assert_eq!(arms.len(), 2);
        for arm in arms {
            let ir = arm.print_to_string().to_string();
            assert!(ir.contains("zeroinitializer") || ir.contains("ptr null"), "{ir}");
            assert!(!ir.contains("@__wosy_core_free("), "{ir}");
        }
        let observer_name = function_with_suffix(&module, "observe");
        let observer = module.get_function(&observer_name).unwrap().print_to_string().to_string();
        assert!(observer.contains("tree_received_live") && observer.contains("call ptr %inline_tree_callee"), "{observer}");
        assert_eq!(observer.matches("call void @__wosy_core_free(").count(), 5, "{observer}");
        if let Some(path) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::NATIVE64 { "native64" } else { "wasm32" };
            let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selection) {{
    %value = call i64 @{observer_name}(i64 %count, i64 %selection)
    ret i64 %value
}}
"#);
            std::fs::write(std::path::Path::new(&path).join(format!("indexed-tree-inline-optional-{layout}.ll")),
                format!("{llvm}{adapter}")).unwrap();
        }
    }
}

#[test]
fn indexed_tree_mixed_anonymous_and_named_receipts_share_the_exact_formal_handoff() {
    let fixture = include_str!("fixtures/projected-owner-inline-tree.w");
    let named = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .split_once("Branch[](u64) _build").unwrap().1.split_once("u64(u64,u64) observe").unwrap().0
        .replace("[factory;", "[first_factory;");
    let definitions = format!("Branch[](u64) _build{named}{}", r#"u64(Branch[],Branch[]) _receive = fn(left,right) {
    *(u64[]) first = &left[0].tips[0].payload;
    *(u64[]) second = &left[0].tips[1].payload;
    *(u64[]) third = &right[0].tips[0].payload;
    *(u64[]) fourth = &right[0].tips[1].payload;
    (*first)[0] + (*second)[0] + (*third)[0] + (*fourth)[0]
};
u64(u64,u64) observe"#);
    let fixture = fixture.replace("u64(u64,u64) observe", &definitions)
        .replace(r#"    *(u64[]) first = &incoming[0].tips[0].payload;
    *(u64[]) second = &incoming[0].tips[1].payload;
    (*first)[0] + (*second)[0]"#, r#"    Branch[] another = _build(count);
    _receive(incoming,another)"#);
    let src = source("projected_indexed_tree_inline_formal", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(
            vec![(declarations(&src, &fixture), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .unwrap_or_else(|error| panic!("{target_layout:?}: {error}")).to_text();
        let context = Context::create();
        let memory = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "mixed indexed tree formal");
        let module = context.create_module_from_ir(memory).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let function = module.get_function(&function_with_suffix(&module, "_receive")).unwrap();
        assert_eq!(function.count_params(), 4);
        assert_eq!(function.get_linkage(), inkwell::module::Linkage::Internal);
        let ir = function.print_to_string().to_string();
        assert_eq!(ir.matches("call void @__wosy_core_free(").count(), 8, "{ir}");
        let observer_name = function_with_suffix(&module, "observe");
        let observer = module.get_function(&observer_name).unwrap().print_to_string().to_string();
        assert!(observer.contains("call ptr %inline_tree_callee") && observer.contains("tree_consumer"), "{observer}");
        assert!(!observer.contains("@__wosy_core_free(") && !observer.contains("@__wosy_core_alloc("), "{observer}");
        if let Some(path) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::NATIVE64 { "native64" } else { "wasm32" };
            let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %selection) {{
    %value = call i64 @{observer_name}(i64 %count, i64 %selection)
    ret i64 %value
}}
"#);
            std::fs::write(std::path::Path::new(&path).join(format!("indexed-tree-inline-formal-{layout}.ll")),
                format!("{llvm}{adapter}")).unwrap();
        }
    }
}

#[test]
fn indexed_tree_generic_receivers_validate_each_real_reserved_instance() {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("u64(u64,u64) observe = fn(count,index) {", r#"generic T;
u64(u64,u64,T) _inspect = fn(count,index,tag) {
    T actual = tag;
    actual;"#)
        .replace("%%end", r#"u64(u64,u64) observe = fn(count,index) {
    _inspect<u8>(count,index,7) + _inspect<bool>(count,index,true)
};
%%end"#);
    verify_entire_indexed_tree_result(&fixture, "-generic-receivers");
    let startup = fixture
        .replace("Branch[](u64) _build = fn(count)", "Branch[](u64,u64) _build = fn(count,row)")
        .replace("root[0].tips", "root[row].tips")
        .replace("_build(count);", "_build(count,index);")
        .replace("incoming[0].tips", "incoming[index].tips")
        .replace(" + _inspect<bool>(count,index,true)", "")
        .replace("%%end", "if (_inspect<bool>(4,2,true) != 22) { core.system_panic(); };
%%end");
    verify_entire_indexed_tree_result(&startup, "-generic-initializer");
}

#[test]
fn indexed_tree_generic_producers_publish_exact_instance_receipts() {
    verify_indexed_tree_generic_producers(false);
}

#[test]
fn indexed_tree_generic_producers_forward_only_selected_real_receipts() {
    verify_indexed_tree_generic_producers(true);
}

// The producer's source is held constant across all exact callers.
fn indexed_tree_generic_producer_source() -> &'static str {
    r#"%%start
struct Leaf { u64[] payload; }
struct Branch { Leaf[] tips; }
u64(u64) factory = fn(index) { index + 10 };
generic T;
Branch[](u64,T) _build = fn(count,tag) {
    T exact = tag;
    exact;
    Branch[count + 1] root;
    Leaf[count + 2] leaves;
    u64[] selected = [factory; count];
    u64 sibling_count = count + 3;
    u64[] sibling = [factory; sibling_count];
    leaves[0].payload = selected;
    leaves[1].payload = sibling;
    root[0].tips = leaves;
    root
};
u64(u64,u64) observe = fn(count,index) {
    Branch[] incoming = _build<u8>(count,7);
    *(u64[]) first = &incoming[0].tips[0].payload;
    *(u64[]) second = &incoming[0].tips[1].payload;
    (*first)[index] + (*second)[0]
};
u64(u64,u64) observe_bool = fn(count,index) {
    Branch[] incoming = _build<bool>(count,true);
    *(u64[]) first = &incoming[0].tips[0].payload;
    *(u64[]) second = &incoming[0].tips[1].payload;
    (*first)[index] + (*second)[0]
};
%%end
"#
}

fn verify_indexed_tree_generic_producers(forward: bool) {
    let fixture = indexed_tree_generic_producer_source();
    let fixture = if forward {
        fixture.replace("u64(u64,u64) observe =", r#"Branch[](u64,bool) _relay = fn(count,choose) {
    if (choose) { _build<u8>(count,7) } else {
        Branch[] actual = _build<bool>(count,true);
        actual
    }
};
u64(u64,u64) observe ="#)
            .replace("Branch[] incoming = _build<u8>(count,7);", "Branch[] incoming = _relay(count,index == 0);")
            .replace("Branch[] incoming = _build<bool>(count,true);", "Branch[] incoming = _relay(count,false);")
    } else { fixture.to_owned() };
    let src = source("projected_indexed_tree_generic_producer", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |fixture| prepare_scalar_project_with_access(
            vec![(declarations(&src, fixture), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
        let actual = prepare(&fixture);
        let build = analyze_scalar_build(&actual);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .unwrap_or_else(|error| panic!("{target_layout:?}: {error}")).to_text();
        let context = Context::create();
        let memory = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "tree producer instances");
        let module = context.create_module_from_ir(memory).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let mut selected = Vec::new();
        for (name, width) in [("observe", 8), ("observe_bool", 1)] {
            if forward { break; }
            let receiver = module.get_function(&function_with_suffix(&module, name)).unwrap();
            let calls = receiver.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call)
                .filter_map(|instruction| CallSiteValue::try_from(instruction).ok()?.get_called_fn_value());
            let mut producers = calls.filter(|f| f.print_to_string().to_string().contains("tree_backing"));
            let producer = producers.next().expect("receiver calls its exact checked producer");
            assert!(producers.next().is_none());
            let ir = producer.print_to_string().to_string();
            assert_eq!(producer.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(producer.count_params(), 3);
            assert!(producer.get_nth_param(2).unwrap().is_pointer_value());
            assert_eq!(producer.get_nth_param(1).unwrap().into_int_value().get_type().get_bit_width(), width);
            assert_eq!(ir.matches("call ptr @__wosy_core_alloc(").count(), 4, "{ir}");
            assert!(!ir.contains("@__wosy_core_free("), "{ir}");
            let ir = receiver.print_to_string().to_string();
            assert_eq!(ir.matches("call void @__wosy_core_free(").count(), 4, "{ir}");
            assert!(!ir.contains("@__wosy_core_alloc("), "{ir}");
            selected.push(producer.get_name().to_str().unwrap().to_owned());
        }
        if forward {
            let relay = module.get_function(&function_with_suffix(&module, "_relay")).unwrap();
            assert_eq!(relay.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(relay.count_params(), 3);
            let ir = relay.print_to_string().to_string();
            assert!(!ir.contains("@__wosy_core_alloc") && !ir.contains("@__wosy_core_free"), "{ir}");
            let calls: Vec<_> = relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .filter(|i| i.get_opcode() == InstructionOpcode::Call).collect();
            assert_eq!(calls.len(), 2, "{ir}");
            let mut widths = Vec::new();
            for call in calls {
                assert_eq!(call.get_operand(2).unwrap().value(), relay.get_last_param());
                let callee = CallSiteValue::try_from(call).unwrap().get_called_fn_value().unwrap();
                assert_eq!(callee.get_linkage(), inkwell::module::Linkage::Internal);
                assert_eq!(callee.count_params(), 3);
                widths.push(callee.get_nth_param(1).unwrap().into_int_value().get_type().get_bit_width());
            }
            widths.sort_unstable();
            assert_eq!(widths, [1, 8]);
            for name in ["observe", "observe_bool"] {
                let receiver = module.get_function(&function_with_suffix(&module, name)).unwrap();
                assert_eq!(receiver.print_to_string().to_string().matches("call void @__wosy_core_free(").count(), 4);
            }
        } else {
            assert_ne!(selected[0], selected[1]);
        }
        if let Some(path) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::NATIVE64 { "native64" } else { "wasm32" };
            std::fs::write(std::path::Path::new(&path).join(format!("indexed-tree-generic-producers{}-{layout}.ll", if forward { "-relay" } else { "" })), llvm).unwrap();
        }

        // The other typed instance remains unchanged; it supplies no receipt for this child.
        let wrong = fixture.replacen("incoming[0].tips[1].payload", "incoming[0].tips[2].payload", 1);
        let invalid = prepare(&wrong);
        let build = analyze_scalar_build(&invalid);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.code == "B0003"), "{:?}", build.diagnostics());
        assert!(emit_scalar_build_project_llvm(&build).is_err());
    }
}

#[test]
fn indexed_tree_generic_producer_and_receiver_match_through_typed_instance_calls() {
    let fixture = indexed_tree_generic_producer_source();
    let begin = fixture.find("u64(u64,u64) observe").unwrap();
    let fixture = format!("{}{}", &fixture[..begin], r#"generic T;
u64(u64,u64,T) _read = fn(count,index,tag) {
    Branch[] incoming = _build<T>(count,tag);
    *(u64[]) first = &incoming[0].tips[0].payload;
    *(u64[]) second = &incoming[0].tips[1].payload;
    (*first)[index] + (*second)[0]
};
u64(u64,u64) observe = fn(count,index) { _read<u8>(count,index,7) };
u64(u64,u64) observe_bool = fn(count,index) { _read<bool>(count,index,true) };
%%end
"#);
    let src = source("projected_indexed_tree_generic_composition", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |fixture| prepare_scalar_project_with_access(
            vec![(declarations(&src, fixture), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
        let actual = prepare(&fixture);
        let build = analyze_scalar_build(&actual);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .unwrap_or_else(|error| panic!("{target_layout:?}: {error}")).to_text();
        let context = Context::create();
        let memory = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "tree producer and receiver instances");
        let module = context.create_module_from_ir(memory).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let mut pairs = Vec::new();
        fn callees<'ctx>(f: inkwell::values::FunctionValue<'ctx>) -> Vec<inkwell::values::FunctionValue<'ctx>> {
            f.get_basic_blocks().into_iter()
                .flat_map(|block| block.get_instructions())
                .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call)
                .filter_map(|instruction| CallSiteValue::try_from(instruction).ok()?.get_called_fn_value())
                .collect()
        }
        for (name, width) in [("observe", 8), ("observe_bool", 1)] {
            let entry = module.get_function(&function_with_suffix(&module, name)).unwrap();
            let receivers = callees(entry);
            let [receiver] = receivers.as_slice() else { panic!("expected one typed receiver") };
            assert_eq!(receiver.count_params(), 3);
            assert_eq!(receiver.get_nth_param(2).unwrap().into_int_value().get_type().get_bit_width(), width);
            let ir = receiver.print_to_string().to_string();
            assert_eq!(ir.matches("call void @__wosy_core_free(").count(), 4, "{ir}");
            let producers: Vec<_> = callees(*receiver).into_iter()
                .filter(|f| f.print_to_string().to_string().contains("tree_backing")).collect();
            let [producer] = producers.as_slice() else { panic!("expected one typed producer") };
            assert_eq!(producer.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(producer.count_params(), 3);
            assert!(producer.get_nth_param(2).unwrap().is_pointer_value());
            assert_eq!(producer.get_nth_param(1).unwrap().into_int_value().get_type().get_bit_width(), width);
            let ir = producer.print_to_string().to_string();
            assert_eq!(ir.matches("call ptr @__wosy_core_alloc(").count(), 4, "{ir}");
            assert!(!ir.contains("@__wosy_core_free("), "{ir}");
            pairs.push((receiver.get_name().to_str().unwrap().to_owned(), producer.get_name().to_str().unwrap().to_owned()));
        }
        assert_ne!(pairs[0].0, pairs[1].0);
        assert_ne!(pairs[0].1, pairs[1].1);
        if let Some(path) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::NATIVE64 { "native64" } else { "wasm32" };
            std::fs::write(std::path::Path::new(&path).join(format!("indexed-tree-generic-producers-compose-{layout}.ll")), llvm).unwrap();
        }
        let wrong = fixture.replace("incoming[0].tips[1].payload", "incoming[0].tips[2].payload");
        let invalid = prepare(&wrong);
        let build = analyze_scalar_build(&invalid);
        assert!(build.diagnostics().iter().any(|diagnostic| diagnostic.code == "B0003"), "{:?}", build.diagnostics());
        assert!(emit_scalar_build_project_llvm(&build).is_err());
    }
}

#[test]
fn received_indexed_tree_allows_exclusive_mutation_of_an_independent_owned_child() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("*(u64[]) first = &incoming", "*!(u64[]) first = &!incoming")
        .replace("(*first)[index] + (*second)[0]", "(*first)[index] = 42;\n    (*first)[index] + (*second)[0]");
    verify_entire_indexed_tree_result(&source_text, "-exclusive");
    let sequential = source_text
        .replace("    *!(u64[]) first", "    *(u64[]) prior_view = &incoming[0].tips[0].payload;\n    u64 prior = (*prior_view)[index];\n    *!(u64[]) first")
        .replace("(*first)[index] + (*second)[0]", "(*first)[index] + (*second)[0] + prior");
    verify_entire_indexed_tree_result(&sequential, "-sequential");
}

#[test]
fn indexed_tree_local_descendants_keep_authored_stores_through_handoff() {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("u64[] selected = [factory; count];", "u64[count] selected;\n    selected[count - 1] = 41;")
        .replace("u64[] sibling = [factory; sibling_count];", "u64[sibling_count] sibling;\n    u64 existing = selected[count - 1];\n    sibling[0] = existing - 24;");
    verify_entire_indexed_tree_result(&fixture, "-local-stores");
    let after_move = fixture.replace("leaves[0].payload = selected;",
        "leaves[0].payload = selected;\n    selected[count - 1] = 43;");
    let src = source("projected_indexed_tree_write_after_move", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let diagnostics = match prepare_scalar_project_with_access(
            vec![(declarations(&src, &after_move), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ) {
            Ok(prepared) => analyze_scalar_build(&prepared).diagnostics().to_vec(),
            Err(failure) => failure.diagnostics.clone(),
        };
        assert!(!diagnostics.is_empty(), "{target_layout:?} accepted a write through a transferred local");
    }
}

#[test]
fn indexed_tree_local_nominal_rows_keep_exact_scalar_fields_through_handoff() {
    let fixture = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("struct Leaf { u64[] payload; }", "struct copy Sample { u64 value; u64 other; }\nstruct Leaf { Sample[] payload; }")
        .replace("u64[] selected = [factory; count];", "Sample[count] selected;\n    selected[count-1].value = 41;")
        .replace("u64[] sibling = [factory; sibling_count];", "Sample[sibling_count] sibling;\n    u64 prior = selected[count-1].value;\n    sibling[0].other = prior+1;")
        .replace("*(u64[])", "*(Sample[])")
        .replace("(*first)[index] + (*second)[0]",
            "*(Sample[]) alias = first;\n    (*alias)[index].value + (*second)[0].other");
    verify_entire_indexed_tree_result(&fixture, "-local-row-fields");
    let mutable = fixture.replace("*(Sample[]) first = &incoming", "*!(Sample[]) first = &!incoming")
        .replace("*(Sample[]) alias = first;\n    (*alias)[index].value",
            "(*first)[index].value = 59;\n    (*first)[index].value");
    verify_entire_indexed_tree_result(&mutable, "-local-row-fields-mutable");
    let formal = mutable.replace(
        "u64(u64,u64) observe = fn(count,index) {\n    Branch[] incoming = _build(count);",
        "u64(Branch[],u64) _read = fn(incoming,index) {")
        .replace("%%end", r#"u64(u64,u64) observe = fn(count,index) {
    Branch[] original = _build(count);
    _read(original,index)
};
%%end"#);
    verify_entire_indexed_tree_result(&formal, "-formal-row-fields-handoff");
    let generic = mutable.replace("u64(u64,u64) observe = fn(count,index) {", r#"generic Tag;
u64(u64,u64,Tag) _inspect = fn(count,index,tag) {
    Tag actual = tag;
    actual;"#)
        .replace("%%end", r#"u64(u64,u64) observe = fn(count,index) {
    _inspect<u8>(count,index,7) + _inspect<bool>(count,index,true)
};
%%end"#);
    verify_entire_indexed_tree_result(&generic, "-generic-mutable-row-fields");
    let overlapping = mutable.replace("    *!(Sample[]) first", r#"    *(Sample[]) shared = &incoming[0].tips[0].payload;
    *!(Sample[]) first"#)
        .replace("+ (*second)[0].other", "+ (*second)[0].other + (*shared)[index].value");
    let stale = fixture.replace("    (*alias)[index].value",
        "    unsafe { core.free(&incoming[0].tips[0].payload); };\n    (*alias)[index].value");
    let generic_stale = generic.replace("    (*first)[index].value = 59;",
        "    unsafe { core.free(&incoming[0].tips[0].payload); };\n    (*first)[index].value = 59;");
    let src = source("projected_copy_row_alias_after_release", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        for (reason, invalid) in [("a copied row loan after owner retirement", &stale),
            ("overlapping shared and exclusive Copy-row loans", &overlapping),
            ("a specialized checked Copy-row write after original retirement", &generic_stale)] {
            let diagnostics = match prepare_scalar_project_with_access(
                vec![(declarations(&src, invalid), Vec::new())], vec![src.clone()],
                ScalarPreparationInputs { target_layout }, Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            ) {
                Ok(prepared) => analyze_scalar_build(&prepared).diagnostics().to_vec(),
                Err(failure) => failure.diagnostics.clone(),
            };
            assert!(!diagnostics.is_empty(), "{target_layout:?} accepted {reason}");
        }
    }
}

#[test]
fn received_indexed_tree_keeps_original_descendants_across_lexical_moves() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("incoming[0].tips", "final_owner[0].tips")
        .replace("    *(u64[]) first", r#"    *(u64[]) prior_view = &incoming[0].tips[0].payload;
    u64 prior = (*prior_view)[index];
    Branch[] relayed = incoming;
    Branch[] final_owner = relayed;
    *(u64[]) first"#)
        .replace("(*first)[index] + (*second)[0]", "(*first)[index] + (*second)[0] + prior");
    verify_entire_indexed_tree_result(&source_text, "-move");
}

#[test]
fn indexed_tree_result_uses_only_the_exact_authored_overload_arm() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("Branch[](u64) _build = fn(count)", "_build = overload { u64() => fn() { 73 }; Branch[](u64) => fn(count)")
        .replace("    root\n};", "    root\n};\n};\nu64 sibling_initializer = _build();")
        .replace("%%end", "u64() sibling_call = fn() { _build() };\n%%end");
    verify_entire_indexed_tree_result(&source_text, "-overload");
    let receiving_arm = source_text
        .replace("u64(u64,u64) observe = fn(count,index)", "_inspect = overload { u64() => fn() { 17 }; u64(u64,u64) => fn(count,index)")
        .replace("u64() sibling_call", "};\nu64(u64,u64) observe = fn(count,index) { _inspect(count,index) };\nu64() sibling_call");
    verify_entire_indexed_tree_result(&receiving_arm, "-overload-receiver");
}

#[test]
fn received_indexed_tree_can_be_explicitly_retired_once_at_the_sealed_owner() {
    let source_text = include_str!("fixtures/projected-owner-returned-indexed-tree.w")
        .replace("Branch[] incoming = _build(count);", "Branch[] original = _build(count);\n    Branch[] incoming = original;")
        .replace("(*first)[index] + (*second)[0]", r#"u64 result = (*first)[index] + (*second)[0];
    unsafe { core.free(&incoming); };
    result"#);
    verify_entire_indexed_tree_result(&source_text, "-early");
    let conditional = source_text
        .replace("    u64 sibling_count = count + 3;\n    u64[] sibling = [factory; sibling_count];\n", "")
        .replace("    leaves[1].payload = sibling;", r#"
    if (count != 1) {
        u64 sibling_count = count + 3;
        u64[] sibling = [factory; sibling_count];
        leaves[1].payload = sibling;
    } else {};
"#)
        .replace("    *(u64[]) second = &incoming[0].tips[1].payload;\n", "")
        .replace(" + (*second)[0]", "")
        .replace("unsafe { core.free(&incoming); };", "if (index != 0) { unsafe { core.free(&incoming); }; } else {};");
    verify_entire_indexed_tree_result(&conditional, "-early-conditional");
    let unread = source_text
        .replace("    *(u64[]) first = &incoming[0].tips[0].payload;
", "")
        .replace("    *(u64[]) second = &incoming[0].tips[1].payload;
", "")
        .replace("(*first)[index] + (*second)[0]", "index + 20");
    verify_entire_indexed_tree_result(&unread, "-early-unread");

}

#[test]
fn received_indexed_tree_can_retire_a_child_without_retiring_its_siblings() {
    let template = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let leaf = template.replace("(*first)[index] + (*second)[0]", r#"u64 kept = (*second)[0];
    if (index != 0) { unsafe { core.free(&incoming[0].tips[1].payload); }; } else {};
    (*first)[index] + kept"#);
    verify_entire_indexed_tree_result(&leaf, "-early-child");
    let subtree = template.replace("(*first)[index] + (*second)[0]", r#"u64 result = (*first)[index] + (*second)[0];
    unsafe { core.free(&incoming[0].tips); };
    result"#);
    verify_entire_indexed_tree_result(&subtree, "-early-subtree");
    let composed = subtree.replace("    unsafe { core.free(&incoming[0].tips); };", r#"
    if (index != 0) { unsafe { core.free(&incoming[0].tips[1].payload); }; } else {};
    unsafe { core.free(&incoming[0].tips); };
    unsafe { core.free(&incoming); };"#);
    verify_entire_indexed_tree_result(&composed, "-early-composed");
}

#[test]
fn received_tree_can_read_on_the_branch_that_did_not_retire_its_backing() {
    let original = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let conditional = original.replace("(*first)[index] + (*second)[0]", r#"
    if (index != 0) {
        unsafe { core.free(&incoming); };
        index + 20
    } else {
        (*first)[index] + (*second)[0]
    }
"#);
    verify_entire_indexed_tree_result(&conditional, "-branch-root-live");
    let child = conditional.replace("core.free(&incoming)", "core.free(&incoming[0].tips[1].payload)");
    verify_entire_indexed_tree_result(&child, "-branch-child-live");
}

#[test]
fn received_tree_disjoins_competing_retirements_at_the_same_owned_slot() {
    let original = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let root = original.replace("(*first)[index] + (*second)[0]", r#"
    u64 result = (*first)[index] + (*second)[0];
    if (index != 0) {
        unsafe { core.free(&incoming); };
    } else {
        unsafe { core.free(&incoming); };
    };
    result
"#);
    verify_entire_indexed_tree_result(&root, "-alternative-root");
    let child = root.replace("core.free(&incoming)", "core.free(&incoming[0].tips[1].payload)");
    verify_entire_indexed_tree_result(&child, "-alternative-child");
}

#[test]
fn received_tree_retires_at_the_exact_nested_branch_scope_that_bound_it() {
    let original = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let local = r#"    Branch[] incoming = _build(count);
    *(u64[]) first = &incoming[0].tips[0].payload;
    *(u64[]) second = &incoming[0].tips[1].payload;
    (*first)[index] + (*second)[0]"#;
    assert!(original.contains(local));
    let one = original.replace(local, &format!("    if (index != 0) {{
{local}
    }} else {{ index + 20 }}"));
    verify_entire_indexed_tree_result(&one, "-nested-scoped");
    let two = original.replace(local, &format!("    if (index != 0) {{
{local}
    }} else {{
{local}
    }}"));
    verify_entire_indexed_tree_result(&two, "-nested-paired");
}

#[test]
fn indexed_tree_branches_forward_one_destination_through_exact_joined_root() {
    let original = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let start = original.find("Branch[](u64) _build").unwrap();
    let end = original.find("u64(u64,u64) observe").unwrap();
    let other = original[start..end].replace("_build", "_other")
        .replace("[factory; count]", "[other_factory; count]")
        .replace("[factory; sibling_count]", "[other_factory; sibling_count]");
    let source_text = format!("{}u64(u64) other_factory = fn(index) {{ index + 30 }};
{other}{}",
        &original[..end], &original[end..]).replace("u64(u64,u64) observe", r#"
Branch[](u64,bool) _route = fn(count,choose) {
    if (choose) {
        _other(count)
    } else {
        if (count == 1) { _build(count) } else { _build(count) }
    }
};
u64(u64,u64) observe"#).replace("incoming = _build(count);", "incoming = _route(count,index != 0);");
    verify_entire_indexed_tree_result(&source_text, "-branch-forward");
}

#[test]
fn indexed_tree_branch_scoped_lexical_relays_only_publish_one_tree() {
    let original = include_str!("fixtures/projected-owner-returned-indexed-tree.w");
    let start = original.find("Branch[](u64) _build").unwrap();
    let end = original.find("u64(u64,u64) observe").unwrap();
    let other = original[start..end].replace("_build", "_other")
        .replace("[factory; count]", "[other_factory; count]")
        .replace("[factory; sibling_count]", "[other_factory; sibling_count]");
    let source_text = format!("{}u64(u64) other_factory = fn(index) {{ index + 30 }};
{other}{}",
        &original[..end], &original[end..]).replace("u64(u64,u64) observe", r#"
Branch[](u64,bool) _route = fn(count,choose) {
    if (choose) {
        Branch[] selected = _other(count);
        Branch[] moved = selected;
        moved
    } else {
        if (count == 1) {
            Branch[] single = _build(count);
            single
        } else {
            Branch[] many = _build(count);
            Branch[] moved = many;
            moved
        }
    }
};
u64(u64,u64) observe"#).replace("incoming = _build(count);", "incoming = _route(count,index != 0);");
    verify_entire_indexed_tree_result(&source_text, "-branch-lexical-forward");
}

#[test]
fn fixed_view_scalar_domain_uses_exact_ranges_not_expression_depth_or_backing_capacity_budgets() {
    let bytes = std::iter::once("65").chain(std::iter::repeat_n("66", 256)).collect::<Vec<_>>().join(", ");
    let deep = " + 0".repeat(30);
    let text = format!(r#"%%start
struct View {{
    *?u8 bytes;
    u64 length;
}}
View() _produce = fn {{
    u8[257] payload = [{bytes}];
    u64 seed = 2;
    u64 span = seed + 1{deep};
    {{ .bytes = unsafe {{ &?payload[0] }}; .length = span; }}
}};
_choose = overload {{ View() => fn {{ _produce() }}; }};
u8() observe = fn {{
    View record = _choose();
    unsafe {{ core.load<u8>(record.bytes) }}
}};
u8 observed = observe();
%%end"#);
    let src = source("fixed_view_full_domain", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let checked = |text: &str| prepare_scalar_project_with_access(
            vec![(declarations(&src, text), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let prepared = checked(&text);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("an exact finite domain can be proven at any authored depth").to_text();
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "fixed view domain")).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let producer = module.get_function(&function_with_suffix(&module, "_produce")).unwrap().print_to_string().to_string();
        let caller_name = function_with_suffix(&module, "observe");
        let caller = module.get_function(&caller_name).unwrap().print_to_string().to_string();
        assert!(producer.contains("getelementptr inbounds [257 x i8], ptr %1") && producer.contains("store i8 65"), "{producer}");
        assert!(caller.contains("fixed_view.backing") && !caller.contains("llvm.memmove") && !caller.contains("llvm.memcpy"), "{caller}");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i32 @wosy_fixed_view_observe() {{
    %value = call i8 @{caller_name}()
    %result = zext i8 %value to i32
    ret i32 %result
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-fixed-view-domain.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        let overflow = text.replace("u64 seed = 2;", "u64 seed = 18446744073709551615;");
        let prepared = checked(&overflow);
        let build = analyze_scalar_build(&prepared);
        assert!(emit_scalar_build_project_llvm(&build).expect_err("arithmetic overflow has no exact domain")
            .contains("returned fixed view has no sealed scalar and index domain"));
    }
}

#[test]
fn fixed_view_multiple_records_keep_exact_independent_backings_and_selected_reads() {
    let text = r#"%%start
struct View { *?u8 bytes; u64 length; }
View(u8) _produce = fn(first) {
    u8[3] payload = [0, 61, 73];
    payload[0] = first;
    { .bytes = unsafe { &?payload[0] }; .length = 3; }
};
_choose = overload { View(u8) => fn(first) { _produce(first) }; };
(u8,u8,u64,u8,u8)(u8,u8,u8,u8) observe = fn(a,b,c,d) {
    View first = _choose(a);
    View second = _choose(b);
    View third = _choose(c);
    View fourth = _choose(d);
    (unsafe { core.load<u8>(fourth.bytes) }),
    (unsafe { core.load<u8>(first.bytes) }),
    third.length,
    (unsafe { core.load<u8>(second.bytes) }),
    (unsafe { core.load<u8>(core.offset<u8>(fourth.bytes, 2)) })
};
u8 last, u8 start, u64 length, u8 next, u8 tail = observe(11,23,35,47);
if (last != 47) { core.system_panic(); };
if (start != 11) { core.system_panic(); };
if (length != 3) { core.system_panic(); };
if (next != 23) { core.system_panic(); };
if (tail != 73) { core.system_panic(); };
%%end"#;
    let src = source("fixed_view_many_exact_records", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let checked = |text: &str| prepare_scalar_project_with_access(
            vec![(declarations(&src, text), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{target_layout:?}: {:?}", failure.diagnostics));
        let prepared = checked(text);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).expect("exact reads and backing custody are independent of handle count").to_text();
        let context = Context::create();
        let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "independent fixed views")).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let caller = module.get_function(&function_with_suffix(&module, "observe")).unwrap().print_to_string().to_string();
        assert_eq!(caller.lines().filter(|line| line.contains("fixed_view.backing") && line.contains("alloca [3 x i8]")).count(), 4, "{caller}");
        assert!(!caller.contains("llvm.memcpy") && !caller.contains("llvm.memmove"), "{caller}");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = "
define i32 @wosy_fixed_view_observe() {
    %status = call i32 @wosy_authored_main()
    %value = add i32 %status, 65
    ret i32 %value
}
";
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-fixed-view-many.ll")),
                format!("{ir}{adapter}")).unwrap();
        }
        let negative = text.replace("fourth.bytes, 2", "fourth.bytes, 3");
        let prepared = checked(&negative);
        let build = analyze_scalar_build(&prepared);
        assert!(emit_scalar_build_project_llvm(&build).expect_err("physical capacity, unlike proof budget, limits reads")
            .contains("returned fixed view has no sealed lexical destination"));
    }
}

#[test]
fn conditional_formal_distinguishes_all_nested_consuming_paths_without_a_count_limit() {
    let source_text = include_str!("fixtures/conditional-formal-transfer.w");
    let nested = source_text.replace("u64(Packet, bool) relay", r#"
u64(u64, Packet) alternative = fn(delta, incoming) { incoming.length + delta };
u64(Packet, bool) relay"#).replace("if (take) { accept_packet(packet) } else { packet.length }", r#"
    if (take) {
        if (packet.length > 2) { accept_packet(packet) } else { alternative(7, packet) }
    } else {
        if (packet.length > 3) { alternative(5, packet) } else { accept_packet(packet) }
    }"#).replace("%%end", r#"
u64(u64, bool) single = fn(length, take) {
    Packet packet = make_packet(length);
    relay(packet, take)
};
%%end"#);
    let partial = nested.replace("if (packet.length > 3) { alternative(5, packet) } else { accept_packet(packet) }",
        "if (packet.length > 3) { alternative(5, packet) } else { packet.length }");
    let src = source("conditional_formals_nested_paths", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |source_text: &str| prepare_scalar_project(
            vec![(declarations(&src, source_text), Vec::new())], vec![src.clone()], ScalarPreparationInputs { target_layout });
        for (suffix, source_text, transfers, guards) in [("all", &nested, 4, 0), ("partial", &partial, 3, 2)] {
            let prepared = prepare(source_text).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|error| panic!("{target_layout:?} {suffix}: {error}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "nested formals")).unwrap();
            module.verify().unwrap();
            let relay = module.get_function(&function_with_suffix(&module, "relay")).unwrap();
            let accept = module.get_function(&function_with_suffix(&module, "accept_packet")).unwrap();
            let alternative = module.get_function(&function_with_suffix(&module, "alternative")).unwrap();
            let release = module.get_function("__wosy_core_free").unwrap();
            let actual = relay.get_last_param();
            let mut consuming = 0;
            let mut free = 0;
            let mut guard = 0;
            for row in relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                if row.get_opcode() == InstructionOpcode::Phi && row.to_string().contains("aggregate_receipt_active") { guard += 1; }
                if row.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(row).unwrap();
                match call.get_called_fn_value() {
                    Some(callee) if callee == accept || callee == alternative => {
                        assert_eq!(row.get_operand(call.count_arguments()-1).unwrap().value(), actual);
                        consuming += 1;
                    }
                    Some(callee) if callee == release => { assert_eq!(row.get_operand(0).unwrap().value(), actual); free += 1; }
                    _ => {},
                }
            }
            assert_eq!((consuming, guard, free), (transfers, guards, usize::from(guards != 0)), "{suffix}: {ir}");
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let single = function_with_suffix(&module, "single");
                let adapter = format!(r#"
define i64 @wosy_formal_single(i64 %length, i32 %take) {{
    %flag = trunc i32 %take to i1
    %base = call i64 @{single}(i64 %length, i1 %flag)
    ret i64 %base
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-formal-nested-{suffix}.ll")),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
        let invalid = nested.replacen("{ accept_packet(packet) }",
            "{ u64 first = accept_packet(packet); first + accept_packet(packet) }", 1);
        if let Ok(prepared) = prepare(&invalid) {
            assert!(emit_scalar_build_project_llvm(&analyze_scalar_build(&prepared)).is_err(),
                "two consumers on one authored path do not obtain the same original");
        }
    }
}

#[test]
fn conditional_local_transfers_cover_all_selected_ordered_subtree_paths() {
    let template = include_str!("fixtures/conditional-aggregate-transfer.w");
    let all = template.replace("u64(u64, bool) drive", r#"
u64(u64, Packet) alternative = fn(delta, incoming) { incoming.length + delta };
u64(u64, bool) drive"#).replace("if (take) { result = accept_packet(packet); };", r#"
    if (take) {
        if (length > 2) { result = accept_packet(packet); } else { result = alternative(7, packet); };
    } else {
        if (length > 3) { result = alternative(5, packet); } else { result = accept_packet(packet); };
    };"#);
    let partial = all.replace("if (length > 3) { result = alternative(5, packet); } else { result = accept_packet(packet); };",
        "if (length > 3) { result = alternative(5, packet); };");
    let src = source("conditional_local_nested_paths", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepare = |text: &str| prepare_scalar_project(
            vec![(declarations(&src, text), Vec::new())], vec![src.clone()], ScalarPreparationInputs { target_layout });
        for (suffix, text, transfers, guards) in [("all", &all, 4, 0), ("partial", &partial, 3, 2)] {
            let prepared = prepare(text).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
            let build = analyze_scalar_build(&prepared);
            assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
            let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|error| panic!("{target_layout:?} {suffix}: {error}")).to_text();
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "nested local owners")).unwrap();
            module.verify().unwrap();
            let drive_name = function_with_suffix(&module, "drive");
            let drive = module.get_function(&drive_name).unwrap();
            let make = module.get_function(&function_with_suffix(&module, "make_packet")).unwrap();
            let accept = module.get_function(&function_with_suffix(&module, "accept_packet")).unwrap();
            let alternative = module.get_function(&function_with_suffix(&module, "alternative")).unwrap();
            let release = module.get_function("__wosy_core_free").unwrap();
            let mut obtained = None;
            let mut moved = Vec::new();
            let mut free = Vec::new();
            let mut guard = 0;
            for row in drive.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                if row.get_opcode() == InstructionOpcode::Phi && row.to_string().contains("aggregate_receipt_active") { guard += 1; }
                if row.get_opcode() != InstructionOpcode::Call { continue; }
                let call = CallSiteValue::try_from(row).unwrap();
                match call.get_called_fn_value() {
                    Some(callee) if callee == make => assert!(obtained.replace(call.try_as_basic_value().basic().unwrap()).is_none()),
                    Some(callee) if callee == accept || callee == alternative =>
                        moved.push(row.get_operand(call.count_arguments()-1).unwrap().value()),
                    Some(callee) if callee == release => free.push(row.get_operand(0).unwrap().value()),
                    _ => {},
                }
            }
            assert!(obtained.is_some());
            assert_eq!((moved.len(), guard, free.len()), (transfers, guards, usize::from(guards != 0)), "{suffix}: {ir}");
            assert!(moved.into_iter().chain(free).all(|value| value == obtained));
            if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
                let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
                let ir = ir.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
                let adapter = format!(r#"
define i64 @wosy_formal_single(i64 %length, i32 %take) {{
    %flag = trunc i32 %take to i1
    %base = call i64 @{drive_name}(i64 %length, i1 %flag)
    ret i64 %base
}}
"#);
                std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-local-nested-{suffix}.ll")),
                    format!("{ir}{adapter}")).unwrap();
            }
        }
        let invalid = all.replacen("result = accept_packet(packet);",
            "result = accept_packet(packet); result = alternative(9, packet);", 1);
        if let Ok(prepared) = prepare(&invalid) {
            assert!(emit_scalar_build_project_llvm(&analyze_scalar_build(&prepared)).is_err(),
                "two calls on one path cannot transfer the same local allocation");
        }
    }
}

fn verify_entire_indexed_tree_result(source_text: &str, qualifier: &str) {
    let src = source("projected_indexed_tree_return", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(
            vec![(declarations(&src, source_text), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .unwrap_or_else(|error| panic!("{target_layout:?}: {error}")).to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "returned indexed ownership tree");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let producer = if qualifier.starts_with("-overload") {
            let mut selected = module.get_functions().filter(|function|
                function.print_to_string().to_string().contains("tree_backing"));
            let arm = selected.next().expect("the exact selected overload arm publishes its ownership tree");
            assert!(selected.next().is_none());
            assert_eq!(arm.count_params(), 2);
            assert_eq!(arm.get_linkage(), inkwell::module::Linkage::Internal);
            let sibling = module.get_function(&function_with_suffix(&module, "sibling_call")).unwrap();
            let sibling = sibling.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .find(|instruction| instruction.get_opcode() == InstructionOpcode::Call).unwrap();
            let sibling = CallSiteValue::try_from(sibling).unwrap().get_called_fn_value().unwrap();
            assert_eq!(sibling.count_params(), 0);
            let sibling = sibling.print_to_string().to_string();
            assert!(sibling.contains("ret i64 73"), "{sibling}");
            arm.print_to_string().to_string()
        } else {
            module.get_function(&function_with_suffix(&module, "_build")).unwrap().print_to_string().to_string()
        };
        let caller_name = function_with_suffix(&module, "observe");
        let caller = if qualifier == "-overload-receiver" {
            let mut receiving = module.get_functions().filter(|function|
                function.print_to_string().to_string().contains("tree_received_record"));
            let arm = receiving.next().expect("the exact receiving arm reconstructs its own receipt");
            assert!(receiving.next().is_none());
            arm.print_to_string().to_string()
        } else {
            module.get_function(&caller_name).unwrap().print_to_string().to_string()
        };
        assert_eq!(producer.matches("call ptr @__wosy_core_alloc(").count(), 4, "{producer}");
        assert!(!producer.contains("call void @__wosy_core_free("), "{producer}");
        if qualifier == "-lexical-forward" {
            let relay = module.get_function(&function_with_suffix(&module, "_lexical")).unwrap();
            assert_eq!(relay.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(relay.count_params(), 2);
            let ir = relay.print_to_string().to_string();
            assert!(!ir.contains("alloca ptr") && !ir.contains("load ptr") && !ir.contains("__wosy_core_free"), "{ir}");
            let instructions: Vec<_> = relay.get_basic_blocks().into_iter()
                .flat_map(|block| block.get_instructions()).collect();
            let call = instructions.iter().find(|i| i.get_opcode() == InstructionOpcode::Call).unwrap();
            assert_eq!(call.get_operand(1).unwrap().value(), relay.get_last_param(), "{ir}");
            let returned = instructions.iter().find(|i| i.get_opcode() == InstructionOpcode::Return).unwrap();
            assert_eq!(returned.get_operand(0).unwrap().value(),
                CallSiteValue::try_from(*call)
                    .unwrap().try_as_basic_value().basic(), "{ir}");
        }
        if matches!(qualifier, "-branch-forward" | "-branch-lexical-forward") {
            let relay = module.get_function(&function_with_suffix(&module, "_route")).unwrap();
            assert_eq!(relay.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(relay.count_params(), 3);
            let ir = relay.print_to_string().to_string();
            assert!(!ir.contains("tree_result_receipts") && !ir.contains("__wosy_core_alloc") && !ir.contains("__wosy_core_free"), "{ir}");
            let calls: Vec<_> = relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call).collect();
            assert_eq!(calls.len(), 3, "{ir}");
            for call in calls {
                assert_eq!(call.get_operand(1).unwrap().value(), relay.get_last_param(), "{ir}");
            }
        }
        if qualifier == "-forward" {
            for depth in 0..13 {
                let function = module.get_function(&function_with_suffix(&module, &format!("_tree_relay{depth}"))).unwrap();
                assert_eq!(function.get_linkage(), inkwell::module::Linkage::Internal);
                assert_eq!(function.count_params(), 3);
                let ir = function.print_to_string().to_string();
                assert!(!ir.contains("tree_result_receipts") && !ir.contains("__wosy_core_alloc") && !ir.contains("__wosy_core_free"), "{ir}");
                let calls: Vec<_> = function.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                    .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call).collect();
                assert_eq!(calls.len(), 1, "{ir}");
                assert_eq!(calls[0].get_operand(2).unwrap().value(), function.get_last_param(), "{ir}");
            }
        }
        if qualifier.ends_with("formal-handoff") || qualifier.starts_with("-formal-") {
            let multiple = qualifier == "-multi-formal-handoff";
            let consumer = module.get_function(&function_with_suffix(&module, "_read")).unwrap();
            assert_eq!(consumer.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(consumer.count_params(), if multiple { 5 } else { 3 });
            let body = consumer.print_to_string().to_string();
            assert_eq!(body.matches("call void @__wosy_core_free(").count(), if multiple { 8 } else { 4 }, "{body}");
            assert!(!body.contains("__wosy_core_alloc"), "{body}");
            let observer = module.get_function(&caller_name).unwrap();
            let producer_fn = module.get_function(&function_with_suffix(&module, "_build")).unwrap();
            let calls: Vec<_> = observer.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .filter_map(|instruction| {
                    let call = CallSiteValue::try_from(instruction).ok()?;
                    let callee = call.get_called_fn_value()?;
                    (callee == consumer || callee == producer_fn).then_some((instruction, callee))
                }).collect();
            let (read, callee) = calls.last().expect("formal consumer call");
            assert_eq!(*callee, consumer);
            assert_eq!(calls.len(), if multiple { 3 } else { 2 });
            let sidecar = if qualifier == "-formal-stable-handoff" { 2 } else { 1 };
            let source_arity = if multiple { 3_u32 } else { 2 };
            for (offset, (produce, callee)) in calls[..calls.len() - 1].iter().enumerate() {
                assert_eq!(*callee, producer_fn);
                assert_eq!(produce.get_operand(sidecar).unwrap().value(),
                    read.get_operand(source_arity + offset as u32).unwrap().value(), "{caller}");
            }
            if multiple {
                assert_ne!(read.get_operand(3).unwrap().value(), read.get_operand(4).unwrap().value(), "{caller}");
            }
            if qualifier == "-formal-shared-callee-handoff" {
                let alternate = module.get_function(&function_with_suffix(&module, "alternate")).unwrap();
                let calls: Vec<_> = alternate.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                    .filter(|instruction| instruction.get_opcode() == InstructionOpcode::Call).collect();
                let [produce, read] = calls.as_slice() else { panic!("independent alternate caller"); };
                assert_eq!(CallSiteValue::try_from(*read).unwrap().get_called_fn_value(), Some(consumer));
                let provider = CallSiteValue::try_from(*produce).unwrap().get_called_fn_value().unwrap();
                assert_ne!(provider, producer_fn);
                assert_eq!(provider.get_linkage(), inkwell::module::Linkage::Internal);
                assert_eq!(produce.get_operand(1).unwrap().value(), read.get_operand(2).unwrap().value());
            }
        }
        if qualifier.starts_with("-generic-") {
            let receiver_bodies: Vec<_> = module.get_functions().filter(|function|
                function.get_name().to_string_lossy().starts_with("wosy_generic__")
                    && function.print_to_string().to_string().contains("tree_received_record")).collect();
            assert_eq!(receiver_bodies.len(), 2);
            let widths: std::collections::BTreeSet<_> = receiver_bodies.iter().map(|receiver|
                receiver.get_nth_param(2).unwrap().into_int_value().get_type().get_bit_width()).collect();
            assert_eq!(widths, std::collections::BTreeSet::from([1, 8]));
            for receiver in receiver_bodies {
                let body = receiver.print_to_string().to_string();
                assert_eq!(receiver.count_params(), 3, "{body}");
                assert_eq!(body.matches("call void @__wosy_core_free(").count(), 4, "{body}");
                assert!(!body.contains("__wosy_core_alloc"), "{body}");
            }
        }
        assert_eq!(caller.matches("call void @__wosy_core_free(").count(), match qualifier { "-formal-handoff" | "-formal-stable-handoff" | "-formal-prior-read-handoff" | "-formal-relayed-handoff" | "-multi-formal-handoff" | "-formal-shared-callee-handoff" | "-generic-receivers" | "-generic-initializer" | "-generic-mutable-row-fields" | "-formal-row-fields-handoff" => 0, "-multi" | "-early-conditional" | "-branch-root-live" | "-nested-paired" => 8, "-early-child" | "-early-composed" | "-branch-child-live" => 5, "-early-subtree" => 7, "-alternative-root" => 12, "-alternative-child" => 6, _ => 4 }, "{caller}");
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let mut adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %value = call i64 @{caller_name}(i64 %count, i64 %index)
    ret i64 %value
}}
"#);
            if qualifier == "-formal-shared-callee-handoff" {
                let alternate = function_with_suffix(&module, "alternate");
                adapter.push_str(&format!(r#"
define i64 @wosy_checked_projected_alternate(i64 %count, i64 %index) {{
    %value = call i64 @{alternate}(i64 %count, i64 %index)
    ret i64 %value
}}
"#));
            }
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-projected-entire-indexed-tree{qualifier}.ll")),
                format!("{llvm}{adapter}")).unwrap();
        }
        for invalid in [
            match qualifier {
                "-branch-lexical-forward" => {
                    let start = source_text.find("Branch[](u64,bool) _route").unwrap();
                    let end = source_text.find("u64(u64,u64) observe").unwrap();
                    format!("{}{}{}", &source_text[..start], r#"Branch[](u64,bool) _route = fn(count,choose) {
    Branch[] a = _build(count);
    Branch[] b = _other(count);
    if (choose) { a } else { b }
};
"#, &source_text[end..])
                }
                "-branch-forward" => source_text.replacen("    leaves[1].payload = sibling;
", "", 1)
                    .replacen("    u64 sibling_count = count + 3;
    u64[] sibling = [factory; sibling_count];
", "", 1),
                "-lexical-forward" => source_text.replace("    third
", "    if (count == 0) { third } else { initial }
"),
                "-optional" => source_text.replace("tips[0].payload", "tips[1].payload"),
                "-stable" | "-forward" => source_text.replace("incoming[index]", "incoming[count]"),
                "-formal-handoff" => source_text.replace("_read = ", "public_read = ").replace("_read(", "public_read("),
                "-formal-stable-handoff" => source_text.replace("incoming[index]", "incoming[index + 1]"),
                "-formal-prior-read-handoff" => source_text.replace("    u64 previous = (*before)[index];
", "")
                    .replace("_read(incoming,previous - 10)", "_read(incoming,(*before)[index] - 10)"),
                "-formal-relayed-handoff" => source_text.replace("moved[0].tips[1]", "moved[0].tips[2]"),
                "-generic-initializer" => source_text.replace("incoming[index]", "incoming[count]"),
                "-multi-formal-handoff" => source_text.replace("other[0].tips[1]", "other[0].tips[2]"),
                "-formal-shared-callee-handoff" => source_text.replace("%%end", r#"u64(Branch[],u64) unknown = fn(external,index) {
    _read(external,index)
};
%%end"#),
                "-literal" => source_text.replace("_build(count,1)", "_build(count,0)"),
                "-exclusive" => source_text.replace("tips[1].payload", "tips[0].payload"),
                "-sequential" => source_text.replace("    u64 prior = (*prior_view)[index];\n", "")
                    .replace("+ prior", "+ (*prior_view)[index]"),
                "-move" => source_text.replacen("first = &final_owner", "first = &incoming", 1),
                "-early" | "-early-unread" => source_text.replace("unsafe { core.free(&incoming); };",
                    "unsafe { core.free(&incoming); core.free(&incoming); };"),
                "-alternative-root" | "-alternative-child" => {
                    let target = if qualifier == "-alternative-root" { "&incoming" } else { "&incoming[0].tips[1].payload" };
                    source_text.replace("    result", &format!("    unsafe {{ core.free({target}); }};
    result"))
                },
                "-branch-root-live" | "-branch-child-live" =>
                    source_text.replace("index + 20", "(*first)[index] + (*second)[0]"),
                "-early-child" => source_text.replace("+ kept", "+ kept + (*second)[0]"),
                "-early-subtree" | "-early-composed" => source_text.replace("    result
", "    (*first)[0] + result
"),
                "-early-conditional" => source_text.replace(" else {};\n    result", " else {};\n    unsafe { core.free(&incoming); };\n    result"),
                _ => source_text.replace("tips[1].payload", "tips[2].payload"),
            },
            source_text.replace("_build = ", "exported_build = ").replace("_build(", "exported_build("),
        ] {
            let invalid = prepare_scalar_project_with_access(
                vec![(declarations(&src, &invalid), Vec::new())], vec![src.clone()],
                ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            ).unwrap_or_else(|failure| panic!("negative must parse and type: {:?}", failure.diagnostics));
            let invalid = analyze_scalar_build(&invalid);
            assert!(emit_scalar_build_project_llvm(&invalid).is_err(),
                "a non-owned row or an unsealed public producer must not get an incoming owner plan");
        }
    }
}

fn verify_indexed_checked_result(source_text: &str, branch: bool) {
    verify_indexed_checked_result_artifact(source_text, branch, if branch { "branch-" } else { "" });
}

fn verify_indexed_checked_result_artifact(source_text: &str, branch: bool, artifact: &str) {
    let src = source("checked_projected_indexed_return", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(
            vec![(declarations(&src, source_text), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let llvm = emit_scalar_build_project_llvm(&build)
            .unwrap_or_else(|error| panic!("{artifact} {target_layout:?}: {error}")).to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(llvm.as_bytes(), "returned indexed field backing");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let producer = if artifact.starts_with("checked-generic-") {
            let mut bodies = module.get_functions().filter(|body|
                body.print_to_string().to_string().matches("call ptr @__wosy_core_alloc(").count() == 4);
            let first = bodies.next().expect("u8 or bool instance");
            let second = bodies.next().expect("distinct real generic instance");
            assert!(bodies.next().is_none());
            let mut widths = Vec::new();
            for body in [first, second] {
                assert_eq!(body.count_params(), 4, "exact three authored inputs and one original backing output");
                assert!(body.get_nth_param(3).unwrap().is_pointer_value());
                widths.push(body.get_nth_param(2).unwrap().into_int_value().get_type().get_bit_width());
            }
            widths.sort_unstable();
            assert_eq!(widths, [1, 8]);
            first.print_to_string().to_string()
        } else if artifact.starts_with("checked-overload-") {
            let mut arms = module.get_functions().filter(|body|
                body.print_to_string().to_string().matches("call ptr @__wosy_core_alloc(").count() == 4);
            let selected = arms.next().expect("only the selected checked arm creates original array storage");
            assert!(arms.next().is_none());
            assert_eq!(selected.count_params(), 3, "two authored inputs and the actual backing result");
            assert_eq!(selected.get_linkage(), inkwell::module::Linkage::Internal);
            let sibling = module.get_function(&function_with_suffix(&module, "sibling_call")).unwrap();
            let sibling = sibling.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .find(|instruction| instruction.get_opcode() == InstructionOpcode::Call).unwrap();
            let sibling = CallSiteValue::try_from(sibling).unwrap().get_called_fn_value().unwrap();
            assert_eq!(sibling.count_params(), 0);
            assert!(sibling.print_to_string().to_string().contains("ret i64 73"));
            selected.print_to_string().to_string()
        } else {
            module.get_function(&function_with_suffix(&module, "_make")).unwrap().print_to_string().to_string()
        };
        let caller_name = function_with_suffix(&module, "observe");
        let caller = if artifact == "checked-overload-receiver-" {
            let mut callers = module.get_functions().filter_map(|body| {
                let ir = body.print_to_string().to_string();
                ir.contains("call void @__wosy_core_free(ptr %checked_backing_base)").then_some(ir)
            });
            let selected = callers.next().expect("only the selected receiver arm discharges the original");
            assert!(callers.next().is_none());
            selected
        } else {
            module.get_function(&caller_name).unwrap().print_to_string().to_string()
        };
        assert_eq!(producer.matches("call ptr @__wosy_core_alloc(").count(), if artifact == "arm-local-choices-" { 8 } else if branch { 5 } else { 4 }, "{producer}");
        assert_eq!(producer.matches("call void @__wosy_core_free(").count(),
            if artifact == "arm-local-choices-" { 6 } else if artifact.starts_with("direct-join-") || artifact.starts_with("checked-generic-null-") || artifact == "arm-local-null-nested-" { 4 } else { 3 }, "{producer}");
        assert_eq!(caller.matches("call void @__wosy_core_free(ptr %checked_backing_base)").count(), 1, "{caller}");
        if artifact == "checked-generic-null-forward-" {
            for relay in ["_first8", "_first_bool", "_forward8", "_forward_bool"] {
                let function = module.get_function(&function_with_suffix(&module, relay)).unwrap();
                assert_eq!(function.get_linkage(), inkwell::module::Linkage::Internal);
                assert_eq!(function.count_params(), 3);
                let ir = function.print_to_string().to_string();
                assert!(!ir.contains("call ptr @__wosy_core_alloc(") && !ir.contains("call void @__wosy_core_free(")
                    && !ir.contains("checked_backing_out"), "{ir}");
            }
        }
        if artifact.starts_with("arm-local-") {
            assert!(!producer.contains("projected_array_pair"),
                "an inventory retired wholly within its authored arm must not spill a cross-arm pointer/extent pair");
        }
        if artifact.contains("-null-") {
            assert!(caller.contains("icmp ne ptr %checked_backing_base, null"), "{caller}");
            let helper = function_with_suffix(&module, "check_non_null_address");
            assert!(caller.contains(&format!("call void @{helper}(")), "D-0033 must guard the checked dereference");
        }
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
            let llvm = llvm.replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %value = call i64 @{caller_name}(i64 %count, i64 %index)
    ret i64 %value
}}
"#);
            let dir = std::path::PathBuf::from(dir);
            std::fs::write(dir.join(format!("{layout}-projected-indexed-{artifact}checked-return.ll")),
                format!("{llvm}{adapter}")).unwrap();
            if artifact.starts_with("checked-generic-") {
                let other = function_with_suffix(&module, "observe_bool");
                let bool_adapter = adapter.replace(&format!("@{caller_name}("), &format!("@{other}("));
                assert_ne!(adapter, bool_adapter);
                std::fs::write(dir.join(format!("{layout}-projected-indexed-{artifact}bool-checked-return.ll")),
                    format!("{llvm}{bool_adapter}")).unwrap();
            }
        }
        let primary_missing = source_text.replace("tips[0].payload[index]", "tips[2].payload[index]");
        let mut negatives = vec![primary_missing];
        if artifact.starts_with("direct-join-") && !artifact.starts_with("direct-join-null") {
            negatives.push(source_text.replace("tips[1].payload[index]", "tips[2].payload[index]"));
        }
        for missing in negatives {
            assert_ne!(missing, source_text);
            let invalid = prepare_scalar_project_with_access(
                vec![(declarations(&src, &missing), Vec::new())], vec![src.clone()],
                ScalarPreparationInputs { target_layout },
                Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
            );
            if let Ok(invalid) = invalid {
                let invalid = analyze_scalar_build(&invalid);
                assert!(emit_scalar_build_project_llvm(&invalid).is_err(),
                    "an absent row must not borrow the selected sibling's backing");
            }
        }
    }
}

fn verify_projected_checked_result(source_text: &str, wrapper_count: usize) {
    let src = source("checked_projected_return", "src/main.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project_with_access(
            vec![(declarations(&src, source_text), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap_or_else(|failure| panic!("{:?}", failure.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap_or_else(|error| panic!("{target_layout:?}: {error}"));
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.to_text().as_bytes(), "returned checked field backing");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let producer_name = function_with_suffix(&module, "_make");
        let caller_name = function_with_suffix(&module, "observe");
        let definition = module.get_function(&producer_name).unwrap();
        assert_eq!(definition.get_linkage(), inkwell::module::Linkage::Internal);
        let producer = definition.print_to_string().to_string();
        for depth in 0..wrapper_count {
            let wrapper = module.get_function(&function_with_suffix(&module, &format!("_carry{depth}"))).unwrap();
            assert_eq!(wrapper.get_linkage(), inkwell::module::Linkage::Internal);
            let ir = wrapper.print_to_string().to_string();
            assert!(!ir.contains("call ptr @__wosy_core_alloc("), "{ir}");
            assert!(!ir.contains("call void @__wosy_core_free"), "{ir}");
        }
        let caller = module.get_function(&caller_name).unwrap().print_to_string().to_string();
        assert_eq!(producer.matches("call ptr @__wosy_core_alloc(").count(), 1, "{producer}");
        assert!(!producer.contains("call void @__wosy_core_free"), "{producer}");
        let direct = (wrapper_count != 0).then(|| {
            let name = function_with_suffix(&module, "direct");
            module.get_function(&name).unwrap().print_to_string().to_string()
        });
        for consumer in std::iter::once(&caller).chain(direct.iter()) {
            assert_eq!(consumer.matches("call void @__wosy_core_free").count(), 1, "{consumer}");
            assert!(consumer.contains("call void @__wosy_core_free(ptr %checked_backing_base)"), "{consumer}");
        }
        let layout = if target_layout == ScalarTargetLayout::WASM32 { "wasm32" } else { "native64" };
        if let Some(dir) = std::env::var_os("WOSY_DEV4_CHECKED_PROJECTED_RETURN_DIR") {
            let text = ir.to_text().replacen("define i32 @main(", "define i32 @wosy_authored_main(", 1);
            let adapter = format!(r#"
define i64 @wosy_checked_projected_observe(i64 %count, i64 %index) {{
    %value = call i64 @{caller_name}(i64 %count, i64 %index)
    ret i64 %value
}}
"#);
            std::fs::write(std::path::PathBuf::from(dir).join(format!("{layout}-projected-checked-return.ll")),
                format!("{text}{adapter}")).unwrap();
        }
        let escaped = source_text.replace("u64(u64,u64) observe", "*u64(u64,u64) observe")
            .replacen("if (result == null) { 0 } else { *result }", "result", 1);
        let prepared = prepare_scalar_project_with_access(
            vec![(declarations(&src, &escaped), Vec::new())], vec![src.clone()],
            ScalarPreparationInputs { target_layout },
            Some(wosy_stdlib_source::CheckedAccessComponent::linked()),
        ).unwrap();
        let rejected = analyze_scalar_build(&prepared);
        assert!(emit_scalar_build_project_llvm(&rejected).is_err(),
            "the closed read-only receiver must not be used for an unsealed escaping result");
    }
}

#[test]
fn mixed_result_direct_cross_module_receive_preserves_qualified_owner_identity() {
    let owner_text = r#"%%start
struct Packet { *?u8 data; u64 length; }
Packet stored = { .data = null; .length = 7; };
(u32, Packet)(u64) make_packet = fn(length) {
    u8[length] backing;
    backing[0] = 19;
    *?u8 data = null;
    unsafe { data = &?backing[0]; };
    Packet packet = { .data = data; .length = length; };
    37, packet
};
%%end"#;
    let decoy_text = r#"%%start
struct Packet { *?u8 data; u64 length; }
Packet stored = { .data = null; .length = 7; };
(u32, Packet)(u64) make_packet = fn(length) {
    u32 marker = core.int_trunc<u32>(length);
    marker + 38, stored
};
%%end"#;
    assert_eq!(owner_text.find("make_packet"), decoy_text.find("make_packet"));
    let app_text = r#"%%start
owned = namespace payload "owner.w";
plain = namespace payload "decoy.w";

u64() receive = fn {
    u32 marker, owned.Packet packet = owned.make_packet(2);
    u32 other, plain.Packet ordinary = plain.make_packet(3);
    u8 byte = unsafe { core.load<u8>(packet.data) };
    core.int_extend<u64>(marker) + core.int_extend<u64>(byte) + packet.length +
        core.int_extend<u64>(other) + ordinary.length
};
if (receive() != 106) { core.system_panic(); };
%%end"#;
    let forwarded_text = app_text.replace(
        "plain = namespace payload \"decoy.w\";",
        "plain = namespace payload \"decoy.w\";
relay = namespace payload \"relay.w\";",
    ).replace("owned.make_packet(2)", "relay.forward(2)");
    let relay_text = r#"%%start
owned = namespace payload "owner.w";
(u32, owned.Packet)(u64) forward = fn(count) {
    u32 marker, owned.Packet packet = owned.make_packet(count);
    marker, packet
};
%%end"#;
    let second_text = r#"%%start
owned = namespace payload "owner.w";
relay = namespace payload "relay.w";
(u32, owned.Packet)(u64) forward_again = fn(count) {
    u32 marker, owned.Packet packet = relay.forward(count);
    marker, packet
};
%%end"#;
    let chained_text = forwarded_text.replace(
        "relay = namespace payload \"relay.w\";",
        "next = namespace payload \"next.w\";",
    ).replace("relay.forward(2)", "next.forward_again(2)");
    for (app_text, relays) in [
        (app_text, &[][..]),
        (forwarded_text.as_str(), &[relay_text][..]),
        (chained_text.as_str(), &[relay_text, second_text][..]),
    ] {
        verify_qualified_mixed_result(app_text, owner_text, decoy_text, relays);
    }
}

fn verify_qualified_mixed_result(app_text: &str, owner_text: &str, decoy_text: &str, relay_texts: &[&str]) {
    let app = source("workbench", "src/cross_mixed.w");
    let owner = source("payload", "src/owner.w");
    let decoy = source("payload", "src/decoy.w");
    let relay = source("payload", "src/relay.w");
    let next = source("payload", "src/next.w");
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let mut app_namespaces = vec![namespace("owned", &owner), namespace("plain", &decoy)];
        if relay_texts.len() == 1 {
            app_namespaces.push(namespace("relay", &relay));
        } else if relay_texts.len() == 2 {
            app_namespaces.push(namespace("next", &next));
        }
        let mut inputs = vec![
            (declarations(&app, app_text), app_namespaces),
            (declarations(&owner, owner_text), Vec::new()),
            (declarations(&decoy, decoy_text), Vec::new()),
        ];
        let mut sources = vec![app.clone(), owner.clone(), decoy.clone()];
        if let Some(text) = relay_texts.first() {
            inputs.push((declarations(&relay, text), vec![namespace("owned", &owner)]));
            sources.push(relay.clone());
        }
        if let Some(text) = relay_texts.get(1) {
            inputs.push((declarations(&next, text), vec![namespace("owned", &owner), namespace("relay", &relay)]));
            sources.push(next.clone());
        }
        let prepared = prepare_scalar_project(inputs, sources, ScalarPreparationInputs { target_layout })
            .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "qualified-mixed-owner");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        use inkwell::values::AnyValue;
        let owner_suffix = format!("__{}__", owner.path.bytes().map(|b| format!("{b:02x}")).collect::<String>());
        let decoy_suffix = format!("__{}__", decoy.path.bytes().map(|b| format!("{b:02x}")).collect::<String>());
        let make = |path: &str| module.get_functions().find(|function| {
            let name = function.get_name().to_str().unwrap();
            name.contains(path) && name.ends_with("__6d616b655f7061636b6574")
        }).expect("exact namespace callee");
        let owner = make(&owner_suffix);
        let ordinary = make(&decoy_suffix);
        let receiver = module.get_function(&function_with_suffix(&module, "receive")).unwrap().print_to_string().to_string();
        assert_eq!(owner.count_params(), 2);
        assert_eq!(ordinary.count_params(), 1);
        let mut called_owner = owner;
        for name in ["forward", "forward_again"].into_iter().take(relay_texts.len()) {
            let relay = module.get_function(&function_with_suffix(&module, name)).unwrap();
            let relay_ir = relay.print_to_string().to_string();
            let mut calls = relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .filter(|inst| inst.get_opcode() == InstructionOpcode::Call);
            let call = calls.next().expect("exact forwarded producer call");
            assert!(calls.next().is_none(), "{relay_ir}");
            let called = CallSiteValue::try_from(call).unwrap();
            assert_eq!(called.get_called_fn_value(), Some(called_owner));
            assert_eq!(call.get_operand(1).unwrap().value(), relay.get_last_param());
            let returned = relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                .find(|inst| inst.get_opcode() == InstructionOpcode::Return).expect("whole pair return");
            assert_eq!(returned.get_operand(0).unwrap().value(), called.try_as_basic_value().basic());
            called_owner = relay;
        }
        for function in [called_owner, ordinary] {
            let target = function.get_name().to_str().unwrap();
            assert_eq!(receiver.matches(&format!("call {{ i32, ptr }} @{target}(")).count(), 1, "{receiver}");
        }
        assert_eq!(receiver.matches("call void @__wosy_core_free(").count(), 1, "{receiver}");
        assert!(receiver.contains("extractvalue { i32, ptr } %aggregate_original_base, 1"), "{receiver}");
        let release = receiver.find("call void @__wosy_core_free(ptr %aggregate_base)").unwrap();
        assert!(receiver[..release].contains("load i8"), "{receiver}");
    }
}

#[test]
fn checked_access_stdlib_helpers_use_ordinary_resolved_calls_and_traps() {
    let app = source("workbench", "src/checked_access.w");
    let standard = source("std", "src/checked_access.w");
    let text = r#"%%start
access = namespace std "checked_access.w";
unit(*?u8, u64, u64) validate = fn(address, index, count) {
    access.check_non_null_address(address);
    access.check_index_in_extent(index, count);
};
u8() run = fn {
    u8 witness = 42;
    unsafe { validate(&?witness, 1, 2); };
    witness
};
if (run() != 42) { core.system_panic(); };
%%end"#;
    for target_layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
        let prepared = prepare_scalar_project(
            vec![
                (declarations(&app, text), vec![namespace("access", &standard)]),
                (declarations(&standard, include_str!("../../../stdlib/src/checked_access.w")), Vec::new()),
            ],
            vec![app.clone(), standard.clone()],
            ScalarPreparationInputs { target_layout },
        )
        .unwrap_or_else(|error| panic!("{target_layout:?}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target_layout:?}: {:?}", build.diagnostics());
        let ir = emit_scalar_build_project_llvm(&build).unwrap().to_text();
        let context = Context::create();
        let buffer = MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "checked-access-helpers");
        let module = context.create_module_from_ir(buffer).unwrap();
        module.verify().unwrap();
        let non_null = function_with_suffix(&module, "check_non_null_address");
        let in_extent = function_with_suffix(&module, "check_index_in_extent");
        let validate = function_with_suffix(&module, "validate");
        assert_eq!(direct_calls(&module, &validate), vec![non_null.clone(), in_extent.clone()]);
        for (symbol, predicate, width) in [
            (non_null, inkwell::IntPredicate::EQ, u32::try_from(target_layout.pointer_size * 8).unwrap()),
            (in_extent, inkwell::IntPredicate::UGE, 64),
        ] {
            assert_eq!(direct_calls(&module, &symbol), vec!["__wosy_core_system_panic"]);
            let function = module.get_function(&symbol).unwrap();
            let comparisons = function.get_basic_blocks().into_iter()
                .flat_map(|block| block.get_instructions())
                .filter(|instruction| instruction.get_opcode() == InstructionOpcode::ICmp)
                .collect::<Vec<_>>();
            let [comparison] = comparisons.as_slice() else { panic!("{target_layout:?}: missing exact comparison in {symbol}") };
            assert_eq!(comparison.get_icmp_predicate(), Some(predicate));
            let blocks = function.get_basic_blocks();
            let failure = blocks.iter().copied().find(|block| {
                block.get_instructions().any(|instruction| {
                    CallSiteValue::try_from(instruction).ok()
                        .and_then(|call| call.get_called_fn_value())
                        .is_some_and(|callee| callee.get_name().to_bytes() == b"__wosy_core_system_panic")
                })
            }).expect("exact trap block");
            let branch = comparison.get_parent().unwrap().get_terminator().unwrap();
            assert_eq!(branch.get_opcode(), InstructionOpcode::Br);
            let condition = branch.get_operand(0).unwrap().value().unwrap();
            assert_eq!(condition.into_int_value().as_instruction_value(), Some(*comparison));
            // LLVM's conditional branch operand layout is condition, false, true.
            assert_eq!(branch.get_operand(2).unwrap().block(), Some(failure));
            assert_ne!(branch.get_operand(1).unwrap().block(), Some(failure));
            if predicate == inkwell::IntPredicate::EQ {
                assert_eq!(
                    comparison.get_operand(1).unwrap().value().unwrap().into_int_value().get_zero_extended_constant(),
                    Some(0)
                );
            }
            for operand in 0..2 {
                let value = comparison.get_operand(operand).unwrap().value().unwrap();
                assert_eq!(value.into_int_value().get_type().get_bit_width(), width);
            }
        }
    }
}

#[test]
fn multi_owning_formals_release_each_exact_original_base() {
    assert_multi_owning_formals(false);
}

#[test]
fn multi_owning_formals_forward_a_complete_permutation_to_grounded_cleanup() {
    assert_multi_owning_formals(true);
}

fn assert_multi_owning_formals(forwarded: bool) {
    let app = source("workbench", "src/multi_owning_formals.w");
    let factory = include_str!("fixtures/conditional-formal-transfer.w")
        .split_once("u64(Packet) accept_packet")
        .expect("reuse the existing checked original-backing factory").0;
    let factory = factory.replace(
        "Packet packet = { .data = data; .length = length; };\n    packet",
        "Packet factory_value = { .data = data; .length = length; };\n    factory_value",
    );
    assert!(factory.contains("Packet factory_value ="));
    let body = include_str!("fixtures/multi-owning-formals.w");
    let body = if forwarded {
        let relays = include_str!("fixtures/multi-owning-forwarders.w");
        let body = body.replace("u64() drive", &format!("{relays}u64() drive"))
            .replace("combine(third, 10, first, second)", "relay_first(third, 10, first, second)");
        assert!(body.contains("relay_first(third, 10, first, second)"));
        body
    } else {
        body.to_owned()
    };
    let text = format!("{factory}{body}");
    for (target, target_layout) in [
        ("native64", ScalarTargetLayout::NATIVE64),
        ("wasm32", ScalarTargetLayout::WASM32),
    ] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, &text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        for (route, ir) in [
            // Match the CLI's ordinary singleton and project routes: both
            // consume the same canonical prepared ownership certificate.
            ("standalone", wosy_compiler::emit_scalar_build_single_module_llvm(&build).unwrap().to_text()),
            ("project", emit_scalar_build_project_llvm(&build).unwrap().to_text()),
        ] {
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
            module.verify().unwrap();
            let name = |name: &str| if route == "standalone" { name.to_owned() } else { function_with_suffix(&module, name) };
            let combine = module.get_function(&name("combine")).unwrap();
            let drive = module.get_function(&name("drive")).unwrap();
            let factory = module.get_function(&name("make_packet")).unwrap();
            let free = module.get_function("__wosy_core_free").unwrap();
            assert_eq!(combine.get_linkage(), inkwell::module::Linkage::Internal, "{target}/{route}: {combine}");
            assert_eq!(combine.count_params(), 7, "{target}/{route}: {ir}");
            fn calls<'ctx>(function: inkwell::values::FunctionValue<'ctx>)
                -> Vec<(inkwell::values::InstructionValue<'ctx>, CallSiteValue<'ctx>)>
            {
                function.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions())
                    .filter_map(|row| CallSiteValue::try_from(row).ok().map(|call| (row, call)))
                    .collect()
            }
            let cleanup: Vec<_> = calls(combine).into_iter().filter_map(|(row, call)|
                (call.get_called_fn_value() == Some(free)).then(|| row.get_operand(0).unwrap().value().unwrap())
            ).collect();
            assert_eq!(cleanup, [6, 5, 4].map(|slot| combine.get_nth_param(slot).unwrap()));

            let consumer = if forwarded {
                let relay_first = module.get_function(&name("relay_first")).unwrap();
                let relay_second = module.get_function(&name("relay_second")).unwrap();
                for (relay, next, permutation) in [
                    (relay_first, relay_second, [5, 6, 4]),
                    (relay_second, combine, [6, 4, 5]),
                ] {
                    assert_eq!(relay.get_linkage(), inkwell::module::Linkage::Internal);
                    assert_eq!(relay.count_params(), 7);
                    let mut forwards = 0;
                    for (row, call) in calls(relay) {
                        let callee = call.get_called_fn_value().expect("direct callee");
                        if callee == next {
                            assert_eq!(call.count_arguments(), 7);
                            for (slot, previous) in (4..7).zip(permutation) {
                                assert_eq!(row.get_operand(slot).unwrap().value().unwrap(),
                                    relay.get_nth_param(previous).unwrap());
                            }
                            forwards += 1;
                        } else {
                            assert!(callee.get_name().to_str().unwrap().starts_with("llvm.memmove."),
                                "{target}/{route}: unexpected relay effect {row}");
                        }
                    }
                    assert_eq!(forwards, 1);
                }
                relay_first
            } else {
                combine
            };

            let mut created = Vec::new();
            let mut transfers = 0;
            let mut retained_cleanup = 0;
            for (row, call) in calls(drive) {
                if call.get_called_fn_value() == Some(factory) {
                    created.push(call.try_as_basic_value().basic().unwrap());
                } else if call.get_called_fn_value() == Some(consumer) {
                    assert_eq!(created.len(), 4);
                    assert_eq!(call.count_arguments(), 7);
                    for (slot, creation) in [(4, 2), (5, 0), (6, 1)] {
                        assert_eq!(row.get_operand(slot).unwrap().value().unwrap(), created[creation]);
                    }
                    transfers += 1;
                } else if call.get_called_fn_value() == Some(free) {
                    assert_eq!(transfers, 1);
                    assert_eq!(row.get_operand(0).unwrap().value().unwrap(), created[3]);
                    retained_cleanup += 1;
                }
            }
            assert_eq!((created.len(), transfers, retained_cleanup), (4, 1, 1));
            let output_env = if forwarded { "WOSY_MULTI_OWNER_FORWARD_IR_DIR" } else { "WOSY_MULTI_OWNER_IR_DIR" };
            if let Some(directory) = std::env::var_os(output_env) {
                let mut witness = ir.replace("define i32 @main(", "define i32 @wosy_authored_main(");
                witness.push_str(&format!("\ndefine i64 @wosy_test_multi_owning_formals() {{\nentry:\n  %value = call i64 @{}()\n  ret i64 %value\n}}\n", name("drive")));
                std::fs::write(std::path::PathBuf::from(directory).join(format!("{target}-{route}.ll")), witness).unwrap();
            }
        }
    }
}

#[test]
fn multiple_returned_owners_preserve_ordered_original_bases() {
    check_multiple_returned_owners(false, false);
}

#[test]
fn multiple_returned_owners_discard_the_unbound_lane_at_its_binding() {
    check_multiple_returned_owners(true, false);
}

#[test]
fn multiple_returned_owners_relay_directly_to_the_original_caller_destinations() {
    check_multiple_returned_owners(false, true);
}

fn check_multiple_returned_owners(discard: bool, forward: bool) {
    let app = source("workbench", "src/multi_returned_owners.w");
    let authored = include_str!("fixtures/multi-returned-owners.w");
    let program = if forward {
        authored.replace("u64() drive = fn {", r#"(Packet, Packet)(u64, u64) relay = fn(left_size, right_size) {
    Packet earlier, Packet later = pair(left_size, right_size);
    earlier, later
};
u64() drive = fn {"#).replace("front, Packet back = pair(2, 5)", "front, Packet back = relay(2, 5)")
    } else if discard {
        authored.replace("Packet front, Packet back = pair(2, 5);", "Packet front = pair(2, 5);")
            .replace("front.length * 100 + back.length", "front.length * 100")
            .replace("drive() != 502", "drive() != 500")
    } else {
        authored.to_owned()
    };
    let text = program.as_str();
    for (target, target_layout) in [("native64", ScalarTargetLayout::NATIVE64), ("wasm32", ScalarTargetLayout::WASM32)] {
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout },
        ).unwrap_or_else(|error| panic!("{target}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{target}: {:?}", build.diagnostics());
        for (route, ir) in [
            ("standalone", wosy_compiler::emit_scalar_build_single_module_llvm(&build).unwrap_or_else(|e| panic!("{target}/standalone: {e}")).to_text()),
            ("project", emit_scalar_build_project_llvm(&build).unwrap_or_else(|e| panic!("{target}/project: {e}")).to_text()),
        ] {
            let context = Context::create();
            let module = context.create_module_from_ir(MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), target)).unwrap();
            module.verify().unwrap();
            let name = |name: &str| if route == "standalone" { name.to_owned() } else { function_with_suffix(&module, name) };
            let producer = module.get_function(&name("pair")).unwrap();
            let consumer = module.get_function(&name("drive")).unwrap();
            let alloc = module.get_function("__wosy_core_alloc").unwrap();
            let free = module.get_function("__wosy_core_free").unwrap();
            assert_eq!(producer.get_linkage(), inkwell::module::Linkage::Internal);
            assert_eq!(producer.count_params(), 4);
            let mut allocations = Vec::new();
            let mut lanes = Vec::new();
            for row in producer.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                if let Ok(call) = CallSiteValue::try_from(row) {
                    assert_ne!(call.get_called_fn_value(), Some(free), "{target}/{route}: producer must not free");
                    if call.get_called_fn_value() == Some(alloc) {
                        allocations.push(call.try_as_basic_value().basic().unwrap());
                    }
                } else if row.get_opcode() == InstructionOpcode::InsertValue && row.get_name().is_some_and(|name| name.to_string_lossy().starts_with("owning_return_base")) {
                    lanes.push((row.get_indices(), row.get_operand(1).unwrap().value().unwrap()));
                }
            }
            assert_eq!(allocations.len(), 2);
            assert_eq!(lanes, [(vec![0], allocations[1]), (vec![1], allocations[0])]);
            let direct = if forward {
                let relay = module.get_function(&name("relay")).unwrap();
                assert_eq!(relay.get_linkage(), inkwell::module::Linkage::Internal);
                assert_eq!(relay.get_type(), producer.get_type());
                let mut transport = None;
                let mut returned = None;
                for row in relay.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                    if let Ok(call) = CallSiteValue::try_from(row) {
                        assert_eq!(call.get_called_fn_value(), Some(producer),
                            "{target}/{route}: relay must not allocate, copy or release: {row}");
                        for slot in 2..4 {
                            assert_eq!(row.get_operand(slot).unwrap().value(), relay.get_nth_param(slot));
                        }
                        assert!(transport.replace(call.try_as_basic_value().basic().unwrap()).is_none());
                    } else if row.get_opcode() == InstructionOpcode::Return {
                        returned = row.get_operand(0).unwrap().value();
                    }
                }
                assert!(transport.is_some());
                assert_eq!(returned, transport, "{target}/{route}: relay must return unchanged backing transport");
                relay
            } else {
                producer
            };
            let mut transport = None;
            let mut received = Vec::new();
            let mut releases = Vec::new();
            let mut cleanup_order = Vec::new();
            for row in consumer.get_basic_blocks().into_iter().flat_map(|block| block.get_instructions()) {
                if let Ok(call) = CallSiteValue::try_from(row) {
                    if call.get_called_fn_value() == Some(direct) {
                        assert_eq!(call.count_arguments(), 4);
                        assert!(transport.replace(call.try_as_basic_value().basic().unwrap()).is_none());
                    } else if call.get_called_fn_value() == Some(free) {
                        cleanup_order.push("release");
                        releases.push(row.get_operand(0).unwrap().value().unwrap().into_pointer_value().as_instruction_value().unwrap());
                    }
                } else if row.get_opcode() == InstructionOpcode::ExtractValue && row.get_operand(0).unwrap().value() == transport {
                    assert_eq!(row.get_indices(), [received.len() as u32]);
                    received.push(row);
                } else if row.get_opcode() == InstructionOpcode::Load && row.to_string().contains("load i64") {
                    cleanup_order.push("read");
                }
            }
            assert_eq!(received.len(), 2);
            if discard {
                assert_eq!(cleanup_order, ["release", "read", "release"], "{target}/{route}: {ir}");
            }
            assert_eq!(releases, [received[1], received[0]], "{target}/{route}: {ir}");
            if let Some(directory) = std::env::var_os("WOSY_MULTI_RETURNED_OWNERS_IR_DIR") {
                let mut witness = ir.replace("define i32 @main(", "define i32 @wosy_authored_main(");
                witness.push_str(&format!("\ndefine i64 @wosy_test_multi_returned_owners() {{\nentry:\n  %value = call i64 @{}()\n  ret i64 %value\n}}\n", name("drive")));
                let variant = if discard { "-discard" } else if forward { "-forward" } else { "" };
                std::fs::write(std::path::PathBuf::from(directory).join(format!("{target}-{route}{variant}.ll")), witness).unwrap();
            }
        }
    }
}

#[test]
fn multiple_returned_owners_leave_unproved_bare_results_and_forwarding_closed() {
    let app = source("workbench", "src/multi_returned_owners.w");
    let valid = include_str!("fixtures/multi-returned-owners.w");
    let discard = valid.replace("Packet front, Packet back = pair(2, 5);", "pair(2, 5);")
        .replace("front.length * 100 + back.length", "0");
    let forward = valid.replace("u64() drive = fn {", r#"(Packet, Packet)(u64, u64) relay = fn(left_size, right_size) {
    Packet earlier, Packet later = pair(left_size, right_size);
    later, earlier
};
u64() drive = fn {"#).replace("front, Packet back = pair(2, 5)", "front, Packet back = relay(2, 5)");
    for (case, text) in [("discard", discard), ("forward", forward)] {
        assert_ne!(text, valid, "{case}");
        let prepared = prepare_scalar_project(
            vec![(declarations(&app, &text), Vec::new())], vec![app.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{case}: {:?}", error.diagnostics));
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{case}: {:?}", build.diagnostics());
        let error = emit_scalar_build_project_llvm(&build).expect_err("unproved ownership route must stay closed");
        assert!(error.contains("multiple owning outputs require an exact full local binding and lexical cleanup"),
            "{case}: {error}");
    }
}
