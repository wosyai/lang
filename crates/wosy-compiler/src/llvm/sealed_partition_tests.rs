use super::{tests::prepare_initializer_test, PartitionMetadata};
use crate::{analyze_scalar_build, emit_scalar_build_cli_artifact_llvm, ResolvedStdlibPolicies, ScalarTargetLayout};
use inkwell::{attributes::AttributeLoc, context::Context, memory_buffer::MemoryBuffer, module::Module};
use std::cell::RefCell;

// Observe only the outer artifact in the current test, not linked policy modules
// or emissions on another libtest thread. No second invocation of codegen.
thread_local! {
    static SELECTED: RefCell<Option<Vec<Sealed>>> = const { RefCell::new(None) };
}

struct Sealed {
    name: String,
    source_name: Vec<u8>,
    layout: Vec<u8>,
    triple: Vec<u8>,
    functions: Vec<(Vec<u8>, u32)>,
    globals: Vec<Vec<u8>>,
    bitcode: Vec<u8>,
}

fn functions(module: &Module<'_>) -> Vec<(Vec<u8>, u32)> {
    module.get_functions().map(|f| (f.get_name().to_bytes().to_vec(), f.count_basic_blocks())).collect()
}

fn globals(module: &Module<'_>) -> Vec<Vec<u8>> {
    module.get_globals().map(|g| g.get_name().to_bytes().to_vec()).collect()
}

pub(super) fn observe_if_selected(module: &Module<'_>, metadata: PartitionMetadata<'_>) {
    if !matches!(metadata, PartitionMetadata::CliExternsOnly(_)) { return; }
    SELECTED.with_borrow_mut(|selected| {
        if let Some(modules) = selected {
            modules.push(Sealed {
                name: module.get_name().to_str().unwrap().to_owned(),
                source_name: module.get_source_file_name().to_bytes().to_vec(),
                layout: module.get_data_layout().as_str().to_bytes().to_vec(),
                triple: module.get_triple().as_str().to_bytes().to_vec(),
                functions: functions(module), globals: globals(module),
                bitcode: module.write_bitcode_to_memory().as_slice().to_vec(),
            });
        }
    });
}

#[test]
fn sealed_module_bitcode_roundtrip_distinguishes_native_ir_from_writer_only_imports() {
    for (source, with_import) in [
        ("%%start\ni32 answer = 42;\n%%end", false),
        (r#"%%start
env = extern wasm "café\" tools\\path\n\t" { unit() read; };
u8[2] row = [1, 2];
u8[2][2] grid = [row, row];
env.read();
%%end"#, true),
    ] {
        let prepared = prepare_initializer_test(source, ScalarTargetLayout::WASM32);
        let build = analyze_scalar_build(&prepared);
        assert!(build.diagnostics().is_empty(), "{:?}", build.diagnostics());
        SELECTED.replace(Some(Vec::new()));
        let partition = emit_scalar_build_cli_artifact_llvm(&build, true, None,
            ResolvedStdlibPolicies { checked_access: None, integer_modes: None }).unwrap();
        let [sealed]: [Sealed; 1] = SELECTED.take().unwrap().try_into().ok().expect("one selected real artifact");
        let fresh = Context::create();
        // LLVM uses the buffer identifier as the restored ModuleID; provide
        // the observed name separately instead of manufacturing it from text.
        let bytes = MemoryBuffer::create_from_memory_range_copy(&sealed.bitcode, &sealed.name);
        let restored = Module::parse_bitcode_from_buffer(&bytes, &fresh).unwrap();
        restored.verify().unwrap();
        assert_eq!(restored.get_name().to_bytes(), sealed.name.as_bytes());
        assert_eq!(restored.get_source_file_name().to_bytes(), sealed.source_name);
        assert_eq!(restored.get_data_layout().as_str().to_bytes(), sealed.layout);
        assert_eq!(restored.get_triple().as_str().to_bytes(), sealed.triple);
        assert!(sealed.functions.iter().any(|(_, blocks)| *blocks > 0));
        assert_eq!(functions(&restored), sealed.functions);
        assert_eq!(globals(&restored), sealed.globals);

        let from_bitcode = restored.print_to_string().to_string();
        let mut expected = Vec::new();
        partition.write_text(&mut expected).unwrap();
        if !with_import {
            assert!(partition.declarations.is_empty());
            assert_eq!(from_bitcode.as_bytes(), expected);
            continue;
        }
        let [decl] = partition.declarations.as_slice() else { panic!("one authored import"); };
        let [attr] = decl.attributes.as_slice() else { panic!("one import group"); };
        assert_eq!(attr.wasm_import_module, "café\" tools\\path\n\t");
        assert_eq!(attr.wasm_import_name, "read");
        let import = restored.get_function(&decl.name).unwrap();
        for key in ["wasm-import-module", "wasm-import-name"] {
            assert!(import.get_string_attribute(AttributeLoc::Function, key).is_none());
        }
        assert!(restored.get_functions().any(|f| f.get_string_attribute(AttributeLoc::Function, "target-features")
            .is_some_and(|a| a.get_string_value().to_bytes() == b"+bulk-memory")));
        assert!(String::from_utf8(expected.clone()).unwrap()
            .contains(r#""wasm-import-module"="caf\C3\A9\22 tools\5Cpath\0A\09""#));
        assert_ne!(from_bitcode.as_bytes(), expected, "the current native module omits the writer's import attributes");
    }
}
