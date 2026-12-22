use super::*;

pub(super) use crate::scalar::integer_mode_policy::ModeHelper;
use crate::scalar::integer_mode_policy::{AuthoredIntegerPolicies, PREFIX};

// Surface arithmetic modes dispatch to std policy compiled from WOSY source.
// Materializing an ABI entry for a used integer type adds no numeric policy.
pub(super) fn link<'ctx>(
    context: &'ctx Context,
    module: &Module<'ctx>,
    target: ScalarTargetLayout,
    metadata: PartitionMetadata<'_>,
) -> Result<(), String> {
    if !module.get_functions().any(|function| function.count_basic_blocks() == 0 && function.get_name().to_bytes().starts_with(PREFIX.as_bytes())) {
        return Ok(());
    }
    let policy = metadata.integer_modes().ok_or(
        "integer modes require integer_modes.w in the project's resolved std package",
    )?;
    policy.used.store(true, std::sync::atomic::Ordering::Relaxed);
    let templates = AuthoredIntegerPolicies::parse(policy.identity.clone(), policy.text.clone(), &policy.comment_categories)?;
    let mut modes = Vec::new();
    use IntegerArithmeticKind::*;
    use IntegerArithmeticMode::*;
    for ty in [ScalarType::I8, ScalarType::I16, ScalarType::I32, ScalarType::I64, ScalarType::I128,
               ScalarType::U8, ScalarType::U16, ScalarType::U32, ScalarType::U64, ScalarType::U128] {
        for kind in [Add, Subtract, Multiply, Divide, Remainder] {
            for mode in [Wrapping, Saturating] {
                let spec = ModeHelper::new(&ty, kind, mode)?;
                let symbol = spec.symbol();
                if let Some(function) = module.get_function(&symbol) {
                    if function.count_basic_blocks() != 0 {
                        return Err(format!("reserved arithmetic mode helper collision: {symbol}"));
                    }
                    modes.push(spec);
                }
            }
        }
    }
    let policy = templates.prepare(&modes, target)?;
    let validation = crate::analyze_scalar_build(&policy.prepared);
    let ir = emit_scalar_build_single_module_with_metadata(&validation, metadata.nested_text(), &[])?.into_text();
    let buffer = inkwell::memory_buffer::MemoryBuffer::create_from_memory_range_copy(ir.as_bytes(), "integer-modes");
    let compiled = context.create_module_from_ir(buffer).map_err(|error| error.to_string())?;
    let main = compiled.get_function("main").ok_or("missing integer-mode module entry")?;
    // The resolved source is a library; only the named overloads are used.
    unsafe { main.delete() };
    for function in compiled.get_functions() {
        if function.get_name().to_bytes().ends_with(b"_policy") && function.count_basic_blocks() != 0 {
            function.set_linkage(Linkage::Internal);
        }
    }
    module.link_in_module(compiled).map_err(|error| error.to_string())?;
    for mode in &modes {
        let binding = policy.binding(mode)?;
        let symbol = &binding.instance.template.function.name;
        let function = module.get_function(symbol)
            .filter(|function| function.count_basic_blocks() != 0)
            .ok_or_else(|| format!("{}: prepared integer-mode implementation did not link: {symbol}", binding.authored.source.path))?;
        function.set_linkage(Linkage::Internal);
    }
    Ok(())
}
