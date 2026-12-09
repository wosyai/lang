use super::*;

const PREFIX: &str = "__wosy_std_integer_mode_";

pub(super) struct ModeHelper {
    tag: &'static str,
    scalar: &'static str,
    kind: IntegerArithmeticKind,
    mode: IntegerArithmeticMode,
    signed: bool,
    width: u32,
}

impl ModeHelper {
    pub(super) fn new(
        ty: &ScalarType,
        kind: IntegerArithmeticKind,
        mode: IntegerArithmeticMode,
    ) -> Result<Self, String> {
        let (scalar, signed, width) = match ty {
            ScalarType::I8 => ("i8", true, 8),
            ScalarType::I16 => ("i16", true, 16),
            ScalarType::I32 => ("i32", true, 32),
            ScalarType::I64 => ("i64", true, 64),
            ScalarType::I128 => ("i128", true, 128),
            ScalarType::U8 => ("u8", false, 8),
            ScalarType::U16 => ("u16", false, 16),
            ScalarType::U32 => ("u32", false, 32),
            ScalarType::U64 => ("u64", false, 64),
            ScalarType::U128 => ("u128", false, 128),
            _ => return Err("std arithmetic modifiers require an integer type".into()),
        };
        let tag = match kind {
            IntegerArithmeticKind::Add => "add",
            IntegerArithmeticKind::Subtract => "sub",
            IntegerArithmeticKind::Multiply => "mul",
            IntegerArithmeticKind::Divide => "div",
            IntegerArithmeticKind::Remainder => "rem",
        };
        Ok(Self { tag, scalar, kind, mode, signed, width })
    }

    pub(super) fn symbol(&self) -> String {
        let mode = match self.mode {
            IntegerArithmeticMode::Wrapping => "wrap",
            IntegerArithmeticMode::Saturating => "sat",
        };
        format!("{PREFIX}{mode}_{}_{}", self.tag, self.scalar)
    }

    fn std_call(&self) -> (&'static str, String) {
        use IntegerArithmeticKind::*;
        use IntegerArithmeticMode::*;
        let (name, bound_count) = match (self.kind, self.mode, self.signed) {
            (Add, Wrapping, _) => ("wrap_add", 0),
            (Subtract, Wrapping, _) => ("wrap_sub", 0),
            (Multiply, Wrapping, _) => ("wrap_mul", 0),
            (Divide, _, false) => ("divide_unsigned", 0),
            (Remainder, _, false) => ("remainder_unsigned", 0),
            (Divide, Wrapping, true) => ("wrap_div_signed", 1),
            (Divide, Saturating, true) => ("sat_div_signed", 2),
            (Remainder, _, true) => ("remainder_signed", 1),
            (Add, Saturating, false) => ("sat_add_unsigned", 1),
            (Subtract, Saturating, false) => ("sat_sub_unsigned", 0),
            (Multiply, Saturating, false) => ("sat_mul_unsigned", 1),
            (Add, Saturating, true) => ("sat_add_signed", 2),
            (Subtract, Saturating, true) => ("sat_sub_signed", 2),
            (Multiply, Saturating, true) => ("sat_mul_signed", 2),
        };
        let mut args = String::from("left, right");
        if bound_count != 0 {
            if self.signed {
                let half = 1u128 << (self.width - 1);
                write!(args, ", -{}", half).expect("string formatting");
                if bound_count == 2 {
                    write!(args, ", {}", half - 1).expect("string formatting");
                }
            } else {
                let max = u128::MAX >> (128 - self.width);
                write!(args, ", {max}").expect("string formatting");
            }
        }
        (name, args)
    }
}

// Specialize the authored scalar signatures and primitive type arguments,
// not the WOSY policy. Token boundaries keep names and numeric literals intact.
fn stringify_specialization(output: &mut String, source: &str, from: &str, to: &str, ty: &str) {
    let mut token = String::new();
    let flush = |out: &mut String, token: &mut String| {
        out.push_str(match token.as_str() {
            "i8" | "u8" => ty,
            name if name == from => to,
            _ => token,
        });
        token.clear();
    };
    for character in source.chars() {
        if character.is_ascii_alphanumeric() || character == '_' {
            token.push(character);
        } else {
            flush(output, &mut token);
            output.push(character);
        }
    }
    flush(output, &mut token);
    output.push('\n');
}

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
    let mut source = "%%start
".to_owned();
    let policy = metadata.integer_modes().ok_or(
        "integer modes require integer_modes.w in the project's resolved std package",
    )?;
    policy.used.store(true, std::sync::atomic::Ordering::Relaxed);
    let templates = crate::parse_source(policy.identity.clone(), policy.text.clone(), &policy.comment_categories);
    if let Some(diagnostic) = templates.diagnostics.first() {
        return Err(format!("{}: invalid integer-mode policy: {diagnostic:?}", policy.identity.path));
    }
    let templates = crate::derive_scalar_declarations_from_cst(templates.result.canonical_cst());
    if let Some(diagnostic) = templates.diagnostics().first() {
        return Err(format!("{}: invalid integer-mode declaration: {diagnostic:?}", policy.identity.path));
    }
    let mut declarations = BTreeMap::new();
    for function in templates.functions() {
        if declarations.insert(function.name.as_str(), function.span).is_some() {
            return Err(format!("{}: duplicate integer policy {}", policy.identity.path, function.name));
        }
    }
    let mut used = Vec::new();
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
                    let scalar = spec.scalar;
                    let (name, arguments) = spec.std_call();
                    let span = declarations.get(name)
                        .ok_or_else(|| format!("{}: missing integer policy {name}", policy.identity.path))?;
                    let template = policy.text.get(span.start as usize..span.end as usize)
                        .ok_or_else(|| format!("invalid source range for integer policy {name}"))?;
                    let implementation = format!("{symbol}_policy");
                    stringify_specialization(&mut source, template, name, &implementation, scalar);
                    writeln!(source, "{scalar}({scalar}, {scalar}) {symbol} = fn(left, right) {{ {implementation}({arguments}) }};")
                        .expect("string formatting");
                    used.push(symbol);
                }
            }
        }
    }
    source.push_str("%%end\n");
    let parsed = crate::parse_source(
        policy.identity.clone(),
        source,
        &policy.comment_categories,
    );
    if let Some(diagnostic) = parsed.diagnostics.first() {
        return Err(format!("resolved integer-mode stdlib has syntax diagnostics: {diagnostic:?}"));
    }
    let helper = crate::derive_scalar_program_with_layout(&parsed.result, target);
    let ir = emit_scalar_llvm_with_metadata(&helper, metadata.nested_text())?.into_text();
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
    for symbol in used {
        let function = module.get_function(&symbol)
            .filter(|function| function.count_basic_blocks() != 0)
            .ok_or_else(|| format!("integer-mode implementation did not link: {symbol}"))?;
        function.set_linkage(Linkage::Internal);
    }
    Ok(())
}
