//! Shared specialization of the actual selected std integer policy.
//! Do not evaluate arithmetic modifiers directly from the surface token:
//! the effective standard library owns their behavior.
use super::{BinaryOperator, IntegerArithmeticKind, IntegerArithmeticMode, ScalarType};
use std::{collections::BTreeMap, fmt::Write};
use wosy_syntax::{ByteSpan, CstNode, ParseResult, SourceIdentity, SourceSpan, SyntaxKind};

pub(crate) const PREFIX: &str = "__wosy_std_integer_mode_";

/// The source operation may authorize a std policy only after its
/// contextual operand type has been selected by the compiler.
pub(crate) fn binary_policy(operation: BinaryOperator) -> Option<(IntegerArithmeticKind, IntegerArithmeticMode)> {
    use IntegerArithmeticKind as Kind;
    use IntegerArithmeticMode as Mode;
    match operation {
        BinaryOperator::IntegerMode(kind, mode) => Some((kind, mode)),
        BinaryOperator::Add => Some((Kind::Add, Mode::Checked)),
        BinaryOperator::Subtract => Some((Kind::Subtract, Mode::Checked)),
        BinaryOperator::Multiply => Some((Kind::Multiply, Mode::Checked)),
        BinaryOperator::Divide => Some((Kind::Divide, Mode::Checked)),
        BinaryOperator::Remainder => Some((Kind::Remainder, Mode::Checked)),
        BinaryOperator::ShiftLeft => Some((Kind::ShiftLeft, Mode::Checked)),
        BinaryOperator::ShiftRight => Some((Kind::ShiftRight, Mode::Checked)),
        _ => None,
    }
}

pub(crate) struct ModeHelper {
    tag: &'static str,
    scalar: &'static str,
    kind: IntegerArithmeticKind,
    mode: IntegerArithmeticMode,
    signed: bool,
    width: u32,
}

impl ModeHelper {
    pub(crate) fn prepared(
        operand: super::SemanticPrimitive, kind: IntegerArithmeticKind, mode: IntegerArithmeticMode,
    ) -> Option<Self> {
        use super::SemanticPrimitive as P;
        let ty = match operand {
            P::I8 => ScalarType::I8, P::I16 => ScalarType::I16, P::I32 => ScalarType::I32,
            P::I64 => ScalarType::I64, P::I128 => ScalarType::I128,
            P::U8 => ScalarType::U8, P::U16 => ScalarType::U16, P::U32 => ScalarType::U32,
            P::U64 => ScalarType::U64, P::U128 => ScalarType::U128,
            _ => return None,
        };
        Self::new(&ty, kind, mode).ok()
    }

    pub(crate) fn new(
        ty: &ScalarType,
        kind: IntegerArithmeticKind,
        mode: IntegerArithmeticMode,
    ) -> Result<Self, String> {
        if mode != IntegerArithmeticMode::Checked
            && matches!(kind, IntegerArithmeticKind::ShiftLeft | IntegerArithmeticKind::ShiftRight)
        {
            return Err("no integer policy for this operator and mode".into());
        }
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
            IntegerArithmeticKind::ShiftLeft => "shl",
            IntegerArithmeticKind::ShiftRight => "shr",
        };
        Ok(Self { tag, scalar, kind, mode, signed, width })
    }

    pub(crate) fn is_shift(&self) -> bool {
        matches!(self.kind, IntegerArithmeticKind::ShiftLeft | IntegerArithmeticKind::ShiftRight)
    }

    pub(crate) fn symbol(&self) -> String {
        let mode = match self.mode {
            IntegerArithmeticMode::Wrapping => "wrap",
            IntegerArithmeticMode::Saturating => "sat",
            IntegerArithmeticMode::Checked => "checked",
        };
        format!("{PREFIX}{mode}_{}_{}", self.tag, self.scalar)
    }

    /// Compiler-authored ABI adapter around the selected std template.
    /// The only policy is the caller-supplied authored WOSY function.
    fn write_specialization(&self, output: &mut String, template: &CstNode) -> OriginPieces {
        let scalar = self.scalar;
        let symbol = self.symbol();
        let (name, arguments) = self.std_call();
        let implementation = format!("{symbol}_policy");
        let pieces = stringify_specialization(output, template, name, &implementation, scalar);
        writeln!(output, "{scalar}({scalar}, {scalar}) {symbol} = fn(left, right) {{ {implementation}({arguments}) }};")
            .expect("string formatting");
        pieces
    }

    fn std_call(&self) -> (&'static str, String) {
        use IntegerArithmeticKind::*;
        use IntegerArithmeticMode::*;
        if self.is_shift() {
            let name = match (self.kind, self.signed) {
                (ShiftLeft, false) => "checked_shl_unsigned",
                (ShiftLeft, true) => "checked_shl_signed",
                (ShiftRight, false) => "checked_shr_unsigned",
                (ShiftRight, true) => "checked_shr_signed",
                _ => unreachable!("only checked shifts select a width policy"),
            };
            return (name, format!("left, right, {}", self.width));
        }
        let (name, bound_count) = match (self.kind, self.mode, self.signed) {
            (Add, Checked, false) => ("checked_add_unsigned", 0),
            (Subtract, Checked, false) => ("checked_sub_unsigned", 0),
            (Add, Checked, true) => ("checked_add_signed", 0),
            (Subtract, Checked, true) => ("checked_sub_signed", 0),
            (Multiply, Checked, false) => ("checked_mul_unsigned", 1),
            (Multiply, Checked, true) => ("checked_mul_signed", 2),
            (Divide, Checked, false) => ("checked_div_unsigned", 0),
            (Divide, Checked, true) => ("checked_div_signed", 1),
            (Remainder, Checked, false) => ("checked_rem_unsigned", 0),
            (Remainder, Checked, true) => ("checked_rem_signed", 1),
            (_, Checked, _) => unreachable!("validated checked arithmetic policy"),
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
            (ShiftLeft | ShiftRight, _, _) => unreachable!("handled by the selected shift policy"),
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

/// The effective std file chosen by the caller, not a bundled template.
/// Every expansion carries a position in the original authored CST.
pub(crate) struct AuthoredIntegerPolicies {
    source: SourceIdentity,
    generated: SourceIdentity,
    comments: Vec<String>,
    templates: BTreeMap<String, CstNode>,
}

/// Shared typed policy bodies and the authored source that selected them.
/// Generated wrapper coordinates are not original source coordinates.
pub(crate) struct PreparedIntegerPolicies {
    pub(crate) prepared: crate::PreparedScalarProject,
    origins: BTreeMap<String, PolicyOrigin>,
}

#[derive(Clone)]
pub(crate) struct PreparedIntegerMode {
    pub(crate) instance: crate::SemanticInstanceId,
    pub(crate) authored: SourceSpan,
    pub(crate) generated: SourceIdentity,
    pieces: OriginPieces,
}

#[derive(Clone)]
struct PolicyOrigin {
    body: SourceSpan,
    generated: SourceIdentity,
    pieces: OriginPieces,
}

type OriginPieces = std::sync::Arc<[OriginPiece]>;

struct OriginPiece {
    authored: ByteSpan,
    expanded: ByteSpan,
    retained: bool,
}

impl PreparedIntegerMode {
    pub(super) fn occurrence(&self, span: ByteSpan) -> Option<SourceSpan> {
        if span.start >= span.end { return None; }
        let first = self.pieces.get(self.pieces.partition_point(|p| p.expanded.end <= span.start))?;
        let last = self.pieces.get(self.pieces.partition_point(|p| p.expanded.end < span.end))?;
        if span.start < first.expanded.start || span.end > last.expanded.end { return None; }
        let start = if first.retained {
            first.authored.start + (span.start - first.expanded.start)
        } else { first.authored.start };
        let end = if last.retained {
            last.authored.start + (span.end - last.expanded.start)
        } else { last.authored.end };
        Some(SourceSpan::new(self.authored.source.clone(), ByteSpan::new(start, end)))
    }
}

impl PreparedIntegerPolicies {
    /// Resolve a concrete prepared call target together with its actual std
    /// source receipt. A backend symbol by itself is not a selection.
    pub(crate) fn binding(&self, mode: &ModeHelper) -> Result<PreparedIntegerMode, String> {
        let symbol = mode.symbol();
        let authored = self.origins.get(&symbol).ok_or_else(||
            format!("integer policy was not prepared: {symbol}"))?.clone();
        select_prepared_binding(&self.prepared, symbol, authored)
    }
}

fn select_prepared_binding(
    prepared: &crate::PreparedScalarProject, symbol: String, authored: PolicyOrigin,
) -> Result<PreparedIntegerMode, String> {
    let id = crate::SemanticBodyId { module: (&authored.generated).into(), name: symbol };
    let crate::SemanticLookup::Found(body) = prepared.semantic_ordinary_body(&id).result else {
        return Err(format!("the prepared integer policy has no exact callable body: {}", id.name));
    };
    let instance = body.template_id().and_then(|template| template.instance(vec![])).ok_or_else(||
        format!("integer policy did not prepare one concrete callable: {}", id.name))?;
    Ok(PreparedIntegerMode { instance, authored: authored.body, generated: authored.generated, pieces: authored.pieces })
}

#[derive(Clone, Copy, Debug)]
pub struct IntegerModeRequest {
    pub operand: super::SemanticPrimitive,
    pub kind: IntegerArithmeticKind,
    pub mode: IntegerArithmeticMode,
}

#[derive(Debug)]
pub enum ProjectWithIntegerPoliciesError {
    Program(crate::ScalarProjectPreparationRejection),
    SelectedPolicy { source: SourceIdentity, detail: String },
}

/// Prepare a caller and its *effective*, explicitly requested concrete std
/// mode bodies in one typed graph. Nothing is modeled from operator syntax.
pub fn prepare_scalar_project_with_integer_policies(
    mut declarations: Vec<(crate::ScalarSourceDeclarations, Vec<crate::ScalarNamespaceBinding>)>,
    mut initialization_order: Vec<SourceIdentity>,
    inputs: crate::ScalarPreparationInputs,
    authored: &crate::StdlibPolicySource,
    requests: &[IntegerModeRequest],
) -> Result<crate::PreparedScalarProject, ProjectWithIntegerPoliciesError> {
    use ProjectWithIntegerPoliciesError as Error;
    if requests.is_empty() {
        let mut prepared = crate::prepare_scalar_project(declarations, initialization_order, inputs).map_err(Error::Program)?;
        prepared.install_integer_mode_bindings(BTreeMap::new());
        return Ok(prepared);
    }
    let reject = |detail| Error::SelectedPolicy { source: authored.identity.clone(), detail };
    let generated_source = generated_policy_source(&authored.identity);
    let source = super::SemanticModuleId::from(&generated_source);
    if declarations.iter().any(|(declaration, _)| super::SemanticModuleId::from(&declaration.source) == source) {
        return Err(reject("the compiler-generated policy identity already exists in this preparation".into()));
    }
    let modes = requests.iter().map(|request| ModeHelper::prepared(request.operand, request.kind, request.mode))
        .collect::<Option<Vec<_>>>().ok_or_else(|| reject("a selected mode has no concrete integer operand type".into()))?;
    let policy = AuthoredIntegerPolicies::parse(authored.identity.clone(), authored.text.clone(), &authored.comment_categories)
        .map_err(reject)?;
    let (policy_decl, origins) = policy.lower_modes(&modes).map_err(reject)?;
    declarations.push((policy_decl, Vec::new()));
    initialization_order.insert(0, generated_source);
    let mut prepared = crate::prepare_scalar_project(declarations, initialization_order, inputs).map_err(Error::Program)?;
    let bindings = origins.into_iter().map(|(symbol, authored)| {
        let binding = select_prepared_binding(&prepared, symbol.clone(), authored).map_err(reject)?;
        Ok((symbol, binding))
    }).collect::<Result<BTreeMap<_, _>, _>>()?;
    prepared.install_integer_mode_bindings(bindings);
    Ok(prepared)
}

impl AuthoredIntegerPolicies {
    pub(crate) fn parse(source: SourceIdentity, text: String, comments: &[String]) -> Result<Self, String> {
        let parsed = crate::parse_source(source.clone(), text, comments);
        if let Some(diagnostic) = parsed.diagnostics.first() {
            return Err(format!("{}: invalid integer-mode policy: {diagnostic:?}", source.path));
        }
        let declarations = crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        if let Some(diagnostic) = declarations.diagnostics().first() {
            return Err(format!("{}: invalid integer-mode declaration: {diagnostic:?}", source.path));
        }
        Ok(Self {
            generated: generated_policy_source(&source), source,
            comments: comments.to_vec(), templates: authored_templates(&parsed.result)?,
        })
    }

    pub(super) fn only_for_check(mut self, mode: &ModeHelper) -> Self {
        self.generated.path.push_str("/check/");
        self.generated.path.push_str(&mode.symbol());
        self
    }

    /// Materialize only concrete requests, using ordinary Prepare for the
    /// authored body, ABI wrapper, control flow, and every invocation.
    pub(crate) fn prepare(
        &self, modes: &[ModeHelper], target_layout: crate::ScalarTargetLayout,
    ) -> Result<PreparedIntegerPolicies, String> {
        let (declarations, origins) = self.lower_modes(modes)?;
        let prepared = crate::prepare_scalar_project(
            vec![(declarations, vec![])],
            vec![self.generated.clone()], crate::ScalarPreparationInputs { target_layout },
        ).map_err(|error| {
            let mut result = format!("{}: selected integer policies did not prepare", self.source.path);
            for diagnostic in error.into_ordered_diagnostics() {
                write!(result, "; {}", diagnostic.message).expect("diagnostic formatting");
            }
            result
        })?;
        Ok(PreparedIntegerPolicies { prepared, origins })
    }

    pub(super) fn prepare_for_check(
        self, mode: &ModeHelper, target: crate::ScalarTargetLayout,
    ) -> Result<(crate::PreparedScalarProject, PreparedIntegerMode), String> {
        let policy = self.only_for_check(mode).prepare(std::slice::from_ref(mode), target)?;
        let binding = policy.binding(mode)?;
        let mut prepared = policy.prepared;
        prepared.install_integer_mode_bindings(BTreeMap::from([(mode.symbol(), binding.clone())]));
        Ok((prepared, binding))
    }

    fn lower_modes(&self, modes: &[ModeHelper])
        -> Result<(crate::ScalarSourceDeclarations, BTreeMap<String, PolicyOrigin>), String>
    {
        let mut output = "%%start\n".to_owned();
        let mut origins = BTreeMap::new();
        for mode in modes {
            let symbol = mode.symbol();
            if !origins.contains_key(&symbol) {
                origins.insert(symbol, self.specialize_into(mode, &mut output)?);
            }
        }
        output.push_str("%%end\n");
        let parsed = crate::parse_source(self.generated.clone(), output, &self.comments);
        if let Some(diagnostic) = parsed.diagnostics.first() {
            return Err(format!("{}: could not materialize selected integer policies ({})",
                self.source.path, diagnostic.message));
        }
        Ok((crate::derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), origins))
    }

    fn specialize_into(&self, mode: &ModeHelper, out: &mut String) -> Result<PolicyOrigin, String> {
        let (name, _) = mode.std_call();
        let body = self.templates.get(name).ok_or_else(||
            format!("{}: missing integer policy {name}", self.source.path))?;
        let pieces = mode.write_specialization(out, body);
        let range = body.text_range();
        Ok(PolicyOrigin { body: SourceSpan::new(self.source.clone(), ByteSpan::new(range.start().into(), range.end().into())), generated: self.generated.clone(), pieces })
    }
}

/// File-backed inputs can never contain NUL in a path. This keeps the
/// compiler-only companion distinct from a loaded module of the same file.
pub(super) fn generated_policy_source(source: &SourceIdentity) -> SourceIdentity {
    let mut generated = source.clone();
    generated.path.insert_str(0, "\0wosy/integer-modes/");
    generated
}

/// Index the original CST, not byte offsets in another tree. In particular,
/// typed comments before a declaration cannot displace the selected body.
fn authored_templates(parse: &ParseResult) -> Result<BTreeMap<String, CstNode>, String> {
    let mut declarations = BTreeMap::new();
    for node in parse.root.descendants().filter(|node| node.kind() == SyntaxKind::FunctionDecl) {
        if !node.ancestors().skip(1).all(|owner|
            matches!(owner.kind(), SyntaxKind::Root | SyntaxKind::Item | SyntaxKind::TopLevelItem))
        { continue; }
        let name = node.children_with_tokens().filter_map(|element| element.into_token())
            .find(|token| token.kind() == SyntaxKind::Identifier)
            .ok_or_else(|| format!("{}: missing integer policy name", parse.source.path))?;
        if declarations.insert(name.text().to_string(), node).is_some() {
            return Err(format!("{}: duplicate integer policy {}", parse.source.path, name.text()));
        }
    }
    Ok(declarations)
}

// Specialize type tokens, not string/comment contents in the patched body.
fn stringify_specialization(output: &mut String, source: &CstNode, from: &str, to: &str, ty: &str) -> OriginPieces {
    let mut pieces: Vec<OriginPiece> = Vec::new();
    for token in source.descendants_with_tokens().filter_map(|element| element.into_token()) {
        let text = token.text();
        let specialized = match token.kind() {
            SyntaxKind::TypeName if matches!(text, "i8" | "u8") => ty,
            SyntaxKind::Identifier if text == from => to,
            _ => text,
        };
        if specialized.is_empty() { continue; }
        let start = output.len();
        output.push_str(specialized);
        let original = token.text_range();
        let piece = OriginPiece {
            authored: ByteSpan::new(original.start().into(), original.end().into()),
            expanded: ByteSpan::new(start.try_into().expect("CST length"), output.len().try_into().expect("CST length")),
            retained: text == specialized,
        };
        if let Some(last) = pieces.last_mut() {
            if last.retained && piece.retained && last.authored.end == piece.authored.start
                && last.expanded.end == piece.expanded.start
            {
                last.authored.end = piece.authored.end;
                last.expanded.end = piece.expanded.end;
                continue;
            }
        }
        pieces.push(piece);
    }
    output.push('\n');
    pieces.into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn specialization_keeps_the_exact_authored_policy_body_literals() {
        let identity = SourceIdentity::new("project".into(), "std".into(), "integer_modes.w".into(), "patched".into());
        let original = r#"%%start
u8(u8, u8) wrap_add = fn(left, right) {
    std.utf8 label = "u8 wrap_add";
    19
};
%%end"#;
        let policies = AuthoredIntegerPolicies::parse(identity.clone(), original.into(), &[]).unwrap();
        let mut output = "%%start\n".to_owned();
        let mode = ModeHelper::new(&ScalarType::U16, IntegerArithmeticKind::Add, IntegerArithmeticMode::Wrapping).unwrap();
        let source = policies.specialize_into(&mode, &mut output).unwrap();
        assert_eq!(source.body.source, identity);
        assert!(original[source.body.range.start as usize .. source.body.range.end as usize].contains("19"));
        output.push_str("%%end\n");
        assert!(output.contains("u16(u16, u16) __wosy_std_integer_mode_wrap_add_u16_policy"));
        assert!(output.contains(r#""u8 wrap_add""#));
        assert!(output.contains("19"));
    }

    #[test]
    fn a_selected_policy_is_an_ordinary_prepared_callable_not_a_hardcoded_builtin() {
        use crate::{SemanticLookup, ScalarTargetLayout};
        use crate::symbolic::{ConditionFact, PreparedExecution, PureOp, Relation, Term, Value};
        let identity = SourceIdentity::new("project".into(), "std".into(), "integer_modes.w".into(), "patched".into());
        let source = "%%start\nu8(u8, u8) wrap_add = fn(left, right) { left; right; 19 };\n%%end";
        let mode = ModeHelper::new(&ScalarType::U16, IntegerArithmeticKind::Add, IntegerArithmeticMode::Wrapping).unwrap();
        let policy = AuthoredIntegerPolicies::parse(identity.clone(), source.into(), &[]).unwrap()
            .prepare(std::slice::from_ref(&mode), ScalarTargetLayout::NATIVE64).unwrap();
        let binding = policy.binding(&mode).unwrap();
        assert_eq!(binding.authored.source, identity);
        let mut evaluator = PreparedExecution::new(&policy.prepared);
        let SemanticLookup::Found(execution) = evaluator.partition_symbolic_callable(&binding.instance.template)
        else { panic!("ordinary execution"); };
        assert!(execution.pending.is_empty());
        let [row] = execution.returns.as_slice() else { panic!("one exact returning lane"); };
        let [result] = row.outputs.as_slice() else { panic!("one selected output"); };
        let expected = Value::Integer(Term::constant(19));
        let result = PureOp::CompareIntegers(Relation::Eq).transfer(&row.path, &[result.clone(), expected]).unwrap();
        assert!(matches!(result.values.as_slice(), [(path, Value::Bool(condition))]
            if path.fact(condition) == ConditionFact::AlwaysTrue));
    }

}

/// Derived helper bodies only, bound to the selected immutable std source
/// and one target layout. This does not store any Check state or verdict.
pub(super) struct CheckIntegerPolicies {
    source: SourceIdentity,
    text: String,
    comments: Vec<String>,
    target: crate::ScalarTargetLayout,
    capsules: std::sync::Mutex<CheckCapsules>,
}

#[derive(Default)]
struct CheckCapsules {
    by_request: BTreeMap<String, Option<crate::SemanticInstanceId>>,
    by_module: BTreeMap<super::SemanticModuleId, std::sync::Arc<crate::PreparedScalarProject>>,
}

impl CheckIntegerPolicies {
    pub(super) fn new(source: &crate::StdlibPolicySource, target: crate::ScalarTargetLayout) -> Self {
        Self {
            source: source.identity.clone(), text: source.text.clone(), comments: source.comment_categories.clone(),
            target, capsules: std::sync::Mutex::new(CheckCapsules::default()),
        }
    }

    pub(super) fn source(&self) -> &SourceIdentity { &self.source }

    pub(super) fn resolve(&self, mode: &ModeHelper) -> Option<crate::SemanticInstanceId> {
        let symbol = mode.symbol();
        let mut capsules = self.capsules.lock().ok()?;
        if let Some(existing) = capsules.by_request.get(&symbol) { return existing.clone(); }
        let result = AuthoredIntegerPolicies::parse(self.source.clone(), self.text.clone(), &self.comments)
            .and_then(|policy| policy.prepare_for_check(mode, self.target));
        let identity = match result {
            Ok((prepared, binding)) => {
                capsules.by_module.insert(binding.instance.template.function.module.clone(),
                    std::sync::Arc::new(prepared));
                Some(binding.instance)
            }
            Err(_) => None,
        };
        capsules.by_request.insert(symbol, identity.clone());
        identity
    }

    pub(super) fn lookup(&self, module: &super::SemanticModuleId) -> Option<std::sync::Arc<crate::PreparedScalarProject>> {
        self.capsules.lock().ok()?.by_module.get(module).cloned()
    }
}
