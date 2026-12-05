//! Typed stdout preparation and readback. No runner, re-entry, or verdict.
use super::{
    analyze_scalar_build, audited_closed_eager_binary, audited_closed_unary, collect_scalar_diagnostics,
    derive_block, prepare_scalar_project, root_receiver_and_initializer, single_binding_type, span_of,
    BoundedStartupWasip1Evaluator, ClosedComptimeFragment, ClosedComptimeRejection, RootInitializer,
    ScalarBlockItem, ScalarExpression,
    ScalarItem, ScalarPreparationInputs, ScalarTargetLayout, ScalarType,
    FUNCTION,
};
use super::super::{
    derive_scalar_declarations_from_cst, derive_scalar_declarations_with_embedding, derive_scalar_declarations_with_embeddings,
    typecheck::is_null_expression, EmbeddedComptimeExpression, ScalarNamespaceBinding, ScalarProject,
    ScalarStruct, ScalarStructFieldId, ScalarStructId, ScalarStructLiteralField,
};
use crate::llvm::{emit_scalar_build_wasip1_comptime_stdout, Wasip1ComptimeOutput};
use crate::{
    emit_scalar_build_project_artifact_llvm, emit_scalar_build_single_module_artifact_llvm, LlvmPartition,
    ScalarBlock, ScalarFunction, ScalarOutput, ScalarOutputSequence, UnaryOperator,
};
use std::{collections::{BTreeSet, HashMap}, fmt, io::{self, Write}, sync::Arc};
use wosy_syntax::{ByteSpan, CanonicalCstRoot, ComptimeCst, CstNode, FreshParseResult, SourceIdentity, SourceSpan, SyntaxKind};

mod literal;
mod imported;
use literal::LiteralStdout;
pub use imported::ComptimeCapturedScalar;

#[derive(Debug)]
pub struct PreparedComptimeStdout {
    site: SourceSpan,
    result_type: ScalarType,
    shape: ShapePlan,
    literal: Option<LiteralStdout>,
    captures: Vec<ComptimeCapturedScalar>,
}

#[derive(Debug)]
enum Shape {
    Bool,
    I32,
    U32,
    Utf8,
    Array { count: usize, element: usize },
    Struct(Vec<(Arc<str>, usize)>),
}

impl Shape {
    fn scalar(ty: &ScalarType) -> Option<Self> {
        match ty {
            ScalarType::Bool => Some(Self::Bool),
            ScalarType::I32 => Some(Self::I32),
            ScalarType::U32 => Some(Self::U32),
            _ => None,
        }
    }
}

/// Prepare the expected output of one authored root comptime expression
/// using the ordinary project's resolved namespace and types. The entry
/// is the first item of the supplied canonical source graph, and all rows
/// are fresh compiler parser output, not caller-supplied result schemas.
/// The caller establishes the selected target/source authority. This is a
/// non-emitting preparation; it does not authorize a runner or substitution.
pub fn prepare_comptime_stdout(
    sources: Vec<(&FreshParseResult, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<wosy_syntax::SourceIdentity>,
    id: &str,
    layout: ScalarTargetLayout,
) -> Result<PreparedComptimeStdout, ClosedComptimeRejection> {
    prepare(sources, initialization_order, id, layout, Delivery::Observe, false).map(|(output, _, _)| output)
}

/// The compiler-issued standalone evaluator and the stdout type from that
/// same ordinary preparation. The explicitly selected preview1 variant
/// includes the compiler's stdout entry; this type never launches a tool.
pub struct PreparedComptimeStdoutEvaluator {
    output: PreparedComptimeStdout,
    llvm: LlvmPartition,
    layout: ScalarTargetLayout,
}

impl PreparedComptimeStdoutEvaluator {
    pub fn output(&self) -> &PreparedComptimeStdout { &self.output }
    pub fn llvm(&self) -> &LlvmPartition { &self.llvm }
    pub fn layout(&self) -> ScalarTargetLayout { self.layout }
    pub(super) fn into_parts(self) -> (PreparedComptimeStdout, LlvmPartition) { (self.output, self.llvm) }
}

/// Emit the actual selected body using ordinary compiler return lowering.
/// The detached evaluator supports a closed audited subset; unrelated
/// initializers/functions never enter its artifact.
pub fn prepare_comptime_stdout_evaluator(
    sources: Vec<(&FreshParseResult, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<wosy_syntax::SourceIdentity>,
    id: &str,
    layout: ScalarTargetLayout,
) -> Result<PreparedComptimeStdoutEvaluator, ClosedComptimeRejection> {
    prepare_evaluator(sources, initialization_order, id, layout, Delivery::Detached)
}

/// Emit the actual selected body and its compiler-owned stdout entry for
/// an explicitly selected WASI preview1 command. Its authored byte budget
/// applies across the supplied graph. No p2 claim or launch.
pub fn prepare_comptime_wasip1_stdout_evaluator(
    sources: Vec<(&FreshParseResult, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<wosy_syntax::SourceIdentity>,
    id: &str,
    max_authored_source_bytes: usize,
    max_stdout: usize,
) -> Result<PreparedComptimeStdoutEvaluator, ClosedComptimeRejection> {
    prepare_evaluator(sources, initialization_order, id, ScalarTargetLayout::WASM32,
        Delivery::Wasip1 { max_authored_source_bytes, max_stdout })
}

/// Exact ordinary authored input held for a later comptime continuation.
/// Neither a result receipt nor permission to execute or substitute a value.
pub struct PreparedWasip1ComptimeContinuation {
    evaluator: PreparedComptimeStdoutEvaluator,
    sources: std::rc::Rc<[(FreshParseResult, Vec<ScalarNamespaceBinding>)]>,
    order: std::rc::Rc<[SourceIdentity]>,
    occurrence: OrdinaryOccurrence,
}

struct OrdinaryOccurrence {
    site: CstNode,
    initializer: CstNode,
}

impl PreparedWasip1ComptimeContinuation {
    /// Select a separate evaluator from the same exact immutable authored graph.
    pub fn prepare_peer(&self, id: &str, max_authored_source_bytes: usize, max_stdout: usize)
        -> Result<Self, ClosedComptimeRejection>
    {
        assemble_wasip1_continuation(self.sources.clone(), self.order.clone(),
            id, max_authored_source_bytes, max_stdout)
    }

    pub fn evaluator(&self) -> &PreparedComptimeStdoutEvaluator { &self.evaluator }
    pub fn authored_sources(&self) -> impl ExactSizeIterator<Item = &SourceIdentity> {
        self.sources.iter().map(|(fresh, _)| &fresh.result().source)
    }
    pub fn initialization_order(&self) -> &[SourceIdentity] { &self.order }
    pub fn initializer_span(&self) -> ByteSpan { wosy_syntax::byte_span(&self.occurrence.initializer) }
    pub fn occurrence_span(&self) -> ByteSpan { wosy_syntax::byte_span(&self.occurrence.site) }

    /// Derive the ordinary LLVM artifact using the exact authored input
    /// already held by this selection, with the validated typed result at
    /// its one original occurrence. The caller still owns terminal and
    /// source-generation authority; this neither runs tools nor publishes.
    pub fn resume_stdout(
        &self, stdout: &[u8], max_stdout: usize, exports: Option<&std::collections::BTreeMap<String, String>>,
    ) -> Result<LlvmPartition, ClosedComptimeRejection> {
        Self::resume_stdout_batch(&[(self, stdout, max_stdout)], exports)
    }

    /// Join independently selected typed terminals against one exact authored
    /// source graph. Other selected values are not supplied to any evaluator.
    pub fn resume_stdout_batch(
        terminals: &[(&Self, &[u8], usize)],
        exports: Option<&std::collections::BTreeMap<String, String>>,
    ) -> Result<LlvmPartition, ClosedComptimeRejection> {
        use ClosedComptimeRejection as Error;
        let Some((basis, _, _)) = terminals.first() else { return Err(Error::InvalidParse); };
        let (entry, _) = basis.sources.first().ok_or(Error::InvalidParse)?;
        let root = entry.result().source.clone();
        let mut bound = Vec::with_capacity(terminals.len());
        let mut seen = std::collections::BTreeSet::new();
        for (owner, stdout, max_stdout) in terminals {
            if !std::rc::Rc::ptr_eq(&owner.sources, &basis.sources) && (
                owner.order != basis.order || owner.sources.len() != basis.sources.len()
                || !owner.sources.iter().zip(basis.sources.iter()).all(|((a, an), (b, bn))| {
                    a.result().source == b.result().source && a.result().text == b.result().text && an == bn
                }))

            {
                return Err(Error::Emitter("typed terminals belong to different authored source graphs".into()));
            }
            let site = basis.sources[0].0.result().root.descendants().find(|node| {
                node.kind() == SyntaxKind::ComptimeExpr && wosy_syntax::byte_span(node) == owner.occurrence_span()
            }).ok_or(Error::SiteNotFound)?;
            if !seen.insert(site.text_range().start()) {
                return Err(Error::Emitter("duplicate typed terminal for one occurrence".into()));
            }
            let initializer = root_receiver_and_initializer(&site).ok_or(Error::InvalidParse)?.initializer;
            let value = owner.evaluator.output.parse_stdout(stdout, *max_stdout)
                .map_err(|error| Error::Emitter(error.to_string()))?;
            bound.push((site, initializer, value));
        }
        let embeddings: Vec<_> = bound.iter().map(|(site, expression, value)| {
            EmbeddedComptimeExpression { site, expression, value }
        }).collect();
        let declarations = basis.sources.iter().enumerate().map(|(index, (fresh, namespaces))| {
            let declarations = if index == 0 {
                derive_scalar_declarations_with_embeddings(fresh.result().canonical_cst(), &embeddings)
            } else {
                derive_scalar_declarations_from_cst(fresh.result().canonical_cst())
            };
            (declarations, namespaces.clone())
        }).collect();
        let prepared = prepare_scalar_project(declarations, basis.order.to_vec(), ScalarPreparationInputs {
            target_layout: ScalarTargetLayout::WASM32,
        }).map_err(|error| ClosedComptimeRejection::OrdinaryDiagnostics(error.into_ordered_diagnostics()))?;
        let checked = analyze_scalar_build(&prepared);
        if !checked.diagnostics().is_empty() {
            return Err(ClosedComptimeRejection::OrdinaryDiagnostics(checked.diagnostics().to_vec()));
        }
        let emitted = match exports {
            Some(exports) => crate::emit_scalar_build_wasm_root_exports_artifact_llvm(&checked, &root, exports),
            None if prepared.project().modules.len() == 1 => emit_scalar_build_single_module_artifact_llvm(&checked),
            None => emit_scalar_build_project_artifact_llvm(&checked),
        };
        emitted.map_err(ClosedComptimeRejection::Emitter)
    }
}

/// Keep the exact selected CST handles used by the ordinary evaluator.
/// Only the caller-selected source graph is retained; no parser is invoked.
pub fn prepare_wasip1_comptime_continuation(
    sources: Vec<(FreshParseResult, Vec<ScalarNamespaceBinding>)>,
    order: Vec<SourceIdentity>,
    id: &str,
    max_authored_source_bytes: usize,
    max_stdout: usize,
) -> Result<PreparedWasip1ComptimeContinuation, ClosedComptimeRejection> {
    assemble_wasip1_continuation(sources.into(), order.into(), id, max_authored_source_bytes, max_stdout)
}

fn assemble_wasip1_continuation(
    sources: std::rc::Rc<[(FreshParseResult, Vec<ScalarNamespaceBinding>)]>,
    order: std::rc::Rc<[SourceIdentity]>,
    id: &str,
    max_authored_source_bytes: usize,
    max_stdout: usize,
) -> Result<PreparedWasip1ComptimeContinuation, ClosedComptimeRejection> {
    let borrowed = sources.iter().map(|(source, namespaces)| (source, namespaces.clone())).collect();
    let layout = ScalarTargetLayout::WASM32;
    let (output, llvm, occurrence) = prepare(borrowed, order.to_vec(), id, layout,
        Delivery::Wasip1 { max_authored_source_bytes, max_stdout }, true)?;
    let evaluator = PreparedComptimeStdoutEvaluator {
        layout, output, llvm: llvm.expect("WASI continuation emits the evaluator"),
    };
    Ok(PreparedWasip1ComptimeContinuation {
        evaluator, sources, order, occurrence: occurrence.expect("retained ordinary occurrence requested"),
    })
}

fn prepare_evaluator(
    sources: Vec<(&FreshParseResult, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<wosy_syntax::SourceIdentity>,
    id: &str,
    layout: ScalarTargetLayout,
    delivery: Delivery,
) -> Result<PreparedComptimeStdoutEvaluator, ClosedComptimeRejection> {
    let (output, llvm, _) = prepare(sources, initialization_order, id, layout, delivery, false)?;
    let llvm = llvm.ok_or_else(|| ClosedComptimeRejection::Emitter("prepared evaluator is missing".into()))?;
    Ok(PreparedComptimeStdoutEvaluator { output, llvm, layout })
}

#[derive(Clone, Copy)]
enum Delivery {
    Observe,
    Detached,
    Wasip1 { max_authored_source_bytes: usize, max_stdout: usize },
}

fn prepare(
    sources: Vec<(&FreshParseResult, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<wosy_syntax::SourceIdentity>,
    id: &str,
    layout: ScalarTargetLayout,
    delivery: Delivery,
    retain_occurrence: bool,
) -> Result<(PreparedComptimeStdout, Option<LlvmPartition>, Option<OrdinaryOccurrence>), ClosedComptimeRejection> {
    use ClosedComptimeRejection as Error;
    let emit = !matches!(delivery, Delivery::Observe);
    if !matches!(layout, ScalarTargetLayout::NATIVE64 | ScalarTargetLayout::WASM32) {
        return Err(Error::UnsupportedLayout);
    }
    let Some((entry, _)) = sources.first() else { return Err(Error::InvalidParse); };
    let mut remaining = match delivery {
        Delivery::Wasip1 { max_authored_source_bytes, .. } => Some(max_authored_source_bytes),
        _ => None,
    };
    for (fresh, _) in &sources {
        if !fresh.result().is_valid() { return Err(Error::InvalidParse); }
        if let Some(bytes) = &mut remaining {
            *bytes = bytes.checked_sub(fresh.result().text.len()).ok_or(Error::SourceLimit)?;
        }
    }
    let parsed = (*entry).result();
    let qualify = |span| SourceSpan::new(parsed.source.clone(), span);
    let mut occurrences = parsed.root.descendants().filter_map(|node| {
        let site = ComptimeCst::from_node(&node)?;
        (site.id.text() == id).then_some((node, site))
    });
    let (node, site) = occurrences.next().ok_or(Error::SiteNotFound)?;
    if let Some((_, repeated)) = occurrences.next() { return Err(Error::RepeatedSite(qualify(repeated.span))); }
    let scope = qualify(site.span);
    let unsupported = |feature| Error::Unsupported { site: scope.clone(), feature };
    let RootInitializer { initializer, .. } = root_receiver_and_initializer(&node)
        .ok_or_else(|| unsupported("expected one explicit root binding"))?;
    for child in site.block.descendants() {
        match child.kind() {
            SyntaxKind::ComptimeExpr | SyntaxKind::Assignment =>
                return Err(unsupported("nested comptime or assignments are not admitted in this preparation")),
            SyntaxKind::LocalBinding if single_binding_type(&child).is_none() =>
                return Err(unsupported("a comptime local binding must have one typed value")),
            _ => {}
        }
    }
    let (diagnostics, _) = collect_scalar_diagnostics(
        &CanonicalCstRoot::new(parsed.source.clone(), site.block.clone()), None, |_| {},
    );
    if !diagnostics.is_empty() { return Err(Error::OrdinaryDiagnostics(diagnostics)); }
    let block = derive_block(&site.block);
    if block.final_expressions().count() != 1 || !matches!(block.items.last(), Some(ScalarBlockItem::Expression(_))) {
        return Err(unsupported("expected one final comptime value"));
    }
    let body_facts = if emit {
        Some(closed_evaluator_body(&block, retain_occurrence && matches!(delivery, Delivery::Wasip1 { .. })).ok_or_else(||
            unsupported("not a closed authored scalar/aggregate evaluator body"))?)
    } else { None };
    let block_span = block.span;
    let value = ScalarExpression::Block(block);
    let mut modules = sources.into_iter().enumerate().map(|(index, (fresh, namespaces))| {
        let source = fresh.result().canonical_cst();
        let declarations = if index == 0 {
            let siblings: Vec<_> = if retain_occurrence {
                parsed.root.descendants().filter_map(|candidate| {
                    let other = ComptimeCst::from_node(&candidate)?;
                    if candidate == node { return None; }
                    let anchor = root_receiver_and_initializer(&candidate)?;
                    Some((candidate, anchor.initializer, ScalarExpression::Block(derive_block(&other.block))))
                }).collect()
            } else { Vec::new() };
            let mut embeddings = Vec::with_capacity(siblings.len() + 1);
            embeddings.push(EmbeddedComptimeExpression { site: &node, expression: &initializer, value: &value });
            embeddings.extend(siblings.iter().map(|(site, expression, value)| EmbeddedComptimeExpression { site, expression, value }));
            derive_scalar_declarations_with_embeddings(source, &embeddings)
        } else {
            derive_scalar_declarations_from_cst(source)
        };
        (declarations, namespaces)
    }).collect::<Vec<_>>();
    let captures = match body_facts.as_ref() {
        Some(facts) if !facts.imports.is_empty() =>
            imported::prove(&modules, &initialization_order, block_span, &facts.imports).map_err(unsupported)?,
        _ => Vec::new(),
    };
    if emit {
        for (index, (declarations, _)) in modules.iter_mut().enumerate() {
            // Retain the ordinary declaration context, moving the selected
            // body out of the exact binding rather than retaining another
            // project/AST copy or compiling arbitrary ambient runtime code.
            let mut root = None;
            for item in std::mem::take(&mut declarations.items) {
                match item {
                    ScalarItem::Namespace(_) => declarations.items.push(item),
                    ScalarItem::Binding(ref binding) if index != 0 && captures.iter().any(|capture|
                        capture.source == declarations.source && capture.name == binding.name
                    ) => declarations.items.push(item),
                    ScalarItem::Binding(binding) if index == 0 && span_of(&binding.value) == block_span => {
                        if root.replace(binding).is_some() {
                            return Err(unsupported("ordinary comptime result binding is not unique"));
                        }
                    }
                    _ => {}
                }
            }
            if index == 0 {
                let binding = root.ok_or_else(|| unsupported("ordinary comptime result binding was not preserved"))?;
                let ScalarExpression::Block(body) = binding.value else {
                    return Err(unsupported("ordinary comptime evaluator body was not preserved"));
                };
                let (result, out) = (binding.declared_type, body.final_output_values[0].span);
                declarations.items.push(ScalarItem::Function(ScalarFunction {
                    name: FUNCTION.into(), name_span: super::super::token_span(&site.id), span: scope.range,
                    signature: ScalarType::Callable {
                        parameters: Vec::new(),
                        outputs: ScalarOutputSequence {
                            outputs: vec![ScalarOutput { ty: result, span: out }], span: out,
                        },
                    },
                    parameters: Vec::new(), parameter_spans: Vec::new(), generic_parameters: Vec::new(),
                    overload_arms: Vec::new(), body, reference_cfg: Default::default(),
                }));
            }
        }
    }
    drop(value);
    let prepared = prepare_scalar_project(modules, initialization_order, ScalarPreparationInputs { target_layout: layout })
        .map_err(|error| Error::OrdinaryDiagnostics(error.into_ordered_diagnostics()))?;
    let build = analyze_scalar_build(&prepared);
    if !build.diagnostics().is_empty() { return Err(Error::OrdinaryDiagnostics(build.diagnostics().to_vec())); }
    let project = prepared.project();
    let module = project.modules.first().filter(|module| module.source == parsed.source)
        .ok_or_else(|| unsupported("expected the selected ordinary module"))?;
    let (result_type, literal_body) = if emit {
        let function = module.items.iter().find_map(|item| match item {
            ScalarItem::Function(function) if function.name == FUNCTION && function.span == scope.range => Some(function),
            _ => None,
        }).ok_or_else(|| unsupported("ordinary comptime evaluator signature was not preserved"))?;
        let ScalarType::Callable { outputs, .. } = &function.signature else {
            return Err(unsupported("ordinary comptime evaluator signature was not preserved"));
        };
        let [result] = outputs.outputs.as_slice() else {
            return Err(unsupported("expected one typed comptime evaluator result"));
        };
        (&result.ty, None)
    } else {
        let mut targets = module.items.iter().filter_map(|item| match item {
            ScalarItem::Binding(binding) if span_of(&binding.value) == block_span => Some(binding),
            _ => None,
        });
        let binding = targets.next().ok_or_else(|| unsupported("ordinary comptime result binding was not preserved"))?;
        if targets.next().is_some() {
            return Err(unsupported("ordinary comptime result binding is not unique"));
        }
        let literal_body = match &binding.value {
            ScalarExpression::Block(block) => match block.items.as_slice() {
                [ScalarBlockItem::Expression(value)] => Some(value),
                _ => None,
            },
            _ => None,
        };
        (&binding.declared_type, literal_body)
    };
    let mut text_fields = matches!(delivery, Delivery::Wasip1 { .. }).then(HashMap::new);
    let shape = shape_for(project, result_type, &mut text_fields)
        .ok_or_else(|| unsupported("unsupported resolved comptime stdout type"))?;
    let literal = literal_body.and_then(|value| LiteralStdout::from_checked(&shape, shape.root, value));
    let llvm = match delivery {
        Delivery::Observe => None,
        Delivery::Detached => Some(if project.modules.len() == 1 {
            emit_scalar_build_single_module_artifact_llvm(&build)
        } else {
            emit_scalar_build_project_artifact_llvm(&build)
        }.map_err(Error::Emitter)?),
        Delivery::Wasip1 { max_stdout, .. } => {
            let text_fields = text_fields.expect("selected WASI output shape");
            let facts = body_facts.expect("selected closed WASI body");
            if !text_fields.is_empty() && (facts.allocates || facts.has_null) {
                return Err(unsupported("WASI text results require literal-backed closed values"));
            }
            let imported_scalars = captures.iter().map(|capture| {
                let (ty, bits) = capture.value.typed_bits();
                (&capture.source, capture.name.as_str(), ty, bits)
            }).collect::<Vec<_>>();
            Some(emit_scalar_build_wasip1_comptime_stdout(&build, Wasip1ComptimeOutput {
                site: &scope, ty: result_type, max_stdout, text_fields: &text_fields,
                max_text_bytes: facts.max_text_bytes,
                imported_scalars: &imported_scalars,
            }).map_err(Error::Emitter)?)
        }
    };
    let occurrence = retain_occurrence.then_some(OrdinaryOccurrence { site: node, initializer });
    Ok((PreparedComptimeStdout { site: scope, result_type: result_type.clone(), shape, literal,
        captures: captures.into_iter().map(|capture| capture.value).collect(),
    }, llvm, occurrence))
}

#[derive(Default)]
struct ClosedBodyFacts {
    allocates: bool,
    has_null: bool,
    max_text_bytes: u32,
    imports: BTreeSet<(String, String)>,
}

fn closed_evaluator_body(body: &ScalarBlock, allow_imports: bool) -> Option<ClosedBodyFacts> {
    if body.unsafe_context { return None; }
    let (ScalarBlockItem::Expression(tail), locals) = body.items.split_last()? else { return None; };
    let mut facts = ClosedBodyFacts::default();
    let mut values = vec![tail];
    let mut local_names = BTreeSet::new();
    for item in locals {
        let ScalarBlockItem::LocalBinding(binding) = item else { return None; };
        facts.allocates |= binding.is_allocation;
        local_names.extend(binding.receivers.iter().map(|receiver| receiver.name.as_str()));
        values.push(&binding.value);
    }
    while let Some(value) = values.pop() {
        match value {
            ScalarExpression::Name { .. } if is_null_expression(value) => facts.has_null = true,
            ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. } |
            ScalarExpression::Name { .. } => {},
            ScalarExpression::Member { receiver, name, .. }
                if allow_imports && !local_names.contains(receiver.as_str()) => {
                    facts.imports.insert((receiver.clone(), name.clone()));
                }
            ScalarExpression::Utf8 { value, .. } =>
                facts.max_text_bytes = facts.max_text_bytes.max(u32::try_from(value.len()).ok()?),
            ScalarExpression::Unary { operator, operand, .. }
                if audited_closed_unary(operator) ||
                   (*operator == UnaryOperator::Negate && matches!(operand.as_ref(), ScalarExpression::Integer { .. })) =>
                values.push(operand),
            ScalarExpression::Binary { operator, left, right, .. } if audited_closed_eager_binary(operator) =>
                values.extend([left.as_ref(), right.as_ref()]),
            ScalarExpression::ArrayLiteral { elements, .. } => values.extend(elements.iter()),
            ScalarExpression::StructLiteral { fields, .. } => values.extend(fields.iter().map(|field| &field.value)),
            _ => return None,
        }
    }
    Some(facts)
}

/// Nodes own only IDs of earlier nodes, so shared nominal subshapes
/// need one row and dropping even a deep plan does not recurse.
#[derive(Debug)]
struct ShapePlan {
    nodes: Vec<Shape>,
    nominal: Vec<Option<ScalarStructId>>,
    root: usize,
}

impl ShapePlan {
    fn scalar(shape: Shape) -> Self {
        Self { nodes: vec![shape], nominal: vec![None], root: 0 }
    }
}

impl ShapePlan {
    fn write_descriptor(&self, out: &mut impl Write) -> io::Result<()> {
        fn length(out: &mut impl Write, value: usize) -> io::Result<()> {
            out.write_all(&(value as u64).to_le_bytes())
        }
        out.write_all(b"Wosy compiler resolved comptime stdout shape v1\0")?;
        length(out, self.nodes.len())?;
        length(out, self.root)?;
        for (shape, nominal) in self.nodes.iter().zip(&self.nominal) {
            serde_json::to_writer(&mut *out, nominal)?;
            match shape {
                Shape::Bool => out.write_all(b"b")?,
                Shape::I32 => out.write_all(b"i")?,
                Shape::U32 => out.write_all(b"u")?,
                Shape::Utf8 => out.write_all(b"t")?,
                Shape::Array { count, element } => {
                    out.write_all(b"a")?;
                    length(out, *count)?;
                    length(out, *element)?;
                }
                Shape::Struct(fields) => {
                    out.write_all(b"s")?;
                    length(out, fields.len())?;
                    for (name, child) in fields {
                        length(out, name.len())?;
                        out.write_all(name.as_bytes())?;
                        length(out, *child)?;
                    }
                }
            }
        }
        Ok(())
    }
}

fn shape_for<'a>(
    project: &'a ScalarProject, ty: &'a ScalarType,
    text_fields: &mut Option<HashMap<ScalarStructId, [&'a ScalarStructFieldId; 2]>>,
) -> Option<ShapePlan> {
    enum Task<'a> {
        Enter(&'a ScalarType),
        Array(usize),
        Struct(&'a ScalarStruct),
    }
    enum Visit { Active, Complete(usize) }
    let mut nodes = Vec::new();
    let mut nominal = Vec::new();
    let mut results = Vec::new();
    let mut memo = HashMap::new();
    let structs: HashMap<_, _> = project.modules.iter().flat_map(|module| &module.structs)
        .map(|structure| (&structure.id, structure)).collect();
    let mut tasks = vec![Task::Enter(ty)];
    while let Some(task) = tasks.pop() {
        let (shape, complete) = match task {
            Task::Enter(ty) => {
                if let Some(shape) = Shape::scalar(ty) {
                    (shape, None)
                } else {
                    match ty {
                        ScalarType::Array { element, length, .. } => {
                            tasks.push(Task::Array(usize::try_from(*length).ok()?));
                            tasks.push(Task::Enter(element));
                            continue;
                        }
                        ScalarType::Struct(id) => {
                            match memo.get(id) {
                                Some(Visit::Active) => return None,
                                Some(&Visit::Complete(index)) => {
                                    results.push(index);
                                    continue;
                                }
                                None => {}
                            }
                            let structure = *structs.get(id)?;
                            if id.source.package == "std" && structure.name == "utf8" {
                                // The resolved standard text declaration, not a
                                // same-spelled user struct or native bytes.
                                let [data, length] = structure.fields.as_slice() else { return None; };
                                if data.name != "data" || length.name != "length"
                                    || !matches!(&data.ty, ScalarType::RawPointer(element) if **element == ScalarType::U8)
                                    || length.ty != ScalarType::U64
                                { return None; }
                                if let Some(fields) = text_fields {
                                    fields.insert(id.clone(), [&data.id, &length.id]);
                                }
                                (Shape::Utf8, Some(&structure.id))
                            } else {
                                memo.insert(&structure.id, Visit::Active);
                                tasks.push(Task::Struct(structure));
                                tasks.extend(structure.fields.iter().rev().map(|field| Task::Enter(&field.ty)));
                                continue;
                            }
                        }
                        _ => return None,
                    }
                }
            }
            Task::Array(count) => {
                let element = results.pop()?;
                (Shape::Array { count, element }, None)
            }
            Task::Struct(structure) => {
                let first = results.len().checked_sub(structure.fields.len())?;
                let fields = structure.fields.iter().zip(results.drain(first..))
                    .map(|(field, index)| (Arc::from(field.name.as_str()), index)).collect();
                (Shape::Struct(fields), Some(&structure.id))
            }
        };
        let index = nodes.len();
        if let Some(id) = complete { memo.insert(id, Visit::Complete(index)); }
        nominal.push(complete.cloned());
        nodes.push(shape);
        results.push(index);
    }
    let [root] = results.as_slice() else { return None; };
    Some(ShapePlan { nodes, nominal, root: *root })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ComptimeStdoutError {
    ByteLimit,
    NonCanonical,
    OutOfRange,
    UnsupportedResultType,
}

impl fmt::Display for ComptimeStdoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ByteLimit => "comptime stdout exceeds its byte budget",
            Self::NonCanonical => "comptime stdout must be one canonical value followed by LF",
            Self::OutOfRange => "comptime stdout integer is outside the expected type",
            Self::UnsupportedResultType => "unsupported comptime stdout result type",
        })
    }
}

impl std::error::Error for ComptimeStdoutError {}

impl PreparedComptimeStdout {
    pub fn site(&self) -> &SourceSpan { &self.site }
    pub fn result_type(&self) -> &ScalarType { &self.result_type }
    pub fn captured_scalars(&self) -> &[ComptimeCapturedScalar] { &self.captures }

    /// Write the exact compiler-observed ordinary literal when the whole
    /// selected body is that value. A computed body still needs the evaluator.
    /// Failure returns no byte count; the caller owns any partial scratch output.
    pub fn write_literal_stdout(&self, out: &mut impl Write, max_bytes: usize) -> io::Result<usize> {
        self.literal.as_ref().ok_or_else(|| io::Error::new(
            io::ErrorKind::Unsupported, "comptime stdout needs an evaluator for this computed body",
        ))?.write_line(out, max_bytes)
    }

    /// Canonical resolved result schema from this compiler-issued plan.
    /// This is flat and replayable for deeply nested or shared aggregates;
    /// nominal source identity is not substituted by equal field spelling.
    /// The caller can stream it into a digest without copying decoded values.
    pub fn write_resolved_shape(&self, out: &mut impl Write) -> io::Result<()> {
        self.shape.write_descriptor(out)
    }

    /// Materialize one parsed compiler value, not authority to apply it.
    pub fn parse_stdout(&self, stdout: &[u8], max_bytes: usize) -> Result<ScalarExpression, ComptimeStdoutError> {
        parse(&self.shape, self.site.range, stdout, max_bytes)
    }
}

impl ClosedComptimeFragment {
    /// Same grammar for the existing compiler-issued scalar fragment.
    pub fn parse_stdout(&self, stdout: &[u8], max_bytes: usize) -> Result<ScalarExpression, ComptimeStdoutError> {
        parse_scalar(self.result_type(), self.site().range, stdout, max_bytes)
    }
}

impl BoundedStartupWasip1Evaluator {
    /// Inspect bytes using the expected type and source span retained from
    /// this compiler-produced evaluator. Not an execution or result receipt.
    pub fn parse_stdout(&self, stdout: &[u8], max_bytes: usize) -> Result<ScalarExpression, ComptimeStdoutError> {
        parse_scalar(self.result_type(), self.output_span(), stdout, max_bytes)
    }
}

pub(super) fn parse_scalar(ty: &ScalarType, span: ByteSpan, stdout: &[u8], max_bytes: usize) -> Result<ScalarExpression, ComptimeStdoutError> {
    let shape = Shape::scalar(ty).ok_or(ComptimeStdoutError::UnsupportedResultType)?;
    parse(&ShapePlan::scalar(shape), span, stdout, max_bytes)
}

fn parse(shape: &ShapePlan, span: ByteSpan, stdout: &[u8], budget: usize) -> Result<ScalarExpression, ComptimeStdoutError> {
    let decoded = decode(shape, stdout, budget)?;
    Ok(decoded.into_expression(span))
}

/// A validated wire record borrows its nominal names from the exact plan
/// rather than accepting caller-supplied field identifiers. Until validation
/// completes, nothing owns nested ordinary AST values.
enum DecodedItem {
    Bool(bool),
    I32(i32),
    U32(u32),
    Utf8(Vec<u8>),
    EndCollection(usize),
}

struct DecodedRecord<'plan> {
    plan: &'plan ShapePlan,
    items: Vec<DecodedItem>,
}

impl DecodedRecord<'_> {
    fn into_expression(self, span: ByteSpan) -> ScalarExpression {
        let mut values = Vec::new();
        for item in self.items {
            let value = match item {
                DecodedItem::Bool(value) => ScalarExpression::Boolean { value, span },
                DecodedItem::I32(value) => ScalarExpression::Integer { value: value.into(), span },
                DecodedItem::U32(value) => ScalarExpression::Integer { value: value.into(), span },
                DecodedItem::Utf8(value) => ScalarExpression::Utf8 { value, span },
                DecodedItem::EndCollection(index) => match &self.plan.nodes[index] {
                    Shape::Array { count, .. } => {
                        let first = values.len() - count;
                        ScalarExpression::ArrayLiteral { elements: values.drain(first..).collect(), span }
                    }
                    Shape::Struct(expected) => {
                        let first = values.len() - expected.len();
                        let fields = expected.iter().zip(values.drain(first..)).map(|((name, _), value)| {
                            ScalarStructLiteralField { name: name.clone(), name_span: span, span, value }
                        }).collect();
                        ScalarExpression::StructLiteral { fields, span }
                    }
                    _ => unreachable!("decoded collection has authenticated aggregate type"),
                },
            };
            values.push(value);
        }
        let [value] = <[_; 1]>::try_from(values).ok().expect("validated record has exactly one root");
        value
    }
}

fn decode<'plan>(shape: &'plan ShapePlan, stdout: &[u8], budget: usize) -> Result<DecodedRecord<'plan>, ComptimeStdoutError> {
    use ComptimeStdoutError as Error;
    if stdout.len() > budget { return Err(Error::ByteLimit); }
    let line = stdout.strip_suffix(b"\n").ok_or(Error::NonCanonical)?;
    let mut parser = Parser { input: line };
    enum Task {
        Value(usize),
        Child { collection: usize, index: usize },
    }
    let mut tasks = vec![Task::Value(shape.root)];
    let mut decoded = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Value(index) => {
                let item = match &shape.nodes[index] {
                    Shape::Bool => {
                        if parser.input.starts_with(b"true") {
                            parser.eat(b"true")?;
                            DecodedItem::Bool(true)
                        } else {
                            parser.eat(b"false")?;
                            DecodedItem::Bool(false)
                        }
                    }
                    Shape::I32 => DecodedItem::I32(i32::try_from(parser.decimal(true)?).map_err(|_| Error::OutOfRange)?),
                    Shape::U32 => DecodedItem::U32(u32::try_from(parser.decimal(false)?).map_err(|_| Error::OutOfRange)?),
                    Shape::Utf8 => DecodedItem::Utf8(parser.text()?),
                    Shape::Array { .. } | Shape::Struct(_) => {
                        parser.eat(b"[")?;
                        tasks.push(Task::Child { collection: index, index: 0 });
                        continue;
                    }
                };
                decoded.push(item);
            }
            Task::Child { collection, index } => {
                let child = match &shape.nodes[collection] {
                    Shape::Array { count, element } => (index < *count).then_some(*element),
                    Shape::Struct(fields) => fields.get(index).map(|(_, child)| *child),
                    _ => unreachable!("children only for authenticated aggregates"),
                };
                if let Some(child) = child {
                    if index != 0 { parser.eat(b",")?; }
                    tasks.push(Task::Child { collection, index: index + 1 });
                    tasks.push(Task::Value(child));
                } else {
                    parser.eat(b"]")?;
                    decoded.push(DecodedItem::EndCollection(collection));
                }
            }
        }
    }
    if !parser.input.is_empty() { return Err(Error::NonCanonical); }
    Ok(DecodedRecord { plan: shape, items: decoded })
}

struct Parser<'a> {
    input: &'a [u8],
}

impl Parser<'_> {
    fn eat(&mut self, text: &[u8]) -> Result<(), ComptimeStdoutError> {
        self.input = self.input.strip_prefix(text).ok_or(ComptimeStdoutError::NonCanonical)?;
        Ok(())
    }

    fn decimal(&mut self, signed: bool) -> Result<i64, ComptimeStdoutError> {
        use ComptimeStdoutError as Error;
        let negative = signed && self.input.starts_with(b"-");
        if negative { self.eat(b"-")?; }
        let (&first, rest) = self.input.split_first().ok_or(Error::NonCanonical)?;
        self.input = rest;
        if first == b'0' && !negative { return Ok(0); }
        if !(b'1'..=b'9').contains(&first) { return Err(Error::NonCanonical); }
        let mut value = i64::from(first - b'0');
        while let Some((&byte, tail)) = self.input.split_first() {
            if !byte.is_ascii_digit() { break; }
            value = value.checked_mul(10).and_then(|v| v.checked_add(i64::from(byte - b'0')))
                .ok_or(Error::OutOfRange)?;
            self.input = tail;
        }
        Ok(if negative { -value } else { value })
    }

    fn text(&mut self) -> Result<Vec<u8>, ComptimeStdoutError> {
        use ComptimeStdoutError as Error;
        self.eat(b"\"")?;
        let mut text = Vec::new();
        let mut start = self.input;
        while let Some((&byte, rest)) = self.input.split_first() {
            self.input = rest;
            if byte == b'"' || byte == b'\\' {
                let length = start.len() - rest.len() - 1;
                let raw = &start[..length];
                // Validate each raw UTF-8 run once before appending it. Its
                // boundaries are ASCII quote/escape, never inside a character.
                std::str::from_utf8(raw).map_err(|_| Error::NonCanonical)?;
                text.extend_from_slice(raw);
                if byte == b'"' { return Ok(text); }
                let (&escaped, after) = self.input.split_first().ok_or(Error::NonCanonical)?;
                self.input = after;
                let value = match escaped {
                    b'"' | b'\\' => escaped,
                    b'n' => b'\n',
                    b'r' => b'\r',
                    b't' => b'\t',
                    b'u' => {
                        let [b'0', b'0', high, low, tail @ ..] = self.input else { return Err(Error::NonCanonical); };
                        let value = hex(*high).and_then(|high| hex(*low).map(|low| high * 16 + low))
                            .filter(|value| *value < 0x20 && !matches!(*value, b'\n' | b'\r' | b'\t'))
                            .ok_or(Error::NonCanonical)?;
                        self.input = tail;
                        value
                    }
                    _ => return Err(Error::NonCanonical),
                };
                text.push(value);
                start = self.input;
            } else if byte < 0x20 {
                return Err(Error::NonCanonical);
            }
        }
        Err(Error::NonCanonical)
    }
}

fn hex(value: u8) -> Option<u8> {
    match value {
        b'0'..=b'9' => Some(value - b'0'),
        b'a'..=b'f' => Some(value - b'a' + 10),
        _ => None,
    }
}

#[cfg(test)]
mod continuation_tests {
    use super::*;
    use crate::Diagnostic;

    const SITE: &str = "comptime solve { u32 left = 7; { .first = left; .second = left ^ 9; } }";
    const LITERAL: &str = "{ .first = 7; .second = 14; }";

    fn authored(text: String) -> FreshParseResult {
        // A controlled single-module oracle keeps the authored diagnostic
        // source identity and LLVM module path identical. No live source
        // observation claims these different input bytes share a revision.
        let source = SourceIdentity::new("fixture".into(), "app".into(), "main.w".into(), "fixture".into());
        let parsed = wosy_syntax::parse_with_snapshot(source, text, &[]);
        assert!(parsed.result().is_valid(), "{:?}", parsed.result().errors);
        parsed
    }

    fn analyze(
        declarations: Vec<(super::super::super::ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)>,
        order: Vec<SourceIdentity>,
    ) -> Result<LlvmPartition, Vec<Diagnostic>> {
        let prepared = prepare_scalar_project(declarations, order, ScalarPreparationInputs {
            target_layout: ScalarTargetLayout::WASM32,
        }).map_err(|error| error.into_ordered_diagnostics())?;
        let build = analyze_scalar_build(&prepared);
        if !build.diagnostics().is_empty() { return Err(build.diagnostics().to_vec()); }
        Ok(emit_scalar_build_single_module_artifact_llvm(&build).expect("ordinary fixture emitter"))
    }

    // A future execution authority must issue completion for this consumed
    // preparation. Until it exists only this test harness may construct one;
    // it owns the exact Rowan continuation, not a caller-comparable digest.
    struct RetainedFixtureCompletion {
        owner: PreparedWasip1ComptimeContinuation,
        value: ScalarExpression,
    }

    impl RetainedFixtureCompletion {
        fn capture_successful_fixture(
            owner: PreparedWasip1ComptimeContinuation, stdout: &[u8],
        ) -> Result<Self, ComptimeStdoutError> {
            let value = owner.evaluator().output().parse_stdout(stdout, 256)?;
            Ok(Self { owner, value })
        }

        fn resume(self) -> Result<LlvmPartition, Vec<Diagnostic>> {
            let Self { owner, value } = self;
            let declarations = owner.sources.iter().enumerate().map(|(index, (fresh, namespaces))| {
                let embedding = (index == 0).then_some(EmbeddedComptimeExpression {
                    site: &owner.occurrence.site, expression: &owner.occurrence.initializer, value: &value,
                });
                (derive_scalar_declarations_with_embedding(fresh.result().canonical_cst(), embedding), namespaces.clone())
            }).collect();
            analyze(declarations, owner.order.to_vec())
        }
    }

    #[test]
    fn shape_plan_keeps_deep_checked_declarations_as_flat_shared_rows() {
        use std::fmt::Write;
        for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let mut source = "%%start\nstruct copy Level0 { u32 value; }\n".to_owned();
            for index in 1..72 {
                writeln!(source, "struct copy Level{index} {{ Level{} first; }}", index - 1).unwrap();
            }
            source.push_str("struct copy Top { Level71 first; Level71 second; }\n%%end\n");
            let fresh = authored(source);
            let identity = fresh.result().source.clone();
            let prepared = prepare_scalar_project(
                vec![(derive_scalar_declarations_from_cst(fresh.result().canonical_cst()), Vec::new())],
                vec![identity], ScalarPreparationInputs { target_layout: layout },
            ).unwrap_or_else(|error| panic!("{:?}", error.into_ordered_diagnostics()));
            let project = prepared.project();
            let top = project.modules[0].structs.iter().find(|structure| structure.name == "Top").unwrap();
            let ty = ScalarType::Struct(top.id.clone());
            let plan = shape_for(project, &ty, &mut None).expect("finite resolved nominal shape");
            assert_eq!(plan.nodes.len(), 74); // one scalar and 73 declarations
            let Shape::Struct(fields) = &plan.nodes[plan.root] else { panic!("Top shape"); };
            let [(first, first_index), (second, second_index)] = fields.as_slice() else { panic!("Top fields"); };
            assert_eq!((first.as_ref(), second.as_ref()), ("first", "second"));
            assert_eq!(first_index, second_index);
            let mut cursor = *first_index;
            for index in (0..72).rev() {
                let Shape::Struct(fields) = &plan.nodes[cursor] else { panic!("Level{index} shape"); };
                let [(name, child)] = fields.as_slice() else { panic!("single field"); };
                assert_eq!(name.as_ref(), if index == 0 { "value" } else { "first" });
                assert!(*child < cursor);
                cursor = *child;
            }
            assert!(matches!(plan.nodes[cursor], Shape::U32));
            let branch = format!("{}7{}", "[".repeat(72), "]".repeat(72));
            let line = format!("[{branch},{branch}]\n");
            let decoded = decode(&plan, line.as_bytes(), line.len()).expect("budget covers wire bytes, not nominal field spellings");
            assert_eq!(decoded.items.len(), 147);
            assert!(matches!(decoded.items.first(), Some(DecodedItem::U32(7))));
            assert!(matches!(decoded.items.last(), Some(DecodedItem::EndCollection(root)) if *root == plan.root));
            let corrupt = line.replacen('7', "false", 1);
            assert!(matches!(decode(&plan, corrupt.as_bytes(), 4096), Err(ComptimeStdoutError::NonCanonical)));
            let late_corrupt = line.replacen("]\n", ",7]\n", 1);
            assert!(matches!(decode(&plan, late_corrupt.as_bytes(), 4096), Err(ComptimeStdoutError::NonCanonical)));
            assert!(matches!(decode(&plan, line.as_bytes(), line.len() - 1), Err(ComptimeStdoutError::ByteLimit)));

        }
    }

    #[test]
    fn repeated_fields_use_only_wire_budget_and_share_the_authenticated_name() {
        let name: Arc<str> = Arc::from("a_valid_authenticated_nominal_field_not_present_in_the_wire_record");
        let shape = ShapePlan {
            nodes: vec![Shape::U32, Shape::Struct(vec![(Arc::clone(&name), 0)]),
                Shape::Array { count: 2, element: 1 }],
            nominal: vec![None, None, None],
            root: 2,
        };
        let wire = b"[[3],[4]]\n";
        let span = ByteSpan::new(0, 1);
        let result = parse(&shape, span, wire, wire.len()).unwrap();
        let ScalarExpression::ArrayLiteral { elements, .. } = &result else { panic!("typed array") };
        for element in elements {
            let ScalarExpression::StructLiteral { fields, .. } = element else { panic!("typed field") };
            assert!(Arc::ptr_eq(&fields[0].name, &name));
        }
        let serialized = serde_json::to_string(&result).unwrap();
        assert!(serialized.contains(name.as_ref()));
        let restored = serde_json::from_str::<ScalarExpression>(&serialized).unwrap();
        assert_eq!(restored, result);
        assert!(matches!(parse(&shape, span, wire, wire.len() - 1), Err(ComptimeStdoutError::ByteLimit)));
    }

    #[test]
    fn retained_wasip1_fixture_value_reenters_ordinary_build_with_exact_ir_and_diagnostics() {
        for bad in [false, true] {
            let later = if bad { "u32() peek = fn { unresolved_read };" }
                else { "u32() peek = fn { result.second };" };
            let original = format!("%%start\nstruct copy Pair {{ u32 first; u32 second; }}\nPair result = {SITE};\n{later}\n%%end\n");
            let control = original.replacen(SITE, &format!("{LITERAL:width$}", width=SITE.len()), 1);
            let fresh = authored(original);
            let identity = fresh.result().source.clone();
            let plan = prepare_wasip1_comptime_continuation(vec![(fresh, Vec::new())],
                vec![identity.clone()], "solve", 1 << 16, 256).expect("once-parsed evaluator");
            assert_eq!(plan.initialization_order(), &[identity.clone()]);
            assert_eq!(plan.authored_sources().count(), 1);
            assert_eq!(plan.occurrence_span(), plan.evaluator().output().site().range);
            assert_eq!(plan.initializer_span(), plan.occurrence_span());

            let retained = RetainedFixtureCompletion::capture_successful_fixture(plan, b"[7,14]\n")
                .expect("approved fixture oracle").resume();
            let known = analyze(vec![(derive_scalar_declarations_from_cst(authored(control).result().canonical_cst()),
                Vec::new())], vec![identity]);
            if bad {
                let actual = retained.err().expect("ordinary later diagnostics");
                let expected = known.err().expect("ordinary literal diagnostics");
                assert!(!actual.is_empty());
                assert_eq!(actual, expected);
            } else {
                let actual = retained.expect("ordinary resumed LLVM").to_text();
                let expected = known.expect("ordinary authored LLVM").to_text();
                assert_eq!(actual, expected);
                assert!(actual.contains("store i32 14") && !actual.contains("@fd_write"));
            }
        }
    }

    #[test]
    fn retained_wasip1_fixture_completion_exists_only_for_the_selected_result_shape() {
        let prepare = |source| {
            let fresh = authored(source);
            let identity = fresh.result().source.clone();
            prepare_wasip1_comptime_continuation(vec![(fresh, Vec::new())],
                vec![identity], "solve", 1 << 16, 256).unwrap()
        };
        let pair = prepare(format!("%%start\nstruct copy Pair {{ u32 first; u32 second; }}\nPair result = {SITE};\n%%end\n"));
        assert!(matches!(RetainedFixtureCompletion::capture_successful_fixture(pair, b"14\n"),
            Err(ComptimeStdoutError::NonCanonical)));
        let scalar = prepare("%%start\nu32 result = comptime solve { u32 second = 7; second ^ 9 };\n%%end\n".into());
        let llvm = RetainedFixtureCompletion::capture_successful_fixture(scalar, b"14\n").unwrap()
            .resume().unwrap().to_text();
        assert!(llvm.contains("store i32 14") && !llvm.contains("@fd_write"));
    }

    #[cfg(target_os = "linux")]
    #[test]
    #[ignore = "qualifies native WASI tools and retained compiler continuation, not default routing"]
    fn real_deep_nominal_wasi_value_compiles_then_resumes_the_ordinary_artifact() {
        use std::{fmt::Write as _, fs, process::Command, time::{SystemTime, UNIX_EPOCH}};
        let depth = std::env::var("WOSY_TEST_NOMINAL_DEPTH").ok()
            .map(|text| text.parse::<usize>().expect("fixture nominal depth")).unwrap_or(72);
        let wire = format!("{}7{}\n", "[".repeat(depth), "]".repeat(depth));
        eprintln!("validated nominal fixture depth: {depth}, wire bytes: {}", wire.len());
        let mut source = "%%start\nstruct copy Level0 { u32 value; }\n".to_owned();
        for index in 1..depth {
            writeln!(source, "struct copy Level{index} {{ Level{} next; }}", index - 1).unwrap();
        }
        writeln!(source, "Level{} result = comptime solve {{", depth - 1).unwrap();
        source.push_str("u32 seed = 7;\nLevel0 layer0 = { .value = seed ^ 0; };\n");
        for index in 1..depth {
            writeln!(source, "Level{index} layer{index} = {{ .next = layer{}; }};", index - 1).unwrap();
        }
        writeln!(source, "layer{}\n}};\n%%end", depth - 1).unwrap();

        let fresh = authored(source);
        let order = vec![fresh.result().source.clone()];
        let owner = prepare_wasip1_comptime_continuation(
            vec![(fresh, Vec::new())], order, "solve", 1 << 20, wire.len(),
        ).expect("authored selected deep WASI evaluator");
        let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
        struct Temp(std::path::PathBuf);
        impl Drop for Temp { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
        let temp = Temp(std::env::temp_dir().join(format!("wosy-real-deep-{}-{now}", std::process::id())));
        fs::create_dir(&temp.0).unwrap();
        let ir = temp.0.join("evaluator.ll");
        let manifest = temp.0.join("manifest.json");
        let module = temp.0.join("selected.wasm");
        fs::write(&ir, owner.evaluator().llvm().to_text()).unwrap();
        fs::write(&manifest, serde_json::to_vec(&serde_json::json!({"executable": module})).unwrap()).unwrap();
        fs::write(temp.0.join("ordinary.py"), include_str!("../../../../wosy-cli/tests/fixtures/ordinary_wasip1_pair.py")).unwrap();
        let build = Command::new("python3").current_dir(&temp.0).args(["ordinary.py", "build"])
            .arg(&ir).arg(&temp.0).arg(&manifest).output().unwrap();
        assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
        let exit = Command::new("wasmtime").args(["run", "-C", "cache=n"]).arg(&module).output().unwrap();
        assert!(exit.status.success(), "{}", String::from_utf8_lossy(&exit.stderr));
        assert_eq!(exit.stdout, wire.as_bytes());
        eprintln!("actual guest passed; start held typed readback and ordinary compilation");
        let resumed = owner.resume_stdout(&exit.stdout, wire.len(), None)
            .unwrap_or_else(|error| panic!("retained ordinary continuation: {error:?}")).to_text();
        assert!(resumed.contains("store i32 7") && !resumed.contains("@fd_write"));
        let ordinary_ir = temp.0.join("ordinary.ll");
        let ordinary_object = temp.0.join("ordinary.o");
        let ordinary_module = temp.0.join("ordinary.wasm");
        fs::write(&ordinary_ir, resumed).unwrap();
        let compile = Command::new("clang").args(["--target=wasm32-wasi", "-c"])
            .arg(&ordinary_ir).arg("-o").arg(&ordinary_object).output().unwrap();
        assert!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));
        // Present a zero-argument fixture entry rather than the toolchain's
        // C main export adapter, whose wasm calling shape includes argv.
        let entry_ir = temp.0.join("fixture-entry.ll");
        let entry_object = temp.0.join("fixture-entry.o");
        fs::write(&entry_ir, r#"target triple = "wasm32-wasi"
declare i32 @main()
define i32 @observe_fixture() {
 %status = call i32 @main()
 ret i32 %status
}
"#).unwrap();
        let compile = Command::new("clang").args(["--target=wasm32-wasi", "-c"])
            .arg(&entry_ir).arg("-o").arg(&entry_object).output().unwrap();
        assert!(compile.status.success(), "{}", String::from_utf8_lossy(&compile.stderr));
        let link = Command::new("wasm-ld").args(["--no-entry", "--export=observe_fixture"])
            .arg(&ordinary_object).arg(&entry_object).arg("-o").arg(&ordinary_module).output().unwrap();
        assert!(link.status.success(), "{}", String::from_utf8_lossy(&link.stderr));
        let resumed = Command::new("wasmtime").args(["run", "-C", "cache=n", "--invoke", "observe_fixture"])
            .arg(&ordinary_module).output().unwrap();
        assert!(resumed.status.success(), "{}", String::from_utf8_lossy(&resumed.stderr));

    }

}
