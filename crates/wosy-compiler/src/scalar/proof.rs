// Proofs are analysis-only; a declaration is never an executable item or an initializer.
mod typing;
mod region;
mod specializations;
mod instantiation;
pub(super) use instantiation::{logical_candidates, logical_template_candidates};
pub(super) use instantiation::ProofInstantiations;
pub use instantiation::{PreparedProofInstance, PreparedProofInstantiationError};
pub(super) use region::{PreparedProofCaptures, PreparedProofRegion, PreparedProofRegions, ProofRegionSeed, ProofRegionSeeds};
pub use region::PreparedProofInput;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PreparedProofSelector {
    pub module: SourceIdentity,
    pub external: Option<String>,
    pub member: String,
    /// Selected/monomorphic family instances that cannot bind this header by
    /// position. Different arities never fall back to another arm's plan.
    pub incompatible_instances: Vec<super::SemanticInstanceId>,
}
mod attachments;
pub use attachments::{ProofQuantifierAttachment, ProofSyntaxAtom, SemanticProofAttachment};
mod verify;
mod domain;
pub(super) use domain::partition_proof_domain;
mod rewrite;
mod diagnostic;
pub use diagnostic::{RefutedProofObligation, proof_obligation_diagnostic};
pub use rewrite::{ProofRewriteFailure, rewrite_prepared_goal, RewriteOperand, select_prepared_rewrite};
pub use domain::{ProofDomainEngine, ProofDomainFailure, ProofReadPhase, restrict_proof_domain};
pub use verify::{ObservedReturn, PreparedProofEngine, PreparedProofFailure, ReturnClosure, verify_prepared_returning};
pub use typing::{PreparedProofArm, PreparedProofPlan, PreparedProofRule, PreparedProofStep, PreparedProofTermEvaluation, PreparedProofTermType, PreparedProofUse, ProofInvocationShape, ProofLogicalBinding, ProofTypedForm, ProofTypedNode};
use std::collections::HashSet;
use rowan::{GreenNode, NodeOrToken};
use super::{ScalarItem, ScalarModule, ScalarProject, ScalarType, Diagnostic, DiagnosticLabel,
    DiagnosticLabelKind, DiagnosticSeverity, SourceSpan};
use wosy_syntax::{byte_span, ByteSpan, CstNode, SourceIdentity, SyntaxKind};

#[derive(Clone, Debug)]
pub struct ProofFormattedNode {
    green: GreenNode,
    span: ByteSpan,
}

impl ProofFormattedNode {
    fn new(node: &CstNode) -> Self {
        Self { green: node.green().into_owned(), span: byte_span(node) }
    }

    pub fn span(&self) -> ByteSpan {
        self.span
    }

    /// The subtree comes from the canonical parse and is never parsed again.
    /// Spans in this detached cursor are relative to the original span start.
    pub fn syntax(&self) -> CstNode {
        CstNode::new_root(self.green.clone())
    }
}

#[derive(Clone, Debug)]
pub struct ProofForBinding {
    pub namespace: Option<String>,
    pub member: String,
    pub span: ByteSpan,
}

#[derive(Clone, Debug)]
pub struct ProofQuantifier {
    pub name: String,
    pub syntax_type: ProofFormattedNode,
    pub where_condition: Option<ProofFormattedNode>,
    pub span: ByteSpan,
}

#[derive(Clone, Debug)]
pub struct ProofDeclaration {
    pub source: SourceIdentity,
    pub name: String,
    pub target: ProofForBinding,
    pub inputs: Vec<String>,
    pub outputs: Vec<String>,
    pub where_condition: Option<ProofFormattedNode>,
    pub quantified: Vec<ProofQuantifier>,
    pub conclusion: ProofFormattedNode,
    pub decreases: Vec<ProofFormattedNode>,
    pub body: ProofFormattedNode,
    pub steps: Vec<ProofSyntaxStep>,
    pub span: ByteSpan,
}

fn child(node: &CstNode, kind: SyntaxKind) -> CstNode {
    node.children().find(|child| child.kind() == kind).expect("canonical proof syntax")
}

fn names(node: &CstNode) -> impl Iterator<Item = String> + '_ {
    node.children_with_tokens().filter_map(NodeOrToken::into_token)
        .filter(|token| token.kind() == SyntaxKind::Identifier)
        .map(|token| token.text().to_owned())
}

fn expression(node: &CstNode) -> ProofFormattedNode {
    ProofFormattedNode::new(&child(node, SyntaxKind::Expression))
}

#[derive(Clone, Debug)]
pub struct ProofSyntaxStep {
    pub span: ByteSpan,
    pub operation: ProofSyntaxOperation,
}

#[derive(Clone, Debug)]
pub enum ProofSyntaxOperation {
    Show(ProofFormattedNode),
    Use(ProofFormattedNode),
    Rewrite {
        equality: ProofFormattedNode,
        context: ProofFormattedNode,
        hole: ByteSpan,
    },
    Witness(ProofFormattedNode),
    If {
        condition: ProofFormattedNode,
        then_steps: Vec<ProofSyntaxStep>,
        else_steps: Vec<ProofSyntaxStep>,
    },
    Match {
        scrutinee: ProofFormattedNode,
        arms: Vec<ProofSyntaxArm>,
    },
}

#[derive(Clone, Debug)]
pub struct ProofSyntaxArm {
    pub variant: String,
    pub parameters: Vec<String>,
    pub steps: Vec<ProofSyntaxStep>,
    pub span: ByteSpan,
}

fn span_of_token(token: &wosy_syntax::CstToken) -> ByteSpan {
    ByteSpan::new(token.text_range().start().into(), token.text_range().end().into())
}

fn is_proof_call_expression(node: &CstNode) -> bool {
    match node.kind() {
        SyntaxKind::Call => true,
        SyntaxKind::Expression | SyntaxKind::Primary | SyntaxKind::Parenthesized => {
            let mut children = node.children();
            children.next().is_some_and(|first| is_proof_call_expression(&first))
                && children.next().is_none()
        }
        _ => false,
    }
}

fn lower_steps(source: &SourceIdentity, node: &CstNode) -> Result<Vec<ProofSyntaxStep>, Diagnostic> {
    let mut steps = Vec::new();
    for statement in node.children() {
        let span = byte_span(&statement);
        let operation = match statement.kind() {
            SyntaxKind::Call => {
                let callee = child(&statement, SyntaxKind::QualifiedCall);
                let names = names(&callee).collect::<Vec<_>>();
                let mut arguments = statement.children()
                    .filter(|child| child.kind() == SyntaxKind::Expression);
                let first = arguments.next();
                let second = arguments.next();
                let only_two = arguments.next().is_none();
                let first_node = first.as_ref();
                let second_node = second.as_ref();
                let called_core = names.first().is_some_and(|name| name == "core");
                let generic = statement.children().any(|node| node.kind() == SyntaxKind::GenericTypeArguments);
                let op = names.get(1).filter(|_| called_core && !generic).map(String::as_str);
                match (op, first_node, second_node, only_two) {
                    (Some("show"), Some(prop), None, true) => ProofSyntaxOperation::Show(ProofFormattedNode::new(prop)),
                    (Some("witness"), Some(value), None, true) => ProofSyntaxOperation::Witness(ProofFormattedNode::new(value)),
                    (Some("use"), Some(call), None, true) if is_proof_call_expression(call) => {
                        ProofSyntaxOperation::Use(ProofFormattedNode::new(call))
                    }
                    (Some("rewrite"), Some(eq), Some(context), true) => {
                        let mut holes = context.descendants_with_tokens().filter_map(NodeOrToken::into_token)
                            .filter(|token| token.kind() == SyntaxKind::Identifier && token.text() == "_")
                            .filter(|token| token.parent().is_some_and(|node| node.kind() == SyntaxKind::Primary));
                        let hole = holes.next().filter(|_| holes.next().is_none()).ok_or_else(|| {
                            diagnostic(source, byte_span(context), "proof rewrite context must contain exactly one hole".into())
                        })?;
                        ProofSyntaxOperation::Rewrite {
                            equality: ProofFormattedNode::new(eq),
                            context: ProofFormattedNode::new(context),
                            hole: span_of_token(&hole),
                        }
                    }
                    _ => return Err(diagnostic(source, span, "invalid proof step or argument list".into())),
                }
            }
            SyntaxKind::ProofIf => {
                let mut arms = statement.children().filter(|child| child.kind() == SyntaxKind::ProofBody);
                let then_steps = lower_steps(source, &arms.next().expect("proof if arm"))?;
                let else_steps = arms.next().map(|arm| lower_steps(source, &arm)).transpose()?.unwrap_or_default();
                ProofSyntaxOperation::If { condition: expression(&statement), then_steps, else_steps }
            }
            SyntaxKind::ProofMatch => {
                let arms = statement.children()
                    .filter(|child| child.kind() == SyntaxKind::ProofMatchArm)
                    .map(|arm| Ok(ProofSyntaxArm {
                        variant: names(&arm).next().expect("proof match variant"),
                        parameters: arm.children()
                            .find(|child| child.kind() == SyntaxKind::Parameters)
                            .map(|binding| names(&binding).collect())
                            .unwrap_or_default(),
                        steps: lower_steps(source, &child(&arm, SyntaxKind::ProofBody))?,
                        span: byte_span(&arm),
                    })).collect::<Result<_, Diagnostic>>()?;
                ProofSyntaxOperation::Match { scrutinee: expression(&statement), arms }
            }
            _ => return Err(diagnostic(source, span, "invalid statement in a proof body".into())),
        };
        steps.push(ProofSyntaxStep { span, operation });
    }
    Ok(steps)
}

pub(super) fn lower_declaration(source: &SourceIdentity, node: &CstNode) -> Result<ProofDeclaration, Diagnostic> {
    let target = child(node, SyntaxKind::ProofFor);
    let path = child(&target, SyntaxKind::ProofTarget);
    let mut path_names = names(&path);
    let first = path_names.next().expect("canonical proof target");
    let (namespace, member) = match path_names.next() {
        Some(member) => (Some(first), member),
        None => (None, first),
    };
    let binding = ProofForBinding { namespace, member, span: byte_span(&path) };


    let mut where_condition = None;
    let mut quantified = Vec::new();
    let mut decreases = Vec::new();
    for clause in node.children() {
        match clause.kind() {
            SyntaxKind::ProofWhere => where_condition = Some(expression(&clause)),
            SyntaxKind::ProofForall => quantified.push(ProofQuantifier {
                name: names(&clause).next().expect("canonical forall binding"),
                syntax_type: ProofFormattedNode::new(&child(&clause, SyntaxKind::TypeSpec)),
                where_condition: clause.children()
                    .find(|child| child.kind() == SyntaxKind::Expression)
                    .map(|expr| ProofFormattedNode::new(&expr)),
                span: byte_span(&clause),
            }),
            SyntaxKind::ProofDecreases => decreases.extend(clause.children()
                .filter(|child| child.kind() == SyntaxKind::Expression)
                .map(|expr| ProofFormattedNode::new(&expr))),
            _ => {}
        }
    }
    let body = child(node, SyntaxKind::ProofBody);
    let steps = lower_steps(source, &body)?;
    Ok(ProofDeclaration {
        source: source.clone(),
        name: names(node).next().expect("canonical proof name"),
        target: binding,
        inputs: names(&child(&target, SyntaxKind::ProofInputs)).collect(),
        outputs: names(&child(&target, SyntaxKind::ProofOutputs)).collect(),
        where_condition,
        quantified,
        conclusion: expression(&child(node, SyntaxKind::ProofEnsures)),
        decreases,
        body: ProofFormattedNode::new(&body),
        steps,
        span: byte_span(node),
    })
}

/// A proof names a callable binding, not a particular invocation or its
/// currently selected callable value. Verify against concrete selections at
/// Check time; the type positions come from the binding as seen by both clients.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedProofForBinding {
    /// Canonical instance selected by ordinary Prepare; None is only a
    /// non-family callable binding with a single declared ABI.
    pub instance: Option<super::SemanticInstanceId>,
    pub(super) region_base: usize,
    pub module: SourceIdentity,
    pub external: Option<String>,
    pub member: String,
    pub inputs: Vec<ScalarType>,
    pub outputs: Vec<ScalarType>,
    pub quantified: Vec<ScalarType>,
    pub terms: Vec<PreparedProofTermType>,
    pub uses: Vec<PreparedProofUse>,
    pub plan: Option<PreparedProofPlan>,
}

impl TypedProofForBinding {
    /// This number belongs to the originating Prepare only. Proof rules keep
    /// plan-local term indices; semantic address queries use this mapping.
    pub fn region_ordinal(&self, term: usize) -> usize { self.region_base + term }
}

fn signature<'a>(
    project: &'a ScalarProject,
    owner: &'a ScalarModule,
    target: &ProofForBinding,
) -> Option<(&'a SourceIdentity, Option<String>, &'a ScalarType)> {
    match &target.namespace {
        None => {
            let ty = owner.items.iter().find_map(|item| match item {
                ScalarItem::Function(func) if func.name == target.member => Some(&func.signature),
                ScalarItem::Binding(binding) => binding.receivers.iter()
                    .find(|receiver| receiver.name == target.member).map(|receiver| &receiver.ty)
                    .or_else(|| (binding.receivers.is_empty() && binding.name == target.member)
                        .then_some(&binding.declared_type)),
                _ => None,
            }).or_else(|| owner.inferred_storage.get(&target.member).map(|(_, ty)| ty))?;
            Some((&owner.source, None, ty))
        }
        Some(namespace) => {
            if let Some(binding) = owner.namespace_bindings.iter().find(|item| &item.binding == namespace) {
                if super::is_module_private_name(&target.member) { return None; }
                let module = project.modules.iter().find(|module| module.source == binding.target)?;
                return Some((&module.source, None, module.members.get(&target.member)?));
            }
            let member = owner.items.iter().find_map(|item| match item {
                ScalarItem::Extern(external) if &external.binding == namespace => {
                    external.functions.iter().find(|func| func.name == target.member)
                }
                _ => None,
            })?;
            Some((&owner.source, Some(namespace.clone()), &member.signature))
        }
    }
}

pub(super) fn diagnostic(source: &SourceIdentity, span: ByteSpan, message: String) -> Diagnostic {
    Diagnostic {
        code: "B0003".into(),
        severity: DiagnosticSeverity::Error,
        labels: vec![DiagnosticLabel {
            kind: DiagnosticLabelKind::Primary,
            span: SourceSpan::new(source.clone(), span),
            message: message.clone(),
        }],
        message,
        notes: Vec::new(),
    }
}

pub(super) fn resolve_headers(
    project: &ScalarProject,
    proofs: &[ProofDeclaration],
    environment: &super::ScalarDeclarationEnvironment,
    overloads: &super::ScalarOverloadEnvironment,
    calls: &super::reference::ProjectCallSiteResults,
    symbols: &super::semantic::SemanticModuleIndex,
) -> Result<(Vec<PreparedProofSelector>, Vec<Vec<TypedProofForBinding>>, ProofRegionSeeds), Vec<Diagnostic>> {
    let mut seen_proofs = HashSet::new();
    let mut errors = Vec::new();
    let mut resolved = Vec::new();
    let mut selectors = Vec::new();
    let concrete_calls = std::cell::OnceCell::new();
    for decl in proofs {
        if !seen_proofs.insert((&decl.source, decl.name.as_str())) {
            errors.push(diagnostic(&decl.source, decl.span, format!("duplicate proof {}", decl.name)));
        }
        let mut bound_names = HashSet::new();
        for (name, span) in decl.inputs.iter().chain(&decl.outputs)
            .map(|name| (name, decl.target.span))
            .chain(decl.quantified.iter().map(|quantifier| (&quantifier.name, quantifier.span)))
        {
            if !bound_names.insert(name.as_str()) {
                errors.push(diagnostic(&decl.source, span, format!("duplicate proof binding {name}")));
            }
        }
        let found = project.modules.iter().find(|module| module.source == decl.source)
            .and_then(|owner| signature(project, owner, &decl.target));
        let Some((module, external, ScalarType::Callable { parameters, outputs })) = found else {
            errors.push(diagnostic(&decl.source, decl.target.span, format!(
                "proof {} must name a callable binding", decl.name,
            )));
            continue;
        };
        let mut selector = PreparedProofSelector {
            module: module.clone(), external: external.clone(), member: decl.target.member.clone(),
            incompatible_instances: Vec::new(),
        };
        let family = if external.is_none() {
            let id = super::SemanticBodyId { module: module.into(), name: decl.target.member.clone() };
            let function = project.modules.iter().find(|candidate| candidate.source == *module)
                .and_then(|owner| owner.items.iter().find_map(|item| match item {
                    ScalarItem::Function(function) if function.name == decl.target.member => Some(function),
                    _ => None,
                }));
            function.filter(|function| !function.generic_parameters.is_empty() || !function.overload_arms.is_empty())
                .map(|function| (id, function))
        } else { None };
        let mut variants = Vec::new();
        if let Some((id, family)) = family {
            let catalog = concrete_calls.get_or_init(|| specializations::collect(project, calls, symbols));
            for (instance, plan_types) in catalog.family(project, symbols, &id, module, family) {
                let ScalarType::Callable { parameters, outputs } = plan_types.signature.as_ref() else { continue; };
                // No invented selector for families with a different arity.
                // The runtime cannot use another arm's plan when this one is absent.
                if let Some(plan) = header_plan(decl, module, &external, parameters.clone(), outputs, Some(instance.clone())) {
                    variants.push((plan, plan_types.arguments));
                } else {
                    selector.incompatible_instances.push(instance);
                }
            }
        } else if let Some(plan) = header_plan(decl, module, &external, parameters.clone(), outputs, None) {
            variants.push((plan, None));
        } else {
            errors.push(diagnostic(&decl.source, decl.target.span, format!(
                "proof {} binds {} inputs and {} outputs; callable requires {} inputs and {} outputs",
                decl.name, decl.inputs.len(), decl.outputs.len(), parameters.len(), proof_output_types(outputs).len(),
            )));
        }
        resolved.push(variants);
        selectors.push(selector);
    }
    if !errors.is_empty() { return Err(errors); }
    let (errors, regions) = typing::check(project, proofs, &mut resolved, environment, overloads);
    if !errors.is_empty() { return Err(errors); }
    let resolved = resolved.into_iter().map(|family| family.into_iter().map(|(plan, _)| plan).collect()).collect();
    Ok((selectors, resolved, regions))
}

fn proof_output_types(outputs: &super::ScalarOutputSequence) -> Vec<ScalarType> {
    let types: Vec<_> = outputs.outputs.iter().map(|output| output.ty.clone()).collect();
    if types.as_slice() == [ScalarType::Unit] { Vec::new() } else { types }
}
fn header_plan(
    declaration: &ProofDeclaration, module: &SourceIdentity, external: &Option<String>,
    inputs: Vec<ScalarType>, outputs: &super::ScalarOutputSequence,
    instance: Option<super::SemanticInstanceId>,
) -> Option<TypedProofForBinding> {
    let outputs = proof_output_types(outputs);
    if inputs.len() != declaration.inputs.len() || outputs.len() != declaration.outputs.len() {
        return None;
    }
    Some(TypedProofForBinding {
        module: module.clone(), external: external.clone(), member: declaration.target.member.clone(),
        instance, region_base: 0, inputs, outputs, quantified: Vec::new(), terms: Vec::new(),
        uses: Vec::new(), plan: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{derive_scalar_declarations_from_cst, prepare_scalar_project, ScalarPreparationInputs, ScalarTargetLayout};

    fn prepare_text(text: &str) -> Result<crate::PreparedScalarProject, crate::ScalarProjectPreparationRejection> {
        let source = SourceIdentity::new("project".into(), "pkg".into(), "main.w".into(), "r2".into());
        let parsed = crate::parse_source(source.clone(), text.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        prepare_scalar_project(
            vec![(declarations, Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 },
        )
    }

    #[test]
    fn overload_proof_regions_keep_distinct_typed_signatures_and_term_addresses() {
        let prepared = prepare_text(r#"%%start
choose = overload {
    u8(u8) => fn(n) { n };
    u16(u16) => fn(n) { n };
};
proof retained for choose(input) -> (out) ensures (out == input) {}
%%end"#).unwrap();
        let p = &prepared.proof_declarations()[0];
        let plans = prepared.proof_plans(0);
        assert_eq!(plans.len(), 2);
        assert!(plans.iter().any(|plan| plan.inputs == [ScalarType::U8]));
        assert!(plans.iter().any(|plan| plan.inputs == [ScalarType::U16]));
        let mut ordinals = HashSet::new();
        for plan in plans {
            assert_eq!(plan.inputs, plan.outputs);
            assert!(plan.instance.is_some());
            let ordinal = plan.region_ordinal(plan.plan.as_ref().unwrap().conclusion);
            assert!(ordinals.insert(ordinal));
            assert!(matches!(prepared.semantic_proof_inputs(&(&p.source).into(), &p.name, ordinal),
                crate::SemanticLookup::Found(_)));
        }
    }

    #[test]
    fn generic_proof_uses_the_concrete_arguments_selected_by_ordinary_calls() {
        let prepared = prepare_text(r#"%%start
generic T;
T(T) identity = fn(n) { n };
u8(u8) use_u8 = fn(n) { identity<u8>(n) };
u16(u16) use_u16 = fn(n) { identity<u16>(n) };
proof retained for identity(input) -> (out) ensures (out == input) {}
%%end"#).unwrap();
        let plans = prepared.proof_plans(0);
        assert_eq!(plans.len(), 2);
        assert!(plans.iter().any(|plan| plan.inputs == [ScalarType::U8]));
        assert!(plans.iter().any(|plan| plan.inputs == [ScalarType::U16]));
        assert_eq!(prepared.proof_binding_selector(0).unwrap().member, "identity");
    }

    #[test]
    fn generic_proof_uses_concrete_types_transmitted_by_multiple_prepared_callers() {
        let prepared = prepare_text(r#"%%start
generic T;
T(T) identity = fn(n) { n };
generic U;
U(U) middle = fn(n) { identity<U>(n) };
generic V;
V(V) wrapper = fn(n) { middle<V>(n) };
u16 answer = wrapper<u16>(42);
proof retained for identity(input) -> (out) ensures (out == input) {}
%%end"#).unwrap();
        let [plan] = prepared.proof_plans(0) else { panic!("expected one reached specialization"); };
        assert_eq!(plan.inputs, [ScalarType::U16]);
        assert_eq!(plan.outputs, [ScalarType::U16]);
        let instance = plan.instance.as_ref().unwrap();
        assert_eq!(instance.type_arguments, [crate::SemanticType::Primitive(crate::SemanticPrimitive::U16)]);
    }

    #[test]
    fn generic_proof_transports_binders_through_an_ordinary_overload_selection() {
        let prepared = prepare_text(r#"%%start
generic T;
T(T) identity = fn(n) { n };
forward = overload {
    generic U;
    U(U) => fn(n) { identity<U>(n) };
};
u8 answer = forward(42);
proof retained for identity(input) -> (out) ensures (out == input) {}
%%end"#).unwrap();
        let [plan] = prepared.proof_plans(0) else { panic!("expected inferred arm specialization"); };
        assert_eq!(plan.inputs, [ScalarType::U8]);
        assert_eq!(plan.outputs, [ScalarType::U8]);
    }

    #[test]
    fn a_citation_cannot_mix_parameter_positions_from_different_proof_signatures() {
        let text = r#"%%start
cross = overload {
    bool(u8, u16) => fn(a, b) { a == 0 && b == 0 };
    bool(u16, u8) => fn(a, b) { a == 0 && b == 0 };
};
bool(u8, u8) local = fn(a, b) { a == b };
proof pair for cross(a, b) -> (out) ensures (out || !out) {}
proof mixed for local(a, b) -> (out) ensures (out || !out) {
    core.use(pair(a, b));
}
%%end"#;
        let Err(error) = prepare_text(text) else { panic!("mixed positions acquired a proof signature"); };
        assert!(error.diagnostics.iter().any(|diagnostic|
            diagnostic.message == "core.use arguments do not match any prepared proof signature"));
    }

    #[test]
    fn logical_template_inference_distinguishes_exact_mismatch_and_abstract_overlap() {
        use crate::{SemanticLookup, SemanticPrimitive, SemanticType};
        let prepared = prepare_text(r#"%%start
generic T;
T(T,T) choose = fn(first, second) { second; first };
proof same_type for choose(first, second) -> (out) ensures (true) {}
%%end"#).unwrap();
        let a = SemanticType::TypeParameter(7);
        let b = SemanticType::TypeParameter(3);
        let SemanticLookup::Found(rows) = prepared.semantic_proof_logical_template_candidates(0, &[a.clone(), a.clone()])
        else { panic!("expected the exact shared type slot"); };
        let [(_, arguments)] = rows.as_slice() else { panic!("expected one template"); };
        assert_eq!(arguments, &[a.clone()]);
        assert!(matches!(prepared.semantic_proof_logical_template_candidates(0, &[a, b]),
            SemanticLookup::Unavailable));
        assert!(matches!(prepared.semantic_proof_logical_template_candidates(0, &[
            SemanticType::Primitive(SemanticPrimitive::U8), SemanticType::Primitive(SemanticPrimitive::U16)]),
            SemanticLookup::Found(rows) if rows.is_empty()));
    }

    #[test]
    fn typed_core_operands_use_the_same_scope_as_concrete_proof_formals() {
        let source = r#"%%start
generic T;
u64(T) width = fn(value) { value; core.size_of<T>() };
u64 output = width<u8>(7);
proof matches_layout for width(input) -> (out)
ensures (out == core.size_of<T>()) {}
%%end"#;
        let prepared = prepare_text(source).unwrap();
        let [proof] = prepared.proof_plans(0) else { panic!("expected the actually selected U8 arm"); };
        let conclusion = proof.plan.as_ref().unwrap().conclusion;
        assert_eq!(proof.terms[conclusion].ty, ScalarType::Bool);
        let root = crate::SemanticExecutionAddress::ProofTerm {
            module: (&prepared.proof_declarations()[0].source).into(),
            proof: "matches_layout".into(), ordinal: proof.region_ordinal(conclusion),
        };
        let mut facts = prepared.semantic_queries();
        let crate::SemanticLookup::Found(crate::SemanticFact::Flow(flow)) =
            facts.read(crate::SemanticQuery::Flow(root.clone())) else { panic!("expected the real typed proof region"); };
        assert!(flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).any(|point| {
            let crate::SemanticFlowPoint::Enter(crate::SemanticNode::Expression(ordinal)) = point else { return false; };
            matches!(facts.read(crate::SemanticQuery::Invocation { root: root.clone(), ordinal }),
                crate::SemanticLookup::Found(crate::SemanticFact::Invocation(invocation))
                if matches!(invocation.target, crate::SemanticInvocationTarget::Core(crate::scalar::CoreOperationId::SizeOf))
                    && invocation.type_arguments == [crate::SemanticType::Primitive(crate::SemanticPrimitive::U8)])
        }));
    }

    #[test]
    fn proof_quantifier_types_follow_the_exact_eager_generic_specialization() {
        let source = r#"%%start
generic T;
T(T) identity = fn(value) { value };
u8 output = identity<u8>(7);
proof referred for identity(input) -> (out)
forall (T arbitrary)
ensures (exists (T chosen) { if (true) { arbitrary; chosen; true } else { false } }) {}
%%end"#;
        let prepared = prepare_text(source).unwrap();
        let [plan] = prepared.proof_plans(0) else { panic!("expected that eager concrete specialization"); };
        assert_eq!(plan.quantified, [ScalarType::U8]);
        assert_eq!(plan.instance.as_ref().unwrap().type_arguments,
            [crate::SemanticType::Primitive(crate::SemanticPrimitive::U8)]);
    }

    #[test]
    fn an_unused_generic_proof_keeps_its_canonical_type_parameter() {
        use crate::{SemanticBodyId, SemanticExecutionAddress, SemanticFact, SemanticFlowPoint,
                    SemanticLookup, SemanticNode, SemanticPrimitive, SemanticQuery, SemanticType};
        let source = r#"%%start
generic T;
T(T) identity = fn(value) { value };
proof parametric for identity(input) -> (out)
ensures (if (true) { out; true } else { false }) {}
%%end"#;
        let prepared = prepare_text(source).unwrap();
        let fresh = prepare_text(source).unwrap();
        let module = (&prepared.proof_declarations()[0].source).into();
        let mut queries = prepared.semantic_queries();
        let SemanticLookup::Found(SemanticFact::CallableTemplates(templates)) =
            queries.read(SemanticQuery::CallableTemplates(SemanticBodyId { module, name: "identity".into() }))
        else { panic!("missing generic template"); };
        let [template] = templates.as_slice() else { panic!("ambiguous generic template"); };
        let generic = prepared.materialize_parametric_proof(0, template).unwrap();
        assert!(generic.binding().instance.is_none());
        let repeated = prepared.materialize_parametric_proof(0, template).unwrap();
        assert!(std::sync::Arc::ptr_eq(&generic, &repeated));
        let root = generic.address(generic.binding().plan.as_ref().unwrap().conclusion).unwrap();
        assert!(matches!(&root, SemanticExecutionAddress::ParametricProofTerm { template: actual, .. } if actual == template));
        let SemanticLookup::Found(SemanticFact::Flow(flow)) = queries.read(SemanticQuery::Flow(root.clone()))
        else { panic!("no canonical flow for the parametric proof"); };
        assert!(flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).any(|point| {
            let (SemanticFlowPoint::Enter(SemanticNode::Expression(ordinal))
                | SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal))) = point else { return false; };
            matches!(queries.read(SemanticQuery::Operation { root: root.clone(), ordinal }),
                SemanticLookup::Found(SemanticFact::Operation { ty: SemanticType::TypeParameter(0), .. }))
        }));
        assert!(queries.finish().changed(&fresh).is_empty(), "parametric typing revalidates without another activation");
        let instance = template.instance(vec![SemanticType::Primitive(SemanticPrimitive::U8)]).unwrap();
        let concrete = prepared.materialize_proof_instance(0, &instance).unwrap();
        assert!(matches!(concrete.address(concrete.binding().plan.as_ref().unwrap().conclusion),
            Some(SemanticExecutionAddress::InstantiatedProofTerm { .. })));
    }

    #[test]
    fn a_concrete_generic_proof_region_is_materialized_in_its_own_prepare_only() {
        use crate::{SemanticBodyId, SemanticExecutionAddress, SemanticFact, SemanticLookup,
            SemanticPrimitive, SemanticQuery, SemanticType};
        let source = r#"%%start
generic T;
T(T) identity = fn(n) { n };
proof captured for identity(input) -> (out)
ensures (if (true) { u16 saved = out; exists (u16 i where i == saved) { i == saved } } else { false }) {}
%%end"#;
        let prepared = prepare_text(source).unwrap();
        let other = prepare_text(source).unwrap();
        assert!(prepared.proof_plans(0).is_empty());
        let module = (&prepared.proof_declarations()[0].source).into();
        let SemanticLookup::Found(SemanticFact::CallableTemplates(templates)) = prepared.semantic_queries()
            .read(SemanticQuery::CallableTemplates(SemanticBodyId { module, name: "identity".into() }))
        else { panic!("missing generic semantic template"); };
        let [template] = templates.as_slice() else { panic!("ambiguous generic template"); };
        let instance = template.instance(vec![SemanticType::Primitive(SemanticPrimitive::U16)]).unwrap();
        let owned = prepared.materialize_proof_instance(0, &instance).unwrap();
        let repeated = prepared.materialize_proof_instance(0, &instance).unwrap();
        assert!(std::sync::Arc::ptr_eq(&owned, &repeated));
        assert!(owned.matches_prepared(&prepared));
        assert!(!owned.matches_prepared(&other));
        assert_eq!(owned.binding().inputs, [ScalarType::U16]);
        let root = owned.address(owned.binding().plan.as_ref().unwrap().conclusion).unwrap();
        assert!(matches!(root, SemanticExecutionAddress::InstantiatedProofTerm { .. }));
        assert!(matches!(prepared.semantic_queries().read(SemanticQuery::Flow(root.clone())),
            SemanticLookup::Found(SemanticFact::Flow(_))));
        assert!(matches!(other.semantic_queries().read(SemanticQuery::Flow(root.clone())), SemanticLookup::Unavailable));
        let independently_prepared = other.materialize_proof_instance(0, &instance).unwrap();
        assert!(owned != independently_prepared);
        assert!(independently_prepared.matches_prepared(&other));
        let captures = (0..owned.binding().terms.len()).filter_map(|ordinal| {
            let address = owned.address(ordinal)?;
            match prepared.semantic_queries().read(SemanticQuery::Capture { root: address, slot: 0 }) {
                SemanticLookup::Found(SemanticFact::Capture(capture)) => Some(capture), _ => None,
            }
        }).collect::<Vec<_>>();
        assert_eq!(captures.len(), 2);
        assert!(captures.iter().all(|capture| capture.owner == root));
        let mut forged = instance;
        forged.template.function.name = "not_the_target".into();
        assert!(matches!(prepared.materialize_proof_instance(0, &forged), Err(PreparedProofInstantiationError::WrongTarget)));
    }

    #[test]
    fn a_literal_citation_uses_the_whole_ordinary_overload_signature() {
        const SOURCE: &str = r#"%%start
choose = overload {
    u8(bool, u8) => fn(flag, value) { flag; value };
    u16(char, u16) => fn(letter, value) { letter; value };
};
proof unchanged for choose(selector, input) -> (out) ensures (out == input) {}
u8() client = fn { 7 };
proof copied for client() -> (out) ensures (out == 7) {
    core.use(unchanged(true, 7));
}
%%end"#;
        let prepared = prepare_text(SOURCE).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let [client] = prepared.proof_plans(1) else { panic!("expected the exact client proof"); };
        let [citation] = client.uses.as_slice() else { panic!("expected one actual citation"); };
        assert_eq!(client.terms[citation.arguments[0]].ty, ScalarType::Bool);
        assert_eq!(client.terms[citation.arguments[1]].ty, ScalarType::U8);
        let ambiguous = SOURCE.replace("u16(char, u16)", "u16(bool, u16)");
        let Err(error) = prepare_text(&ambiguous) else { panic!("an integer default chose an ambiguous proof arm"); };
        assert!(error.diagnostics.iter().any(|error| error.message.contains("unique prepared proof signature")));
    }

    #[test]
    fn a_generic_proof_citation_uses_a_type_invariant_parameter_as_literal_context() {
        const SOURCE: &str = r#"%%start
generic T;
u8(T, u8, bool) count = fn(value, level, flag) { value; level; flag; 7 };
proof measure for count(input, level, flag) -> (out)
ensures (out == 7) decreases (level) {
    if (level > 0) { core.use(measure(input, 0, flag)); }
}
u8 result = count<u16>(12, 1, true);
%%end"#;
        let prepared = prepare_text(SOURCE).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let [binding] = prepared.proof_plans(0) else { panic!("expected the ordinary U16 proof instance"); };
        let [citation] = binding.uses.as_slice() else { panic!("expected the authored recursive citation"); };
        assert_eq!(binding.terms[citation.arguments[1]].ty, ScalarType::U8);
        let out_of_range = SOURCE.replace("measure(input, 0, flag)", "measure(input, 256, flag)");
        assert!(prepare_text(&out_of_range).is_err(), "a contextual U8 literal must fit the exact ABI");
    }

    #[test]
    fn a_logical_citation_can_infer_a_concrete_generic_instance_without_an_ordinary_call() {
        use crate::{SemanticLookup, SemanticPrimitive, SemanticType};
        let prepared = prepare_text(r#"%%start
generic T;
T(T) identity = fn(n) { n };
proof law for identity(input) -> (out) ensures (out == input) {}
%%end"#).unwrap();
        assert!(prepared.proof_plans(0).is_empty());
        let input = SemanticType::Primitive(SemanticPrimitive::U16);
        let SemanticLookup::Found(candidates) = prepared.semantic_proof_logical_candidates(0, &[input.clone()])
            else { panic!("missing nominal candidates"); };
        let [instance] = candidates.as_slice() else { panic!("expected unique input ABI"); };
        assert_eq!(instance.type_arguments, [input]);
        assert_eq!(prepared.materialize_proof_instance(0, instance).unwrap().binding().outputs, [ScalarType::U16]);
    }

    #[test]
    fn a_logical_citation_does_not_choose_between_different_outputs_with_equal_input_abi() {
        use crate::{SemanticLookup, SemanticPrimitive, SemanticType};
        let prepared = prepare_text(r#"%%start
pick = overload {
    u8(u8) => fn(n) { n };
    u16(u8) => fn(n) { 1 };
};
proof law for pick(input) -> (out) ensures (true) {}
%%end"#).unwrap();
        let input = SemanticType::Primitive(SemanticPrimitive::U8);
        let SemanticLookup::Found(candidates) = prepared.semantic_proof_logical_candidates(0, &[input])
            else { panic!("missing nominal candidates"); };
        assert_eq!(candidates.len(), 2, "a citation has no expected output context");
    }

    #[test]
    fn a_transparent_block_keeps_the_existing_existential_goal_type() {
        let prepared = prepare_text(r#"%%start
u8() caller = fn { 7 };
proof selected for caller() -> (out)
ensures (if (true) { exists (u8 candidate) { candidate == out } } else { false }) { core.witness(7); }
%%end"#).unwrap();
        let [binding] = prepared.proof_plans(0) else { panic!("expected the caller plan"); };
        let [step] = binding.plan.as_ref().unwrap().steps.as_slice() else { panic!("expected witness"); };
        let PreparedProofRule::Witness(term) = step.rule else { panic!("expected witness"); };
        assert_eq!(binding.terms[term].ty, ScalarType::U8);
    }

    #[test]
    fn a_prepared_match_uses_each_variants_existential_witness_type() {
        let prepared = prepare_text(r#"%%start
enum copy Choice {
    small(u8);
    wide(u16);
}
bool(Choice) observer = fn(which) { match (which) {
    small(item) { item == 7 }
    wide(item) { item == 300 }
} };
proof tagged for observer(which) -> (out)
ensures (match (which) {
    small(item) { exists (u8 candidate) { candidate == item && out } }
    wide(item) { exists (u16 candidate) { candidate == item && out } }
}) {
    match (which) {
        small(value) { core.witness(7); }
        wide(value) { core.witness(300); }
    }
}
%%end"#).unwrap();
        let [binding] = prepared.proof_plans(0) else { panic!("expected one proof"); };
        let [rule] = binding.plan.as_ref().unwrap().steps.as_slice() else { panic!("expected match"); };
        let PreparedProofRule::Match { arms, .. } = &rule.rule else { panic!("expected match"); };
        let types: Vec<_> = arms.iter().map(|arm| {
            let [step] = arm.steps.as_slice() else { panic!("expected one step"); };
            let PreparedProofRule::Witness(term) = step.rule else { panic!("expected witness"); };
            binding.terms[term].ty.clone()
        }).collect();
        assert_eq!(types, [ScalarType::U8, ScalarType::U16]);
    }

    #[test]
    fn incompatible_family_arm_cannot_borrow_a_different_plan() {
        let prepared = prepare_text(r#"%%start
pick = overload {
    u8(u8, u8) => fn(a, b) { a + b };
    u16(u16) => fn(n) { n };
};
proof single for pick(input) -> (out) ensures (out == input) {}
%%end"#).unwrap();
        let [plan] = prepared.proof_plans(0) else { panic!("incompatible arm supplied a proof plan"); };
        assert_eq!(plan.inputs, [ScalarType::U16]);
        let selector = prepared.proof_binding_selector(0).unwrap();
        assert_eq!(selector.member, "pick");
        assert_eq!(selector.incompatible_instances.len(), 1);
        assert_ne!(plan.instance.as_ref(), selector.incompatible_instances.first());
    }

    #[test]
    fn imported_proofs_respect_the_same_callable_visibility_as_ordinary_calls() {
        let library = SourceIdentity::new("project".into(), "pkg".into(), "values.w".into(), "r1".into());
        let main = SourceIdentity::new("project".into(), "pkg".into(), "main.w".into(), "r1".into());
        let lib = crate::parse_source(library.clone(), r#"%%start
u8(u8) public_value = fn(n) { n };
u8(u8) _hidden_value = fn(n) { n };
proof hidden_local for _hidden_value(input) -> (out) ensures (out == input) {}
%%end"#.into(), &[]);
        assert!(lib.diagnostics.is_empty(), "{:?}", lib.diagnostics);
        for target in ["public_value", "_hidden_value"] {
            let source = format!(
                "%%start\nimported = namespace package \"values.w\";\nproof visible for imported.{target}(input) -> (out) ensures (out == input) {{}}\n%%end"
            );
            let parsed = crate::parse_source(main.clone(), source, &[]);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
            let namespace = declarations.namespaces().next().unwrap();
            let binding = crate::ScalarNamespaceBinding {
                binding: namespace.binding.clone(), target: library.clone(), span: namespace.span,
            };
            let prepared = prepare_scalar_project(vec![
                (declarations, vec![binding]),
                (derive_scalar_declarations_from_cst(lib.result.canonical_cst()), Vec::new()),
            ], vec![library.clone(), main.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::WASM32 });
            if target == "public_value" {
                let prepared = prepared.unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
                assert!(prepared.typed_proof_bindings().iter().any(|binding|
                    binding.member == target && binding.module == library));
            } else {
                let Err(error) = prepared else { panic!("private callable became visible through a proof"); };
                assert!(error.diagnostics.iter().any(|diagnostic| diagnostic.message.contains("must name a callable binding")));
            }
        }
    }

    #[test]
    fn valid_unit_binding_keeps_empty_proof_positions_and_a_body_may_be_empty() {
        let prepared = prepare_text("%%start\nunit() noop = fn {};\nproof trivial for noop() -> () ensures (true) {}\n%%end").unwrap();
        let [proof] = prepared.proof_declarations() else { panic!("expected one proof") };
        let [binding] = prepared.typed_proof_bindings() else { panic!("expected one proof binding") };
        assert!(proof.inputs.is_empty() && proof.outputs.is_empty() && proof.steps.is_empty());
        assert!(binding.inputs.is_empty() && binding.outputs.is_empty());
    }

    #[test]
    fn rewrite_hole_is_structural_and_cannot_be_omitted_or_doubled() {
        for context in ["output == input", "_ == _"] {
            let text = format!(
                "%%start\nu8(u8) echo = fn(value) {{ value }};\nproof same for echo(input) -> (output) ensures (output == input) {{ core.rewrite(output == input, {context}); }}\n%%end"
            );
            let result = prepare_text(&text);
            let Err(rejected) = result else { panic!("invalid hole count accepted") };
            assert!(rejected.diagnostics.iter().any(|d| d.message == "proof rewrite context must contain exactly one hole"));
        }
    }

    #[test]
    fn rewrite_can_select_one_branch_output_without_replacing_the_other() {
        let prepared = prepare_text(r#"%%start
u8(u8) echo = fn(v) { v };
proof choose for echo(input) -> (out)
ensures ((if (input == 0) { out } else { out }) == input)
{
    core.rewrite(out == input, (if (input == 0) { _ } else { out }) == input);
}
%%end"#).unwrap();
        let binding = &prepared.typed_proof_bindings()[0];
        let plan = binding.plan.as_ref().unwrap();
        let [step] = plan.steps.as_slice() else { panic!("expected rewrite step"); };
        let PreparedProofRule::Rewrite { equality, context } = step.rule
            else { panic!("not a rewrite"); };
        let (after, side) = select_prepared_rewrite(
            &binding.terms[plan.conclusion].graph,
            &binding.terms[equality].graph,
            &binding.terms[context].graph,
            &binding.terms,
        ).unwrap();
        assert_eq!(side, RewriteOperand::Right);
        let ProofTypedForm::Apply { operands, .. } = after.form else { panic!("missing comparison"); };
        let ProofTypedForm::Apply { operands: branches, .. } = &operands[0].form else { panic!("missing conditional"); };
        let ProofTypedForm::ExpressionBlock { expressions: selected, .. } = &branches[1].form else { panic!("missing selected arm"); };
        let ProofTypedForm::ExpressionBlock { expressions: untouched, .. } = &branches[2].form else { panic!("missing untouched arm"); };
        assert!(matches!(selected[0].form, ProofTypedForm::Bound(PreparedProofInput::CallInput(0))));
        assert!(matches!(untouched[0].form, ProofTypedForm::Bound(PreparedProofInput::CallOutput(0))));
    }

    #[test]
    fn prepared_rewrite_term_keeps_the_actual_typed_boolean_operation() {
        use crate::{SemanticExecutionAddress, SemanticFact, SemanticFlowPoint, SemanticLookup, SemanticNode,
            SemanticOperation, SemanticPrimitive, SemanticQuery, SemanticType};
        let prepared = prepare_text(r#"%%start
u8(u8) echo = fn(n) { n };
proof preservation for echo(input) -> (out) ensures (out == input) {
core.rewrite(out == input, _ == input);
}
%%end"#).unwrap();
        let proof = &prepared.proof_declarations()[0];
        let binding = &prepared.typed_proof_bindings()[0];
        let [step] = binding.plan.as_ref().unwrap().steps.as_slice() else { panic!("expected rewrite"); };
        let PreparedProofRule::Rewrite { equality, .. } = step.rule else { panic!("expected rewrite"); };
        let root = SemanticExecutionAddress::ProofTerm { module: (&proof.source).into(), proof: proof.name.clone(), ordinal: equality };
        let mut semantic = prepared.semantic_queries();
        let SemanticLookup::Found(SemanticFact::Flow(flow)) = semantic.read(SemanticQuery::Flow(root.clone()))
        else { panic!("missing equality flow"); };
        let found = flow.edges.iter().filter_map(|edge| match edge.to {
            SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal)) => Some(ordinal), _ => None,
        }).any(|ordinal| matches!(semantic.read(SemanticQuery::Operation { root: root.clone(), ordinal }),
            SemanticLookup::Found(SemanticFact::Operation {
                operation: SemanticOperation::Binary(crate::scalar::BinaryOperator::Equal),
                ty: SemanticType::Primitive(SemanticPrimitive::Bool), ..
            })));
        assert!(found, "the original comparison was split into independent outputs");
    }

    #[test]
    fn rewrite_in_a_lexical_initializer_preserves_the_following_assignment_target() {
        let prepared = prepare_text(r#"%%start
u8(u8) echo = fn(v) { v };
proof local_rewrite for echo(input) -> (out)
ensures (if (true) { u8 local = input; local = core.add_wrapping<u8>(local, 1); local == core.add_wrapping<u8>(out, 1) } else { false })
{
    core.rewrite(input == out, if (true) { u8 local = _; local = core.add_wrapping<u8>(local, 1); local == core.add_wrapping<u8>(out, 1) } else { false });
}
%%end"#).unwrap();
        let binding = &prepared.typed_proof_bindings()[0];
        let plan = binding.plan.as_ref().unwrap();
        let [step] = plan.steps.as_slice() else { panic!("expected rewrite step"); };
        let PreparedProofRule::Rewrite { equality, context } = step.rule else { panic!("not a rewrite"); };
        let (after, side) = select_prepared_rewrite(
            &binding.terms[plan.conclusion].graph,
            &binding.terms[equality].graph,
            &binding.terms[context].graph,
            &binding.terms,
        ).unwrap();
        assert_eq!(side, RewriteOperand::Right);
        let ProofTypedForm::ExpressionBlock { expressions, .. } = &after.transparent_goal().form else { panic!("missing selected block"); };
        let [declaration, assignment, _] = expressions.as_slice() else { panic!("missing lexical sequence"); };
        let ProofTypedForm::BindShape { binder, operands, .. } = &declaration.form else { panic!("missing binding"); };
        let ProofTypedForm::AssignShape { targets, .. } = &assignment.form else { panic!("missing assignment"); };
        assert!(matches!(operands[0].form, ProofTypedForm::Bound(PreparedProofInput::CallOutput(0))));
        assert!(matches!(targets[0].form, ProofTypedForm::LexicalRead { binder: target, position: 0 } if target == *binder));
    }

    #[test]
    fn rewrite_retains_match_branch_binding_when_the_other_arm_contains_the_hole() {
        let prepared = prepare_text(r#"%%start
enum Mark { chosen(u8); other(u8); }
u8(u8) echo = fn(v) { v };
proof choose for echo(input) -> (out)
ensures ((match (Mark::chosen(out)) {
    chosen(payload) { payload }
    other(unused) { out }
}) == input)
{
    core.rewrite(out == input, (match (Mark::chosen(out)) {
        chosen(payload) { payload }
        other(unused) { _ }
    }) == input);
}
%%end"#).unwrap();
        let binding = &prepared.typed_proof_bindings()[0];
        let plan = binding.plan.as_ref().unwrap();
        let [step] = plan.steps.as_slice() else { panic!("expected rewrite step"); };
        let PreparedProofRule::Rewrite { equality, context } = step.rule else { panic!("not a rewrite"); };
        let (after, side) = select_prepared_rewrite(
            &binding.terms[plan.conclusion].graph,
            &binding.terms[equality].graph,
            &binding.terms[context].graph,
            &binding.terms,
        ).unwrap();
        assert_eq!(side, RewriteOperand::Right);
        let ProofTypedForm::Apply { operands, .. } = after.form else { panic!("missing comparison"); };
        let ProofTypedForm::MatchShape { arms, .. } = &operands[0].form else { panic!("missing match"); };
        let ProofTypedForm::MatchArmShape { binder, body, .. } = &arms[0].form else { panic!("missing first arm"); };
        let ProofTypedForm::ExpressionBlock { expressions, .. } = &body.form else { panic!("missing arm expressions"); };
        assert!(matches!(expressions[0].form, ProofTypedForm::LexicalRead { binder: actual, position: 0 } if actual == *binder));
    }

    #[test]
    fn declaration_rejects_wrong_positional_arity_without_a_check_verdict() {
        let text = "%%start\nu8(u8) echo = fn(value) { value };\nproof same for echo() -> () ensures (true) {}\n%%end";
        let result = prepare_text(text);
        let Err(rejected) = result else { panic!("invalid arity accepted") };
        assert!(rejected.diagnostics.iter().any(|d| d.message.contains("callable requires 1 inputs and 1 outputs")));
    }

    #[test]
    fn build_frontend_checks_typed_proof_terms_but_does_not_verify_the_claim() {
        let prepared = prepare_text(r#"%%start
u8(u8) echo = fn(value) { value };
proof impossible for echo(input) -> (output) ensures (output != core.old(input)) {}
proof uses_it for echo(input) -> (output) ensures (true) {
    core.use(impossible(input));
}
%%end"#).unwrap();
        let typed = prepared.typed_proof_bindings();
        let proposition = typed[0].terms.last().unwrap();
        assert_eq!(proposition.ty, ScalarType::Bool);
        let ProofTypedForm::Apply { operands, .. } = &proposition.graph.form else {
            panic!("expected a comparison over an output and the entry observation")
        };
        let ProofTypedForm::Logical(ProofLogicalBinding::Entry { expression }) = &operands[1].form else {
            panic!("old was not lowered to an entry observation")
        };
        assert!(matches!(typed[0].terms[*expression].graph.form, ProofTypedForm::Bound(PreparedProofInput::CallInput(0))));
        assert_eq!(typed[1].uses.len(), 1);
        assert_eq!(typed[1].uses[0].proof_name, "impossible");
        assert_eq!(prepared.project().modules[0].items.len(), 1);
    }

    #[test]
    fn existential_reads_the_actual_ordinary_lexical_slot_in_its_parent_term() {
        use crate::{SemanticExecutionAddress, SemanticFact, SemanticLocalSlot, SemanticLookup, SemanticPrimitive, SemanticQuery, SemanticStorageFact, SemanticType};
        let prepared = prepare_text(r#"%%start
u8(u8) echo = fn(value) { value };
proof captured for echo(input) -> (out)
ensures (if (true) { u8 saved = out; exists (u8 i where i == saved) { i == saved } } else { false }) {}
%%end"#).unwrap();
        let binding = &prepared.typed_proof_bindings()[0];
        let authored = &prepared.proof_declarations()[0];
        let root = |ordinal| SemanticExecutionAddress::ProofTerm {
            module: (&authored.source).into(), proof: authored.name.clone(), ordinal,
        };
        let mut semantics = prepared.semantic_queries();
        let expected = root(binding.plan.as_ref().unwrap().conclusion);
        let captures = (0..binding.terms.len()).filter_map(|ordinal|
            match semantics.read(SemanticQuery::Capture { root: root(ordinal), slot: 0 }) {
                SemanticLookup::Found(SemanticFact::Capture(capture)) => Some(capture.clone()),
                _ => None,
            }).collect::<Vec<_>>();
        assert_eq!(captures.len(), 2);
        assert!(captures.iter().all(|receipt| receipt.owner == expected
            && receipt.ty == SemanticType::Primitive(SemanticPrimitive::U8)
            && matches!(receipt.storage, SemanticStorageFact::Local(SemanticLocalSlot::Item { .. }))));
    }

    #[test]
    fn terms_use_the_same_semantic_call_and_storage_queries_without_executable_items() {
        use crate::{SemanticBodyId, SemanticExecutionAddress, SemanticFact, SemanticLookup, SemanticQuery};
        let prepared = prepare_text(r#"%%start
bool(u8) within = fn(value) { value < 10 };
u8(u8) echo = fn(value) { value };
proof restricted for echo(input) -> (out) where (within(input))
    ensures (within(out) && out == core.old(input)) {}
%%end"#).unwrap();
        let proof = &prepared.proof_declarations()[0];
        let plan = prepared.typed_proof_bindings()[0].plan.as_ref().unwrap();
        let module: crate::SemanticModuleId = (&proof.source).into();
        let condition = plan.applicability.unwrap();
        let root = SemanticExecutionAddress::ProofTerm {
            module: module.clone(), proof: proof.name.clone(), ordinal: condition,
        };
        assert!(matches!(prepared.semantic_proof_inputs(&module, &proof.name, condition),
            SemanticLookup::Found([PreparedProofInput::CallInput(0)])));
        let mut query = prepared.semantic_queries();
        let graph = query.read(SemanticQuery::Flow(root.clone()));
        assert!(matches!(graph, SemanticLookup::Found(SemanticFact::Flow(_))));
        let invoked = (0..8).filter_map(|ordinal| match query.read(SemanticQuery::Invocation {
            root: root.clone(), ordinal,
        }) {
            SemanticLookup::Found(SemanticFact::Invocation(row)) => Some(row.target),
            _ => None,
        }).collect::<Vec<_>>();
        assert!(matches!(&invoked[..], [crate::SemanticInvocationTarget::Instance(target)]
            if target.template.function.name == "within"), "{invoked:?}");
        assert!(matches!(prepared.semantic_ordinary_body(&SemanticBodyId {
            module, name: proof.name.clone(),
        }).result, SemanticLookup::Absent));
        assert_eq!(prepared.project().modules[0].items.len(), 2);
    }

    #[test]
    fn proof_match_uses_ordinary_borrowed_payload_types() {
        let prepared = prepare_text(r#"%%start
enum Item { ready(u8); unavailable; }
u8(*Item) unwrap = fn(item) {
    match (item) {
        ready(value) { *value }
        unavailable { 0 }
    }
};
proof references for unwrap(entry) -> (out) ensures (true) {
    match (entry) {
        ready(value) { core.show(*value == out); }
        unavailable { core.show(out == 0); }
    }
}
%%end"#).unwrap();
        let proof = &prepared.typed_proof_bindings()[0];
        let [step] = &proof.plan.as_ref().unwrap().steps[..] else { panic!("expected case split") };
        let PreparedProofRule::Match { arms, .. } = &step.rule else { panic!("expected prepared match") };
        let ready = &arms[0];
        assert_eq!(ready.access, Some(crate::scalar::ScalarReferenceMutability::Shared));
        let [step] = &ready.steps[..] else { panic!("expected case step") };
        let PreparedProofRule::Show(term) = step.rule else { panic!("expected case claim") };
        let ProofTypedForm::Apply { operands, .. } = &proof.terms[term].graph.form else { panic!("expected equality") };
        let ProofTypedForm::Dereference { pointer, .. } = &operands[0].form else { panic!("expected a typed borrowed payload") };
        assert!(matches!(pointer.form, ProofTypedForm::Bound(PreparedProofInput::MatchPayload { arm, position: 0 }) if arm == ready.span));
    }

    #[test]
    fn output_names_are_not_entry_values_and_proof_use_arguments_are_typed() {
        for body in [
            "proof bad for echo(input) -> (output) ensures (core.old(output) == input) {}",
            "proof bad for echo(input) -> (output) ensures (true) { core.use(bad(false)); }",
        ] {
            let text = format!("%%start\nu8(u8) echo = fn(value) {{ value }};\n{body}\n%%end");
            assert!(prepare_text(&text).is_err(), "{body}");
        }
    }

    #[test]
    fn prepare_retains_proof_declaration_outside_executable_module_items() {
        let source = SourceIdentity::new("proj".into(), "pkg".into(), "main.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), r#"%%start
u8(u8) clamp = fn(value) { if (value > 10) { 10 } else { value } };
proof bounded
    for clamp(input) -> (output)
    where (input <= 10)
    forall (u64 index where index < 4)
    ensures (output == input)
    decreases (input, input)
{
    if (input <= 10) { core.show(output == input); }
}
%%end"#.into(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let declarations = derive_scalar_declarations_from_cst(parsed.result.canonical_cst());
        let prepared = prepare_scalar_project(
            vec![(declarations, Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap();
        assert_eq!(prepared.project().modules[0].items.len(), 1);
        let [proof] = prepared.proof_declarations() else { panic!("expected one proof") };
        assert_eq!(proof.name, "bounded");
        assert_eq!(proof.target.member, "clamp");
        assert_eq!(proof.inputs, ["input"]);
        assert_eq!(proof.outputs, ["output"]);
        assert_eq!(proof.quantified[0].name, "index");
        assert_eq!(proof.decreases.len(), 2);
        let [step] = proof.steps.as_slice() else { panic!("expected one case split") };
        assert!(matches!(step.operation, ProofSyntaxOperation::If { .. }));
        let [binding] = prepared.typed_proof_bindings() else { panic!("expected one typed proof binding") };
        assert_eq!(binding.inputs, [ScalarType::U8]);
        assert_eq!(binding.outputs, [ScalarType::U8]);
        assert_eq!(proof.conclusion.syntax().text().to_string(), "output == input");
        assert!(proof.body.span().start > proof.conclusion.span().end);
    }
}
