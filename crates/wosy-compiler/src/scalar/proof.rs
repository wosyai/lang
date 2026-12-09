// Proofs are analysis-only; a declaration is never an executable item or an initializer.
use std::collections::HashSet;
use rowan::GreenNode;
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
    pub span: ByteSpan,
}

fn child(node: &CstNode, kind: SyntaxKind) -> CstNode {
    node.children().find(|child| child.kind() == kind).expect("canonical proof syntax")
}

fn names(node: &CstNode) -> impl Iterator<Item = String> + '_ {
    node.children()
        .filter(|child| child.kind() == SyntaxKind::Identifier)
        .map(|child| child.text().to_string())
}

fn expression(node: &CstNode) -> ProofFormattedNode {
    ProofFormattedNode::new(&child(node, SyntaxKind::Expression))
}

pub(super) fn lower_declaration(source: &SourceIdentity, node: &CstNode) -> ProofDeclaration {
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
    ProofDeclaration {
        source: source.clone(),
        name: names(node).next().expect("canonical proof name"),
        target: binding,
        inputs: names(&child(&target, SyntaxKind::ProofInputs)).collect(),
        outputs: names(&child(&target, SyntaxKind::ProofOutputs)).collect(),
        where_condition,
        quantified,
        conclusion: expression(&child(node, SyntaxKind::ProofEnsures)),
        decreases,
        body: ProofFormattedNode::new(&child(node, SyntaxKind::ProofBody)),
        span: byte_span(node),
    }
}

/// A proof names a callable binding, not a particular invocation or its
/// currently selected callable value. Verify against concrete selections at
/// Check time; the type positions come from the binding as seen by both clients.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedProofForBinding {
    pub module: SourceIdentity,
    pub external: Option<String>,
    pub member: String,
    pub inputs: Vec<ScalarType>,
    pub outputs: Vec<ScalarType>,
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
                ScalarItem::Binding(binding) if binding.name == target.member => Some(&binding.declared_type),
                _ => None,
            }).or_else(|| owner.inferred_storage.get(&target.member).map(|(_, ty)| ty))?;
            Some((&owner.source, None, ty))
        }
        Some(namespace) => {
            if let Some(binding) = owner.namespace_bindings.iter().find(|item| &item.binding == namespace) {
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

fn diagnostic(decl: &ProofDeclaration, span: ByteSpan, message: String) -> Diagnostic {
    Diagnostic {
        code: "B0003".into(),
        severity: DiagnosticSeverity::Error,
        labels: vec![DiagnosticLabel {
            kind: DiagnosticLabelKind::Primary,
            span: SourceSpan::new(decl.source.clone(), span),
            message: message.clone(),
        }],
        message,
        notes: Vec::new(),
    }
}

pub(super) fn resolve_headers(
    project: &ScalarProject,
    proofs: &[ProofDeclaration],
) -> Result<Vec<TypedProofForBinding>, Vec<Diagnostic>> {
    let mut seen_proofs = HashSet::new();
    let mut errors = Vec::new();
    let mut resolved = Vec::new();
    for decl in proofs {
        if !seen_proofs.insert((&decl.source, decl.name.as_str())) {
            errors.push(diagnostic(decl, decl.span, format!("duplicate proof {}", decl.name)));
        }
        let mut bound_names = HashSet::new();
        for (name, span) in decl.inputs.iter().chain(&decl.outputs)
            .map(|name| (name, decl.target.span))
            .chain(decl.quantified.iter().map(|quantifier| (&quantifier.name, quantifier.span)))
        {
            if !bound_names.insert(name.as_str()) {
                errors.push(diagnostic(decl, span, format!("duplicate proof binding {name}")));
            }
        }
        let found = project.modules.iter().find(|module| module.source == decl.source)
            .and_then(|owner| signature(project, owner, &decl.target));
        let Some((module, external, ScalarType::Callable { parameters, outputs })) = found else {
            errors.push(diagnostic(decl, decl.target.span, format!(
                "proof {} must name a callable binding", decl.name,
            )));
            continue;
        };
        let output_types: Vec<_> = outputs.outputs.iter().map(|output| output.ty.clone()).collect();
        // A unit-returning function has no proof output position. A tuple with
        // multiple outputs retains every declared position, including unit.
        let output_types = if output_types.as_slice() == [ScalarType::Unit] {
            Vec::new()
        } else {
            output_types
        };
        if parameters.len() != decl.inputs.len() || output_types.len() != decl.outputs.len() {
            errors.push(diagnostic(decl, decl.target.span, format!(
                "proof {} binds {} inputs and {} outputs; callable requires {} inputs and {} outputs",
                decl.name, decl.inputs.len(), decl.outputs.len(), parameters.len(), output_types.len(),
            )));
        }
        resolved.push(TypedProofForBinding {
            module: module.clone(), external, member: decl.target.member.clone(),
            inputs: parameters.clone(), outputs: output_types,
        });
    }
    if errors.is_empty() { Ok(resolved) } else { Err(errors) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{derive_scalar_declarations_from_cst, prepare_scalar_project, ScalarPreparationInputs, ScalarTargetLayout};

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
    decreases (input, index)
{
    core.show(output == input);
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
        let [binding] = prepared.typed_proof_bindings() else { panic!("expected one typed proof binding") };
        assert_eq!(binding.inputs, [ScalarType::U8]);
        assert_eq!(binding.outputs, [ScalarType::U8]);
        assert_eq!(proof.conclusion.syntax().text().to_string(), "output == input");
        assert!(proof.body.span().start > proof.conclusion.span().end);
    }
}
