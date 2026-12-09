// Proofs are analysis-only; a declaration is never an executable item or an initializer.
use rowan::GreenNode;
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
    let binding = if let Some(path) = target.children().find(|child| child.kind() == SyntaxKind::QualifiedMember) {
        let mut path_names = names(&path);
        let namespace = path_names.next().expect("canonical proof namespace");
        let member = path_names.next().expect("canonical proof member");
        ProofForBinding { namespace: Some(namespace), member, span: byte_span(&path) }
    } else {
        let ident = child(&target, SyntaxKind::Identifier);
        ProofForBinding { namespace: None, member: ident.text().to_string(), span: byte_span(&ident) }
    };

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
        assert_eq!(proof.conclusion.syntax().text().to_string(), "output == input");
        assert!(proof.body.span().start > proof.conclusion.span().end);
    }
}
