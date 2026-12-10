//! Semantic membership of checks attached to a module callable.
//! Structural rows ignore locations and trivia; they never stand for a
//! verified proof or a cache key for a dynamic application.
use super::super::SemanticModuleId;
use super::{PreparedProofSelector, ProofDeclaration, ProofFormattedNode};
use wosy_syntax::SyntaxKind;

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct SemanticProofAttachment {
    pub module: SemanticModuleId,
    pub name: String,
    pub external: Option<String>,
    pub inputs: Vec<String>,
    pub outputs: Vec<String>,
    pub applicability: Option<Vec<ProofSyntaxAtom>>,
    pub quantified: Vec<ProofQuantifierAttachment>,
    pub conclusion: Vec<ProofSyntaxAtom>,
    pub decreases: Vec<Vec<ProofSyntaxAtom>>,
    pub steps: Vec<ProofSyntaxAtom>,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ProofQuantifierAttachment {
    pub name: String,
    pub domain_type: Vec<ProofSyntaxAtom>,
    pub applicability: Option<Vec<ProofSyntaxAtom>>,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum ProofSyntaxAtom {
    Enter(SyntaxKind),
    Token(SyntaxKind, String),
    Leave,
}

impl SemanticProofAttachment {
    pub(in crate::scalar) fn from_prepared(declaration: &ProofDeclaration, selector: &PreparedProofSelector) -> Self {
        Self {
            module: (&declaration.source).into(),
            name: declaration.name.clone(),
            external: selector.external.clone(),
            inputs: declaration.inputs.clone(),
            outputs: declaration.outputs.clone(),
            applicability: declaration.where_condition.as_ref().map(shape),
            quantified: declaration.quantified.iter().map(|binder| ProofQuantifierAttachment {
                name: binder.name.clone(),
                domain_type: shape(&binder.syntax_type),
                applicability: binder.where_condition.as_ref().map(shape),
            }).collect(),
            conclusion: shape(&declaration.conclusion),
            decreases: declaration.decreases.iter().map(shape).collect(),
            steps: shape(&declaration.body),
        }
    }
}

fn shape(term: &ProofFormattedNode) -> Vec<ProofSyntaxAtom> {
    use rowan::{NodeOrToken, WalkEvent};
    term.syntax().preorder_with_tokens().filter_map(|event| match event {
        WalkEvent::Enter(NodeOrToken::Node(node)) => Some(ProofSyntaxAtom::Enter(node.kind())),
        WalkEvent::Leave(NodeOrToken::Node(_)) => Some(ProofSyntaxAtom::Leave),
        WalkEvent::Enter(NodeOrToken::Token(token)) if !matches!(token.kind(),
            SyntaxKind::Whitespace | SyntaxKind::LineEnding | SyntaxKind::Indentation | SyntaxKind::TypedComment) =>
        {
            Some(ProofSyntaxAtom::Token(token.kind(), token.text().to_owned()))
        }
        _ => None,
    }).collect()
}
