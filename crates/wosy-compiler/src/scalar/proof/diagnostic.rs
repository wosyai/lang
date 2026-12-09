//! Construct the public diagnostic only from a refined failed obligation.
//! Open symbolic exploration has no representation in this interface.

use super::ProofDeclaration;
use crate::{Diagnostic, DiagnosticLabel, DiagnosticLabelKind, DiagnosticSeverity, SourceSpan};
use wosy_syntax::ByteSpan;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RefutedProofObligation<'a> {
    pub goal_or_step: ByteSpan,
    pub explanation: &'a str,
    pub call_site: Option<SourceSpan>,
    pub context: &'a str,
}

pub fn proof_obligation_diagnostic(
    declaration: &ProofDeclaration,
    failure: RefutedProofObligation<'_>,
) -> Diagnostic {
    let mut labels = vec![DiagnosticLabel {
        kind: DiagnosticLabelKind::Primary,
        span: SourceSpan::new(declaration.source.clone(), failure.goal_or_step),
        message: failure.explanation.into(),
    }];
    if failure.goal_or_step != declaration.span {
        labels.push(DiagnosticLabel {
            kind: DiagnosticLabelKind::Secondary,
            span: SourceSpan::new(declaration.source.clone(), declaration.span),
            message: format!("proof {} is declared here", declaration.name),
        });
    }
    if let Some(call) = failure.call_site {
        labels.push(DiagnosticLabel {
            kind: DiagnosticLabelKind::Secondary,
            span: call,
            message: "applicable call context".into(),
        });
    }
    Diagnostic {
        code: "C0001".into(),
        severity: DiagnosticSeverity::Error,
        message: format!("could not establish proof {}", declaration.name),
        labels,
        notes: vec![failure.context.into()],
    }
}
