//! Check-only regions built by the ordinary Prepare expression walk.
use super::super::*;
use super::ProofLogicalBinding;

/// Slot-to-observation mapping. These select proof bindings, not names in the
/// runtime caller's environment and not executable arguments on an artifact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PreparedProofInput {
    CallInput(usize),
    CallOutput(usize),
    Universal(usize),
    Existential(ByteSpan),
    MatchPayload { arm: ByteSpan, position: usize },
    Logical(ProofLogicalBinding),
    RewriteHole,
}

pub(in crate::scalar) struct PreparedProofRegion {
    pub(in crate::scalar) parameters: Vec<PreparedProofInput>,
    pub(in crate::scalar) calls: reference::FunctionCallSites,
}
