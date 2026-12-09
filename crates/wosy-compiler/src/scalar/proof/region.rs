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

/// The transient syntax and its occurrence typing travel together until the
/// single project resolution pass. The expression Vec retains its allocation.
pub(in crate::scalar) struct ProofRegionSeed {
    pub(in crate::scalar) parameters: Vec<PreparedProofInput>,
    pub(in crate::scalar) names: Vec<String>,
    pub(in crate::scalar) name_spans: Vec<ByteSpan>,
    pub(in crate::scalar) signature: ScalarType,
    pub(in crate::scalar) span: ByteSpan,
    pub(in crate::scalar) body: ScalarBlock,
    pub(in crate::scalar) occurrence: inference::PreparationOccurrenceTyping,
    pub(in crate::scalar) assignments: inference::ScalarAssignmentTyping,
}

pub(in crate::scalar) type ProofRegionSeeds = Vec<Vec<Option<ProofRegionSeed>>>;
pub(in crate::scalar) type PreparedProofRegions = Vec<Vec<Option<PreparedProofRegion>>>;
