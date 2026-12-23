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

#[derive(PartialEq)]
pub(in crate::scalar) struct PreparedProofRegion {
    pub(in crate::scalar) parameters: Vec<PreparedProofInput>,
    pub(in crate::scalar) calls: reference::FunctionCallSites,
    pub(in crate::scalar) captures: Option<PreparedProofCaptures>,
}

#[derive(PartialEq)]
pub(in crate::scalar) struct PreparedProofCaptures {
    pub(in crate::scalar) parent_term: usize,
    pub(in crate::scalar) closure_path: Vec<SemanticClosureSite>,
    // One source slot for each cell in the canonical callable inventory.
    // An unresolved selection never falls back to its source name.
    pub(in crate::scalar) sources: Vec<Option<SemanticStorageFact>>,
    // Positional inputs of the type checker's requested proof scope,
    // mapped to the same canonical ordered capture inventory.
    pub(in crate::scalar) lexical_capture_slots: Vec<Option<usize>>,
}

/// The transient syntax and its occurrence typing travel together until the
/// single project resolution pass. The expression Vec retains its allocation.
pub(in crate::scalar) struct ProofRegionSeed {
    /// Prepared lexical parent of an existential clause. This ties
    /// captures to one proof demand occurrence, never to a runtime name.
    pub(in crate::scalar) enclosing_proof: Option<ByteSpan>,
    pub(in crate::scalar) parameters: Vec<PreparedProofInput>,
    pub(in crate::scalar) names: Vec<String>,
    pub(in crate::scalar) name_spans: Vec<ByteSpan>,
    pub(in crate::scalar) signature: ScalarType,
    pub(in crate::scalar) span: ByteSpan,
    pub(in crate::scalar) body: ScalarBlock,
    pub(in crate::scalar) occurrence: inference::PreparationOccurrenceTyping,
    pub(in crate::scalar) assignments: inference::ScalarAssignmentTyping,
}

pub(in crate::scalar) type ProofRegionSeeds = Vec<Vec<Vec<Option<ProofRegionSeed>>>>;
pub(in crate::scalar) type ProofRegionTable = std::sync::Arc<[Option<PreparedProofRegion>]>;
pub(in crate::scalar) type PreparedProofRegions = Vec<ProofRegionTable>;
