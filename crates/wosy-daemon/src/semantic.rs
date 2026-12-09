//! Storage boundary for Prepare facts. This module consumes recorded reads
//! from the real compiler, never reinterprets ASTs or makes proof decisions.

use crate::graph::{Edge, EdgeKind, Error, Node, NodeKind};
use serde::{Deserialize, Serialize};
use wosy_compiler::{
    PreparedScalarProject, SemanticInstanceId, SemanticLookup, SemanticOccurrenceId, SemanticQuery,
    SemanticReads, SemanticReceipt, SemanticTemplateId, SEMANTIC_QUERY_CONTRACT,
};

/// A scope that some compiler producer has authenticated from its live Prepare.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Subject {
    Callable(SemanticTemplateId),
    Instance(SemanticInstanceId),
    Occurrence(SemanticOccurrenceId),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Observation {
    read: SemanticReceipt,
    site: Option<SemanticOccurrenceId>,
}

impl Observation {
    /// For a snapshot-relative observation, pass the live occurrence identity
    /// established from the producer's snapshot lineage. The same ordinal
    /// and equal result bytes are not sufficient evidence.
    pub fn new(read: SemanticReceipt, site: Option<SemanticOccurrenceId>) -> Result<Self, Error> {
        // Only explicitly stable addresses may omit an anchor. New
        // compiler query variants must not become reusable by default.
        let is_positional = !matches!(
            &read.query,
            SemanticQuery::ModuleMember { .. }
                | SemanticQuery::OrdinaryBody(_)
                | SemanticQuery::ModuleInitialization(_)
                | SemanticQuery::CallableTemplates(_)
                | SemanticQuery::InitializationSteps(_)
                | SemanticQuery::NamespaceTarget { .. }
                | SemanticQuery::TargetLayout(_)
                | SemanticQuery::NominalDefinition(_)
                | SemanticQuery::NominalLayout(_)
        );
        if is_positional && site.is_none() {
            return Err(Error::Invalid("snapshot-relative read has no occurrence anchor"));
        }
        if read.contract != SEMANTIC_QUERY_CONTRACT || !usable(&read) {
            return Err(Error::Invalid("read cannot be compared across snapshots"));
        }
        Ok(Self { read, site })
    }

    /// A genuine absent lookup may be retained; comparing two unavailable
    /// lookups never makes a valid reusable observation.
    pub fn unchanged(&self, current: &Observation) -> bool {
        self.site == current.site
            && self.read.contract == SEMANTIC_QUERY_CONTRACT
            && usable(&self.read)
            && self.read == current.read
    }

    pub fn as_node(&self) -> Result<Node, Error> {
        Node::new(NodeKind::ReadReceipt, serde_json::to_vec(self)?, Vec::new())
    }
}

fn usable(read: &SemanticReceipt) -> bool {
    matches!(&read.result, SemanticLookup::Found(_) | SemanticLookup::Absent)
}

/// Capture the entire session, including auxiliary reads that Prepare records
/// automatically (such as the live set of candidates for a direct invocation).
pub fn capture(
    reads: &SemanticReads,
    mut locate: impl FnMut(&SemanticQuery) -> Option<SemanticOccurrenceId>,
) -> Result<Vec<Observation>, Error> {
    reads.receipts().map(|read| {
        let site = locate(&read.query);
        Observation::new(read, site)
    }).collect()
}

/// Validate a persisted session against the current live Prepare. Additional
/// candidate reads triggered by a new binding prevent equality as well.
pub fn revalidate(
    prepared: &PreparedScalarProject,
    previous: &[Observation],
    locate: impl FnMut(&SemanticQuery) -> Option<SemanticOccurrenceId>,
) -> Result<bool, Error> {
    let mut reader = prepared.semantic_queries();
    for old in previous { reader.read(old.read.query.clone()); }
    let current = match capture(&reader.finish(), locate) {
        Ok(rows) => rows,
        // Unavailable sites/read comparisons are ordinary derivation misses,
        // never evidence qualifying reuse or rejecting the user's program.
        Err(Error::Invalid(_)) => return Ok(false),
        Err(err) => return Err(err),
    };
    Ok(previous.len() == current.len() && previous.iter().zip(&current).all(|(a, b)| a.unchanged(b)))
}

/// Re-read only recorded addresses. The consumer still must compare or
/// re-establish every positional anchor using the *current* live snapshot.
pub fn reread(
    prepared: &PreparedScalarProject,
    previous: &Observation,
    current_site: Option<SemanticOccurrenceId>,
) -> Result<Observation, Error> {
    let mut reader = prepared.semantic_queries();
    let read = SemanticReceipt {
        contract: SEMANTIC_QUERY_CONTRACT,
        query: previous.read.query.clone(),
        result: reader.read(previous.read.query.clone()),
    };
    Observation::new(read, current_site)
}

#[derive(Serialize, Deserialize)]
struct Derivation {
    producer: [u8; 32],
    subject: Subject,
    value: Vec<u8>,
}

/// Return a producer-authored previous value only if the semantic version,
/// current attachment site, observed inputs and explicit context edges all
/// agree. The caller supplies only nodes from the authorized previous root.
pub fn reusable_value(
    previous: &Node,
    receipt_nodes: &[Node],
    kind: NodeKind,
    producer: [u8; 32],
    subject: &Subject,
    mut current_dependencies: Vec<Edge>,
    prepared: &PreparedScalarProject,
    locate: impl FnMut(&SemanticQuery) -> Option<SemanticOccurrenceId>,
) -> Result<Option<Vec<u8>>, Error> {
    if previous.kind() != kind { return Ok(None); }
    let stored: Derivation = serde_json::from_slice(previous.data())?;
    if stored.producer != producer || &stored.subject != subject { return Ok(None); }
    if current_dependencies.iter().any(|edge| edge.kind == EdgeKind::Uses) {
        return Err(Error::Invalid("receipt edges are supplied separately"));
    }
    current_dependencies.sort_unstable();
    if !previous.edges().iter().filter(|edge| edge.kind != EdgeKind::Uses).eq(current_dependencies.iter()) {
        return Ok(None);
    }
    let stored_reads: Vec<_> = previous.edges().iter().filter(|edge| edge.kind == EdgeKind::Uses).collect();
    if stored_reads.len() != receipt_nodes.len() { return Ok(None); }
    let mut observations = Vec::new();
    for (receipt, edge) in receipt_nodes.iter().zip(stored_reads) {
        if receipt.kind() != NodeKind::ReadReceipt || receipt.id()? != edge.to {
            return Ok(None);
        }
        observations.push(serde_json::from_slice(receipt.data())?);
    }
    Ok(revalidate(prepared, &observations, locate)?.then_some(stored.value))
}

/// A result and each of its observations become separate graph nodes, so two
/// consumers of one observation can share it and reach it via reverse edges.
/// Extra dependencies can reference other typed facts and contextual state.
pub fn encode_derivation(
    kind: NodeKind,
    producer: [u8; 32],
    subject: &Subject,
    canonical_value: &[u8],
    observations: &[Observation],
    mut dependencies: Vec<Edge>,
) -> Result<(Node, Vec<Node>), Error> {
    if dependencies.iter().any(|edge| edge.kind == EdgeKind::Uses) {
        return Err(Error::Invalid("explicit dependencies cannot use the receipt relation"));
    }
    let mut nodes = Vec::new();
    for (slot, observation) in observations.iter().enumerate() {
        let slot = u32::try_from(slot).map_err(|_| Error::Invalid("dependency index exceeds format"))?;
        let node = observation.as_node()?;
        dependencies.push(Edge { kind: EdgeKind::Uses, slot, to: node.id()? });
        nodes.push(node);
    }
    let data = serde_json::to_vec(&Derivation { producer, subject: subject.clone(), value: canonical_value.to_vec() })?;
    Ok((Node::new(kind, data, dependencies)?, nodes))
}
