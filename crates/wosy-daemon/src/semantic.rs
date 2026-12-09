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
    let current = capture(&reader.finish(), locate)?;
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

/// A result and each of its observations become separate graph nodes, so two
/// consumers of one observation can share it and reach it via reverse edges.
/// Extra dependencies can reference other typed facts and contextual state.
pub fn encode_derivation(
    kind: NodeKind,
    subject: &Subject,
    canonical_value: &[u8],
    observations: &[Observation],
    mut dependencies: Vec<Edge>,
) -> Result<(Node, Vec<Node>), Error> {
    #[derive(Serialize)]
    struct Derivation<'a> {
        subject: &'a Subject,
        value: &'a [u8],
    }
    let mut nodes = Vec::new();
    for (slot, observation) in observations.iter().enumerate() {
        let slot = u32::try_from(slot).map_err(|_| Error::Invalid("dependency index exceeds format"))?;
        let node = observation.as_node()?;
        dependencies.push(Edge { kind: EdgeKind::Uses, slot, to: node.id()? });
        nodes.push(node);
    }
    let data = serde_json::to_vec(&Derivation { subject, value: canonical_value })?;
    Ok((Node::new(kind, data, dependencies)?, nodes))
}
