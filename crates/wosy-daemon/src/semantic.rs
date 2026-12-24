//! Storage boundary for Prepare facts. This module consumes recorded reads
//! from the real compiler, never reinterprets ASTs or makes proof decisions.

use crate::graph::{Edge, EdgeKind, Error, Node, NodeId, NodeKind, RevisionEvent};
use serde::{de::DeserializeOwned, Deserialize, Serialize};
use wosy_compiler::{
    PreparedScalarProject, SemanticFact, SemanticInstanceId, SemanticLookup, SemanticOccurrenceId, SemanticQuery,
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

#[derive(Serialize, Deserialize)]
struct ReadIdentity {
    query: SemanticQuery,
    contract: u32,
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

    /// Only these addressed results are independently meaningful outside
    /// the producer's occurrence context. An anchor never upgrades a
    /// snapshot-relative fact into a portable value by itself.
    fn nominal_only(&self) -> bool {
        use SemanticFact as F;
        use SemanticLookup::{Absent, Found};
        use SemanticQuery as Q;
        self.site.is_none() && matches!((&self.read.query, &self.read.result),
            (Q::ModuleMember { .. }, Found(F::MemberType(_)) | Absent)
            | (Q::NamespaceTarget { .. }, Found(F::NamespaceTarget(_)) | Absent)
            | (Q::TargetLayout(_), Found(F::TargetLayout(_)) | Absent)
            | (Q::NominalDefinition(_), Found(F::Definition(_)) | Absent)
            | (Q::NominalLayout(_), Found(F::Layout(_)) | Absent)
        )
    }

    fn graph_nodes(&self) -> Result<(Node, Option<Node>), Error> {
        let identity = ReadIdentity {
            query: self.read.query.clone(), contract: self.read.contract, site: self.site.clone(),
        };
        let fact = match &self.read.result {
            SemanticLookup::Found(value) => Some(Node::new(
                NodeKind::PreparedFact, serde_json::to_vec(value)?, Vec::new(),
            )?),
            SemanticLookup::Absent => None,
            _ => return Err(Error::Invalid("cannot persist an unavailable semantic result")),
        };
        let edges = fact.as_ref().map(|node| -> Result<_, Error> {
            Ok(Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: node.id()? })
        }).transpose()?.into_iter().collect();
        Ok((Node::new(NodeKind::ReadReceipt, serde_json::to_vec(&identity)?, edges)?, fact))
    }

    fn from_graph(receipt: &Node, fact: Option<&Node>) -> Result<Self, Error> {
        let identity: ReadIdentity = serde_json::from_slice(receipt.data())?;
        let result = match (receipt.edges(), fact) {
            ([], None) => SemanticLookup::Absent,
            ([Edge { kind: EdgeKind::DerivedFrom, slot: 0, to }], Some(fact))
                if fact.kind() == NodeKind::PreparedFact && fact.id()? == *to =>
            {
                SemanticLookup::Found(serde_json::from_slice::<SemanticFact>(fact.data())?)
            }
            _ => return Err(Error::Invalid("typed semantic receipt value is not its own graph dependency")),
        };
        Self::new(SemanticReceipt { contract: identity.contract, query: identity.query, result }, identity.site)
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

/// A producer supplies its actual serde type, not pre-encoded bytes. The
/// schema names that contract within the typed node kind.
pub trait PersistedCompilerValue: Serialize + DeserializeOwned {
    const KIND: NodeKind;
    const SCHEMA: &'static str;
    /// Explicitly opt in only for a schema whose payload cannot contain
    /// source positions, frame/local slots, or snapshot-relative identities.
    const NOMINAL_ONLY: bool = false;
}

#[derive(Serialize, Deserialize)]
struct Derivation<T> {
    schema: String,
    producer: [u8; 32],
    subject: Subject,
    /// These receipts still carry snapshot-local references. A producer
    /// must normalize all embedded references before allowing real
    /// cross-context reuse, not merely translate each query's ordinal.
    occurrence_context: RevisionEvent,
    value: T,
}

/// Return a producer-authored previous value only if the semantic version,
/// current attachment site, observed inputs and explicit context edges all
/// agree. The caller supplies only nodes from the authorized previous root.
fn reusable_value<T: PersistedCompilerValue>(
    previous: &Node,
    receipt_nodes: &[(Node, Option<Node>)],
    producer: [u8; 32],
    subject: &Subject,
    occurrence_context: RevisionEvent,
    mut current_dependencies: Vec<Edge>,
    prepared: &PreparedScalarProject,
    locate: impl FnMut(&SemanticQuery) -> Option<SemanticOccurrenceId>,
) -> Result<Option<T>, Error> {
    if previous.kind() != T::KIND { return Ok(None); }
    // Inspect envelope identities without decoding a potentially incompatible
    // producer value. Typed decoding occurs only after actual revalidation.
    #[derive(Deserialize)]
    struct Header {
        schema: String,
        producer: [u8; 32],
        subject: Subject,
        occurrence_context: RevisionEvent,
    }
    let stored: Header = serde_json::from_slice(previous.data())?;
    if stored.schema != T::SCHEMA || stored.producer != producer || &stored.subject != subject {
        return Ok(None);
    }
    let different_context = stored.occurrence_context != occurrence_context;
    if different_context && (!T::NOMINAL_ONLY || matches!(subject, Subject::Occurrence(_))) {
        return Ok(None);
    }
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
    for ((receipt, fact), edge) in receipt_nodes.iter().zip(stored_reads) {
        if receipt.kind() != NodeKind::ReadReceipt || receipt.id()? != edge.to {
            return Ok(None);
        }
        observations.push(Observation::from_graph(receipt, fact.as_ref())?);
    }
    if different_context && (observations.is_empty() || !observations.iter().all(Observation::nominal_only)) {
        return Ok(None);
    }
    if !revalidate(prepared, &observations, locate)? { return Ok(None); }
    let verified: Derivation<T> = serde_json::from_slice(previous.data())?;
    Ok(Some(verified.value))
}

/// Select a prior result with its evidence from a retained snapshot. The
/// producer owns the path and context; the transport cannot select query
/// results or dictate that a stale result has been verified. The caller
/// materializes the current Prepare before opening a shared prior graph read.
/// A cold kernel is a miss, not a reason to take a nested graph barrier.
pub fn reuse_at<T: PersistedCompilerValue>(
    prior: &crate::graph::GraphRead<'_>,
    role: crate::graph::RootKind,
    path: &[(EdgeKind, u32)],
    producer: [u8; 32],
    subject: &Subject,
    context: Vec<Edge>,
    prepared: &crate::prepare::PreparedRevision,
    locate: impl FnMut(&SemanticQuery) -> Option<SemanticOccurrenceId>,
) -> Result<Option<T>, Error> {
    let Some(typed) = prepared.resident_typed() else { return Ok(None); };
    let Some((candidate, receipts)) = prior.selected_evidence(role, path)? else { return Ok(None); };
    reusable_value(&candidate, &receipts, producer, subject, prepared.occurrence_context,
        context, typed, locate)
}

/// A result and each of its observations become separate graph nodes, so two
/// consumers of one observation can share it and reach it via reverse edges.
/// Extra dependencies can reference other typed facts and contextual state.
pub fn encode_derivation<T: PersistedCompilerValue>(
    producer: [u8; 32],
    subject: &Subject,
    prepared: &crate::prepare::PreparedRevision,
    value: &T,
    observations: &[Observation],
    mut dependencies: Vec<Edge>,
) -> Result<(Node, Vec<Node>), Error> {
    if observations.is_empty() && dependencies.is_empty() {
        return Err(Error::Invalid("derived semantic output requires an observed compiler input"));
    }
    if T::NOMINAL_ONLY && (matches!(subject, Subject::Occurrence(_)) || observations.is_empty()
        || !observations.iter().all(Observation::nominal_only))
    {
        return Err(Error::Invalid("portable semantic output requires only nominal typed read evidence"));
    }
    if dependencies.iter().any(|edge| edge.kind == EdgeKind::Uses) {
        return Err(Error::Invalid("explicit dependencies cannot use the receipt relation"));
    }
    let nodes = encode_observations(observations, &mut dependencies)?;
    let data = serde_json::to_vec(&Derivation {
        schema: T::SCHEMA.to_owned(), producer, subject: subject.clone(),
        occurrence_context: prepared.occurrence_context, value,
    })?;
    Ok((Node::new(T::KIND, data, dependencies)?, nodes))
}

fn encode_observations(observations: &[Observation], dependencies: &mut Vec<Edge>) -> Result<Vec<Node>, Error> {
    let mut nodes = Vec::with_capacity(observations.len());
    let mut facts = std::collections::BTreeMap::new();
    for (slot, observation) in observations.iter().enumerate() {
        let slot = u32::try_from(slot).map_err(|_| Error::Invalid("dependency index exceeds format"))?;
        let (receipt, fact) = observation.graph_nodes()?;
        dependencies.push(Edge { kind: EdgeKind::Uses, slot, to: receipt.id()? });
        if let Some(fact) = fact {
            let id = receipt.edge(EdgeKind::DerivedFrom, 0)
                .ok_or(Error::Invalid("typed fact missing its produced receipt edge"))?.to;
            facts.entry(id).or_insert(fact);
        }
        nodes.push(receipt);
    }
    nodes.extend(facts.into_values());
    Ok(nodes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use wosy_compiler::{
        derive_scalar_declarations_from_cst, prepare_scalar_project, ScalarPreparationInputs,
        ScalarTargetLayout, SemanticBodyId, SemanticModuleId, SemanticRevision,
    };
    use wosy_syntax::{parse, SourceIdentity};

    fn prepared(text: &str, rev: &str) -> (PreparedScalarProject, SemanticModuleId) {
        let source = SourceIdentity::new("p".to_owned(), "main".to_owned(), "main.w".to_owned(), rev.to_owned());
        let module = SemanticModuleId::from(&source);
        let parse = parse(source.clone(), format!("%%start\n{text}\n%%end\n"), &[]);
        assert!(parse.errors.is_empty());
        let declarations = derive_scalar_declarations_from_cst(parse.canonical_cst());
        let output = prepare_scalar_project(
            vec![(declarations, Vec::new())], vec![source],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap();
        (output, module)
    }

    #[test]
    fn equal_compiler_fact_is_shared_without_collapsing_its_receipts() {
        let (prepared, module) = prepared("u8 left = 1; u8 right = 2;", "two-members");
        let mut session = prepared.semantic_queries();
        for name in ["left", "right"] {
            let observed = session.read(SemanticQuery::ModuleMember { module: module.clone(), name: name.into() });
            assert!(matches!(observed, SemanticLookup::Found(SemanticFact::MemberType(_))));
        }
        let observations = capture(&session.finish(), |_| None).unwrap();
        let (a, fact_a) = observations[0].graph_nodes().unwrap();
        let (b, fact_b) = observations[1].graph_nodes().unwrap();
        assert_ne!(a.id().unwrap(), b.id().unwrap());
        assert_eq!(fact_a.as_ref().unwrap().id().unwrap(), fact_b.as_ref().unwrap().id().unwrap());
        let round_trip = Observation::from_graph(&a, fact_a.as_ref()).unwrap();
        assert_eq!(round_trip, observations[0]);
        let mut edges = Vec::new();
        let nodes = encode_observations(&observations, &mut edges).unwrap();
        assert_eq!(nodes.len(), 3, "two receipts plus only one fact in the prepared write batch");
        assert_eq!(nodes.iter().filter(|node| node.kind() == NodeKind::PreparedFact).count(), 1);
        assert_eq!(edges.len(), 2);
        assert_ne!(edges[0].to, edges[1].to);
    }

    #[test]
    fn real_prepare_negative_lookup_is_invalidated_by_new_declaration() {
        let (first, module) = prepared("u8 value = 7;", "first");
        let (after, _) = prepared("u8 value = 7; u8 added = 8;", "after");
        let key = SemanticQuery::ModuleMember { module, name: "added".to_owned() };
        let mut session = first.semantic_queries();
        assert_eq!(session.read(key), SemanticLookup::Absent);
        let reads = capture(&session.finish(), |_| None).unwrap();
        assert!(revalidate(&first, &reads, |_| None).unwrap());
        assert!(!revalidate(&after, &reads, |_| None).unwrap());
    }

    #[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
    struct SignaturePolicy(wosy_compiler::SemanticType);

    impl PersistedCompilerValue for SignaturePolicy {
        const KIND: NodeKind = NodeKind::PreparedFact;
        const SCHEMA: &'static str = "fixture:nominal-signature-policy-v1";
        const NOMINAL_ONLY: bool = true;
    }

    #[test]
    fn nominal_producer_reuses_equal_inputs_after_unrelated_edit_not_after_selected_type_changes() {
        let (first, module) = prepared("i32() stable = fn { 42 }; u8 other = 1;", "first");
        let (later, _) = prepared("i32() stable = fn { 42 }; u8 other = 7;", "unrelated");
        let (changed, _) = prepared("i32() stable = fn { 42 }; bool other = true;", "member-type");
        let id = SemanticBodyId { module: module.clone(), name: "stable".into() };
        let SemanticLookup::Found(body) = first.semantic_ordinary_body(&id).result else { panic!("stable callable"); };
        let subject = Subject::Callable(body.template_id().unwrap().clone());
        let mut observations = first.semantic_queries();
        let SemanticLookup::Found(SemanticFact::MemberType(ty)) =
            observations.read(SemanticQuery::ModuleMember { module, name: "other".into() })
        else { panic!("nominal observation"); };
        let observations = capture(&observations.finish(), |_| None).unwrap();
        let (receipt, fact) = observations[0].graph_nodes().unwrap();
        let producer = [1; 32];
        let before = RevisionEvent::from_producer_event([4; 32]);
        let after = RevisionEvent::from_producer_event([5; 32]);
        let value = SignaturePolicy(ty);
        let stored = Node::new(NodeKind::PreparedFact, serde_json::to_vec(&Derivation {
            schema: SignaturePolicy::SCHEMA.into(), producer, subject: subject.clone(),
            occurrence_context: before, value: &value,
        }).unwrap(), vec![Edge { kind: EdgeKind::Uses, slot: 0, to: receipt.id().unwrap() }]).unwrap();
        let receipts = [(receipt, fact)];
        let reuse = |candidate: &PreparedScalarProject| reusable_value::<SignaturePolicy>(
            &stored, &receipts, producer, &subject, after, vec![], candidate, |_| None,
        ).unwrap();
        assert_eq!(reuse(&later), Some(value));
        assert_eq!(reuse(&changed), None);
    }

    #[test]
    fn restored_source_bytes_do_not_authenticate_an_unproven_site() {
        let (first, module) = prepared("i32() f = fn { 42 };", "same-bytes");
        let (later, _) = prepared("i32() f = fn { 42 };", "same-bytes");
        let id = SemanticBodyId { module, name: "f".to_owned() };
        let SemanticLookup::Found(before) = first.semantic_ordinary_body(&id).result
            else { panic!("missing function") };
        let SemanticLookup::Found(after) = later.semantic_ordinary_body(&id).result
            else { panic!("missing function") };
        let occurrence = before.occurrences().next().unwrap();
        let template = before.template_id().cloned().unwrap();
        let before_lineage = before.snapshot(SemanticRevision { lineage: "worktree".into(), event: 1 }, None);
        let after_lineage = after.snapshot(SemanticRevision { lineage: "worktree".into(), event: 3 },
            Some(&before_lineage));
        let a = before_lineage.occurrence_id(occurrence.ordinal).unwrap();
        let b = after_lineage.occurrence_id(occurrence.ordinal).unwrap();
        assert_ne!(a, b);
        let mut session = first.semantic_queries();
        let key = SemanticQuery::Operation { root: template.into(), ordinal: occurrence.ordinal };
        assert!(matches!(session.read(key), SemanticLookup::Found(_)));
        let observations = capture(&session.finish(), |_| Some(a.clone())).unwrap();
        assert!(!revalidate(&later, &observations, |_| Some(b.clone())).unwrap());
    }
}

/// Exact context evidence from a live canonical producer session. Positional
/// facts are linked to that Prepare, not exported as timeless promises.
pub struct LiveReceipts {
    pub root: NodeId,
    pub nodes: Vec<Node>,
}

const LIVE_RECEIPT_SCHEMA: &str = "live-prepare-receipt-v1";
const LIVE_SET_SCHEMA: &str = "live-prepare-receipt-set-v1";

#[derive(Serialize, Deserialize)]
enum LiveReadStatus {
    Fact,
    Absent,
    Ambiguous,
    Unavailable,
}

/// Historical observation, not a live read set or a reusable derivation.
/// Decoding accepts nodes already supplied by the graph reader and performs
/// no graph lookup or execution.
#[derive(Debug, Eq, PartialEq)]
pub struct RecordedPrepareRead {
    pub context: RevisionEvent,
    pub preparation: NodeId,
    pub query: SemanticQuery,
    pub result: SemanticLookup<SemanticFact>,
}

impl RecordedPrepareRead {
    pub fn from_nodes(receipt: &Node, fact: Option<&Node>) -> Result<Self, Error> {
        if receipt.kind() != NodeKind::ReadReceipt { return Err(Error::Invalid("expected live Prepare receipt")); }
        let (schema, context, contract, query, status): (&str, _, u32, _, LiveReadStatus) =
            serde_json::from_slice(receipt.data())?;
        if schema != LIVE_RECEIPT_SCHEMA || contract != SEMANTIC_QUERY_CONTRACT {
            return Err(Error::Invalid("unknown live Prepare receipt format"));
        }
        let Some(about) = receipt.edge(EdgeKind::About, 0) else {
            return Err(Error::Invalid("recorded Prepare receipt has no source Prepare"));
        };
        let result = match (status, fact) {
            (LiveReadStatus::Fact, Some(node)) if node.kind() == NodeKind::PreparedFact
                && node.edges().is_empty() && receipt.edges().len() == 2
                && receipt.edge(EdgeKind::DerivedFrom, 0).map(|edge| edge.to) == Some(node.id()?) =>
                SemanticLookup::Found(serde_json::from_slice(node.data())?),
            (LiveReadStatus::Absent, None) if receipt.edges().len() == 1 => SemanticLookup::Absent,
            (LiveReadStatus::Ambiguous, None) if receipt.edges().len() == 1 => SemanticLookup::AmbiguousModule,
            (LiveReadStatus::Unavailable, None) if receipt.edges().len() == 1 => SemanticLookup::Unavailable,
            _ => return Err(Error::Invalid("recorded lookup and linked Prepare fact do not match")),
        };
        Ok(Self { context, preparation: about.to, query, result })
    }
}

/// Read the complete, ordered history of one observation session. All nodes
/// are supplied by its existing reader; this is not a graph lookup API.
pub struct RecordedPrepareReads {
    pub context: RevisionEvent,
    pub preparation: NodeId,
    pub reads: Vec<RecordedPrepareRead>,
}

/// A session can be decoded one linked receipt at a time without retaining
/// graph nodes or serialized fact payloads. It yields only a complete history.
pub struct RecordedSessionDecoder<'a> {
    members: &'a [Edge],
    archive: RecordedPrepareReads,
}

impl<'a> RecordedSessionDecoder<'a> {
    pub fn new(set: &'a Node) -> Result<Self, Error> {
        if set.kind() != NodeKind::Provenance { return Err(Error::Invalid("expected live Prepare receipt set")); }
        let (schema, context, preparation): (&str, RevisionEvent, NodeId) = serde_json::from_slice(set.data())?;
        if schema != LIVE_SET_SCHEMA || set.edge(EdgeKind::DerivedFrom, 0).map(|edge| edge.to) != Some(preparation) {
            return Err(Error::Invalid("recorded session has a different Prepare source"));
        }
        // Graph edges are canonicalized by kind and slot. Borrow just the
        // contiguous receipt edges instead of holding owned nodes.
        let edges = set.edges();
        let start = edges.partition_point(|edge| edge.kind < EdgeKind::Contains);
        let end = edges.partition_point(|edge| edge.kind <= EdgeKind::Contains);
        let members = &edges[start..end];
        if members.len() + 1 != edges.len() {
            return Err(Error::Invalid("recorded session has an unrelated edge"));
        }
        Ok(Self { members, archive: RecordedPrepareReads {
            context, preparation, reads: Vec::with_capacity(members.len()),
        } })
    }

    pub fn push(&mut self, receipt: &Node, fact: Option<&Node>) -> Result<(), Error> {
        let slot = self.archive.reads.len();
        let Some(edge) = self.members.get(slot) else {
            return Err(Error::Invalid("recorded session has extra reads"));
        };
        if edge.slot as usize != slot || edge.to != receipt.id()? {
            return Err(Error::Invalid("recorded session has a different read at this slot"));
        }
        let row = RecordedPrepareRead::from_nodes(receipt, fact)?;
        if row.context != self.archive.context || row.preparation != self.archive.preparation {
            return Err(Error::Invalid("recorded read belongs to a different session"));
        }
        self.archive.reads.push(row);
        Ok(())
    }

    pub fn finish(self) -> Result<RecordedPrepareReads, Error> {
        if self.archive.reads.len() != self.members.len() {
            return Err(Error::Invalid("recorded session lacks a read"));
        }
        Ok(self.archive)
    }
}

impl RecordedPrepareReads {
    pub fn from_nodes<'a>(
        set: &Node, members: impl IntoIterator<Item = (&'a Node, Option<&'a Node>)>,
    ) -> Result<Self, Error> {
        let mut decoder = RecordedSessionDecoder::new(set)?;
        for (receipt, fact) in members { decoder.push(receipt, fact)?; }
        decoder.finish()
    }
}

/// Record what the engine actually observed, including misses. These
/// receipts document a finalized projection; they are not accepted by
/// `reuse_at` as independently reusable evidence. That requires the live
/// consumer's occurrence anchors and matching context dependencies.
pub fn live_receipts(
    prepared: &crate::prepare::PreparedRevision, selected: &crate::graph::GraphRead<'_>, reads: &SemanticReads,
) -> Result<LiveReceipts, Error> {
    let typed = prepared.resident_typed().ok_or(Error::Invalid("live receipt Prepare must already be resident"))?;
    if !reads.belongs_to(typed) || selected.selected_root() != prepared.snapshot {
        return Err(Error::Invalid("live compilation evidence belongs to a different selected Prepare"));
    }
    let preparation_root = selected.component(crate::graph::RootKind::Preparation)?
        .ok_or(Error::Invalid("compiler evidence has no admitted Prepare root"))?.id()?;
    let mut nodes = Vec::new();
    let mut facts = std::collections::BTreeMap::new();
    let mut members = vec![Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: preparation_root }];
    for (slot, (query, lookup)) in reads.reads().enumerate() {
        let mut edges = vec![Edge { kind: EdgeKind::About, slot: 0, to: preparation_root }];
        let status = match lookup {
            SemanticLookup::Found(value) => {
                let fact = Node::new(NodeKind::PreparedFact, serde_json::to_vec(value)?, Vec::new())?;
                let id = fact.id()?;
                edges.push(Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: id });
                facts.entry(id).or_insert(fact);
                LiveReadStatus::Fact
            }
            SemanticLookup::Absent => LiveReadStatus::Absent,
            SemanticLookup::AmbiguousModule => LiveReadStatus::Ambiguous,
            SemanticLookup::Unavailable => LiveReadStatus::Unavailable,
        };
        let receipt = Node::new(NodeKind::ReadReceipt, serde_json::to_vec(&(
            LIVE_RECEIPT_SCHEMA, prepared.occurrence_context, SEMANTIC_QUERY_CONTRACT, query, status,
        ))?, edges)?;
        let slot = u32::try_from(slot).map_err(|_| Error::Invalid("read set member exceeds format"))?;
        members.push(Edge { kind: EdgeKind::Contains, slot, to: receipt.id()? });
        nodes.push(receipt);
    }
    let set = Node::new(NodeKind::Provenance, serde_json::to_vec(&(
        LIVE_SET_SCHEMA, prepared.occurrence_context, preparation_root,
    ))?, members)?;
    let root = set.id()?;
    nodes.extend(facts.into_values());
    nodes.push(set);
    Ok(LiveReceipts { root, nodes })
}
