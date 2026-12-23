//! Immutable, content-addressed compiler graph. One database transaction publishes
//! new nodes, both adjacency directions, and the root. No compiler verdict is
//! synthesized here.

use serde::{Deserialize, Serialize};
use std::{collections::{BTreeMap, BTreeSet}, path::Path};
use surrealkv::{Durability, LSMIterator, Mode, Transaction, Tree, TreeBuilder};

pub(crate) mod retention;
pub(crate) mod jobs;
mod sources;
pub use sources::{KnownFile, SourceDeltaPlan};
mod wire;
mod collect;
mod forest;
mod impact;
mod packages;
mod artifacts;
mod asts;
pub use packages::{GitPackageKey, PackageRevision};
pub use impact::Affected;
pub use forest::{SourceForest, SourceForestDelta};
pub use collect::Collection;
pub use jobs::{JobClaim, JobId, JobPhase, JobPriority, JobRequest, JobStatus};
pub use retention::{BlobId, CasStore, UploadedBlob, LeaseId, LeaseGrant, Retainer};

const FORMAT: u32 = 1;
const STORE_HEADER: &[u8] = &[0];
const STORE_SCHEMA: u32 = 16;
const NODE: u8 = 1;
const INTERN: u8 = 2;
const OUT: u8 = 3;
const IN: u8 = 4;
const ROOT: u8 = 5;
const BLOB_REF: u8 = 15;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct NodeId([u8; 32]);

impl NodeId {
    pub fn wire(self) -> wosy_protocol::Identity { wosy_protocol::Identity(self.0) }
}


#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct RevisionEvent([u8; 32]);

impl RevisionEvent {
    /// Issued by the revision producer. Must not be derived from source bytes.
    pub fn from_producer_event(bytes: [u8; 32]) -> Self { Self(bytes) }
    pub(crate) fn wire(self) -> wosy_protocol::Identity { wosy_protocol::Identity(self.0) }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SnapshotId(NodeId);

impl SnapshotId {
    pub fn wire(self) -> wosy_protocol::Identity { wosy_protocol::Identity((self.0).0) }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum RootKind {
    ProjectConfig,
    ExecutableSource,
    Annotations,
    Dependencies,
    Comptime,
    Preparation,
    Build,
    Check,
    Provenance,
    AcceptedArtifact,
    ComptimeDraft,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum NodeKind {
    Snapshot,
    ProjectConfig,
    SourceTree,
    AnnotationTree,
    File,
    Token,
    Cst,
    Ast,
    Lowered,
    Ir,
    Flow,
    Resolution,
    Type,
    Ownership,
    Borrow,
    Dependency,
    Relation,
    Constraint,
    AbstractState,
    Possibility,
    ProofSummary,
    Requirement,
    Witness,
    PackageSource,
    PackagePatch,
    TargetInput,
    Comptime,
    Build,
    Check,
    ArtifactPartition,
    ArtifactManifest,
    Recording,
    Provenance,
    ReadReceipt,
    PreparedFact,
    ComptimeInvocation,
    ArtifactRecipe,
    AstFragment,
    ComptimeSource,
    ComptimeDraft,
    ComptimeTyping,
    ComptimeLexicalAst,
    ComptimeWatchPolicy,
    ComptimeWatchedFile,
    ComptimeResultSchema,
    FileLineageIndex,
    FileIncarnation,
    ComptimeLookup,
    ComptimeEvaluatorIr,
    PackageEffectiveView,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[repr(u8)]
pub enum EdgeKind {
    Contains = 1,
    DerivedFrom = 2,
    About = 3,
    Violates = 4,
    Uses = 5,
    AppliesTo = 6,
    Retains = 7,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct Edge {
    pub kind: EdgeKind,
    /// An ordering within this relation, for example the child's CST position.
    pub slot: u32,
    pub to: NodeId,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Snapshot {
    pub event: RevisionEvent,
    pub roots: BTreeMap<RootKind, NodeId>,
}

#[derive(Debug)]
pub enum Error {
    Store(surrealkv::Error),
    Encoding(serde_json::Error),
    Io(std::io::Error),
    Missing(NodeId),
    ObservationChanged,
    Invalid(&'static str),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Store(err) => write!(f, "graph storage: {err}"),
            Self::Encoding(err) => write!(f, "graph encoding: {err}"),
            Self::Io(err) => write!(f, "graph CAS: {err}"),
            Self::Missing(node) => write!(f, "graph dependency missing: {node:?}"),
            Self::ObservationChanged => write!(f, "resolved project metadata changed after client observation"),
            Self::Invalid(why) => write!(f, "invalid graph: {why}"),
        }
    }
}

impl std::error::Error for Error {}
impl From<surrealkv::Error> for Error { fn from(err: surrealkv::Error) -> Self { Self::Store(err) } }
impl From<std::io::Error> for Error { fn from(err: std::io::Error) -> Self { Self::Io(err) } }
impl From<serde_json::Error> for Error { fn from(err: serde_json::Error) -> Self { Self::Encoding(err) } }

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Node {
    format: u32,
    kind: NodeKind,
    /// Producer-specific deterministic semantic encoding, not arbitrary
    /// binary artifacts and not a source-site identity.
    data: Vec<u8>,
    edges: Vec<Edge>,
    blobs: Vec<BlobId>,
}

impl Node {
    pub fn new(kind: NodeKind, data: Vec<u8>, mut edges: Vec<Edge>) -> Result<Self, Error> {
        if kind == NodeKind::Snapshot { return Err(Error::Invalid("use publish for snapshots")); }
        edges.sort_unstable();
        if edges.windows(2).any(|pair| (pair[0].kind, pair[0].slot) == (pair[1].kind, pair[1].slot)) {
            return Err(Error::Invalid("duplicate edge slot"));
        }
        Ok(Self { format: FORMAT, kind, data, edges, blobs: Vec::new() })
    }
    pub fn with_blobs(mut self, mut blobs: Vec<BlobId>) -> Self {
        blobs.sort_unstable();
        blobs.dedup();
        self.blobs = blobs;
        self
    }
    pub fn kind(&self) -> NodeKind { self.kind }
    pub fn data(&self) -> &[u8] { &self.data }
    pub fn edges(&self) -> &[Edge] { &self.edges }
    pub(crate) fn edge(&self, kind: EdgeKind, slot: u32) -> Option<&Edge> {
        self.edges.binary_search_by_key(&(kind, slot), |edge| (edge.kind, edge.slot)).ok()
            .map(|index| &self.edges[index])
    }
    pub fn blobs(&self) -> &[BlobId] { &self.blobs }
    pub fn id(&self) -> Result<NodeId, Error> { Ok(encoded(self)?.0) }
}

#[derive(Serialize, Deserialize)]
struct StoreHeader {
    schema: u32,
    instance: [u8; 32],
}

/// Capability minted only when the graph atomically publishes this
/// command's accepted evaluator batch against its authenticated draft.
pub struct AcceptedDraftBatch {
    draft: SnapshotId,
    accepted: SnapshotId,
}

impl AcceptedDraftBatch {
    pub fn draft(&self) -> SnapshotId { self.draft }
    pub fn snapshot(&self) -> SnapshotId { self.accepted }
}

pub struct GraphStore {
    tree: Tree,
    instance: [u8; 32],
    publication: tokio::sync::RwLock<()>,
}

impl GraphStore {
    pub async fn open(path: &Path, block_cache_bytes: u64, memtable_bytes: usize) -> Result<Self, Error> {
        let tree = TreeBuilder::new()
            .with_path(path.to_path_buf())
            .with_block_cache_capacity(block_cache_bytes)
            .with_max_memtable_size(memtable_bytes)
            .with_enable_vlog(false)
            .with_versioning(false, 0)
            .build_async().await?;
        let header = match initialize_store(&tree, path).await {
            Ok(header) => header,
            Err(error) => { let _ = tree.close().await; return Err(error); }
        };
        Ok(Self { tree, instance: header.instance, publication: tokio::sync::RwLock::new(()) })
    }

    pub async fn close(&self) -> Result<(), Error> { Ok(self.tree.close().await?) }

    /// Recomputable publications are visible atomically and need not await fsync.
    /// A RootKind describes the role of a root, independently from the graph node's hash.
    pub async fn publish(&self, snapshot: &Snapshot, nodes: impl IntoIterator<Item = Node>) -> Result<SnapshotId, Error> {
        self.publish_with_lease(snapshot, nodes, None).await
    }

    /// An externally issued root and the recipient's temporary retention
    /// become visible in the same transaction.
    pub async fn publish_with_lease(
        &self, snapshot: &Snapshot, nodes: impl IntoIterator<Item = Node>, grant: Option<LeaseGrant>,
    ) -> Result<SnapshotId, Error> {
        self.publish_inner(snapshot, nodes, grant, None, None).await
    }

    pub(crate) async fn publish_completed_job(
        &self, snapshot: &Snapshot, nodes: impl IntoIterator<Item = Node>,
        grant: LeaseGrant, completion: jobs::Completion,
    ) -> Result<SnapshotId, Error> {
        self.publish_inner(snapshot, nodes, Some(grant), Some(completion), None).await
    }

    /// Attach an accepted evaluation to its authenticated unfinished typed
    /// draft in the same commit as its temporary lease.
    pub(crate) async fn publish_comptime_draft_results(
        &self, draft: SnapshotId, now: u64, snapshot: &Snapshot,
        nodes: impl IntoIterator<Item = Node>, grant: LeaseGrant,
    ) -> Result<AcceptedDraftBatch, Error> {
        let accepted = self.publish_inner(snapshot, nodes, Some(grant), None, Some((draft, now))).await?;
        Ok(AcceptedDraftBatch { draft, accepted })
    }

    async fn publish_inner(
        &self, snapshot: &Snapshot, nodes: impl IntoIterator<Item = Node>,
        grant: Option<LeaseGrant>, completion: Option<jobs::Completion>,
        draft: Option<(SnapshotId, u64)>,
    ) -> Result<SnapshotId, Error> {
        let _publication = self.publication.read().await;
        validate_root_roles(snapshot)?;
        let root = Node {
            format: FORMAT,
            kind: NodeKind::Snapshot,
            data: serde_json::to_vec(snapshot)?,
            blobs: Vec::new(),
            edges: snapshot.roots.values().enumerate().map(|(i, &to)|
                Edge { kind: EdgeKind::Contains, slot: i as u32, to }).collect(),
        };
        let (id, root_bytes) = encoded(&root)?;
        let mut batch = BTreeMap::new();
        for node in nodes {
            let (id, bytes) = encoded(&node)?;
            match batch.entry(id) {
                std::collections::btree_map::Entry::Vacant(slot) => { slot.insert((node, bytes)); }
                std::collections::btree_map::Entry::Occupied(prior) => {
                    if prior.get().1 != bytes { return Err(Error::Invalid("content identity collision")); }
                }
            }
        }
        batch.insert(id, (root, root_bytes));
        // Reject detached supplied nodes and cyclic new dependency chains.
        // Previously published nodes already have closed immutable dependencies.
        let order = closed_batch(id, &batch)?;
        loop {
            // Like other recomputable intermediate compiler facts, the
            // entire draft receipt is restartable but does not promise a
            // confirmed pin or require a separate fsync on the hot path.
            let mut tx = self.tree.begin()?.with_durability(Durability::Eventual);
            if let Some((draft, now)) = draft {
                let Some(grant) = grant else { return Err(Error::Invalid("draft inputs require a retained scope")); };
                if grant.expires_unix_millis <= now || !retention::has_authority(&tx, draft, grant.principal, now)? {
                    return Err(Error::Invalid("cannot register evaluator values for an unauthorized draft"));
                }
                let original = read_root(&tx, draft)?.ok_or(Error::Missing(draft.0))?;
                let mut original: Snapshot = serde_json::from_slice(original.data())?;
                let accepted = *snapshot.roots.get(&RootKind::Comptime)
                    .ok_or(Error::Invalid("draft accepted no evaluator input root"))?;
                if !original.roots.contains_key(&RootKind::ComptimeDraft)
                    || original.roots.insert(RootKind::Comptime, accepted).is_some() || original != *snapshot
                {
                    return Err(Error::Invalid("draft inputs changed the authorized program identity"));
                }
            }
            for (role, child) in &snapshot.roots {
                let actual = match batch.get(child) {
                    Some((node, _)) => node.kind,
                    None => {
                        tx.get_for_update(key(NODE, *child))?.ok_or(Error::Missing(*child))?;
                        load(&tx, *child)?.kind
                    }
                };
                if !root_matches(*role, actual) {
                    return Err(Error::Invalid("snapshot root role disagrees with node type"));
                }
            }
            for node_id in &order {
                let (node, bytes) = &batch[node_id];
                for edge in &node.edges {
                    if !batch.contains_key(&edge.to) && tx.get_for_update(key(NODE, edge.to))?.is_none() {
                        return Err(Error::Missing(edge.to));
                    }
                }
                intern(&mut tx, *node_id, node, bytes)?;
            }
            tx.set(key(ROOT, id), id.0.to_vec())?;
            if let Some(grant) = grant {
                retention::write_lease_with_draft(&mut tx, grant, SnapshotId(id), draft.map(|(draft, _)| draft))?;
            }
            if let Some(completion) = completion {
                jobs::finish_projection(&mut tx, completion, snapshot)?;
            }
            match tx.commit().await {
                Ok(()) => return Ok(SnapshotId(id)),
                Err(surrealkv::Error::TransactionWriteConflict | surrealkv::Error::TransactionRetry) => continue,
                Err(err) => return Err(err.into()),
            }
        }
    }

    pub fn snapshot(&self, id: SnapshotId) -> Result<Option<Snapshot>, Error> {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let Some(root) = read_root(&tx, id)? else { return Ok(None); };
        Ok(Some(serde_json::from_slice(root.data())?))
    }

    /// Internal access is relative to a published snapshot, never a protocol
    /// operation permitting clients to fetch by arbitrary global content hash.
    pub async fn read(&self, id: SnapshotId) -> Result<Option<GraphRead<'_>>, Error> {
        let access = self.publication.read().await;
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        let Some(snapshot) = read_snapshot_async(&tx, id).await? else { return Ok(None); };
        Ok(Some(GraphRead { tx, root: id.0, snapshot, _access: access }))
    }

    /// A wire root does not itself authorize traversal. Both lookup and
    /// authorization use one graph read transaction and retention barrier.
    pub async fn read_authorized(
        &self,
        root: wosy_protocol::Identity,
        principal: Retainer,
        now_unix_millis: u64,
    ) -> Result<Option<(SnapshotId, GraphRead<'_>)>, Error> {
        let id = SnapshotId(NodeId(root.0));
        let access = self.publication.read().await;
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        if !retention::has_authority(&tx, id, principal, now_unix_millis)? {
            return Ok(None);
        }
        let Some(snapshot) = read_snapshot_async(&tx, id).await? else { return Ok(None); };
        Ok(Some((id, GraphRead { tx, root: id.0, snapshot, _access: access })))
    }

    /// Recover the last durably accepted evaluator input batch for an
    /// authenticated, still-unfinished draft. Contents are ranked again
    /// against current watch and configuration inputs before any reuse.
    pub(crate) async fn read_comptime_draft_results(
        &self, draft: SnapshotId, principal: Retainer, now: u64,
    ) -> Result<Option<GraphRead<'_>>, Error> {
        let access = self.publication.read().await;
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        if !retention::has_authority(&tx, draft, principal, now)? { return Ok(None); }
        let Some(root) = retention::read_comptime_draft_receipt(&tx, principal, draft, now)? else { return Ok(None); };
        let Some(snapshot) = read_snapshot_async(&tx, root).await? else {
            return Err(Error::Invalid("retained evaluator input root is missing"));
        };
        Ok(Some(GraphRead { tx, root: root.0, snapshot, _access: access }))
    }

    /// Server-side reverse dependency index, not exposed on the client transport.
    pub fn parents(&self, to: NodeId) -> Result<Vec<(NodeId, u32)>, Error> {
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        reverse(&tx, to)
    }

    /// Verify a kernel reconstructed from routed inputs, not a client-supplied
    /// address. All parent, authority and role reads use one retention view.
    #[cfg(feature = "compiler-kernel")]
    pub(crate) async fn has_retained_preparation(
        &self, kernel: NodeId, principal: Retainer, now: u64,
    ) -> Result<bool, Error> {
        let _access = self.publication.read().await;
        let tx = self.tree.begin_with_mode(Mode::ReadOnly)?;
        any_parent(&tx, kernel, Some(EdgeKind::Contains), |parent, _| {
            let id = SnapshotId(parent);
            if !retention::has_authority(&tx, id, principal, now)? { return Ok(false); }
            let Some(node) = read_root(&tx, id)? else { return Ok(false); };
            let snapshot: Snapshot = serde_json::from_slice(node.data())?;
            Ok(snapshot.roots.get(&RootKind::Preparation) == Some(&kernel))
        })
    }
}

async fn initialize_store(tree: &Tree, path: &Path) -> Result<StoreHeader, Error> {
    use std::{sync::atomic::{AtomicU64, Ordering}, time::{SystemTime, UNIX_EPOCH}};
    static GENERATION: AtomicU64 = AtomicU64::new(0);
    loop {
        let mut tx = tree.begin()?.with_durability(Durability::Immediate);
        if let Some(bytes) = tx.get_for_update(STORE_HEADER)? {
            let found: StoreHeader = serde_json::from_slice(&bytes)?;
            if found.schema != STORE_SCHEMA {
                return Err(Error::Invalid("incompatible compiler graph store schema"));
            }
            return Ok(found);
        }
        {
            let mut entries = tx.range(vec![0], vec![u8::MAX])?;
            entries.seek_first()?;
            if entries.valid() {
                return Err(Error::Invalid("directory contains a graph from an unrecognized store"));
            }
        }
        let mut hash = blake3::Hasher::new_derive_key("Wosy persistent graph instance v1");
        hash.update(std::fs::canonicalize(path)?.to_string_lossy().as_bytes());
        hash.update(&SystemTime::now().duration_since(UNIX_EPOCH).map_err(std::io::Error::other)?.as_nanos().to_be_bytes());
        hash.update(&std::process::id().to_be_bytes());
        hash.update(&GENERATION.fetch_add(1, Ordering::Relaxed).to_be_bytes());
        let header = StoreHeader { schema: STORE_SCHEMA, instance: *hash.finalize().as_bytes() };
        tx.set(STORE_HEADER.to_vec(), serde_json::to_vec(&header)?)?;
        match tx.commit().await {
            Ok(()) => return Ok(header),
            Err(surrealkv::Error::TransactionWriteConflict | surrealkv::Error::TransactionRetry) => continue,
            Err(error) => return Err(error.into()),
        }
    }
}

pub struct GraphRead<'a> {
    _access: tokio::sync::RwLockReadGuard<'a, ()>,
    tx: Transaction,
    root: NodeId,
    snapshot: Snapshot,
}

impl GraphRead<'_> {
    #[cfg(feature = "compiler-kernel")]
    pub(crate) fn selected_root(&self) -> SnapshotId { SnapshotId(self.root) }

    /// Select a component of an additionally authorized snapshot within
    /// the same read transaction, without recursively taking the
    /// publication lock while a writer might be waiting.
    #[cfg(any(feature = "compiler-kernel", test))]
    pub(crate) fn retained_component(
        &self, root: wosy_protocol::Identity, principal: Retainer, now: u64, role: RootKind,
    ) -> Result<Option<Node>, Error> {
        let root = SnapshotId(NodeId(root.0));
        if !retention::has_authority(&self.tx, root, principal, now)? { return Ok(None); }
        let snapshot = read_root(&self.tx, root)?
            .ok_or(Error::Invalid("authorized retained root is missing"))?;
        let snapshot: Snapshot = serde_json::from_slice(snapshot.data())?;
        let Some(&id) = snapshot.roots.get(&role) else { return Ok(None); };
        let node = load(&self.tx, id)?;
        if !root_matches(role, node.kind()) {
            return Err(Error::Invalid("retained root disagrees with selected component"));
        }
        Ok(Some(node))
    }

    pub fn selected_snapshot(&self) -> Result<Snapshot, Error> {
        Ok(self.snapshot.clone())
    }

    /// Access a typed component of this capability without depending on
    /// the position of optional components in the serialized root.
    pub fn component(&self, role: RootKind) -> Result<Option<Node>, Error> {
        let Some(&id) = self.snapshot.roots.get(&role) else { return Ok(None); };
        let node = load(&self.tx, id)?;
        if !root_matches(role, node.kind()) {
            return Err(Error::Invalid("stored root disagrees with selected component"));
        }
        Ok(Some(node))
    }

    pub(crate) async fn component_async(&self, role: RootKind) -> Result<Option<Node>, Error> {
        let Some(&id) = self.snapshot.roots.get(&role) else { return Ok(None); };
        let node = load_async(&self.tx, id).await?;
        if !root_matches(role, node.kind()) {
            return Err(Error::Invalid("stored root disagrees with selected component"));
        }
        Ok(Some(node))
    }

    fn children(&self, parent: &Node, kind: EdgeKind) -> Result<Vec<Node>, Error> {
        parent.edges().iter().filter(|edge| edge.kind == kind)
            .map(|edge| load(&self.tx, edge.to)).collect()
    }

    pub(crate) async fn selected_children_async(&self, parent: &Node, kind: EdgeKind)
        -> Result<Vec<Node>, Error> {
        let mut nodes = Vec::new();
        for edge in parent.edges().iter().filter(|edge| edge.kind == kind) {
            nodes.push(load_async(&self.tx, edge.to).await?);
        }
        Ok(nodes)
    }

    pub(crate) async fn selected_child_async(
        &self, parent: &Node, wire: wosy_protocol::Identity,
    ) -> Result<Option<Node>, Error> {
        let Some(edge) = parent.edges().iter().find(|edge|
            edge.kind == EdgeKind::Contains && edge.to.wire() == wire)
        else { return Ok(None); };
        Ok(Some(load_async(&self.tx, edge.to).await?))
    }

    pub(crate) async fn selected_dependency_async(
        &self, parent: &Node, slot: u32,
    ) -> Result<Option<Node>, Error> {
        self.selected_relation_async(parent, EdgeKind::DerivedFrom, slot).await
    }

    pub(crate) async fn selected_relation_async(
        &self, parent: &Node, kind: EdgeKind, slot: u32,
    ) -> Result<Option<Node>, Error> {
        let Some(edge) = parent.edge(kind, slot)
        else { return Ok(None); };
        Ok(Some(load_async(&self.tx, edge.to).await?))
    }

    /// Keep a producer result and its evidence in one read transaction of
    /// the same graph capability. A transport never supplies these addresses.
    pub(crate) fn selected_evidence(
        &self, role: RootKind, path: &[(EdgeKind, u32)],
    ) -> Result<Option<(Node, Vec<(Node, Option<Node>)>)>, Error> {
        let Some(mut parent) = self.component(role)? else { return Ok(None); };
        for &(kind, slot) in path {
            let Some(link) = parent.edge(kind, slot)
                else { return Ok(None); };
            parent = load(&self.tx, link.to)?;
        }
        let evidence = self.children(&parent, EdgeKind::Uses)?.into_iter().map(|receipt| {
            let value = match receipt.edges() {
                [] => None,
                [Edge { kind: EdgeKind::DerivedFrom, slot: 0, to }] => Some(load(&self.tx, *to)?),
                _ => return Err(Error::Invalid("invalid stored value edge of read receipt")),
            };
            Ok((receipt, value))
        }).collect::<Result<_, Error>>()?;
        Ok(Some((parent, evidence)))
    }

    /// Follow exact child links from the authorized root.
    pub fn follow(&self, path: &[(EdgeKind, u32)]) -> Result<Option<Node>, Error> {
        let mut node = load(&self.tx, self.root)?;
        for &(kind, slot) in path {
            let Some(edge) = node.edges.iter().find(|edge| (edge.kind, edge.slot) == (kind, slot)) else {
                return Ok(None);
            };
            node = load(&self.tx, edge.to)?;
        }
        Ok(Some(node))
    }
}

fn root_matches(role: RootKind, kind: NodeKind) -> bool {
    match role {
        RootKind::ProjectConfig => kind == NodeKind::ProjectConfig,
        RootKind::ExecutableSource => kind == NodeKind::SourceTree,
        RootKind::Annotations => kind == NodeKind::AnnotationTree,
        RootKind::Dependencies => kind == NodeKind::Dependency,
        RootKind::Comptime => kind == NodeKind::Comptime,
        RootKind::ComptimeDraft => kind == NodeKind::ComptimeDraft,
        RootKind::Preparation => kind == NodeKind::Lowered,
        RootKind::Build => kind == NodeKind::Build,
        RootKind::Check => kind == NodeKind::Check,
        RootKind::Provenance => kind == NodeKind::Provenance,
        RootKind::AcceptedArtifact => kind == NodeKind::ArtifactManifest,
    }
}

fn validate_root_roles(s: &Snapshot) -> Result<(), Error> {
    for required in [RootKind::ProjectConfig, RootKind::ExecutableSource, RootKind::Annotations, RootKind::Dependencies] {
        if !s.roots.contains_key(&required) { return Err(Error::Invalid("incomplete snapshot")); }
    }
    if s.roots.contains_key(&RootKind::ComptimeDraft)
        && [RootKind::Preparation, RootKind::Check, RootKind::Build]
            .iter().any(|role| s.roots.contains_key(role))
    {
        return Err(Error::Invalid("draft types cannot authorize final preparation or projections"));
    }
    if (s.roots.contains_key(&RootKind::Build) || s.roots.contains_key(&RootKind::Check))
        && (!s.roots.contains_key(&RootKind::Comptime) || !s.roots.contains_key(&RootKind::Preparation))
    {
        return Err(Error::Invalid("projection missing preparation or comptime roots"));
    }
    Ok(())
}

fn encoded(node: &Node) -> Result<(NodeId, Vec<u8>), Error> {
    let bytes = wire::encode(node)?;
    Ok((wire::hash(&bytes), bytes))
}

fn key(tag: u8, id: NodeId) -> Vec<u8> {
    let mut key = Vec::with_capacity(33);
    key.push(tag);
    key.extend_from_slice(&id.0);
    key
}

fn adjacency(tag: u8, first: NodeId, edge: Edge, last: NodeId) -> Vec<u8> {
    let mut key = key(tag, first);
    key.push(edge.kind as u8);
    key.extend_from_slice(&last.0);
    key.extend_from_slice(&edge.slot.to_be_bytes());
    key
}

fn read_root(tx: &Transaction, id: SnapshotId) -> Result<Option<Node>, Error> {
    let Some(value) = tx.get(key(ROOT, id.0))? else { return Ok(None); };
    if value.as_slice() != (id.0).0 { return Err(Error::Invalid("root index mismatch")); }
    let node = load(tx, id.0)?;
    if node.kind != NodeKind::Snapshot { return Err(Error::Invalid("root is not a snapshot")); }
    Ok(Some(node))
}

fn load(tx: &Transaction, id: NodeId) -> Result<Node, Error> {
    let stored = tx.get(key(NODE, id))?.ok_or(Error::Missing(id))?;
    if wire::hash(&stored) != id { return Err(Error::Invalid("node identity mismatch")); }
    wire::decode(&stored)
}

async fn load_async(tx: &Transaction, id: NodeId) -> Result<Node, Error> {
    let stored = tx.get_async(key(NODE, id)).await?.ok_or(Error::Missing(id))?;
    if wire::hash(&stored) != id { return Err(Error::Invalid("node identity mismatch")); }
    wire::decode(&stored)
}

async fn read_snapshot_async(tx: &Transaction, id: SnapshotId) -> Result<Option<Snapshot>, Error> {
    let Some(value) = tx.get_async(key(ROOT, id.0)).await? else { return Ok(None); };
    if value.as_slice() != (id.0).0 { return Err(Error::Invalid("root index mismatch")); }
    let root = load_async(tx, id.0).await?;
    if root.kind != NodeKind::Snapshot { return Err(Error::Invalid("root is not a snapshot")); }
    Ok(Some(serde_json::from_slice(root.data())?))
}

fn blob_prefix(blob: BlobId) -> Vec<u8> {
    let mut key = vec![BLOB_REF];
    key.extend_from_slice(&blob.0);
    key
}

fn blob_reference(blob: BlobId, node: NodeId) -> Vec<u8> {
    let mut key = blob_prefix(blob);
    key.extend_from_slice(&node.0);
    key
}

fn intern(tx: &mut Transaction, id: NodeId, node: &Node, bytes: &[u8]) -> Result<(), Error> {
    if let Some(known) = tx.get_for_update(key(INTERN, id))? {
        if known.as_slice() != id.0 || tx.get(key(NODE, id))?.as_deref() != Some(bytes) {
            return Err(Error::Invalid("interned content mismatch"));
        }
        // Reobservation also fills the derived index for an immutable
        // overlay published before exact-overlay lookup was installed.
        if matches!(node.kind, NodeKind::PackagePatch | NodeKind::PackageEffectiveView) {
            packages::register(tx, id, node)?;
        }
        return Ok(());
    }
    tx.set(key(NODE, id), bytes.to_vec())?;
    tx.set(key(INTERN, id), id.0.to_vec())?;
    packages::register(tx, id, node)?;
    artifacts::register(tx, id, node)?;
    asts::register(tx, id, node)?;
    for &blob in &node.blobs { tx.set(blob_reference(blob, id), Vec::new())?; }
    for &edge in &node.edges {
        tx.set(adjacency(OUT, id, edge, edge.to), Vec::new())?;
        tx.set(adjacency(IN, edge.to, edge, id), Vec::new())?;
    }
    Ok(())
}

fn prefix_end(prefix: &[u8]) -> Vec<u8> {
    let mut end = prefix.to_vec();
    while end.last() == Some(&u8::MAX) { end.pop(); }
    // Namespace tags are below 255, so an upper bound always exists.
    *end.last_mut().expect("graph namespace") += 1;
    end
}

fn reverse(tx: &Transaction, to: NodeId) -> Result<Vec<(NodeId, u32)>, Error> {
    let mut result = Vec::new();
    any_parent(tx, to, None, |id, slot| {
        result.push((id, slot));
        Ok(false)
    })?;
    Ok(result)
}

fn any_parent(tx: &Transaction, to: NodeId, kind: Option<EdgeKind>,
    mut matches: impl FnMut(NodeId, u32) -> Result<bool, Error>,
) -> Result<bool, Error> {
    let mut prefix = key(IN, to);
    if let Some(kind) = kind { prefix.push(kind as u8); }
    let end = prefix_end(&prefix);
    let mut iter = tx.range(prefix, end)?;
    iter.seek_first()?;
    while iter.valid() {
        let k = iter.key().user_key();
        if k.len() != 70 { return Err(Error::Invalid("edge index length")); }
        let mut id = [0; 32];
        id.copy_from_slice(&k[34..66]);
        let mut slot = [0; 4];
        slot.copy_from_slice(&k[66..]);
        if matches(NodeId(id), u32::from_be_bytes(slot))? { return Ok(true); }
        iter.next()?;
    }
    Ok(false)
}

fn closed_batch(root: NodeId, batch: &BTreeMap<NodeId, (Node, Vec<u8>)>) -> Result<Vec<NodeId>, Error> {
    let mut pending = vec![(root, false)];
    let mut active = BTreeSet::new();
    let mut visited = BTreeSet::new();
    let mut order = Vec::new();
    while let Some((id, exiting)) = pending.pop() {
        if exiting {
            active.remove(&id);
            visited.insert(id);
            order.push(id);
        } else if let Some((node, _)) = batch.get(&id) {
            if visited.contains(&id) { continue; }
            if !active.insert(id) { return Err(Error::Invalid("cycle in graph delta")); }
            pending.push((id, true));
            pending.extend(node.edges.iter().rev().map(|edge| (edge.to, false)));
        }
    }
    if order.len() != batch.len() { return Err(Error::Invalid("detached node in graph delta")); }
    Ok(order)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{path::PathBuf, sync::atomic::{AtomicU64, Ordering}};

    struct Temp(PathBuf);
    impl Temp {
        fn new() -> Self {
            static COUNT: AtomicU64 = AtomicU64::new(0);
            let count = COUNT.fetch_add(1, Ordering::Relaxed);
            let temp = std::env::temp_dir().join(format!("wosy-graph-{}-{count}", std::process::id()));
            std::fs::create_dir(&temp).unwrap();
            Self(temp)
        }
    }
    impl Drop for Temp {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }

    fn leaf(kind: NodeKind, b: u8) -> Node {
        Node::new(kind, vec![b], Vec::new()).unwrap()
    }

    fn seed(event: u8) -> (Snapshot, Vec<Node>) {
        let entries = [
            (RootKind::ProjectConfig, leaf(NodeKind::ProjectConfig, 0)),
            (RootKind::ExecutableSource, leaf(NodeKind::SourceTree, 0)),
            (RootKind::Annotations, leaf(NodeKind::AnnotationTree, 0)),
            (RootKind::Dependencies, leaf(NodeKind::Dependency, 0)),
        ];
        let roots = entries.iter().map(|(k, n)| (*k, n.id().unwrap())).collect();
        let nodes = entries.into_iter().map(|(_, node)| node).collect();
        (Snapshot { event: RevisionEvent::from_producer_event([event; 32]), roots }, nodes)
    }

    #[tokio::test]
    async fn locked_git_source_indexes_are_schema_scoped_and_overlay_indexes_are_reclaimed() {
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        let (mut snapshot, mut nodes) = seed(1);
        let removed = snapshot.roots[&RootKind::Dependencies];
        nodes.retain(|node| node.id().unwrap() != removed);
        let base = PackageRevision {
            identity: GitPackageKey::from_canonical_origin("https://example.invalid/sibling", &"1".repeat(40), &"2".repeat(40)).unwrap(),
            source_schema: Some(wosy_protocol::Identity([13; 32])),
            executable_source: snapshot.roots[&RootKind::ExecutableSource],
            annotations: snapshot.roots[&RootKind::Annotations],
        };
        let original = base.graph_node().unwrap();
        let original_id = original.id().unwrap();
        let legacy = PackageRevision { source_schema: None, ..base.clone() };
        let legacy = legacy.graph_node().unwrap();
        let legacy_id = legacy.id().unwrap();
        let change = packages::patch_record(&base.identity, [5; 32]).unwrap();
        let edited = leaf(NodeKind::SourceTree, 17);
        let baseline = [14; 32];
        let (effective, patch) = packages::verified_overlay_fixture(&base, original_id, baseline,
            edited.id().unwrap(), change.id().unwrap()).unwrap();
        let other_change = packages::patch_record(&base.identity, [6; 32]).unwrap();
        let (also_effective, other_patch) = packages::verified_overlay_fixture(&base, original_id, baseline,
            edited.id().unwrap(), other_change.id().unwrap()).unwrap();
        assert_eq!(effective.id().unwrap(), also_effective.id().unwrap());
        assert_ne!(patch.id().unwrap(), other_patch.id().unwrap());
        assert_eq!(crate::graph::wire::encode(&effective).unwrap()[4], 51);
        let patch_id = patch.id().unwrap();
        let evidence = Node::new(NodeKind::Dependency, vec![0], vec![
            Edge { kind: EdgeKind::Uses, slot: 0, to: patch_id },
            Edge { kind: EdgeKind::Uses, slot: 1, to: legacy_id },
            Edge { kind: EdgeKind::Uses, slot: 2, to: other_patch.id().unwrap() },
        ]).unwrap();
        snapshot.roots.insert(RootKind::Dependencies, evidence.id().unwrap());
        let other_patch_id = other_patch.id().unwrap();
        nodes.extend([original, legacy, change, edited, effective, patch, other_change, other_patch, evidence]);
        graph.publish(&snapshot, nodes).await.unwrap();
        graph.close().await.unwrap();
        drop(graph);
        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        assert_eq!(graph.git_package_for_schema(&base.identity, base.source_schema).unwrap().unwrap().0, original_id);
        assert_eq!(graph.git_package(&base.identity).unwrap().unwrap().0, legacy_id);
        assert_eq!(graph.git_overlay(original_id, &base.identity, [5; 32]).unwrap(), Some(patch_id));
        assert_eq!(graph.git_overlay(original_id, &base.identity, [6; 32]).unwrap(), Some(other_patch_id));
        assert!(graph.has_effective_package_view(original_id, baseline).unwrap());
        assert!(!graph.has_effective_package_view(legacy_id, baseline).unwrap());
        assert!(!graph.has_effective_package_view(original_id, [15; 32]).unwrap());
        assert_eq!(graph.git_overlay(legacy_id, &base.identity, [5; 32]).unwrap(), None);
        for _ in 0..16 {
            if let Collection::Swept { roots_evicted: 0, nodes_reclaimed: 0 } =
                graph.collect_graph(1, 64).await.unwrap()
            { break; }
        }
        assert_eq!(graph.git_overlay(original_id, &base.identity, [5; 32]).unwrap(), None);
        assert!(!graph.has_effective_package_view(original_id, baseline).unwrap());
        assert_eq!(graph.git_overlay(original_id, &base.identity, [6; 32]).unwrap(), None);
        assert!(graph.git_package_for_schema(&base.identity, base.source_schema).unwrap().is_none());
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn preceding_comptime_component_uses_the_same_read_barrier_and_live_retention() {
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1_048_576, 1_048_576).await.unwrap();
        let principal = Retainer::from_authenticated([21; 32]);
        let (mut first, mut nodes) = seed(1);
        let historical = leaf(NodeKind::Comptime, 31);
        let historical_id = historical.id().unwrap();
        first.roots.insert(RootKind::Comptime, historical_id);
        nodes.push(historical);
        let older = graph.publish_with_lease(&first, nodes, Some(LeaseGrant {
            principal, lease: LeaseId([1; 32]), expires_unix_millis: 600,
        })).await.unwrap();
        let (second, nodes) = seed(2);
        let next = graph.publish_with_lease(&second, nodes, Some(LeaseGrant {
            principal, lease: LeaseId([2; 32]), expires_unix_millis: 1000,
        })).await.unwrap();
        let (_, read) = graph.read_authorized(next.wire(), principal, 101).await.unwrap().unwrap();
        assert!(graph.publication.try_write().is_err());
        assert!(read.component(RootKind::Comptime).unwrap().is_none());
        assert_eq!(read.retained_component(older.wire(), principal, 101, RootKind::Comptime)
            .unwrap().unwrap().id().unwrap(), historical_id);
        assert!(read.retained_component(older.wire(), principal, 601, RootKind::Comptime).unwrap().is_none());
        drop(read);
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn accepted_evaluator_inputs_resume_only_under_the_exact_retained_draft() {
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1_048_576, 1_048_576).await.unwrap();
        let principal = Retainer::from_authenticated([11; 32]);
        let grant = |id: u8, expires_unix_millis| LeaseGrant {
            principal, lease: LeaseId([id; 32]), expires_unix_millis,
        };
        let (mut snapshot, mut nodes) = seed(1);
        let typing = leaf(NodeKind::ComptimeDraft, 54);
        snapshot.roots.insert(RootKind::ComptimeDraft, typing.id().unwrap());
        nodes.push(typing);
        let draft = graph.publish_with_lease(&snapshot, nodes, Some(grant(1, 1200))).await.unwrap();
        let accepted = leaf(NodeKind::Comptime, 55);
        let accepted_id = accepted.id().unwrap();
        snapshot.roots.insert(RootKind::Comptime, accepted_id);
        let unauthorized = LeaseGrant { principal: Retainer::from_authenticated([12; 32]), ..grant(2, 800) };
        assert!(graph.publish_comptime_draft_results(draft, 200, &snapshot, [accepted.clone()], unauthorized).await.is_err());
        let mut moved = snapshot.clone();
        moved.event = RevisionEvent::from_producer_event([10; 32]);
        assert!(graph.publish_comptime_draft_results(draft, 200, &moved, [accepted.clone()], grant(2, 800)).await.is_err());
        let accepted_root = graph.publish_comptime_draft_results(draft, 200, &snapshot, [accepted], grant(2, 800)).await.unwrap();
        graph.close().await.unwrap();
        drop(graph);

        let graph = GraphStore::open(&dir.0, 1_048_576, 1_048_576).await.unwrap();
        {
            let resumed = graph.read_comptime_draft_results(draft, principal, 400).await.unwrap().unwrap();
            assert_eq!(resumed.selected_snapshot().unwrap().roots.get(&RootKind::Comptime), Some(&accepted_id));
        }
        assert!(graph.read_comptime_draft_results(accepted_root.snapshot(), principal, 400).await.unwrap().is_none());
        assert!(graph.read_comptime_draft_results(draft, unauthorized.principal, 400).await.unwrap().is_none());
        assert!(graph.read_comptime_draft_results(draft, principal, 801).await.unwrap().is_none());
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn reopen_shares_unchanged_nodes_but_distinguishes_revision_events() {
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        let (a, nodes) = seed(1);
        let a_id = graph.publish(&a, nodes).await.unwrap();
        let (b, _) = seed(2);
        let b_id = graph.publish(&b, []).await.unwrap();
        assert_ne!(a_id, b_id);
        let source = a.roots[&RootKind::ExecutableSource];
        assert_eq!(graph.parents(source).unwrap().len(), 2);
        graph.close().await.unwrap();
        drop(graph);
        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        assert_eq!(graph.snapshot(a_id).unwrap(), Some(a));
        assert_eq!(graph.snapshot(b_id).unwrap(), Some(b));
        assert_eq!(graph.read(a_id).await.unwrap().unwrap().follow(&[(EdgeKind::Contains, 1)])
            .unwrap().unwrap().id().unwrap(), source);
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn unreachable_or_missing_node_never_publishes_a_root() {
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        let (snapshot, mut nodes) = seed(1);
        nodes.push(leaf(NodeKind::AnnotationTree, 1));
        assert!(matches!(graph.publish(&snapshot, nodes).await, Err(Error::Invalid(_))));
        assert!(matches!(graph.publish(&snapshot, []).await, Err(Error::Missing(_))));
        let tx = graph.tree.begin_with_mode(Mode::ReadOnly).unwrap();
        let mut roots = tx.range(vec![ROOT], vec![ROOT + 1]).unwrap();
        roots.seek_first().unwrap();
        assert!(!roots.valid());
        drop(roots);
        drop(tx);
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn accepted_comptime_reuses_value_without_losing_invocation_after_reopen() {
        use crate::comptime::{AcceptedComptime, ComptimeInputs, ComptimeValue, ExpectedInvocation, accept_with_source};
        use wosy_protocol::Identity;
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1_048_576, 1_048_576).await.unwrap();
        let (mut snapshot, mut nodes) = seed(1);
        let dependency = leaf(NodeKind::Lowered, 71);
        let id = dependency.id().unwrap();
        let input = ComptimeInputs {
            package: [31; 32], dependency_binding: None, identifier: "compiled_table".into(),
            fragment_ir: id, result_schema: id, specialize: [9; 32], consumed_values: id,
            target_and_profile: id, runner_and_toolchain: id, compile_parameters: id,
            build_permissions: id, comptime_builder: id, watch_rules: id, matching_files: BTreeMap::new(), watch_fingerprints: None, command_fingerprints: None, parameter_fingerprint: None,
        };
        let value = ComptimeValue { evaluated_key: input.key().unwrap(), value: vec![42] };
        let anchors = [leaf(NodeKind::ComptimeSource, 7), leaf(NodeKind::ComptimeSource, 8)];
        let invocations = anchors.each_ref().map(|anchor| anchor.id().unwrap().wire());
        let source = anchors.iter().map(|anchor| {
            let id = anchor.id().unwrap();
            (id.0, id)
        }).collect();
        let mut expected: Vec<_> = invocations.iter().map(|&fragment|
            ExpectedInvocation { fragment, inputs: input.clone(), retained: Some(std::sync::Arc::new(value.clone())) }).collect();
        // More than one leaf and an independent keyed specialization for
        // each extra invocation. The ranking query does not load the rest.
        for id in 10..30 {
            let specialized = ComptimeInputs { specialize: [id; 32], ..input.clone() };
            expected.push(ExpectedInvocation {
                fragment: Identity([id; 32]),
                retained: Some(std::sync::Arc::new(ComptimeValue { evaluated_key: specialized.key().unwrap(), value: vec![id] })),
                inputs: specialized,
            });
        }
        let (root, evaluations) = accept_with_source(Identity([1; 32]), expected,
            vec![], &source, |_, _| Ok(())).unwrap();
        assert!(evaluations.iter().filter(|node| node.kind() == NodeKind::ComptimeLookup).count() > 1);
        snapshot.roots.insert(RootKind::Comptime, root.id().unwrap());
        nodes.extend(evaluations);
        nodes.extend(anchors);
        nodes.extend([dependency, root]);
        let saved = graph.publish(&snapshot, nodes).await.unwrap();
        graph.close().await.unwrap();
        drop(graph);
        let graph = GraphStore::open(&dir.0, 1_048_576, 1_048_576).await.unwrap();
        let read = graph.read(saved).await.unwrap().unwrap();
        let accepted = AcceptedComptime::read(&read).await.unwrap();
        let evaluation_root = read.component_async(RootKind::Comptime).await.unwrap().unwrap();
        let mut restored_sources = BTreeSet::new();
        assert_eq!(evaluation_root.edges().len(), 2, "root holds index roots, not one edge per invocation");
        for binding in AcceptedComptime::binding_records(&read, &evaluation_root).await.unwrap() {
            if let Some(anchor) = read.selected_relation_async(&binding, EdgeKind::AppliesTo, 0).await.unwrap() {
                assert_eq!(anchor.kind(), NodeKind::ComptimeSource);
                restored_sources.insert(anchor.id().unwrap().wire());
            }
        }
        assert_eq!(restored_sources, invocations.into_iter().collect());
        let specialization = Identity(input.specialize);
        assert_eq!(accepted.get(invocations[0], specialization, &input), Some(&value));
        assert_eq!(accepted.get(invocations[1], specialization, &input), Some(&value));
        assert!(accepted.get(Identity([6; 32]), specialization, &input).is_none());
        assert_eq!(accepted.reusable_value(&input).unwrap(), Some(&value));
        assert_eq!(AcceptedComptime::rank(&read, &input).await.unwrap(), Some(value.clone()));
        assert_eq!(AcceptedComptime::read_invocation(&read, invocations[0], &input).await.unwrap(), Some(value.clone()));
        assert_eq!(AcceptedComptime::read_invocation(&read, invocations[1], &input).await.unwrap(), Some(value.clone()));
        assert!(AcceptedComptime::read_invocation(&read, Identity([6; 32]), &input).await.unwrap().is_none());
        let changed_input = ComptimeInputs { target_and_profile: NodeId([0; 32]), ..input.clone() };
        assert!(AcceptedComptime::read_invocation(&read, invocations[0], &changed_input).await.unwrap().is_none());
        for id in 10..30 {
            let specialized = ComptimeInputs { specialize: [id; 32], ..input.clone() };
            let result = AcceptedComptime::rank(&read, &specialized).await.unwrap().unwrap();
            assert_eq!(result.evaluated_key, specialized.key().unwrap());
            assert_eq!(result.value, [id]);
        }
        let changed = ComptimeInputs { identifier: "another_table".into(), ..input.clone() };
        assert!(AcceptedComptime::rank(&read, &changed).await.unwrap().is_none());
        let fresh = |site, inputs: ComptimeInputs| ExpectedInvocation { fragment: Identity([site; 32]), inputs, retained: None };
        let mut expected = vec![fresh(6, input.clone()), fresh(5, changed.clone()), fresh(4, input.clone())];
        let mut missing: Vec<_> = expected.iter().map(|request| wosy_protocol::ComptimeFragment {
            fragment: request.fragment, declaration: request.inputs.declaration(),
            specialization: Identity(request.inputs.specialize), evaluator_ir: vec![],
            compiler_inputs: request.inputs.compiler_inputs(), parameter_values_json: Vec::new(),
            expected_inputs: request.inputs.key().unwrap().wire(),
        }).collect();
        crate::comptime::retain_selected_prior(&read, &mut expected, &mut missing).await.unwrap();
        assert_eq!(expected[0].retained.as_deref(), Some(&value));
        assert_eq!(expected[1].retained, None);
        assert_eq!(expected[2].retained.as_deref(), Some(&value));
        assert!(std::sync::Arc::ptr_eq(expected[0].retained.as_ref().unwrap(), expected[2].retained.as_ref().unwrap()));
        assert_eq!(missing.iter().map(|fragment| fragment.fragment).collect::<Vec<_>>(), [Identity([5; 32])]);
        assert!(accepted.get(invocations[0], specialization, &changed).is_none());
        assert!(accepted.reusable_value(&changed).unwrap().is_none());
        drop(read);
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn completed_projection_is_atomic_and_reused_after_reopen() {
        use crate::projection::{admit_projection, restore_projection, CheckRecord, ProjectionPublication, RestoredProjection};
        use wosy_protocol::{Outcome, Projection};

        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1_048_576, 1_048_576).await.unwrap();
        let (mut first, mut nodes) = seed(1);
        let prepare = leaf(NodeKind::Lowered, 17);
        first.roots.insert(RootKind::Preparation, prepare.id().unwrap());
        nodes.push(prepare);
        graph.publish(&first, nodes).await.unwrap();
        let comptime = leaf(NodeKind::Comptime, 18);
        let comptime_id = comptime.id().unwrap();
        let owner = Retainer::from_authenticated([2; 32]);
        let grant = |id| LeaseGrant {
            principal: owner, lease: LeaseId([id; 32]), expires_unix_millis: 1000,
        };
        let ready = admit_projection(&graph, first.clone(), grant(10), Projection::Check(wosy_protocol::CheckOptions::default()),
            Some([3; 32]), first.event, comptime_id, vec![comptime], false).await.unwrap();
        let job = ready.job.unwrap();
        let claim = JobClaim { worker_event: [4; 32], expires_unix_millis: 700 };
        assert!(graph.claim_job(job, claim, 500).await.unwrap());
        let cas = CasStore::open(&dir.0.join("cas"), &graph).unwrap();
        let (witness, upload) = crate::witness::stage(
            &cas, [3; 32], 4096, [first.roots[&RootKind::Preparation]],
            |output| output.write_all(b"{\"fixture\":\"atomic-publication\"}"),
        ).unwrap();
        let witness_id = witness.id().unwrap();
        let publication = |version, outcome| ProjectionPublication::check(
            first.clone(), version, comptime_id, &CheckRecord {
                witness: witness_id, outcome, diagnostics: vec![],
            }, None, [witness_id], vec![witness.clone()],
        );
        assert!(publication([9; 32], Outcome::Accepted).is_err());
        assert_eq!(graph.job_status(job).unwrap(), Some(JobStatus::Running(claim)));
        let completed = publication([3; 32], Outcome::Accepted).unwrap()
            .complete(&graph, &ready, grant(11), claim, 511).await.unwrap();
        assert!(publication([3; 32], Outcome::Rejected).unwrap().complete(&graph, &ready, grant(12), claim, 511).await.is_err());
        assert!(matches!(graph.job_status(job).unwrap(), Some(JobStatus::Complete(_))));
        drop(upload);
        graph.close().await.unwrap();
        drop(graph);
        let graph = GraphStore::open(&dir.0, 1_048_576, 1_048_576).await.unwrap();
        let second = Snapshot { event: RevisionEvent::from_producer_event([2; 32]), roots: first.roots };
        let ready = admit_projection(&graph, second.clone(), grant(13), Projection::Check(wosy_protocol::CheckOptions::default()),
            Some([3; 32]), first.event, comptime_id, vec![], false).await.unwrap();
        assert_eq!(ready.job, Some(job));
        let Some(RestoredProjection::Check(root, retained)) =
            restore_projection(&graph, &ready, grant(14), 540).await.unwrap() else {
                panic!("real persisted projection was not selected")
            };
        assert_eq!(retained.outcome, Outcome::Accepted);
        assert_ne!(root, completed);
        assert_eq!(graph.snapshot(root).unwrap().unwrap().event, second.event);
        let broken_continuity = admit_projection(&graph, second.clone(), grant(15), Projection::Check(wosy_protocol::CheckOptions::default()),
            Some([3; 32]), second.event, comptime_id, vec![], false).await.unwrap();
        assert_ne!(broken_continuity.job, Some(job));
        assert!(restore_projection(&graph, &broken_continuity, grant(16), 540).await.unwrap().is_none());
        let source_aware = admit_projection(&graph, second.clone(), grant(17),
            Projection::Check(wosy_protocol::CheckOptions::default()),
            Some([3; 32]), first.event, comptime_id, vec![], true).await.unwrap();
        assert_ne!(source_aware.job, Some(job));
        let mut annotated = second;
        let other_annotations = leaf(NodeKind::AnnotationTree, 71);
        annotated.roots.insert(RootKind::Annotations, other_annotations.id().unwrap());
        let updated_source_aware = admit_projection(&graph, annotated, grant(18),
            Projection::Check(wosy_protocol::CheckOptions::default()),
            Some([3; 32]), first.event, comptime_id, vec![other_annotations], true).await.unwrap();
        assert_ne!(updated_source_aware.job, source_aware.job);
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn collection_respects_durable_pin_and_a_later_expired_lease() {
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        let (first, nodes) = seed(1);
        let first_id = graph.publish(&first, nodes).await.unwrap();
        let (second, _) = seed(2);
        let second_id = graph.publish(&second, []).await.unwrap();
        let owner = Retainer::from_authenticated([7; 32]);
        let cas = CasStore::open(&dir.0.join("cas"), &graph).unwrap();
        graph.confirm_pin(owner, "kept", first_id, &cas).await.unwrap();
        graph.renew_lease(owner, LeaseId([1; 32]), second_id, 900).await.unwrap();
        assert!(matches!(graph.collect_graph(800, 500).await.unwrap(),
            Collection::Swept { roots_evicted: 0, .. }));
        assert!(matches!(graph.collect_graph(1000, 500).await.unwrap(),
            Collection::Swept { roots_evicted: 1, .. }));
        assert!(graph.snapshot(second_id).unwrap().is_none());
        graph.close().await.unwrap();
        drop(graph);
        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        assert_eq!(graph.pins(owner).unwrap(), vec![(String::from("kept"), first_id)]);
        assert_eq!(graph.snapshot(first_id).unwrap(), Some(first));
        assert!(graph.snapshot(second_id).unwrap().is_none());
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn automatic_dirty_pin_cannot_overwrite_a_newer_daemon_selection() {
        use retention::PinUpdate;
        use wosy_protocol::AutomaticPin;
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1_048_576, 1_048_576).await.unwrap();
        let cas = CasStore::open(&dir.0.join("cas"), &graph).unwrap();
        let who = Retainer::from_authenticated([7; 32]);
        let (first, nodes) = seed(1);
        let first = graph.publish(&first, nodes).await.unwrap();
        let (second, _) = seed(2);
        let second = graph.publish(&second, []).await.unwrap();
        graph.renew_lease(who, LeaseId([1; 32]), first, 30).await.unwrap();
        graph.renew_lease(who, LeaseId([2; 32]), second, 30).await.unwrap();
        let dirty = AutomaticPin::DirtyWorktree { worktree: "project".into() };
        assert!(matches!(graph.set_automatic_pin(who, &dirty, None, Some(first.wire()), &cas, 1)
            .await.unwrap(), PinUpdate::Retained));
        assert!(matches!(graph.set_automatic_pin(who, &dirty, Some(first.wire()), Some(second.wire()), &cas, 2)
            .await.unwrap(), PinUpdate::Retained));
        assert!(matches!(graph.set_automatic_pin(who, &dirty, Some(first.wire()), None, &cas, 3)
            .await.unwrap(), PinUpdate::Changed(Some(selected)) if selected == second));
        let branch = AutomaticPin::LatestBuild { branch: "main".into() };
        assert!(graph.set_automatic_pin(who, &branch, None, Some(second.wire()), &cas, 3).await.is_err());
        assert_eq!(graph.pins(who).unwrap(), vec![("automatic/dirty/project".to_owned(), second)]);
        assert!(!retention::explicit_pin_name("automatic/dirty/project"));
        assert!(!retention::explicit_pin_name("artifact/package/binary"));
        assert!(matches!(graph.set_automatic_pin(who, &dirty, Some(second.wire()), None, &cas, 4)
            .await.unwrap(), PinUpdate::Retained));
        assert!(graph.pins(who).unwrap().is_empty());
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn cas_reclamation_respects_uploads_and_graph_ownership() {
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0.join("graph"), 1_048_576, 1_048_576).await.unwrap();
        let other = GraphStore::open(&dir.0.join("other"), 1_048_576, 1_048_576).await.unwrap();
        let cas = CasStore::open(&dir.0.join("cas"), &graph).unwrap();
        let staged = cas.import(&b"owned staged bytes"[..]).unwrap();
        assert!(CasStore::open(&dir.0.join("cas"), &other).is_err());
        assert!(other.collect_cas(&cas, 1, 64).await.is_err());
        assert_eq!(graph.collect_cas(&cas, 1, 64).await.unwrap(), 0);
        let id = staged.id();
        drop(staged);
        assert_eq!(graph.collect_cas(&cas, 1, 64).await.unwrap(), 1);
        assert!(cas.verify_blob(id).is_err());
        graph.close().await.unwrap();
        other.close().await.unwrap();
    }

    #[tokio::test]
    async fn collection_can_advance_with_a_budget_below_the_size_of_live_graph() {
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        let (mut keep, mut nodes) = seed(1);
        let shared = keep.roots[&RootKind::ExecutableSource];
        let mut head = shared;
        for slot in 0u8..40 {
            let node = Node::new(NodeKind::SourceTree, vec![slot], vec![
                Edge { kind: EdgeKind::Contains, slot: 0, to: head },
            ]).unwrap();
            head = node.id().unwrap();
            nodes.push(node);
        }
        keep.roots.insert(RootKind::ExecutableSource, head);
        let keep_id = graph.publish(&keep, nodes).await.unwrap();
        let (discard, _) = seed(2);
        let discard_id = graph.publish(&discard, []).await.unwrap();
        let owner = Retainer::from_authenticated([6; 32]);
        let cas = CasStore::open(&dir.0.join("cas"), &graph).unwrap();
        graph.confirm_pin(owner, "live40", keep_id, &cas).await.unwrap();
        assert!(matches!(graph.collect_graph(500, 4).await.unwrap(),
            Collection::Swept { roots_evicted: 1, nodes_reclaimed: 1 }));
        graph.close().await.unwrap();
        drop(graph);

        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        assert!(matches!(graph.collect_graph(500, 4).await.unwrap(),
            Collection::Swept { roots_evicted: 0, .. }));
        assert!(graph.snapshot(discard_id).unwrap().is_none());
        let read = graph.read_authorized(keep_id.wire(), owner, 500).await.unwrap().unwrap().1;
        let path = std::iter::once((EdgeKind::Contains, 1)).chain(
            std::iter::repeat_n((EdgeKind::Contains, 0), 40)).collect::<Vec<_>>();
        assert_eq!(read.follow(&path).unwrap().unwrap().id().unwrap(), shared);
        drop(read);
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn maintenance_advances_past_live_leases_with_one_entry_per_page() {
        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1_048_576, 1_048_576).await.unwrap();
        let (first, nodes) = seed(1);
        let first_id = graph.publish(&first, nodes).await.unwrap();
        let owner = Retainer::from_authenticated([7; 32]);
        let shared = first.roots[&RootKind::ExecutableSource];
        // The retention set is larger than any one maintenance page.
        let mut keep = Vec::new();
        let mut expire = Vec::new();
        for event in 2..15 {
            let (candidate, _) = seed(event);
            let root = graph.publish(&candidate, []).await.unwrap();
            let deadline = if event % 2 == 0 { 1800 } else { 100 };
            graph.renew_lease(owner, LeaseId([event; 32]), root, deadline).await.unwrap();
            if event % 2 == 0 { keep.push(root); } else { expire.push(root); }
        }
        let active = JobRequest { phase: JobPhase::Prepare, producer: [4; 32], occurrence_context: None, check_options: None, inputs: vec![shared] };
        let job = graph.enqueue(first_id, active, JobPriority::Requested).await.unwrap();
        let claim = JobClaim { worker_event: [1; 32], expires_unix_millis: 650 };
        assert!(graph.claim_job(job, claim, 350).await.unwrap());
        for _ in 0..50 {
            assert!(matches!(graph.collect_graph(500, 1).await.unwrap(), Collection::Swept { .. }));
        }
        assert!(graph.snapshot(first_id).unwrap().is_some(), "running work lost its selected root");
        for root in &keep { assert!(graph.snapshot(*root).unwrap().is_some()); }
        for root in &expire { assert!(graph.snapshot(*root).unwrap().is_none()); }
        for _ in 0..30 { graph.collect_graph(700, 1).await.unwrap(); }
        assert!(graph.snapshot(first_id).unwrap().is_none());
        assert_eq!(graph.job_status(job).unwrap(), None);
        for root in keep { assert!(graph.snapshot(root).unwrap().is_some()); }
        graph.close().await.unwrap();
    }

    #[tokio::test]
    async fn typed_comment_delta_retains_executable_forest_after_reopen() {
        use wosy_protocol::{source::FileStructure, Identity};
        use wosy_syntax::{CanonicalCstSnapshotElement as Element, CanonicalCstSnapshotNode, SyntaxKind};

        let dir = Temp::new();
        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        let package = Identity([1; 32]);
        let name = "src/main.w".to_owned();
        let make = |comment: &str| FileStructure::from_lowered(&CanonicalCstSnapshotNode {
            kind: SyntaxKind::Root, text: String::new(),
            children: vec![
                Element::Token { kind: SyntaxKind::Identifier, text: String::from("main") },
                Element::Token { kind: SyntaxKind::TypedComment, text: comment.to_owned() },
            ],
        }).unwrap();
        let first = make("before");
        let second = make("after");
        let mut forest = SourceForest::rooted(None).unwrap();
        forest.apply(&first.delta(package, name.clone(), None).unwrap()).unwrap();
        let initial = forest.finish().unwrap();
        let (mut snapshot, mut nodes) = seed(1);
        nodes.retain(|node| !matches!(node.kind(), NodeKind::SourceTree | NodeKind::AnnotationTree));
        snapshot.roots.insert(RootKind::ExecutableSource, initial.executable);
        snapshot.roots.insert(RootKind::Annotations, initial.annotations);
        nodes.extend(initial.nodes);
        let first_id = graph.publish(&snapshot, nodes).await.unwrap();
        graph.close().await.unwrap();
        drop(graph);

        let graph = GraphStore::open(&dir.0, 1024 * 1024, 1024 * 1024).await.unwrap();
        let base = graph.read(first_id).await.unwrap().unwrap();
        let mut forest = SourceForest::rooted(Some(&base)).unwrap();
        forest.apply(&second.delta(package, name, Some(&first)).unwrap()).unwrap();
        let change = forest.finish().unwrap();
        drop(base);
        assert_eq!(change.executable, initial.executable);
        assert_ne!(change.annotations, initial.annotations);
        snapshot.event = RevisionEvent::from_producer_event([2; 32]);
        snapshot.roots.insert(RootKind::Annotations, change.annotations);
        let second_id = graph.publish(&snapshot, change.nodes).await.unwrap();
        assert_ne!(first_id, second_id);
        graph.close().await.unwrap();
    }
}
