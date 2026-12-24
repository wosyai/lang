//! Daemon adapter for the real compiler frontend. Client requests supply
//! lowered, validated CST structures, not AST or semantic facts.
use crate::graph::{Edge, EdgeKind, Error, KnownFile, Node, NodeKind};
use serde::{Deserialize, Serialize};
use std::{borrow::{Borrow, Cow}, collections::BTreeMap, sync::OnceLock};
use wosy_compiler::{
    derive_scalar_declarations_reusing_items, prepare_scalar_project, relocate_scalar_item, PreparedScalarProject,
    ScalarNamespaceBinding, ScalarPreparationInputs, ScalarProjectPreparationRejection,
    ScalarSourceDeclarations,
};
use wosy_syntax::SourceIdentity;

#[derive(Serialize, Deserialize)]
struct FileAst {
    producer: [u8; 32],
    source: SourceIdentity,
    fragments: u32,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    item_offsets: BTreeMap<u32, u32>,
}

/// The actual compiler AST plus separate typed nodes not already retained.
pub struct LoweredFile {
    value: Node,
    ast: ScalarSourceDeclarations,
    additions: Vec<Node>,
    changed_items_derived: usize,
    changed_items_reused: usize,
    reused: bool,
}

impl LoweredFile {
    pub fn graph_node(&self) -> &Node { &self.value }
    pub fn reused(&self) -> bool { self.reused }
}

#[derive(Serialize, Deserialize)]
struct StoredFragment<'a> {
    item: Option<[u8; 32]>,
    #[serde(default)]
    relative: bool,
    value: wosy_compiler::ScalarSourceFragment<'a>,
}

fn reassemble<N: Borrow<Node>>(
    header: FileAst, fragments: impl IntoIterator<Item = Result<N, Error>>,
) -> Result<ScalarSourceDeclarations, Error> {
    if header.item_offsets.last_key_value().is_some_and(|(&slot, _)| slot >= header.fragments) {
        return Err(Error::Invalid("AST item lies outside the selected file placement table"));
    }
    // Both streams have ascending slot numbers. Consume sparse placements in
    // one walk instead of looking each fragment up in a tree during reopen.
    let mut offsets = header.item_offsets.into_iter().peekable();
    let mut count = 0;
    let fragments = fragments.into_iter().map(|node| {
        let slot = count;
        if slot >= header.fragments { return Err(Error::Invalid("retained AST has an incomplete fragment set")); }
        count += 1;
        let node = node?;
        let stored: StoredFragment<'static> = serde_json::from_slice(node.borrow().data())?;
        let offset = offsets.next_if(|(placed, _)| *placed == slot).map(|(_, offset)| offset);
        match (stored.relative, offset, stored.value) {
            (false, None, value) => Ok(value),
            (true, Some(offset), wosy_compiler::ScalarSourceFragment::Item(value)) =>
                relocate_scalar_item(value.into_owned(), 0, offset)
                    .map(|value| wosy_compiler::ScalarSourceFragment::Item(Cow::Owned(value)))
                    .ok_or(Error::Invalid("relative AST item cannot be placed in its selected source")),
            _ => Err(Error::Invalid("AST item coordinate mode does not match its selected placement")),
        }
    });
    let ast = ScalarSourceDeclarations::try_from_fragments(header.source, fragments)?;
    if count != header.fragments { return Err(Error::Invalid("retained AST has an incomplete fragment set")); }
    Ok(ast)
}

fn retained_file(
    current: crate::graph::NodeId, source: &SourceIdentity, producer: [u8; 32],
    previous: Option<&Node>, graph: &crate::graph::GraphRead<'_>,
) -> Result<Option<LoweredFile>, Error> {
    let dependency = Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: current };
    let Some(cached) = previous.filter(|node| node.kind() == NodeKind::Ast && node.edges().contains(&dependency))
        else { return Ok(None); };
    let header: FileAst = serde_json::from_slice(cached.data())?;
    if header.producer != producer || &header.source != source { return Ok(None); }
    let additions = graph.ast_fragments(cached)?;
    let ast = reassemble(header, additions.iter().map(Ok))?;
    // Republish the immutable set if its prior root retired between read
    // and publication. Existing nodes still intern to their exact IDs.
    Ok(Some(LoweredFile { value: cached.clone(), ast, additions,
        changed_items_derived: 0, changed_items_reused: 0, reused: true }))
}

fn item_stamp(source: &SourceIdentity, producer: [u8; 32], syntax: &wosy_syntax::CstNode) -> [u8; 32] {
    let mut hash = blake3::Hasher::new_derive_key("Wosy untyped AST item syntax v2");
    hash.update(&producer);
    let sized = |hash: &mut blake3::Hasher, text: &str| {
        hash.update(&(text.len() as u64).to_be_bytes());
        hash.update(text.as_bytes());
    };
    for part in [&source.project, &source.package, &source.path] { sized(&mut hash, part); }
    wosy_syntax::visit_structure(syntax, |event| match event {
        wosy_syntax::Structure::Enter(kind) => {
            hash.update(&[0]);
            hash.update(&(kind as u16).to_be_bytes());
        }
        wosy_syntax::Structure::Token(kind, text) => {
            hash.update(&[1]);
            hash.update(&(kind as u16).to_be_bytes());
            sized(&mut hash, text);
        }
        wosy_syntax::Structure::Leave => { hash.update(&[2]); }
    });
    *hash.finalize().as_bytes()
}

pub fn derive_file(
    file: &KnownFile, source: SourceIdentity, producer: [u8; 32], selected: &crate::graph::GraphRead<'_>,
) -> Result<LoweredFile, Error> {
    let executable = file.canonical_cst(source, false)?;
    derive_executable(file.executable_file(), executable, producer, selected)
}

fn derive_executable(
    file: crate::graph::NodeId, executable: wosy_syntax::CanonicalCstRoot, producer: [u8; 32],
    selected: &crate::graph::GraphRead<'_>,
) -> Result<LoweredFile, Error> {
    let source = executable.source.clone();
    let mut items = Vec::new();
    let mut index_failure = None;
    let ast = derive_scalar_declarations_reusing_items(&executable, |syntax, derive| {
        let stamp = item_stamp(&source, producer, syntax);
        let offset = wosy_syntax::byte_span(syntax).start;
        let reusable = (|| -> Result<_, Error> {
            let Some((id, node)) = selected.ast_item(&stamp)? else { return Ok(None); };
            let stored: StoredFragment<'static> = serde_json::from_slice(node.data())?;
            let wosy_compiler::ScalarSourceFragment::Item(value) = stored.value else {
                return Err(Error::Invalid("AST item index points to a different fragment kind"));
            };
            if node.id()? != id || !stored.relative {
                return Err(Error::Invalid("AST index returned mismatched item or coordinate format"));
            }
            let value = relocate_scalar_item(value.into_owned(), 0, offset)
                .ok_or(Error::Invalid("cached AST item cannot occupy its current syntax position"))?;
            Ok(Some((node, value)))
        })();
        match reusable {
            Ok(Some((node, value))) => { items.push((stamp, offset, Some(node))); value }
            Ok(None) => { items.push((stamp, offset, None)); derive(syntax) }
            Err(error) => { index_failure.get_or_insert(error); items.push((stamp, offset, None)); derive(syntax) }
        }
    });
    if let Some(error) = index_failure { return Err(error); }
    let changed_items_reused = items.iter().filter(|(_, _, candidate)| candidate.is_some()).count();
    let changed_items_derived = items.len() - changed_items_reused;
    let mut items = items.into_iter();
    let mut additions = Vec::new();
    let mut edges = vec![Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: file }];
    let mut item_offsets = BTreeMap::new();
    for (slot, value) in ast.fragments().enumerate() {
        let slot = u32::try_from(slot).map_err(|_| Error::Invalid("compiler AST fragment index overflow"))?;
        let node = if let wosy_compiler::ScalarSourceFragment::Item(item) = &value {
            let (stamp, offset, previous) = items.next().ok_or(Error::Invalid("missing syntax anchor for AST item"))?;
            if let Some(node) = previous {
                item_offsets.insert(slot, offset);
                node
            } else if let Some(relative) = relocate_scalar_item(item.as_ref().clone(), offset, 0) {
                item_offsets.insert(slot, offset);
                Node::new(NodeKind::AstFragment, serde_json::to_vec(&StoredFragment {
                    item: Some(stamp), relative: true, value: wosy_compiler::ScalarSourceFragment::Item(Cow::Owned(relative)),
                })?, Vec::new())?
            } else {
                // Only cache origin-independent AST. An unrelocatable
                // diagnostic/synthetic item keeps its exact original position.
                Node::new(NodeKind::AstFragment, serde_json::to_vec(&StoredFragment {
                    item: None, relative: false, value,
                })?, Vec::new())?
            }
        } else {
            Node::new(NodeKind::AstFragment, serde_json::to_vec(&StoredFragment {
                item: None, relative: false, value,
            })?, Vec::new())?
        };
        let id = node.id()?;
        additions.push(node);
        edges.push(Edge { kind: EdgeKind::Contains, slot, to: id });
    }
    if items.next().is_some() { return Err(Error::Invalid("unused syntax anchor for AST item")); }
    let fragments = u32::try_from(edges.len() - 1).map_err(|_| Error::Invalid("compiler AST fragment index overflow"))?;
    let graph = Node::new(NodeKind::Ast, serde_json::to_vec(&FileAst { producer, source, fragments, item_offsets })?, edges)?;
    Ok(LoweredFile { value: graph, ast, additions, changed_items_derived, changed_items_reused, reused: false })
}

/// Calls the same compiler Prepare as Build and Check consume. No independent
/// parser, fallback analyzer, proof verification, ownership or LLVM runs here.
pub fn prepare(
    inputs: impl IntoIterator<Item = (LoweredFile, Vec<ScalarNamespaceBinding>)>,
    initialization_order: Vec<SourceIdentity>,
    options: ScalarPreparationInputs,
) -> Result<PreparedScalarProject, ScalarProjectPreparationRejection> {
    let declarations = inputs.into_iter().map(|(file, aliases)| (file.ast, aliases)).collect();
    prepare_scalar_project(declarations, initialization_order, options)
}

/// Compiler consumer boundary: both projections receive the one real
/// prepared project in memory, while the persisted tree records its inputs.
type KernelInputs = (
    Vec<(ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)>,
    Vec<SourceIdentity>,
    ScalarPreparationInputs,
);

#[derive(serde::Serialize, serde::Deserialize)]
struct PreparationRecord<Order = Vec<SourceIdentity>, Routing = Vec<(SourceIdentity, Vec<ScalarNamespaceBinding>)>> {
    producer: [u8; 32],
    layout: wosy_compiler::ScalarTargetLayout,
    order: Order,
    routing: Routing,
}

fn encode_preparation_record(
    producer: [u8; 32], layout: wosy_compiler::ScalarTargetLayout, order: &[SourceIdentity],
    declarations: &[(ScalarSourceDeclarations, Vec<ScalarNamespaceBinding>)],
) -> Result<Vec<u8>, Error> {
    Ok(serde_json::to_vec(&PreparationRecord {
        producer, layout, order,
        routing: declarations.iter().map(|(ast, bindings)| (ast.source(), bindings.as_slice())).collect::<Vec<_>>(),
    })?)
}

#[derive(Debug)]
pub enum KernelError {
    Graph(Error),
    Compiler(ScalarProjectPreparationRejection),
}

pub struct PreparedRevision {
    pub snapshot: crate::graph::SnapshotId,
    pub occurrence_context: crate::graph::RevisionEvent,
    prepared: OnceLock<Result<PreparedScalarProject, KernelError>>,
    pub files_rederived: usize,
    pub files_reused: usize,
    pub changed_items_derived: usize,
    pub changed_items_reused: usize,
}

impl PreparedRevision {
    /// A retained validated Prepare can satisfy a completed projection without
    /// constructing a second in-memory typed project. A new projection can
    /// request that project lazily through the exact same compiler.
    pub fn typed(&self, store: &crate::graph::GraphStore) -> Result<&PreparedScalarProject, &KernelError> {
        self.prepared.get_or_init(|| {
            let (declarations, order, options) = self.load_kernel(store).map_err(KernelError::Graph)?;
            prepare_scalar_project(declarations, order, options).map_err(KernelError::Compiler)
        }).as_ref()
    }

    fn load_kernel(&self, store: &crate::graph::GraphStore) -> Result<KernelInputs, Error> {
        store.with_selected_asts(self.snapshot, |root, asts| {
            let record: PreparationRecord = serde_json::from_slice(root.data())?;
            let ast_count = root.edges().iter().filter(|edge| edge.kind == EdgeKind::Contains).count();
            if ast_count != record.routing.len() {
                return Err(Error::Invalid("retained Prepare AST count does not match routing"));
            }
            let mut declarations = Vec::with_capacity(record.routing.len());
            for (slot, (source, aliases)) in record.routing.into_iter().enumerate() {
                let selected = asts.file(slot)?;
                let header: FileAst = serde_json::from_slice(selected.header().data())?;
                if header.producer != record.producer || header.source != source {
                    return Err(Error::Invalid("retained AST has different provenance than its Prepare"));
                }
                declarations.push((reassemble(header, selected.fragments()?)?, aliases));
            }
            let options = ScalarPreparationInputs { target_layout: record.layout };
            Ok((declarations, record.order, options))
        })
    }

    /// Borrow an already typed kernel while an older graph read is open.
    /// Never re-enter the graph's read barrier inside this method.
    pub(crate) fn resident_typed(&self) -> Option<&PreparedScalarProject> {
        self.prepared.get().and_then(|prepared| prepared.as_ref().ok())
    }

    /// A cached reconstruction error is not a resident compiler project.
    pub fn typed_is_resident(&self) -> bool { self.resident_typed().is_some() }
}

#[derive(Debug)]
pub enum PrepareError {
    Graph(Error),
    User(ScalarProjectPreparationRejection),
    Draft { snapshot: crate::graph::SnapshotId, rejection: ScalarProjectPreparationRejection },
}

impl From<Error> for PrepareError { fn from(error: Error) -> Self { Self::Graph(error) } }

/// Useful prepare work does not require a Build or Check projection or
/// compiler execution. Previous AST nodes have been chosen by the daemon
/// from a workspace-authorized snapshot.
/// Resolver-owned selection from actual package configuration and dependency
/// roots, never identities invented by the client.
pub struct SelectedSource {
    pub package: wosy_protocol::Identity,
    pub path: String,
    pub project_name: String,
    pub package_name: String,
    pub bindings: Vec<ScalarNamespaceBinding>,
}

type SourceKey = (wosy_protocol::Identity, String, String, String);

/// A grounded source selector for namespace resolution. The resolver starts
/// at the target's real entry and follows the namespaces it finds here.
/// Typed Prepare consumes these same cached declarations, not a second
/// interpretation of imports or a file list asserted by the client.
pub struct SourceCatalog<'read, 'store> {
    current: &'read crate::graph::GraphRead<'store>,
    producer: [u8; 32],
    files: std::collections::BTreeMap<SourceKey, LoweredFile>,
}

impl SourceCatalog<'_, '_> {
    fn key(source: &SelectedSource) -> SourceKey {
        (source.package, source.path.clone(), source.project_name.clone(), source.package_name.clone())
    }

    /// Discover source declarations only through this Prepare's admitted
    /// catalog. Neither the path nor occurrence comes from the runner.
    pub fn authored_comptime_fragments(&self, selected: &SelectedSource)
        -> Result<Vec<crate::comptime::DiscoveredFragment>, Error>
    {
        let (_, source) = self.current.selected_file_provenance(
            selected.package, &selected.path, selected.project_name.clone(), selected.package_name.clone(),
        )?.ok_or(Error::Invalid("comptime needs a resolved source in the selected package"))?;
        crate::comptime::AuthoredFragment::selected(self.current, selected.package, &source)
    }

    pub fn declarations(&mut self, selected: &SelectedSource) -> Result<Option<&ScalarSourceDeclarations>, Error> {
        use std::collections::btree_map::Entry;
        let output = match self.files.entry(Self::key(selected)) {
            Entry::Occupied(ready) => ready.into_mut(),
            Entry::Vacant(open) => {
                let Some(ast) = Self::load(self.current, self.producer, selected)? else { return Ok(None); };
                open.insert(ast)
            }
        };
        Ok(Some(&output.ast))
    }

    fn load(current: &crate::graph::GraphRead<'_>, producer: [u8; 32], selected: &SelectedSource)
        -> Result<Option<LoweredFile>, Error>
    {
        let Some((file, candidate)) = current.selected_file_ast(
            selected.package, &selected.path, selected.project_name.clone(), selected.package_name.clone(), producer,
        )? else { return Ok(None); };
        if let Some(cached) = retained_file(file.id, &file.source, producer, candidate.as_ref(), current)? {
            Ok(Some(cached))
        } else {
            Ok(Some(derive_executable(file.id, file.restore()?, producer, current)?))
        }
    }

    fn take(&mut self, selected: &SelectedSource) -> Result<LoweredFile, Error> {
        if let Some(cached) = self.files.remove(&Self::key(selected)) { return Ok(cached); }
        Self::load(self.current, self.producer, selected)?
            .ok_or(Error::Invalid("resolved source is absent from the accepted snapshot"))
    }
}

pub struct PrepareBatch {
    source: crate::graph::Snapshot,
    producer: [u8; 32],
    inputs: Vec<(LoweredFile, Vec<ScalarNamespaceBinding>)>,
    prior_preparation: Option<Node>,
}

impl PrepareBatch {
    pub fn new(source: crate::graph::Snapshot, producer: [u8; 32]) -> Self {
        Self { source, producer, inputs: Vec::new(), prior_preparation: None }
    }

    /// Every file is selected through a source capability; candidates in
    /// the global store are valid only for the exact file and AST producer.
    fn from_source(
        mut catalog: SourceCatalog<'_, '_>,
        files: impl IntoIterator<Item = SelectedSource>,
        prior_preparation: Option<Node>,
    ) -> Result<Self, Error> {
        let mut batch = Self::new(catalog.current.selected_snapshot()?, catalog.producer);
        batch.prior_preparation = prior_preparation;
        let mut routed = std::collections::BTreeSet::new();
        for entry in files {
            if !routed.insert((entry.package, entry.path.clone())) {
                return Err(Error::Invalid("namespace resolution selected the same source more than once"));
            }
            let ast = catalog.take(&entry)?;
            batch.add(ast, entry.bindings);
        }
        if routed.is_empty() {
            return Err(Error::Invalid("namespace resolution selected no target source"));
        }
        Ok(batch)
    }

    pub fn add(&mut self, file: LoweredFile, aliases: Vec<ScalarNamespaceBinding>) {
        self.inputs.push((file, aliases));
    }

    pub async fn finish(
        self,
        store: &crate::graph::GraphStore,
        grant: crate::graph::LeaseGrant,
        initialization_order: Vec<SourceIdentity>,
        options: ScalarPreparationInputs,
        occurrence_context: crate::graph::RevisionEvent,
    ) -> Result<PreparedRevision, PrepareError> {
        self.finish_at(store, grant, initialization_order, options, occurrence_context, None).await
    }

    async fn finish_at(
        self,
        store: &crate::graph::GraphStore,
        grant: crate::graph::LeaseGrant,
        initialization_order: Vec<SourceIdentity>,
        options: ScalarPreparationInputs,
        occurrence_context: crate::graph::RevisionEvent,
        observed_at: Option<u64>,
    ) -> Result<PreparedRevision, PrepareError> {
        use crate::graph::RootKind;
        let mut source = self.source;
        // Changed source invalidates projections until their real producers
        // attach an answer. Neither phase is synthesized here.
        source.roots.remove(&RootKind::Build);
        source.roots.remove(&RootKind::Check);
        source.roots.remove(&RootKind::Comptime);
        source.roots.remove(&RootKind::ComptimeDraft);
        let mut ast_nodes = Vec::new();
        let mut declarations = Vec::new();
        let mut edges = Vec::new();
        let mut routed_sources = Vec::with_capacity(self.inputs.len());
        let mut files_rederived = 0;
        let mut files_reused = 0;
        let mut changed_items_derived = 0;
        let mut changed_items_reused = 0;
        for (slot, (entry, aliases)) in self.inputs.into_iter().enumerate() {
            let ast_id = entry.value.id()?;
            edges.push(Edge {
                to: ast_id,
                kind: EdgeKind::Contains,
                slot: u32::try_from(slot).map_err(|_| Error::Invalid("prepare inputs exceed graph format"))?,
            });
            if entry.reused { files_reused += 1; } else { files_rederived += 1; }
            routed_sources.push(entry.ast.source().clone());
            changed_items_derived += entry.changed_items_derived;
            changed_items_reused += entry.changed_items_reused;
            ast_nodes.extend(entry.additions);
            ast_nodes.push(entry.value);
            declarations.push((entry.ast, aliases));
        }
        for (slot, role) in [RootKind::ProjectConfig, RootKind::ExecutableSource, RootKind::Dependencies]
            .into_iter().enumerate()
        {
            if let Some(&to) = source.roots.get(&role) {
                edges.push(Edge { to, kind: EdgeKind::DerivedFrom, slot: slot as u32 });
            }
        }
        // The graph owns encoded bytes, not a second copy of the compiler's
        // alias tables or initialization order. Readers still deserialize
        // the same owned record. Keep just source identities for draft facts.
        let data = encode_preparation_record(self.producer, options.target_layout, &initialization_order, &declarations)?;
        let root = Node::new(NodeKind::Lowered, data, edges)?;
        let root_id = root.id()?;
        // The ordinary resolver has traversed this revision. An edit in an
        // unreachable file changes the workspace tree, not the kernel inputs.
        // Compare the full routed record (including alias targets and order)
        // and every edge, except the destination of the workspace source edge.
        // Do not transplant the old root, occurrence context or projections.
        let same_kernel = self.prior_preparation.as_ref().is_some_and(|prior| {
            prior.kind() == root.kind() && prior.data() == root.data() && prior.blobs() == root.blobs()
                && prior.edges().len() == root.edges().len()
                && prior.edges().iter().zip(root.edges()).all(|(a, b)| {
                    a == b || (a.kind == EdgeKind::DerivedFrom && a.slot == 1 && a.kind == b.kind && a.slot == b.slot)
                })
        });
        // A Parse publication has no Preparation slot. After routing the
        // selected inputs, the exact reconstructed kernel may nevertheless
        // have a retained successful Prepare. A bare Lowered node (also
        // stored by comptime drafts) is not such evidence.
        let mut validated = same_kernel;
        if !validated && files_rederived == 0 && files_reused != 0 {
            if let Some(now) = observed_at {
                validated = store.has_retained_preparation(root_id, grant.principal, now).await?;
            }
        }
        let prepared = match (!validated).then(|| prepare_scalar_project(declarations, initialization_order, options)) {
            None => OnceLock::new(),
            Some(Ok(typed)) => OnceLock::from(Ok(typed)),
            Some(Err(rejection)) if !rejection.comptime_type_observations().is_empty() => {
                let sources: std::collections::HashMap<_, _> = routed_sources.iter()
                    .zip(root.edges().iter().filter(|edge| edge.kind == EdgeKind::Contains).map(|edge| edge.to)).collect();
                let mut facts = vec![Edge { to: root_id, kind: EdgeKind::DerivedFrom, slot: 0 }];
                for (slot, observation) in rejection.comptime_type_observations().iter().enumerate() {
                    let authored_ast = sources.get(&observation.source)
                        .ok_or(Error::Invalid("comptime typing has no canonical AST input"))?;
                    let fact = Node::new(NodeKind::ComptimeTyping,
                        serde_json::to_vec(&observation).map_err(Error::from)?,
                        vec![Edge { to: *authored_ast, kind: EdgeKind::DerivedFrom, slot: 0 }])?;
                    facts.push(Edge {
                        to: fact.id()?, kind: EdgeKind::Contains,
                        slot: u32::try_from(slot).map_err(|_| Error::Invalid("comptime typing exceeds graph format"))?,
                    });
                    ast_nodes.push(fact);
                }
                let draft = Node::new(NodeKind::ComptimeDraft, COMPTIME_DRAFT_SCHEMA.to_vec(), facts)?;
                source.roots.remove(&RootKind::Preparation);
                source.roots.insert(RootKind::ComptimeDraft, draft.id()?);
                ast_nodes.extend([root, draft]);
                let snapshot = store.publish_with_lease(&source, ast_nodes, Some(grant)).await?;
                return Err(PrepareError::Draft { snapshot, rejection });
            }
            Some(Err(rejection)) => return Err(PrepareError::User(rejection)),
        };
        source.roots.insert(RootKind::Preparation, root_id);
        ast_nodes.push(root);
        let snapshot = store.publish_with_lease(&source, ast_nodes, Some(grant)).await?;
        Ok(PreparedRevision { snapshot, occurrence_context, prepared, files_rederived, files_reused,
            changed_items_derived, changed_items_reused })
    }
}

const COMPTIME_DRAFT_SCHEMA: &[u8] = b"comptime-typing-v1";

/// A typed candidate retained for the canonical specialization producer.
/// This deliberately offers neither a PreparedRevision nor an evaluator value.
pub struct ComptimeTypingInput {
    pub node: crate::graph::NodeId,
    pub source_ast: crate::graph::NodeId,
    pub observation: wosy_compiler::ComptimeTypeObservation,
}

pub async fn read_comptime_draft(
    selected: &crate::graph::GraphRead<'_>,
) -> Result<Option<Vec<ComptimeTypingInput>>, Error> {
    use crate::graph::RootKind;
    let Some(root) = selected.component_async(RootKind::ComptimeDraft).await? else { return Ok(None); };
    if root.data() != COMPTIME_DRAFT_SCHEMA {
        return Err(Error::Invalid("unknown comptime draft producer schema"));
    }
    let candidate = selected.selected_dependency_async(&root, 0).await?
        .filter(|node| node.kind() == NodeKind::Lowered)
        .ok_or(Error::Invalid("comptime draft candidate input is not a lowered node"))?;
    let selected_asts: std::collections::BTreeSet<_> = candidate.edges().iter()
        .filter(|edge| edge.kind == EdgeKind::Contains).map(|edge| edge.to).collect();
    let mut source_headers = std::collections::BTreeMap::new();
    let mut inputs = Vec::new();
    for (slot, member) in root.edges().iter().filter(|edge| edge.kind == EdgeKind::Contains).enumerate() {
        if member.slot as usize != slot {
            return Err(Error::Invalid("comptime draft typing members are not contiguous"));
        }
        let fact = selected.selected_relation_async(&root, EdgeKind::Contains, member.slot).await?
            .filter(|node| node.kind() == NodeKind::ComptimeTyping)
            .ok_or(Error::Invalid("comptime draft member is not a type observation"))?;
        let [Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: source_ast }] = fact.edges() else {
            return Err(Error::Invalid("comptime draft type has no canonical source AST"));
        };
        if !selected_asts.contains(source_ast) {
            return Err(Error::Invalid("comptime typing source belongs to another candidate"));
        }
        use std::collections::btree_map::Entry;
        let header = match source_headers.entry(*source_ast) {
            Entry::Occupied(header) => header.into_mut(),
            Entry::Vacant(slot) => {
                let ast = selected.selected_dependency_async(&fact, 0).await?
                    .filter(|node| node.kind() == NodeKind::Ast)
                    .ok_or(Error::Invalid("comptime typing has no source AST"))?;
                slot.insert(serde_json::from_slice::<FileAst>(ast.data())?)
            }
        };
        let observation: wosy_compiler::ComptimeTypeObservation = serde_json::from_slice(fact.data())?;
        if header.source != observation.source {
            return Err(Error::Invalid("comptime typing has inconsistent source provenance"));
        }
        inputs.push(ComptimeTypingInput { node: member.to, source_ast: *source_ast, observation });
    }
    if inputs.is_empty() { return Err(Error::Invalid("comptime draft has no type observations")); }
    Ok(Some(inputs))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResolutionIdentity {
    pub project_config: wosy_protocol::Identity,
    pub dependencies: wosy_protocol::Identity,
    pub profile: wosy_protocol::Identity,
}

pub struct ResolvedConfiguration {
    pub identity: ResolutionIdentity,
    pub dependency_roots: Vec<crate::graph::NodeId>,
    pub dependency_nodes: Vec<Node>,
}

pub struct ResolvedRouting {
    pub selected_files: Vec<SelectedSource>,
    pub initialization_order: Vec<SourceIdentity>,
    pub target: ScalarPreparationInputs,
}

pub enum RoutingError {
    Graph(Error),
    Rejected(Vec<wosy_protocol::Diagnostic>),
}
impl From<Error> for RoutingError {
    fn from(error: Error) -> Self { Self::Graph(error) }
}

pub enum PreparationResponse {
    Prepared(PreparedRevision),
    Rejected {
        source_snapshot: crate::graph::SnapshotId,
        diagnostics: Vec<wosy_protocol::Diagnostic>,
    },
    /// Typed, but still dependent on the client evaluator. It is neither a
    /// rejected source program nor authority for a Build or Check result.
    ComptimePending {
        source_snapshot: crate::graph::SnapshotId,
        draft: crate::graph::SnapshotId,
        planning: Box<wosy_compiler::ScalarComptimePreparation>,
        occurrence_context: crate::graph::RevisionEvent,
    },
    ReconcileBase,
}

pub struct PreparationRequest {
    pub projection: wosy_protocol::Projection,
    pub base: Option<wosy_protocol::Identity>,
    pub revision: wosy_protocol::WorkspaceRevision,
    pub deltas: Vec<wosy_protocol::CstDelta>,
}

pub struct PreparationScope {
    pub source: crate::graph::LeaseGrant,
    pub prepared: crate::graph::LeaseGrant,
    pub derive_inputs: crate::graph::LeaseGrant,
    pub result: crate::graph::LeaseGrant,
    pub now_unix_millis: u64,
    pub schema: crate::source_revision::ProducerSchema,
    pub prepare_producer: [u8; 32],
}

/// Publish the CST delta, open the exact resulting root and run the
/// canonical compiler preparation. All compiler inputs must come from the
/// host's actual project resolver. The prepared lease remains live while the
/// client evaluates Comptime from that preparation.
pub async fn prepare_revision(
    store: &crate::graph::GraphStore,
    scope: PreparationScope,
    request: PreparationRequest,
    inputs: ResolvedConfiguration,
    route: impl FnOnce(&mut SourceCatalog<'_, '_>) -> Result<ResolvedRouting, RoutingError>,
) -> Result<PreparationResponse, PrepareError> {
    use crate::source_revision::SourcePublication;
    let PreparationScope { source, prepared, now_unix_millis, schema, prepare_producer, .. } = scope;
    let requested = ResolutionIdentity {
        project_config: request.revision.project_config,
        dependencies: request.revision.dependencies,
        profile: request.revision.profile,
    };
    if requested != inputs.identity {
        return Err(Error::ObservationChanged.into());
    }
    if source.principal != prepared.principal || source.lease == prepared.lease {
        return Err(Error::Invalid("source and Prepare require distinct leases of the same workspace").into());
    }
    if source.expires_unix_millis <= now_unix_millis || prepared.expires_unix_millis <= now_unix_millis {
        return Err(Error::Invalid("Prepare received an already expired lease").into());
    }
    let base = if let Some(base) = request.base {
        let Some((_, read)) = store.read_authorized(base, source.principal, now_unix_millis).await?
            else { return Ok(PreparationResponse::ReconcileBase); };
        Some(read)
    } else {
        None
    };
    let publication = SourcePublication::prepare(
        base.as_ref(), &request.revision, &request.deltas, schema, inputs.dependency_roots, inputs.dependency_nodes,
    )?;
    let previous_preparation = base.as_ref().map(|read| read.component(crate::graph::RootKind::Preparation))
        .transpose()?.flatten();
    drop(base);
    let occurrence_context = publication.occurrence_context;
    let current = publication.publish_for_session(store, source).await?;
    if let Some(root) = &previous_preparation {
        use crate::graph::RootKind;
        let mut snapshot = store.snapshot(current)?.ok_or(Error::Invalid("new source changed before Prepare"))?;
        let expected = [RootKind::ProjectConfig, RootKind::ExecutableSource, RootKind::Dependencies]
            .into_iter().map(|role| snapshot.roots.get(&role).copied());
        let seen = root.edges().iter().filter(|edge| edge.kind == EdgeKind::DerivedFrom).map(|edge| Some(edge.to));
        if expected.eq(seen) {
            #[derive(serde::Deserialize)]
            struct StoredProducer { producer: [u8; 32] }
            let stored: StoredProducer = serde_json::from_slice(root.data()).map_err(Error::from)?;
            if stored.producer == prepare_producer {
                let retained = root.id()?;
                snapshot.roots.insert(RootKind::Preparation, retained);
                match store.publish_with_lease(&snapshot, [], Some(prepared)).await {
                    Ok(snapshot) => {
                        // Same compiler root, different source event if
                        // there was a rejected revision in between.
                        return Ok(PreparationResponse::Prepared(PreparedRevision {
                            snapshot, occurrence_context, prepared: OnceLock::new(),
                            files_rederived: 0, changed_items_derived: 0, changed_items_reused: 0,
                            files_reused: root.edges().iter().filter(|edge| edge.kind == EdgeKind::Contains).count(),
                        }));
                    }
                    // The old base may expire after reading its metadata.
                    // Reuse is not evidence if its selected graph retired.
                    Err(Error::Missing(node)) if node == retained => {}
                    Err(error) => return Err(error.into()),
                }
            }
        }
    }
    let (batch, routing) = {
        let Some((_, read)) = store.read_authorized(current.wire(), source.principal, now_unix_millis).await?
            else { return Ok(PreparationResponse::ReconcileBase); };
        let mut catalog = SourceCatalog { current: &read, producer: prepare_producer,
            files: std::collections::BTreeMap::new() };
        let routing = match route(&mut catalog) {
            Ok(routing) => routing,
            Err(RoutingError::Graph(error)) => return Err(error.into()),
            Err(RoutingError::Rejected(diagnostics)) => return Ok(PreparationResponse::Rejected {
                source_snapshot: current, diagnostics,
            }),
        };
        let batch = PrepareBatch::from_source(catalog, routing.selected_files, previous_preparation)?;
        (batch, (routing.initialization_order, routing.target))
    };
    match batch.finish_at(store, prepared, routing.0, routing.1, occurrence_context, Some(now_unix_millis)).await {
        Ok(value) => Ok(PreparationResponse::Prepared(value)),
        Err(PrepareError::User(rejection)) => Ok(PreparationResponse::Rejected {
            source_snapshot: current,
            diagnostics: rejection.into_ordered_diagnostics().into_iter().map(compiler_diagnostic).collect(),
        }),
        Err(PrepareError::Draft { snapshot, rejection }) => {
            let planning = rejection.into_comptime_preparation()
                .ok_or(Error::Invalid("stored comptime draft has no canonical typed plan"))?;
            Ok(PreparationResponse::ComptimePending {
                source_snapshot: current, draft: snapshot, planning: Box::new(planning), occurrence_context,
            })
        },
        Err(error) => Err(error),
    }
}

/// Publish the real compiler's closed specialization project under the
/// selected accepted draft. Its typed preparation depends on that exact
/// comptime input root, not only on unchanged source/configuration.
pub async fn publish_final_comptime_preparation(
    store: &crate::graph::GraphStore, draft: &crate::session::ComptimeDraft,
    accepted: crate::graph::SnapshotId, grant: crate::graph::LeaseGrant, now: u64,
    typed: PreparedScalarProject,
) -> Result<PreparedRevision, Error> {
    use crate::graph::RootKind;
    if grant.expires_unix_millis <= now {
        return Err(Error::Invalid("finalized comptime preparation lease expired"));
    }
    let mut original = store.snapshot(draft.snapshot)?.ok_or(Error::Invalid("original typed draft is unavailable"))?;
    let (_, selected) = store.read_authorized(accepted.wire(), grant.principal, now).await?
        .ok_or(Error::Invalid("accepted comptime values are not retained for this authority"))?;
    let mut output = selected.selected_snapshot()?;
    let value_root = *output.roots.get(&RootKind::Comptime)
        .ok_or(Error::Invalid("final comptime preparation requires the accepted value root"))?;
    if original.roots.insert(RootKind::Comptime, value_root).is_some() || original != output
        || output.roots.contains_key(&RootKind::Preparation)
    {
        return Err(Error::Invalid("accepted values do not belong to the exact typed draft"));
    }
    let draft_node = selected.component_async(RootKind::ComptimeDraft).await?
        .ok_or(Error::Invalid("expected typed draft graph records"))?;
    let base = selected.selected_relation_async(&draft_node, EdgeKind::DerivedFrom, 0).await?
        .filter(|node| node.kind() == NodeKind::Lowered)
        .ok_or(Error::Invalid("typed draft no longer has its canonical lexical preparation"))?;
    let record: PreparationRecord = serde_json::from_slice(base.data())?;
    if typed.project().initialization_order != record.order
        || !typed.project().modules.iter().map(|module| &module.source)
            .eq(record.routing.iter().map(|(source, _)| source))
    {
        return Err(Error::Invalid("compiled specialization changed the selected program identity"));
    }
    let mut edges = base.edges().to_vec();
    edges.push(Edge { kind: EdgeKind::DerivedFrom, slot: 3, to: value_root });
    let root = Node::new(NodeKind::Lowered, base.data().to_vec(), edges)?;
    output.roots.remove(&RootKind::ComptimeDraft);
    output.roots.insert(RootKind::Preparation, root.id()?);
    drop(selected);
    let snapshot = store.publish_with_lease(&output, [root], Some(grant)).await?;
    Ok(PreparedRevision { snapshot, occurrence_context: draft.occurrence_context, prepared: OnceLock::from(Ok(typed)),
        files_rederived: 0, files_reused: 0, changed_items_derived: 0, changed_items_reused: 0 })
}

pub(crate) fn compiler_diagnostic(diagnostic: wosy_compiler::Diagnostic) -> wosy_protocol::Diagnostic {
    use wosy_compiler::{DiagnosticLabelKind, DiagnosticSeverity};
    use wosy_protocol::{Diagnostic, DiagnosticLabel, Severity};
    let severity = match diagnostic.severity {
        DiagnosticSeverity::Error => Severity::Error,
        DiagnosticSeverity::Warning => Severity::Warning,
        DiagnosticSeverity::Note => Severity::Note,
    };
    Diagnostic {
        code: diagnostic.code,
        message: diagnostic.message,
        severity,
        labels: diagnostic.labels.into_iter().map(|label| DiagnosticLabel {
            primary: label.kind == DiagnosticLabelKind::Primary,
            canonical_base_span: label.span,
            message: label.message,
        }).collect(),
        notes: diagnostic.notes,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{graph::{GraphStore, LeaseGrant, LeaseId, Retainer}, source_revision::ProducerSchema};
    use wosy_protocol::{source::FileStructure, Identity, WorkspaceRevision};

    #[test]
    fn encoded_preparation_keeps_the_owned_route_bytes_and_the_compilers_bindings() {
        let parse = |path: &str, text: &str| {
            let source = SourceIdentity::new("demo".into(), "main".into(), path.into(), "r1".into());
            let parsed = wosy_syntax::parse(source, text.into(), &[]);
            assert!(parsed.is_valid(), "{:?}", parsed.errors);
            wosy_compiler::derive_scalar_declarations_from_cst(&parsed.canonical_cst())
        };
        let lib = parse("lib.w", "%%start\ni32() answer = fn { 42 };\n%%end");
        let app = parse("app.w", "%%start\nlib = namespace main \"lib.w\";\ni32() call = fn { lib.answer() };\n%%end");
        let ns = app.namespaces().next().unwrap();
        let binding = ScalarNamespaceBinding { binding: ns.binding.clone(), target: lib.source().clone(), span: ns.span };
        let order = vec![lib.source().clone(), app.source().clone()];
        let declarations = vec![(app, vec![binding]), (lib, vec![])];
        let layout = wosy_compiler::ScalarTargetLayout::NATIVE64;
        let expected: PreparationRecord = PreparationRecord {
            producer: [12; 32], layout, order: order.clone(),
            routing: declarations.iter().map(|(ast, bindings)| (ast.source().clone(), bindings.clone())).collect(),
        };
        let actual = encode_preparation_record(expected.producer, layout, &order, &declarations).unwrap();
        assert_eq!(actual, serde_json::to_vec(&expected).unwrap());
        let restored: PreparationRecord = serde_json::from_slice(&actual).unwrap();
        assert_eq!(restored.order, order);
        assert_eq!(restored.routing, expected.routing);
        let typed = prepare_scalar_project(declarations, order, ScalarPreparationInputs { target_layout: layout }).unwrap();
        assert_eq!(typed.project().initialization_order, restored.order);
    }

    #[test]
    fn reassembles_mixed_declaration_fragments_in_compiler_order() {
        let source = SourceIdentity::new("example".into(), "main".into(), "mixed.w".into(), "r1".into());
        let parsed = wosy_syntax::parse(source.clone(), concat!("%%start\n", "struct Empty {}\n",
            "i32() first = fn { 7 };\n", "enum Status { open; closed; }\n",
            "i32() second = fn { 1 };\n", "%%end").into(), &[]);
        assert!(parsed.is_valid(), "{:?}", parsed.errors);
        let expected = wosy_compiler::derive_scalar_declarations_from_cst(&parsed.canonical_cst());
        let mut kinds = [0_usize; 4];
        let mut item_offsets = BTreeMap::new();
        let fragments: Vec<_> = expected.fragments().enumerate().map(|(slot, value)| {
            use wosy_compiler::ScalarSourceFragment::*;
            kinds[match &value { Item(_) => 0, Struct(_) => 1, Enum(_) => 2, SyntaxDiagnostic(_) => 3 }] += 1;
            // Keep the first item absolute and the second relative. Remaining
            // struct/enum declarations carry no placement entries.
            let (relative, value) = match value {
                Item(item) if kinds[0] == 2 => {
                    let offset = 1;
                    item_offsets.insert(slot as u32, offset);
                    (true, Item(Cow::Owned(relocate_scalar_item(item.into_owned(), offset, 0).unwrap())))
                }
                value => (false, value),
            };
            Node::new(NodeKind::AstFragment, serde_json::to_vec(&StoredFragment {
                item: None, relative, value,
            }).unwrap(), vec![]).unwrap()
        }).collect();
        assert_eq!(kinds, [2, 1, 1, 0]);
        let header = || FileAst { source: source.clone(), producer: [12; 32], fragments: fragments.len().try_into().unwrap(),
            item_offsets: item_offsets.clone() };
        let actual = reassemble(header(), fragments.iter().map(Ok)).unwrap();
        assert_eq!(serde_json::to_vec(&actual).unwrap(), serde_json::to_vec(&expected).unwrap());
        assert!(matches!(reassemble(header(), fragments.iter().take(3).map(Ok)),
            Err(Error::Invalid("retained AST has an incomplete fragment set"))));
        assert!(matches!(reassemble(header(), fragments.iter().chain(fragments.first()).map(Ok)),
            Err(Error::Invalid("retained AST has an incomplete fragment set"))));

    }

    fn file(path: &str, name: &str, value: u8) -> FileStructure {
        let source = SourceIdentity::new("worktree".into(), "main".into(), path.into(), String::new());
        let parsed = wosy_syntax::parse(source, format!("%%start\ni32() {name} = fn {{ {value} }};\ni32() {name}keep = fn {{ {name}() + {name}() }};\n%%end\n"), &[]);
        assert!(parsed.errors.is_empty());
        FileStructure::from_lowered(&parsed.canonical_cst().snapshot().root).unwrap()
    }

    async fn prepare_fixture(
        store: &GraphStore, scope: PreparationScope, request: PreparationRequest,
        files: &[(&str, &FileStructure)], package: Identity,
    ) -> Result<PreparationResponse, PrepareError> {
        let configuration = ResolvedConfiguration {
            identity: ResolutionIdentity {
                project_config: Identity([1; 32]), dependencies: Identity([2; 32]), profile: Identity([3; 32]),
            },
            dependency_roots: vec![], dependency_nodes: vec![],
        };
        let selected_files = files.iter().map(|(path, _)| SelectedSource {
            package, path: (*path).into(), project_name: "worktree".into(),
            package_name: "main".into(), bindings: vec![],
        }).collect::<Vec<_>>();
        let initialization_order = files.iter().map(|(path, structure)| SourceIdentity::new(
            "worktree".into(), "main".into(), (*path).into(),
            blake3::Hash::from_bytes(structure.executable.0).to_hex().to_string(),
        )).collect();
        prepare_revision(store, scope, request, configuration, |catalog| {
            // The two-file cold/edit/reopen fixture exercises both ways to
            // hand off a selected file: a catalog hit after resolver discovery
            // and direct loading of an already selected path.
            for selected in selected_files.iter().step_by(2) {
                let declarations = catalog.declarations(selected)?
                    .ok_or(Error::Invalid("fixture file missing from the accepted graph"))?;
                assert!(declarations.namespaces().next().is_none());
            }
            Ok(ResolvedRouting {
                selected_files, initialization_order,
                target: ScalarPreparationInputs { target_layout: wosy_compiler::ScalarTargetLayout::NATIVE64 },
            })
        }).await
    }

    #[tokio::test]
    async fn full_prepare_after_reopen_reuses_a_pinned_kernel_but_rederives_after_eviction() {
        use crate::graph::{CasStore, Collection, RootKind};
        let path = std::env::temp_dir().join(format!("wosy-retained-prepare-{}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        struct Remove(std::path::PathBuf);
        impl Drop for Remove {
            fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
        }
        let _remove = Remove(path.clone());
        let graph = path.join("graph");
        let package = Identity([4; 32]);
        let input = file("main.w", "value", 42);
        let owner = Retainer::from_authenticated([7; 32]);
        let schema = ProducerSchema { grammar: Identity([5; 32]), lowering: Identity([6; 32]) };
        let observe = async |store: &GraphStore, event: u8, now: u64| {
            let grant = |slot| LeaseGrant {
                principal: owner, lease: LeaseId([event * 4 + slot; 32]), expires_unix_millis: now + 10,
            };
            let scope = PreparationScope { source: grant(0), prepared: grant(1), derive_inputs: grant(2),
                result: grant(3), now_unix_millis: now, schema, prepare_producer: [12; 32] };
            // No base capability or AST/kernel supplied by the client.
            let request = PreparationRequest { projection: wosy_protocol::Projection::Build, base: None,
                revision: WorkspaceRevision {
                    event: Identity([event; 32]), previous_observation: None, executable_inputs: Identity([9; 32]),
                    git: None, project_config: Identity([1; 32]), dependencies: Identity([2; 32]),
                    grammar: schema.grammar, lowering: schema.lowering, profile: Identity([3; 32]),
                    target: None, parameter_overrides: Default::default(),
                }, deltas: vec![input.delta(package, "main.w".into(), None).unwrap()] };
            let result = prepare_fixture(store, scope, request, &[("main.w", &input)], package).await.unwrap();
            let PreparationResponse::Prepared(result) = result else { panic!("source failed to prepare"); };
            result
        };
        let store = GraphStore::open(&graph, 1_048_576, 1_048_576).await.unwrap();
        let initial = observe(&store, 1, 0).await;
        let snapshot = initial.snapshot;
        let kernel = store.snapshot(snapshot).unwrap().unwrap().roots[&RootKind::Preparation];
        assert_eq!((initial.files_rederived, initial.files_reused), (1, 0));
        assert!(initial.typed_is_resident());
        let cold_project = serde_json::to_vec(initial.typed(&store).unwrap().project()).unwrap();
        let cas = CasStore::open(&path.join("cas"), &store).unwrap();
        assert!(store.pin_selected(owner, "selected", snapshot.wire(), &cas, 1).await.unwrap());
        drop((initial, cas));
        store.close().await.unwrap();
        drop(store);
        let store = GraphStore::open(&graph, 1_048_576, 1_048_576).await.unwrap();
        let sweep = async |now| {
            loop {
                match store.collect_graph(now, 256).await.unwrap() {
                    Collection::Swept { roots_evicted: 0, nodes_reclaimed: 0 } => break,
                    Collection::Swept { .. } => {}
                    Collection::Deferred => panic!("nonzero collection budget deferred"),
                }
            }
        };
        sweep(10).await;
        assert!(store.snapshot(snapshot).unwrap().is_some());
        let warm = observe(&store, 2, 10).await;
        assert_eq!(store.snapshot(warm.snapshot).unwrap().unwrap().roots[&RootKind::Preparation], kernel);
        assert_eq!((warm.files_rederived, warm.files_reused), (0, 1));
        assert!(!warm.typed_is_resident());
        assert_eq!(serde_json::to_vec(warm.typed(&store).unwrap().project()).unwrap(), cold_project);
        store.unpin(owner, "selected").await.unwrap();
        sweep(20).await;
        assert!(store.snapshot(snapshot).unwrap().is_none());
        assert!(store.snapshot(warm.snapshot).unwrap().is_none());
        drop(warm);
        let cold = observe(&store, 3, 20).await;
        assert_eq!(store.snapshot(cold.snapshot).unwrap().unwrap().roots[&RootKind::Preparation], kernel);
        assert_eq!((cold.files_rederived, cold.files_reused), (1, 0));
        assert!(cold.typed_is_resident());
        store.close().await.unwrap();
    }

    #[tokio::test]
    async fn comptime_types_are_persistent_but_do_not_authorize_projection() {
        use crate::graph::RootKind;
        let path = std::env::temp_dir().join(format!("wosy-comptime-types-{}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        struct Remove(std::path::PathBuf);
        impl Drop for Remove {
            fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
        }
        let _remove = Remove(path.clone());
        let path = path.as_path();
        let store = GraphStore::open(path, 1_048_576, 1_048_576).await.unwrap();
        let source = SourceIdentity::new("worktree".into(), "main".into(), "a.w".into(), String::new());
        let parsed = wosy_syntax::parse(source, "%%start\n#WHY: só anotação\ni32 value = comptime fixture { 42 };\n%%end".into(), &["WHY".into()]);
        assert!(parsed.errors.is_empty());
        let structure = FileStructure::from_lowered(&parsed.canonical_cst().snapshot().root).unwrap();
        let package = Identity([4; 32]);
        let schema = ProducerSchema { grammar: Identity([5; 32]), lowering: Identity([6; 32]) };
        let principal = Retainer::from_authenticated([3; 32]);
        let lease = |index| LeaseGrant { principal, lease: LeaseId([index; 32]), expires_unix_millis: 1000 };
        let scope = PreparationScope {
            source: lease(0), prepared: lease(1), derive_inputs: lease(2), result: lease(3),
            now_unix_millis: 500, schema, prepare_producer: [12; 32],
        };
        let revision = WorkspaceRevision {
            event: Identity([10; 32]), previous_observation: None,
            executable_inputs: Identity([10; 32]), git: None,
            project_config: Identity([1; 32]), dependencies: Identity([2; 32]),
            grammar: schema.grammar, lowering: schema.lowering, profile: Identity([3; 32]),
            target: None, parameter_overrides: Default::default(),
        };
        let result = prepare_fixture(&store, scope, PreparationRequest {
            projection: wosy_protocol::Projection::Check(wosy_protocol::CheckOptions { main_flow_only: false, dependencies: false }), base: None, revision: revision.clone(),
            deltas: vec![structure.delta(package, "a.w".into(), None).unwrap()],
        }, &[("a.w", &structure)], package).await.unwrap();
        let PreparationResponse::ComptimePending { source_snapshot, draft, planning, .. } = result
            else { panic!("unresolved comptime must retain its type observations without accepting Prepare"); };
        assert_ne!(source_snapshot, draft);
        assert_eq!(planning.types().len(), 1);
        let anchor_id = {
            let read = store.read_authorized(source_snapshot.wire(), principal, 500).await.unwrap().unwrap().1;
            let source = &planning.types()[0].source;
            let anchors = crate::comptime::AuthoredFragment::selected_anchors(&read, package, source).unwrap();
            assert_eq!(anchors.len(), 1);
            let anchor = &anchors[0];
            assert_eq!(anchor.authored().identifier, "fixture");
            assert_eq!(anchor.authored().span, planning.types()[0].site.span);
            assert_eq!(anchor.authored().birth, read.selected_file_birth(package, "a.w").unwrap().unwrap());
            let known = read.selected_file(package, "a.w").unwrap().unwrap();
            let plain = known.canonical_cst(source.clone(), false).unwrap();
            assert_eq!(plain.unique_executable_selector(anchor.authored().span, wosy_syntax::SyntaxKind::ComptimeExpr).unwrap(),
                anchor.authored().selector);
            let stale = SourceIdentity { revision: String::from("stale"), ..source.clone() };
            assert!(matches!(crate::comptime::AuthoredFragment::selected_anchors(&read, package, &stale),
                Err(Error::Invalid("compile-time fragment belongs to a different executable revision"))));
            anchor.node().id().unwrap()
        };
        // The real draft retains the exact lexical Lowered node and AST.
        // Re-routing from its source-only snapshot must still request the
        // evaluator; that lexical root was never a successful Preparation.
        let retry_scope = PreparationScope {
            source: lease(10), prepared: lease(11), derive_inputs: lease(12), result: lease(13),
            now_unix_millis: 500, schema, prepare_producer: [12; 32],
        };
        let retry = prepare_fixture(&store, retry_scope, PreparationRequest {
            projection: wosy_protocol::Projection::Build, base: Some(source_snapshot.wire()), revision,
            deltas: vec![],
        }, &[("a.w", &structure)], package).await.unwrap();
        assert!(matches!(retry, PreparationResponse::ComptimePending { draft: again, .. } if again == draft));
        store.close().await.unwrap();
        drop(store);
        let store = GraphStore::open(path, 1_048_576, 1_048_576).await.unwrap();
        let snapshot = store.read_authorized(draft.wire(), principal, 500).await.unwrap().unwrap().1;
        for role in [RootKind::Preparation, RootKind::Comptime, RootKind::Build, RootKind::Check] {
            assert!(snapshot.component(role).unwrap().is_none());
        }
        let typing = read_comptime_draft(&snapshot).await.unwrap().unwrap();
        assert_eq!(typing.len(), 1);
        assert_eq!(typing[0].observation.site.identifier, "fixture");
        let fragments = crate::comptime::AuthoredFragment::selected(&snapshot, package, &typing[0].observation.source).unwrap();
        assert_eq!(fragments.len(), 1);
        assert_eq!(fragments[0].node().id().unwrap(), anchor_id);
        assert_eq!(typing[0].observation.result, wosy_compiler::ScalarType::I32);
        let typed_root = snapshot.component(RootKind::ComptimeDraft).unwrap().unwrap().id().unwrap();
        drop(snapshot);
        use crate::comptime::{AcceptedComptime, ComptimeInputs, ExpectedInvocation, retain_draft_results};
        let inputs = ComptimeInputs {
            package: package.0, dependency_binding: None, identifier: "fixture".into(),
            fragment_ir: typed_root, result_schema: typed_root, specialize: [7; 32],
            consumed_values: typed_root, target_and_profile: typed_root, runner_and_toolchain: typed_root,
            compile_parameters: typed_root, build_permissions: typed_root, comptime_builder: typed_root,
            watch_rules: typed_root, matching_files: Default::default(), watch_fingerprints: None, command_fingerprints: None, parameter_fingerprint: None,
        };
        let fragment = Identity([8; 32]);
        let specialization = Identity(inputs.specialize);
        let expected = || vec![ExpectedInvocation { fragment, inputs: inputs.clone(), retained: None }];
        let result = wosy_protocol::ComptimeResult {
            preparation: draft.wire(), fragment, specialization,
            effective_inputs: inputs.wire_inputs().identity().unwrap(), value: vec![42],
        };
        let validate = |_: &ExpectedInvocation, value: &crate::comptime::ComptimeValue| {
            if value.value == [42] { Ok(()) } else { Err(Error::Invalid("foreign fixture payload")) }
        };
        let foreign = wosy_protocol::ComptimeResult { preparation: source_snapshot.wire(), ..result.clone() };
        assert!(retain_draft_results(&store, draft, expected(), vec![foreign], lease(4), 500, validate).await.is_err());
        let accepted = retain_draft_results(&store, draft, expected(), vec![result.clone()], lease(4), 500, validate).await.unwrap();
        assert_ne!(accepted, draft);
        let unauthorized = LeaseGrant { principal: Retainer::from_authenticated([9; 32]), ..lease(5) };
        assert!(retain_draft_results(&store, draft, expected(), vec![result.clone()], unauthorized, 500, validate).await.is_err());
        assert!(retain_draft_results(&store, accepted, expected(), vec![result], lease(5), 500, validate).await.is_err());
        store.close().await.unwrap();
        drop(store);
        let store = GraphStore::open(path, 1_048_576, 1_048_576).await.unwrap();
        let snapshot = store.read_authorized(accepted.wire(), principal, 500).await.unwrap().unwrap().1;
        assert_eq!(snapshot.component(RootKind::ComptimeDraft).unwrap().unwrap().id().unwrap(), typed_root);
        for role in [RootKind::Preparation, RootKind::Build, RootKind::Check] {
            assert!(snapshot.component(role).unwrap().is_none());
        }
        let accepted = AcceptedComptime::read(&snapshot).await.unwrap();
        assert_eq!(accepted.get(fragment, specialization, &inputs).unwrap().value, [42]);
        drop(snapshot);
        store.close().await.unwrap();

    }

    #[tokio::test]
    async fn reloaded_source_graph_rederives_only_the_edited_files_ast() {
        let directory = std::env::temp_dir().join(format!("wosy-incremental-prepare-{}", std::process::id()));
        std::fs::create_dir(&directory).unwrap();
        struct Remove(std::path::PathBuf);
        impl Drop for Remove {
            fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
        }
        let _remove = Remove(directory.clone());
        let store = GraphStore::open(&directory, 1_048_576, 1_048_576).await.unwrap();
        let a = file("a.w", "f", 42);
        let b = file("b.w", "g", 17);
        let edited = file("b.w", "g", 118);
        let package = Identity([4; 32]);
        let schema = ProducerSchema { grammar: Identity([5; 32]), lowering: Identity([6; 32]) };
        let principal = Retainer::from_authenticated([3; 32]);
        let scope = |event: u8| PreparationScope {
            source: LeaseGrant { principal, lease: LeaseId([event * 4; 32]), expires_unix_millis: 1000 },
            prepared: LeaseGrant { principal, lease: LeaseId([event * 4 + 1; 32]), expires_unix_millis: 1000 },
            derive_inputs: LeaseGrant { principal, lease: LeaseId([event * 4 + 2; 32]), expires_unix_millis: 1000 },
            result: LeaseGrant { principal, lease: LeaseId([event * 4 + 3; 32]), expires_unix_millis: 1000 },
            now_unix_millis: 500,
            schema, prepare_producer: [12; 32],
        };
        let revision = |event: u8| WorkspaceRevision {
            event: Identity([event; 32]),
            previous_observation: (event > 1).then(|| Identity([event - 1; 32])),
            executable_inputs: Identity([event; 32]), git: None,
            project_config: Identity([1; 32]), dependencies: Identity([2; 32]),
            grammar: schema.grammar, lowering: schema.lowering, profile: Identity([3; 32]),
            target: None, parameter_overrides: Default::default(),
        };
        let PreparationResponse::Prepared(cold) = prepare_fixture(&store, scope(1), PreparationRequest {
            projection: wosy_protocol::Projection::Build, base: None, revision: revision(1), deltas: vec![
                a.delta(package, "a.w".into(), None).unwrap(),
                b.delta(package, "b.w".into(), None).unwrap(),
            ],
        }, &[("a.w", &a), ("b.w", &b)], package).await.unwrap() else { panic!("initial Prepare was rejected"); };
        assert_eq!((cold.files_rederived, cold.files_reused), (2, 0));
        let base = cold.snapshot.wire();
        use crate::semantic::{capture, encode_derivation, reuse_at, PersistedCompilerValue, Subject};
        use wosy_compiler::{SemanticBodyId, SemanticFact, SemanticLookup, SemanticModuleId, SemanticQuery, SemanticType};

        #[derive(Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
        struct RetainedMember(SemanticType);
        impl PersistedCompilerValue for RetainedMember {
            const KIND: NodeKind = NodeKind::PreparedFact;
            const SCHEMA: &'static str = "fixture:retained-nominal-member-v1";
            const NOMINAL_ONLY: bool = true;
        }
        let kernel = cold.typed(&store).unwrap();
        let module = kernel.project().modules.iter().find(|module| module.source.path == "a.w").unwrap();
        let module = SemanticModuleId::from(&module.source);
        let id = SemanticBodyId { module: module.clone(), name: "f".into() };
        let SemanticLookup::Found(body) = kernel.semantic_ordinary_body(&id).result else { panic!("fixture body"); };
        let subject = Subject::Callable(body.template_id().unwrap().clone());
        let mut query = kernel.semantic_queries();
        let SemanticLookup::Found(SemanticFact::MemberType(result)) = query.read(SemanticQuery::ModuleMember {
            module, name: "f".into(),
        }) else { panic!("fixture member type"); };
        let tracked = capture(&query.finish(), |_| None).unwrap();
        let retained_member = RetainedMember(result);
        let producer = [14; 32];
        const MEMBER_SLOT: u32 = 91;
        async fn with_observation(
            store: &GraphStore, base: crate::graph::SnapshotId, grant: LeaseGrant,
            derived: Node, mut objects: Vec<Node>,
        ) -> crate::graph::SnapshotId {
            let read = store.read(base).await.unwrap().unwrap();
            let old_provenance = read.component(RootKind::Provenance).unwrap().unwrap();
            let mut snapshot = read.selected_snapshot().unwrap();
            let mut attached = old_provenance.edges().to_vec();
            attached.push(Edge { kind: EdgeKind::Contains, slot: MEMBER_SLOT, to: derived.id().unwrap() });
            let provenance = Node::new(NodeKind::Provenance, old_provenance.data().to_vec(), attached).unwrap();
            snapshot.roots.insert(RootKind::Provenance, provenance.id().unwrap());
            drop(read);
            objects.extend([derived, provenance]);
            store.publish_with_lease(&snapshot, objects, Some(grant)).await.unwrap()
        }
        let (derived, objects) = encode_derivation(producer, &subject, &cold, &retained_member, &tracked, vec![]).unwrap();
        let retained_result = with_observation(&store, cold.snapshot, scope(1).result, derived, objects).await;
        let cold_context = cold.occurrence_context;
        drop(cold);
        store.close().await.unwrap();
        drop(store);
        let store = GraphStore::open(&directory, 1_048_576, 1_048_576).await.unwrap();
        let PreparationResponse::Prepared(warm) = prepare_fixture(&store, scope(2), PreparationRequest {
            projection: wosy_protocol::Projection::Build, base: Some(base), revision: revision(2),
            deltas: vec![edited.delta(package, "b.w".into(), Some(&b)).unwrap()],
        }, &[("a.w", &a), ("b.w", &edited)], package).await.unwrap() else { panic!("edited Prepare was rejected"); };
        assert_eq!((warm.files_rederived, warm.files_reused), (1, 1));
        assert_eq!((warm.changed_items_derived, warm.changed_items_reused), (1, 1));
        assert!(warm.typed_is_resident());
        assert_ne!(warm.occurrence_context, cold_context);
        {
            let (_, prior) = store.read_authorized(retained_result.wire(), principal, 500).await.unwrap().unwrap();
            assert_eq!(reuse_at::<RetainedMember>(&prior, RootKind::Provenance, &[(EdgeKind::Contains, MEMBER_SLOT)],
                producer, &subject, vec![], &warm, |_| None).unwrap(), Some(retained_member));
        }
        {
            use crate::graph::RootKind;
            let current = store.read(warm.snapshot).await.unwrap().unwrap();
            let (_, prior) = store.read_authorized(base, principal, 500).await.unwrap().unwrap();
            let prepare = current.component(RootKind::Preparation).unwrap().unwrap();
            let file = |node: &Node| node.edges().iter()
                .find(|edge| edge.kind == EdgeKind::Contains && edge.slot == 1).unwrap().to.wire();
            let new_file = current.selected_child_async(&prepare, file(&prepare)).await.unwrap().unwrap();
            let prepare = prior.component(RootKind::Preparation).unwrap().unwrap();
            let old_file = prior.selected_child_async(&prepare, file(&prepare)).await.unwrap().unwrap();
            let fragment = |node: &Node, slot| node.edges().iter()
                .find(|edge| edge.kind == EdgeKind::Contains && edge.slot == slot).unwrap().to;
            assert_ne!(fragment(&old_file, 0), fragment(&new_file, 0));
            assert_eq!(fragment(&old_file, 1), fragment(&new_file, 1));
            let before: FileAst = serde_json::from_slice(old_file.data()).unwrap();
            let after: FileAst = serde_json::from_slice(new_file.data()).unwrap();
            assert_eq!(before.item_offsets[&1] + 1, after.item_offsets[&1]);

            let known = current.selected_file(package, "b.w").unwrap().unwrap();
            let source = known.canonical_cst(after.source.clone(), false).unwrap();
            let fresh = wosy_compiler::derive_scalar_declarations_from_cst(&source);
            let loaded = reassemble(after, current.ast_fragments(&new_file).unwrap().iter().map(Ok)).unwrap();
            assert_eq!(serde_json::to_vec(&loaded).unwrap(), serde_json::to_vec(&fresh).unwrap(),
                "reused structure must restore all fresh source spans");

            let root = current.component(RootKind::Preparation).unwrap().unwrap();
            let mut snapshot = current.selected_snapshot().unwrap();
            let mut edges = root.edges().to_vec();
            edges.push(Edge { kind: EdgeKind::Contains, slot: 2, to: old_file.id().unwrap() });
            let root = Node::new(NodeKind::Lowered, root.data().to_vec(), edges).unwrap();
            snapshot.roots.insert(RootKind::Preparation, root.id().unwrap());
            drop(prior);
            drop(current);
            let snapshot = store.publish_with_lease(&snapshot, [root], Some(scope(4).prepared)).await.unwrap();
            let invalid = PreparedRevision {
                snapshot, occurrence_context: warm.occurrence_context, prepared: OnceLock::new(),
                files_rederived: 0, files_reused: 0, changed_items_derived: 0, changed_items_reused: 0,
            };
            assert!(matches!(invalid.typed(&store),
                Err(KernelError::Graph(Error::Invalid("retained Prepare AST count does not match routing")))));
            assert!(!invalid.typed_is_resident());
        }

        let PreparationResponse::Prepared(same_inputs) = prepare_revision(&store, scope(3), PreparationRequest {
            projection: wosy_protocol::Projection::Build, base: Some(warm.snapshot.wire()), revision: revision(3), deltas: vec![],
        }, ResolvedConfiguration {
            identity: ResolutionIdentity {
                project_config: Identity([1; 32]), dependencies: Identity([2; 32]), profile: Identity([3; 32]),
            },
            dependency_roots: Vec::new(), dependency_nodes: Vec::new(),
        }, |_| panic!("same accepted inputs must not reroute or deserialize ASTs")).await.unwrap() else { panic!("unchanged Prepare lost its root"); };
        assert_eq!((same_inputs.files_rederived, same_inputs.files_reused), (0, 2));
        assert!(!same_inputs.typed_is_resident());
        let replayed = same_inputs.typed(&store).unwrap();
        let original = warm.typed(&store).unwrap();
        assert_eq!(replayed.project().modules.len(), 2);
        assert!(replayed.project().modules.iter().map(|module| &module.source)
            .eq(original.project().modules.iter().map(|module| &module.source)),
            "lazy reconstruction must preserve the exact ordered module revisions");
        for module in &original.project().modules {
            let module = SemanticModuleId::from(&module.source);
            for name in ["f", "g", "not_declared"] {
                let slot = SemanticQuery::ModuleMember { module: module.clone(), name: name.into() };
                let mut fresh = original.semantic_queries();
                let mut retained = replayed.semantic_queries();
                let fresh = fresh.read(slot.clone());
                let retained = retained.read(slot);
                match (fresh, retained) {
                    (SemanticLookup::Found(SemanticFact::MemberType(a)),
                     SemanticLookup::Found(SemanticFact::MemberType(b))) => assert_eq!(a, b),
                    (SemanticLookup::Absent, SemanticLookup::Absent) => {}
                    other => panic!("unexpected replayed member observations: {other:?}"),
                }
            }
        }
        assert!(same_inputs.typed_is_resident());
        assert_eq!(same_inputs.occurrence_context, warm.occurrence_context);
        let PreparationResponse::Prepared(after_gap) = prepare_fixture(&store, scope(5), PreparationRequest {
            projection: wosy_protocol::Projection::Build, base: Some(same_inputs.snapshot.wire()), revision: revision(5), deltas: vec![],
        }, &[("a.w", &a), ("b.w", &edited)], package).await.unwrap() else { panic!("retained CST was not accepted after an observation without a CST"); };
        assert_eq!((after_gap.files_rederived, after_gap.files_reused), (0, 2));
        assert!(!after_gap.typed_is_resident());
        assert_ne!(after_gap.occurrence_context, same_inputs.occurrence_context);
        let capture = async |prepared: &PreparedRevision| {
            use wosy_compiler::{SemanticLookup, SemanticModuleId, SemanticQuery};
            let typed = prepared.typed(&store).unwrap();
            let source = &typed.project().modules.iter().find(|row| row.source.path == "a.w").unwrap().source;
            let module = SemanticModuleId::from(source);
            let mut read = typed.semantic_queries();
            assert!(matches!(read.read(SemanticQuery::TargetLayout(module.clone())), SemanticLookup::Found(_)));
            let id = SemanticBodyId { module: module.clone(), name: "f".into() };
            let SemanticLookup::Found(body) = typed.semantic_ordinary_body(&id).result else { panic!("source f"); };
            let literal = body.occurrences().find(|op| op.operation == wosy_compiler::SemanticOperation::Integer).unwrap();
            assert!(matches!(read.read(SemanticQuery::Operation {
                root: body.template_id().unwrap().clone().into(), ordinal: literal.ordinal,
            }), SemanticLookup::Found(SemanticFact::Operation { .. })));
            let caller_id = SemanticBodyId { module: module.clone(), name: "fkeep".into() };
            let SemanticLookup::Found(caller) = typed.semantic_ordinary_body(&caller_id).result else { panic!("source fkeep"); };
            let caller_root = caller.template_id().unwrap().clone();
            let mut invocations = Vec::new();
            for site in caller.occurrences().filter(|op| op.operation == wosy_compiler::SemanticOperation::InvokeName) {
                let SemanticLookup::Found(SemanticFact::Invocation(row)) = read.read(SemanticQuery::Invocation {
                    root: caller_root.clone().into(), ordinal: site.ordinal,
                }) else { panic!("prepared call"); };
                invocations.push((site.ordinal, row));
            }
            assert_eq!(invocations.len(), 2);
            assert_ne!(invocations[0].0, invocations[1].0);
            assert_eq!(invocations[0].1, invocations[1].1);
            assert!(matches!(read.read(SemanticQuery::ModuleMember { module, name: "not_declared".into() }),
                SemanticLookup::Absent));
            let reads = read.finish();
            let selected = store.read(prepared.snapshot).await.unwrap().unwrap();
            crate::semantic::live_receipts(prepared, &selected, &reads).unwrap()
        };
        let initial = capture(&same_inputs).await;
        let again = capture(&after_gap).await;
        {
            let foreign = same_inputs.typed(&store).unwrap().semantic_queries().finish();
            let selected = store.read(after_gap.snapshot).await.unwrap().unwrap();
            assert!(matches!(crate::semantic::live_receipts(&after_gap, &selected, &foreign),
                Err(Error::Invalid("live compilation evidence belongs to a different selected Prepare"))));
        }
        assert_ne!(initial.root, again.root, "an exact fact is not continuity of a session receipt");
        assert_eq!(initial.nodes.iter().filter(|node| node.kind() == NodeKind::PreparedFact).count(), 4);
        assert_eq!(initial.nodes.iter().filter(|node| node.kind() == NodeKind::ReadReceipt).count(), 6);
        let archived_event = same_inputs.occurrence_context;
        let archived_prepare = store.snapshot(same_inputs.snapshot).unwrap().unwrap().roots[&RootKind::Preparation];
        let initial_id = initial.root;
        let mut nodes = initial.nodes;
        let set_index = nodes.iter().position(|node| node.id().unwrap() == initial_id).unwrap();
        let archived_set = nodes.swap_remove(set_index);
        let archived_snapshot = with_observation(&store, same_inputs.snapshot, LeaseGrant {
            principal, lease: LeaseId([97; 32]), expires_unix_millis: 1000,
        }, archived_set, nodes).await;

        use crate::canonical_build::{BuildAttempt, PolicySources, Variant};
        use crate::graph::{CasStore, JobClaim, RootKind};
        use crate::projection::{admit_projection, restore_projection, RestoredProjection};
        use wosy_protocol::{Outcome, Projection, Response};

        // The real routing adapter must derive no AST for a source that is
        // present in the catalog but cannot be reached by the chosen target.
        use wosy_project::{NamespacePackages, PackageRelativePath, SourceIdentity as ProjectSource};
        let declared = |path: &str, text: &str| {
            let source = SourceIdentity::new("worktree".into(), "main".into(), path.into(), String::new());
            let parsed = wosy_syntax::parse(source, text.to_owned(), &[]);
            assert!(parsed.errors.is_empty());
            FileStructure::from_lowered(&parsed.canonical_cst().snapshot().root).unwrap()
        };
        let imports = declared("a.w", "%%start\nimported = namespace main \"b.w\";\ni32() f = fn { 42 };\n%%end");
        let unreachable = declared("c.w", "%%start\nmissing = namespace main \"not-a-real-module.w\";\n%%end");
        let configuration = || ResolvedConfiguration {
            identity: ResolutionIdentity {
                project_config: Identity([1; 32]), dependencies: Identity([2; 32]), profile: Identity([3; 32]),
            }, dependency_roots: Vec::new(), dependency_nodes: Vec::new(),
        };
        let packages = std::collections::BTreeMap::new();
        let addresses = std::collections::BTreeMap::from([(("worktree".into(), "main".into()), package)]);
        let route = |catalog: &mut SourceCatalog<'_, '_>| crate::project_route::resolve(
            catalog, crate::project_route::ProjectRoute {
                packages: NamespacePackages { root_name: "main", root_source: None, dependencies: &packages },
                entry: ProjectSource::new("worktree".into(), "main".into(), PackageRelativePath::source_file("a.w".into()).unwrap()),
                package_sources: &addresses,
                target: ScalarPreparationInputs { target_layout: wosy_compiler::ScalarTargetLayout::NATIVE64 },
            },
        );
        let PreparationResponse::Prepared(reachable) = prepare_revision(&store, scope(7), PreparationRequest {
            projection: Projection::Build, base: Some(after_gap.snapshot.wire()), revision: revision(7),
            deltas: vec![
                imports.delta(package, "a.w".into(), Some(&a)).unwrap(),
                unreachable.delta(package, "c.w".into(), None).unwrap(),
            ],
        }, configuration(), route).await.unwrap() else { panic!("canonical namespace route rejected reachable code"); };
        assert_eq!((reachable.files_rederived, reachable.files_reused), (1, 1));
        assert!(reachable.typed_is_resident());
        let cas = CasStore::open(&directory.join("cas"), &store).unwrap();
        let version = [17; 32];
        let admit = async |db: &GraphStore, p: &PreparedRevision, grant: LeaseGrant| {
            // This routed source has no comptime syntax.
            let (comptime, _) = crate::comptime::accept_results(
                p.snapshot.wire(), vec![], vec![], |_, _| unreachable!("source has no comptime"),
            ).unwrap();
            let values = comptime.id().unwrap();
            let ready = admit_projection(db, db.snapshot(p.snapshot).unwrap().unwrap(), grant, Projection::Build,
                Some(version), p.occurrence_context, values, vec![comptime], false).await.unwrap();
            (ready, values)
        };
        let claim = JobClaim { worker_event: [9; 32], expires_unix_millis: 900 };
        let build = async |db: &GraphStore, cas: &CasStore, p: &PreparedRevision,
            ready: &crate::projection::ReadyProjection, values: crate::graph::NodeId, grant: LeaseGrant| {
            let snapshot = db.snapshot(p.snapshot).unwrap().unwrap();
            let artifact_source = snapshot.roots[&RootKind::ExecutableSource];
            let artifact_dependencies = snapshot.roots[&RootKind::Dependencies];
            let policy_sources = {
                let read = db.read(p.snapshot).await.unwrap().unwrap();
                let routed = NamespacePackages { root_name: "main", root_source: None, dependencies: &packages };
                PolicySources::resolve(&read, &routed, "worktree", &addresses).unwrap()
            };
            let target = Node::new(NodeKind::TargetInput, b"native output fixture".to_vec(), vec![]).unwrap();
            let build_inputs = target.id().unwrap();
            assert!(db.claim_job(ready.job.unwrap(), claim, 510).await.unwrap());
            crate::canonical_build::complete(db, cas, p, BuildAttempt {
                ready, grant, claim, now_unix_millis: &|| Ok(520), producer: version,
            }, vec![Variant {
                package: package.0, source: artifact_source, dependencies: artifact_dependencies,
                target_layout: wosy_compiler::ScalarTargetLayout::NATIVE64, artifact: "main".into(), profile: "debug".into(), target: "fixture".into(),
                backend: "llvm".into(), output: "native".into(), compiler_rules: [8; 32],
                builder: [7; 32], builder_arguments: vec![], root_exports: None,
                stdlib: policy_sources,
                patches: vec![], comptime_values: values, build_inputs, parameters: Default::default(),
                maximum_ir_bytes: 1_048_576,
            }], vec![target], |validation| {
                assert!(validation.prepared().project().modules.len() == 2);
                Ok(crate::canonical_build::BuildEvidence { roots: Vec::new(), nodes: Vec::new() })
            }).await.unwrap()
        };
        let (ready, values) = admit(&store, &reachable, scope(6).derive_inputs).await;
        let emitted = build(&store, &cas, &reachable, &ready, values, scope(6).result).await;
        assert_eq!(emitted.outcome, Outcome::Accepted);
        let [artifact] = emitted.artifacts.as_slice() else { panic!("one real partition expected"); };
        let entire_ir = async |db: &GraphStore, cas: &CasStore, root: crate::graph::SnapshotId,
            key: Identity, partition: Identity| {
            let mut out = Vec::new();
            loop {
                let offset = u64::try_from(out.len()).unwrap();
                let Response::PartitionChunk { offset: start, total_bytes, bytes, .. } = crate::partition::read(
                    db, cas, principal, 550, crate::partition::Selection {
                        root: root.wire(), artifact: key, partition, offset, bytes: 1024,
                    },
                ).await.unwrap() else { panic!("partition not served by this Build"); };
                assert_eq!(start, offset);
                assert!(!bytes.is_empty());
                out.extend(bytes);
                let end = u64::try_from(out.len()).unwrap();
                if end == total_bytes { break out; }
                assert!(end < total_bytes);
            }
        };
        let first_ir = entire_ir(&store, &cas, emitted.root, artifact.key, artifact.partition).await;
        let restore_grant = LeaseGrant { principal, lease: LeaseId([70; 32]), expires_unix_millis: 1000 };
        let Some(RestoredProjection::Build(_, restored)) =
            restore_projection(&store, &ready, restore_grant, 540).await.unwrap() else {
            panic!("the retained real Build partition was not reused")
        };
        assert_eq!(restored.artifacts[0].partition, artifact.partition);

        // Preserve a real absent namespace lookup alongside the completed Build.
        // Its subject lives in the unchanged imported module, not the edited entry.
        let entry = SemanticModuleId { project: "worktree".into(), package: "main".into(), path: "a.w".into() };
        let typed = reachable.typed(&store).unwrap();
        let module = SemanticModuleId { path: "b.w".into(), ..entry.clone() };
        let SemanticLookup::Found(body) = typed.semantic_ordinary_body(&SemanticBodyId { module, name: "g".into() }).result
            else { panic!("expected routed callable"); };
        let alias_subject = Subject::Callable(body.template_id().unwrap().clone());
        let mut read = typed.semantic_queries();
        #[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
        struct AliasMissing(bool);
        impl PersistedCompilerValue for AliasMissing {
            const KIND: NodeKind = NodeKind::PreparedFact;
            const SCHEMA: &'static str = "fixture:absent-namespace-v1";
            const NOMINAL_ONLY: bool = true;
        }
        let absent = read.namespace_member(&entry, "renamed", "g");
        assert_eq!(absent, SemanticLookup::Absent);
        let value = AliasMissing(absent == SemanticLookup::Absent);
        let observations = crate::semantic::capture(&read.finish(), |_| None).unwrap();
        let (derived, nodes) = encode_derivation(producer, &alias_subject, &reachable, &value, &observations, vec![]).unwrap();
        let old_snapshot = with_observation(&store, emitted.root, scope(7).result, derived, nodes).await;
        let old_context = reachable.occurrence_context;
        drop(reachable);
        drop(cas);
        store.close().await.unwrap();
        drop(store);

        // A different executable tree still needs actual namespace resolution.
        // After restart the target can, however, select exactly the accepted
        // kernel without rerunning its compiler until a consumer asks for it.
        let store = GraphStore::open(&directory, 1_048_576, 1_048_576).await.unwrap();
        {
            // Read the recorded results from the reopened graph, without
            // constructing a current Prepare or using them to satisfy a query.
            let graph = store.read(archived_snapshot).await.unwrap().unwrap();
            let provenance = graph.component(RootKind::Provenance).unwrap().unwrap();
            let set = graph.selected_child_async(&provenance, initial_id.wire()).await.unwrap().unwrap();
            let mut history = crate::semantic::RecordedSessionDecoder::new(&set).unwrap();
            let mut reverse = crate::semantic::RecordedSessionDecoder::new(&set).unwrap();
            let mut prefix = crate::semantic::RecordedSessionDecoder::new(&set).unwrap();
            let mut count = 0;
            for edge in set.edges().iter().filter(|edge| edge.kind == EdgeKind::Contains) {
                let receipt = graph.selected_relation_async(&set, EdgeKind::Contains, edge.slot).await.unwrap().unwrap();
                let fact = graph.selected_dependency_async(&receipt, 0).await.unwrap();
                history.push(&receipt, fact.as_ref()).unwrap();
                if count == 0 { prefix.push(&receipt, fact.as_ref()).unwrap(); }
                if count == 2 {
                    assert!(matches!(reverse.push(&receipt, fact.as_ref()),
                        Err(Error::Invalid("recorded session has a different read at this slot"))));
                }
                count += 1;
            }
            assert!(matches!(prefix.finish(), Err(Error::Invalid("recorded session lacks a read"))));
            let archive = history.finish().unwrap();
            assert_eq!((archive.context, archive.preparation), (archived_event, archived_prepare));
            let restored = archive.reads.into_iter().map(|row| (row.query, row.result)).collect::<Vec<_>>();
            assert_eq!(restored.len(), 6);
            let calls = restored.iter().filter_map(|(q, value)| match (q, value) {
                (SemanticQuery::Invocation { root, ordinal }, SemanticLookup::Found(SemanticFact::Invocation(row)))
                    => Some((root, ordinal, row)),
                _ => None,
            }).collect::<Vec<_>>();
            assert_eq!(calls.len(), 2);
            assert_eq!(calls[0].0, calls[1].0);
            assert_ne!(calls[0].1, calls[1].1);
            assert_eq!(calls[0].2, calls[1].2);
            assert!(restored.iter().any(|(q, value)| matches!((q, value),
                (SemanticQuery::CallableTemplates(owner), SemanticLookup::Found(SemanticFact::CallableTemplates(templates)))
                    if owner.name == "f" && templates.len() == 1)));
            assert!(restored.iter().any(|(q, value)| matches!((q, value), (SemanticQuery::Operation { .. },
                SemanticLookup::Found(SemanticFact::Operation {
                    operation: wosy_compiler::SemanticOperation::Integer,
                    constant: Some(wosy_compiler::SemanticConstant::Integer(n)), ..
                })) if n == &42.into())));
            assert!(restored.iter().any(|(q, value)| matches!((q, value), (SemanticQuery::TargetLayout(_),
                SemanticLookup::Found(SemanticFact::TargetLayout(wosy_compiler::ScalarTargetLayout::NATIVE64))))));
            assert!(restored.iter().any(|(q, value)| matches!((q, value), (SemanticQuery::ModuleMember { name, .. },
                SemanticLookup::Absent) if name == "not_declared")));
        }
        let cas = CasStore::open(&directory.join("cas"), &store).unwrap();
        // New request and leases against the persisted store, not a replay
        // of the old ReadyProjection. No real Build can execute without a claim
        // or without materializing the typed kernel.
        let PreparationResponse::Prepared(reopened) = prepare_revision(&store, scope(11), PreparationRequest {
            projection: Projection::Build, base: Some(old_snapshot.wire()),
            revision: WorkspaceRevision { previous_observation: Some(revision(7).event), ..revision(11) },
            deltas: vec![],
        }, configuration(), route).await.unwrap() else { panic!("unchanged source was not prepared"); };
        assert_eq!(reopened.occurrence_context, old_context);
        assert!(!reopened.typed_is_resident());
        assert!(!store.snapshot(reopened.snapshot).unwrap().unwrap().roots.contains_key(&RootKind::Build));
        let (request, _) = admit(&store, &reopened, scope(11).derive_inputs).await;
        assert_ne!(request.inputs, ready.inputs);
        assert_eq!(request.job, ready.job);
        let Some(RestoredProjection::Build(root, record)) =
            restore_projection(&store, &request, scope(11).result, 540).await.unwrap()
            else { panic!("new request did not restore completed Build after restart"); };
        assert_eq!(record.outcome, Outcome::Accepted);
        let [one] = record.artifacts.as_slice() else { panic!("expected one restored partition"); };
        assert_eq!((one.key, one.partition), (artifact.key, artifact.partition));
        assert_eq!(entire_ir(&store, &cas, root, one.key, one.partition).await, first_ir);
        assert!(!store.claim_job(request.job.unwrap(), claim, 550).await.unwrap());
        assert!(!reopened.typed_is_resident());
        let changed_unused = declared("c.w", "%%start\nmissing = namespace main \"still-missing.w\";\n%%end");
        let PreparationResponse::Prepared(unused_edit) = prepare_revision(&store, scope(8), PreparationRequest {
            projection: Projection::Build, base: Some(old_snapshot.wire()), revision: revision(8),
            deltas: vec![changed_unused.delta(package, "c.w".into(), Some(&unreachable)).unwrap()],
        }, configuration(), route).await.unwrap() else { panic!("an unreachable edit changed the accepted route"); };
        assert!(!unused_edit.typed_is_resident());
        assert_eq!((unused_edit.files_rederived, unused_edit.files_reused), (0, 2));
        assert_ne!(old_context, unused_edit.occurrence_context);
        let old = store.snapshot(old_snapshot).unwrap().unwrap();
        let new = store.snapshot(unused_edit.snapshot).unwrap().unwrap();
        assert!(old.roots.contains_key(&RootKind::Build), "the reopened base must actually contain the emitted projection");
        let read_partition = async |root: crate::graph::SnapshotId| {
            crate::partition::read(&store, &cas, principal, 550, crate::partition::Selection {
                root: root.wire(), artifact: artifact.key, partition: artifact.partition, offset: 0, bytes: 1024,
            }).await.unwrap()
        };
        assert!(matches!(read_partition(old_snapshot).await, Response::PartitionChunk { bytes, .. } if !bytes.is_empty()));
        assert!(matches!(read_partition(unused_edit.snapshot).await, Response::MissingBase));
        assert_ne!(old.roots[&RootKind::ExecutableSource], new.roots[&RootKind::ExecutableSource]);
        assert_ne!(old.roots[&RootKind::Preparation], new.roots[&RootKind::Preparation]);
        assert!(!new.roots.contains_key(&RootKind::Build) && !new.roots.contains_key(&RootKind::Check));
        {
            let read = store.read(unused_edit.snapshot).await.unwrap().unwrap();
            let prepare = read.component(RootKind::Preparation).unwrap().unwrap();
            assert_eq!(prepare.edge(EdgeKind::DerivedFrom, 1).unwrap().to, new.roots[&RootKind::ExecutableSource]);
        }
        let member = |prepared: &PreparedRevision, name: &str| {
            prepared.typed(&store).unwrap().semantic_queries().namespace_member(&entry, "imported", name)
        };
        assert!(matches!(member(&unused_edit, "g"), SemanticLookup::Found(SemanticFact::MemberType(_))));
        assert!(unused_edit.typed_is_resident());

        let retained_negative = async |prepared: &PreparedRevision| {
            let (_, prior) = store.read_authorized(old_snapshot.wire(), principal, 550).await.unwrap().unwrap();
            reuse_at::<AliasMissing>(&prior, RootKind::Provenance, &[(EdgeKind::Contains, MEMBER_SLOT)],
                producer, &alias_subject, vec![], prepared, |_| None).unwrap()
        };
        assert_eq!(retained_negative(&unused_edit).await, Some(value));

        // Fork directly from the same persisted Build, changing only the alias.
        // The old negative receipt must miss even though its target module and
        // callable subject are unchanged. The old Build is not an answer here.
        let renamed = declared("a.w", "%%start\nrenamed = namespace main \"b.w\";\ni32() f = fn { 42 };\n%%end");
        let PreparationResponse::Prepared(alias_edit) = prepare_revision(&store, scope(10), PreparationRequest {
            projection: Projection::Build, base: Some(old_snapshot.wire()),
            revision: WorkspaceRevision { previous_observation: Some(revision(7).event), ..revision(10) },
            deltas: vec![renamed.delta(package, "a.w".into(), Some(&imports)).unwrap()],
        }, configuration(), route).await.unwrap() else { panic!("reachable alias edit was not prepared"); };
        assert!(alias_edit.typed_is_resident());
        assert_eq!((alias_edit.files_rederived, alias_edit.files_reused), (1, 1));
        let alias_root = store.snapshot(alias_edit.snapshot).unwrap().unwrap();
        assert!(!alias_root.roots.contains_key(&RootKind::Build));
        assert!(matches!(read_partition(alias_edit.snapshot).await, Response::MissingBase));
        assert_ne!(alias_root.roots[&RootKind::Preparation], old.roots[&RootKind::Preparation]);
        assert_eq!(retained_negative(&alias_edit).await, None);
        assert_eq!(member(&alias_edit, "g"), SemanticLookup::Absent);
        assert!(matches!(alias_edit.typed(&store).unwrap().semantic_queries().namespace_member(&entry, "renamed", "g"),
            SemanticLookup::Found(SemanticFact::MemberType(_))));

        let (alias_job, values) = admit(&store, &alias_edit, scope(10).derive_inputs).await;
        assert_ne!(alias_job.job, request.job);
        assert!(restore_projection(&store, &alias_job, scope(10).result, 510).await.unwrap().is_none());
        let edited_build = build(&store, &cas, &alias_edit, &alias_job, values, scope(10).result).await;
        assert_eq!(edited_build.outcome, Outcome::Accepted);
        let [one] = edited_build.artifacts.as_slice() else { panic!("expected one edited partition"); };
        let edited_ir = entire_ir(&store, &cas, edited_build.root, one.key, one.partition).await;
        assert!(!store.claim_job(alias_job.job.unwrap(), claim, 550).await.unwrap());

        // Independent cold database and CAS: submit the same three final
        // files in full. There is no shared job or previous source root.
        let cold_path = directory.join("cold-control");
        let cold_db = GraphStore::open(&cold_path, 1_048_576, 1_048_576).await.unwrap();
        let cold_cas = CasStore::open(&cold_path.join("cas"), &cold_db).unwrap();
        let PreparationResponse::Prepared(clean) = prepare_revision(&cold_db, scope(10), PreparationRequest {
            projection: Projection::Build, base: None, revision: revision(10), deltas: vec![
                renamed.delta(package, "a.w".into(), None).unwrap(),
                edited.delta(package, "b.w".into(), None).unwrap(),
                unreachable.delta(package, "c.w".into(), None).unwrap(),
            ],
        }, configuration(), route).await.unwrap() else { panic!("cold control was not prepared"); };
        let cold_sources = cold_db.snapshot(clean.snapshot).unwrap().unwrap();
        assert_eq!(cold_sources.roots[&RootKind::ExecutableSource], alias_root.roots[&RootKind::ExecutableSource]);
        assert_eq!((clean.files_rederived, clean.files_reused), (2, 0));
        let (cold_job, values) = admit(&cold_db, &clean, scope(10).derive_inputs).await;
        assert!(restore_projection(&cold_db, &cold_job, scope(10).result, 510).await.unwrap().is_none());
        let clean_build = build(&cold_db, &cold_cas, &clean, &cold_job, values, scope(10).result).await;
        assert_eq!(clean_build.outcome, edited_build.outcome);
        assert_eq!(clean_build.diagnostics, edited_build.diagnostics);
        let [one] = clean_build.artifacts.as_slice() else { panic!("expected one cold partition"); };
        assert_eq!(entire_ir(&cold_db, &cold_cas, clean_build.root, one.key, one.partition).await, edited_ir);
        cold_db.close().await.unwrap();

        // The same routing topology is not enough: different reachable AST
        // inputs must run the compiler before publishing a successful Prepare.
        let changed_used = file("b.w", "replacement", 17);
        let PreparationResponse::Prepared(used_edit) = prepare_revision(&store, scope(9), PreparationRequest {
            projection: Projection::Build, base: Some(unused_edit.snapshot.wire()), revision: revision(9),
            deltas: vec![changed_used.delta(package, "b.w".into(), Some(&edited)).unwrap()],
        }, configuration(), route).await.unwrap() else { panic!("reachable edit was not prepared"); };
        assert!(used_edit.typed_is_resident());
        assert_eq!((used_edit.files_rederived, used_edit.files_reused), (1, 1));
        assert!(matches!(member(&used_edit, "g"), SemanticLookup::Absent));
        assert!(matches!(member(&used_edit, "replacement"), SemanticLookup::Found(SemanticFact::MemberType(_))));

        store.close().await.unwrap();
    }
}
