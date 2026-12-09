//! Daemon adapter for the real compiler frontend. Client requests supply
//! lowered, validated CST structures, not AST or semantic facts.
use crate::graph::{Edge, EdgeKind, Error, KnownFile, Node, NodeKind};
use serde::{Deserialize, Serialize};
use wosy_compiler::{
    derive_scalar_declarations_from_cst, prepare_scalar_project, PreparedScalarProject,
    ScalarNamespaceBinding, ScalarPreparationInputs, ScalarProjectPreparationRejection,
    ScalarSourceDeclarations,
};
use wosy_syntax::SourceIdentity;

#[derive(Serialize, Deserialize)]
struct FileAst {
    producer: [u8; 32],
    declarations: ScalarSourceDeclarations,
}

/// A typed AST graph value recovered from the canonical source projection.
pub struct LoweredFile {
    value: Node,
    ast: ScalarSourceDeclarations,
    reused: bool,
}

impl LoweredFile {
    pub fn graph_node(&self) -> &Node { &self.value }
    pub fn reused(&self) -> bool { self.reused }
}

/// Verify custody, revision and producer before reading a saved AST.
/// The candidate is selected by the daemon from a prior authorized root.
pub fn derive_file(
    file: &KnownFile,
    source: SourceIdentity,
    producer: [u8; 32],
    previous: Option<&Node>,
) -> Result<LoweredFile, Error> {
    let dependency = Edge {
        kind: EdgeKind::DerivedFrom,
        slot: 0,
        to: file.executable_file(),
    };
    if let Some(cached) = previous.filter(|node| node.kind() == NodeKind::Ast && node.edges() == [dependency]) {
        let entry: FileAst = serde_json::from_slice(cached.data())?;
        if entry.producer == producer && entry.declarations.source() == &source {
            return Ok(LoweredFile { value: cached.clone(), ast: entry.declarations, reused: true });
        }
    }
    let executable = file.canonical_cst(source, false)?;
    let entry = FileAst {
        producer,
        declarations: derive_scalar_declarations_from_cst(&executable),
    };
    let graph = Node::new(NodeKind::Ast, serde_json::to_vec(&entry)?, vec![dependency])?;
    Ok(LoweredFile { value: graph, ast: entry.declarations, reused: false })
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
pub struct PreparedRevision {
    pub snapshot: crate::graph::SnapshotId,
    pub typed: PreparedScalarProject,
}

#[derive(Debug)]
pub enum PrepareError {
    Graph(Error),
    User(ScalarProjectPreparationRejection),
}

impl From<Error> for PrepareError { fn from(error: Error) -> Self { Self::Graph(error) } }

/// Useful prepare work does not require a Build or Check projection or
/// compiler execution. Previous AST nodes have been chosen by the daemon
/// from a workspace-authorized snapshot.
pub struct PrepareBatch {
    source: crate::graph::Snapshot,
    producer: [u8; 32],
    inputs: Vec<(LoweredFile, Vec<ScalarNamespaceBinding>)>,
}

impl PrepareBatch {
    pub fn new(source: crate::graph::Snapshot, producer: [u8; 32]) -> Self {
        Self { source, producer, inputs: Vec::new() }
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
    ) -> Result<PreparedRevision, PrepareError> {
        use crate::graph::RootKind;
        let mut source = self.source;
        // Changed source invalidates projections until their real producers
        // attach an answer. Neither phase is synthesized here.
        source.roots.remove(&RootKind::Build);
        source.roots.remove(&RootKind::Check);
        source.roots.remove(&RootKind::Comptime);
        let mut ast_nodes = Vec::new();
        let mut declarations = Vec::new();
        let mut edges = Vec::new();
        let mut routing = Vec::new();
        for (slot, (entry, aliases)) in self.inputs.into_iter().enumerate() {
            edges.push(Edge {
                to: entry.value.id()?,
                kind: EdgeKind::Contains,
                slot: u32::try_from(slot).map_err(|_| Error::Invalid("prepare inputs exceed graph format"))?,
            });
            routing.push((entry.ast.source().clone(), aliases.clone()));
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
        let data = serde_json::to_vec(&(
            self.producer, options.target_layout, &initialization_order, routing,
        )).map_err(Error::from)?;
        let typed = prepare_scalar_project(declarations, initialization_order, options).map_err(PrepareError::User)?;
        let root = Node::new(NodeKind::Lowered, data, edges)?;
        source.roots.insert(RootKind::Preparation, root.id()?);
        ast_nodes.push(root);
        let snapshot = store.publish_with_lease(&source, ast_nodes, Some(grant)).await?;
        Ok(PreparedRevision { snapshot, typed })
    }
}
