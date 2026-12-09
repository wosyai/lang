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

fn retained_file(
    current: crate::graph::NodeId,
    source: &SourceIdentity,
    producer: [u8; 32],
    previous: Option<&Node>,
) -> Result<Option<LoweredFile>, Error> {
    let dependency = Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: current };
    let Some(cached) = previous.filter(|node| node.kind() == NodeKind::Ast && node.edges() == [dependency])
        else { return Ok(None); };
    let entry: FileAst = serde_json::from_slice(cached.data())?;
    if entry.producer == producer && entry.declarations.source() == source {
        return Ok(Some(LoweredFile { value: cached.clone(), ast: entry.declarations, reused: true }));
    }
    Ok(None)
}

/// Verify custody, revision and producer before reading a saved AST.
/// The candidate is selected by the daemon from a prior authorized root.
pub fn derive_file(
    file: &KnownFile,
    source: SourceIdentity,
    producer: [u8; 32],
    previous: Option<&Node>,
) -> Result<LoweredFile, Error> {
    if let Some(cached) = retained_file(file.executable_file(), &source, producer, previous)? {
        return Ok(cached);
    }
    let dependency = Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: file.executable_file() };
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
/// Resolver-owned selection from actual package configuration and dependency
/// roots, never identities invented by the client.
pub struct SelectedSource {
    pub package: wosy_protocol::Identity,
    pub path: String,
    pub project_name: String,
    pub package_name: String,
    pub bindings: Vec<ScalarNamespaceBinding>,
}

pub struct PrepareBatch {
    source: crate::graph::Snapshot,
    producer: [u8; 32],
    inputs: Vec<(LoweredFile, Vec<ScalarNamespaceBinding>)>,
}

impl PrepareBatch {
    pub fn new(source: crate::graph::Snapshot, producer: [u8; 32]) -> Self {
        Self { source, producer, inputs: Vec::new() }
    }

    /// Use both snapshot capabilities instead of opening an arbitrary graph
    /// node by digest. No declaration is obtained from the client transport.
    fn from_previous_asts(
        current: &crate::graph::GraphRead<'_>,
        previous: Vec<Node>,
        producer: [u8; 32],
        files: impl IntoIterator<Item = SelectedSource>,
    ) -> Result<Self, Error> {
        use std::collections::BTreeMap;
        let mut previous_asts = BTreeMap::new();
        for ast in previous {
            match (ast.kind(), ast.edges()) {
                (NodeKind::Ast, [Edge { kind: EdgeKind::DerivedFrom, slot: 0, to }]) => {
                    previous_asts.insert(*to, ast);
                }
                _ => return Err(Error::Invalid("malformed persisted Prepare AST entry")),
            }
        }
        let mut batch = Self::new(current.selected_snapshot()?, producer);
        for entry in files {
            let (file_id, source) = current.selected_file_provenance(
                entry.package, &entry.path, entry.project_name, entry.package_name,
            )?.ok_or(Error::Invalid("resolved source is absent from the accepted snapshot"))?;
            let ast = if let Some(cached) = retained_file(file_id, &source, producer, previous_asts.get(&file_id))? {
                cached
            } else {
                let file = current.selected_file(entry.package, &entry.path)?
                    .ok_or(Error::Invalid("accepted source header has no complete file"))?;
                derive_file(&file, source, producer, None)?
            };
            batch.add(ast, entry.bindings);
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

pub struct ResolvedInputs {
    pub dependency_roots: Vec<crate::graph::NodeId>,
    pub selected_files: Vec<SelectedSource>,
    pub initialization_order: Vec<SourceIdentity>,
    pub target: ScalarPreparationInputs,
}

pub enum PreparationResponse {
    Prepared(PreparedRevision),
    Rejected {
        source_snapshot: crate::graph::SnapshotId,
        diagnostics: Vec<wosy_protocol::Diagnostic>,
    },
    ReconcileBase,
}

pub struct PreparationRequest {
    pub base: Option<wosy_protocol::Identity>,
    pub revision: wosy_protocol::WorkspaceRevision,
    pub deltas: Vec<wosy_protocol::CstDelta>,
}

pub struct PreparationScope {
    pub source: crate::graph::LeaseGrant,
    pub prepared: crate::graph::LeaseGrant,
    pub now_unix_millis: u64,
    pub schema: crate::source_revision::ProducerSchema,
}

/// Publish the CST delta, open the exact resulting root and run the
/// canonical compiler preparation. All compiler inputs must come from the
/// host's actual project resolver. The prepared lease remains live while the
/// client evaluates Comptime from that preparation.
pub async fn prepare_revision(
    store: &crate::graph::GraphStore,
    scope: PreparationScope,
    request: PreparationRequest,
    inputs: ResolvedInputs,
) -> Result<PreparationResponse, PrepareError> {
    use crate::source_revision::SourcePublication;
    let PreparationScope { source, prepared, now_unix_millis, schema } = scope;
    if source.principal != prepared.principal || source.lease == prepared.lease {
        return Err(Error::Invalid("source and Prepare require distinct leases of the same workspace").into());
    }
    let base = if let Some(base) = request.base {
        let Some((_, read)) = store.read_authorized(base, source.principal, now_unix_millis).await?
            else { return Ok(PreparationResponse::ReconcileBase); };
        Some(read)
    } else {
        None
    };
    let publication = SourcePublication::prepare(
        base.as_ref(), &request.revision, &request.deltas, schema, inputs.dependency_roots,
    )?;
    let previous = base.map(|read| read.component_children(crate::graph::RootKind::Preparation, EdgeKind::Contains))
        .transpose()?.unwrap_or_default();
    let current = publication.publish_for_session(store, source).await?;
    let batch = {
        let Some((_, read)) = store.read_authorized(current.wire(), source.principal, now_unix_millis).await?
            else { return Ok(PreparationResponse::ReconcileBase); };
        PrepareBatch::from_previous_asts(&read, previous, schema.lowering.0, inputs.selected_files)?
    };
    match batch.finish(store, prepared, inputs.initialization_order, inputs.target).await {
        Ok(value) => Ok(PreparationResponse::Prepared(value)),
        Err(PrepareError::User(rejection)) => Ok(PreparationResponse::Rejected {
            source_snapshot: current,
            diagnostics: rejection.into_ordered_diagnostics().into_iter().map(compiler_diagnostic).collect(),
        }),
        Err(error) => Err(error),
    }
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
