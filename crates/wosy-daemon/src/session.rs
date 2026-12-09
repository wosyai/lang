//! Command session for the actual compiler path. The authenticated host
//! supplies the resolution and producers; the wire never provides facts,
//! compiler verdicts, current operands, or resolved project inputs.
use crate::{
    comptime::{accept_results, ExpectedInvocation},
    graph::{Error, GraphStore, Node, NodeId, SnapshotId},
    prepare::{prepare_revision, PreparationRequest, PreparationResponse, PreparationScope, PreparedRevision, ResolvedInputs},
};
use wosy_protocol::{Artifact, ComptimeFragment, Diagnostic, Outcome, Projection, Request, Response};

/// The host lists only unresolved invocations in the client request. It
/// includes cached invocations in expected only after ranking their inputs.
pub struct SelectedComptime {
    pub expected: Vec<ExpectedInvocation>,
    pub missing: Vec<ComptimeFragment>,
}

pub struct ProjectionResult {
    pub root: SnapshotId,
    pub outcome: Outcome,
    pub diagnostics: Vec<Diagnostic>,
    pub artifacts: Vec<Artifact>,
}

pub trait CompilerProducers {
    fn resolve(&mut self, request: &PreparationRequest) -> Result<ResolvedInputs, Error>;

    fn select_comptime(&mut self, prepared: &PreparedRevision) -> Result<SelectedComptime, Error>;

    async fn derive(
        &mut self,
        store: &GraphStore,
        prepared: PreparedRevision,
        comptime_root: NodeId,
        unpublished_comptime: Vec<Node>,
        projection: Projection,
    ) -> Result<ProjectionResult, Error>;
}

struct Pending {
    prepared: PreparedRevision,
    invocations: Vec<ExpectedInvocation>,
}

pub struct Session<'graph, P> {
    store: &'graph GraphStore,
    producers: P,
    pending: Option<Pending>,
}

impl<'graph, P: CompilerProducers> Session<'graph, P> {
    pub fn new(store: &'graph GraphStore, producers: P) -> Self {
        Self { store, producers, pending: None }
    }

    pub async fn compile(
        &mut self,
        scope: PreparationScope,
        request: Request,
    ) -> Result<Response, Error> {
        match request {
            Request::Prepare { base, revision, lowered } => {
                if self.pending.is_some() {
                    return Err(Error::Invalid("prior preparation has not been consumed"));
                }
                let request = PreparationRequest { base, revision, deltas: lowered };
                let inputs = self.producers.resolve(&request)?;
                match prepare_revision(self.store, scope, request, inputs).await {
                    Ok(PreparationResponse::ReconcileBase) => Ok(Response::MissingBase),
                    Ok(PreparationResponse::Rejected { source_snapshot, diagnostics }) => {
                        Ok(Response::PreparationRejected { source_snapshot: source_snapshot.wire(), diagnostics })
                    }
                    Ok(PreparationResponse::Prepared(prepared)) => {
                        let SelectedComptime { expected, missing } = self.producers.select_comptime(&prepared)?;
                        let preparation = prepared.snapshot.wire();
                        self.pending = Some(Pending { prepared, invocations: expected });
                        Ok(Response::Prepared { preparation, fragments: missing })
                    }
                    Err(crate::prepare::PrepareError::Graph(error)) => Err(error),
                    Err(crate::prepare::PrepareError::User(_)) => {
                        Err(Error::Invalid("Prepare rejection lacked its committed source root"))
                    }
                }
            }
            Request::Derive { preparation, comptime, projection } => {
                let Some(pending) = self.pending.take() else { return Ok(Response::MissingBase); };
                if pending.prepared.snapshot.wire() != preparation {
                    self.pending = Some(pending);
                    return Err(Error::Invalid("derivation does not name the selected preparation"));
                }
                let (root, mut nodes) = accept_results(preparation, pending.invocations, comptime)?;
                let root_id = root.id()?;
                nodes.push(root);
                let result = self.producers.derive(self.store, pending.prepared, root_id, nodes, projection).await?;
                Ok(Response::Published {
                    snapshot: result.root.wire(),
                    projection,
                    outcome: result.outcome,
                    diagnostics: result.diagnostics,
                    artifacts: result.artifacts,
                })
            }
            _ => Err(Error::Invalid("retention requires the host's authenticated retention dispatcher")),
        }
    }
}
