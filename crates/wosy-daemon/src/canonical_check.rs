//! Publication boundary for the compiler's completed Check. The witness
//! value is the producer's own serializable output, not a daemon-owned
//! alternate analysis or a second witness schema.
use crate::{
    graph::{CasStore, Error, GraphStore, JobClaim, LeaseGrant, Node, NodeId, RootKind},
    projection::{CheckRecord, ProjectionPublication, ReadyProjection},
    session::ProjectionResult,
};
use serde::Serialize;
use std::io;
use wosy_protocol::{CheckOptions, Diagnostic, Outcome, Projection};

pub struct CheckAttempt<'a> {
    pub ready: &'a ReadyProjection,
    pub retention: LeaseGrant,
    pub claim: JobClaim,
    pub producer: [u8; 32],
    pub now_unix_millis: &'a (dyn Fn() -> Result<u64, Error> + Sync),
}

/// Must be assembled from the real engine's finalized result. The caller
/// cannot convert open proof work or unsupported execution to this record.
pub struct FinishedCheck<'a, W> {
    pub coverage: CheckOptions,
    pub outcome: Outcome,
    pub diagnostics: Vec<Diagnostic>,
    pub authored_witness: &'a W,
    pub witness_byte_limit: u64,
    pub analysis_inputs: Vec<NodeId>,
    pub evidence: Vec<Node>,
}

pub async fn publish<W: Serialize>(
    store: &GraphStore, cas: &CasStore, attempt: CheckAttempt<'_>, closed: FinishedCheck<'_, W>,
) -> Result<ProjectionResult, Error> {
    if attempt.ready.projection != Projection::Check(closed.coverage) {
        return Err(Error::Invalid("Check conclusion belongs to another requested coverage"));
    }
    cas.check_owner(store)?;
    let snapshot = store.snapshot(attempt.ready.inputs)?
        .ok_or(Error::Invalid("Check inputs retired before publication"))?;
    let comptime = *snapshot.roots.get(&RootKind::Comptime)
        .ok_or(Error::Invalid("Check output lacks selected compile-time semantics"))?;
    let mut nodes = closed.evidence;
    let (witness, upload) = crate::witness::stage(
        cas, attempt.producer, closed.witness_byte_limit, closed.analysis_inputs, |output|
            serde_json::to_writer(output, closed.authored_witness).map_err(io::Error::other),
    )?;
    let record = CheckRecord { witness: witness.id()?, outcome: closed.outcome, diagnostics: closed.diagnostics };
    nodes.push(witness);
    let publication = ProjectionPublication::check(
        snapshot, attempt.producer, comptime, &record, attempt.ready.check_metadata, [record.witness], nodes,
    )?;
    let root = publication.complete(
        store, attempt.ready, attempt.retention, attempt.claim, (attempt.now_unix_millis)()?,
    ).await?;
    drop(upload);
    Ok(ProjectionResult {
        root, outcome: record.outcome, diagnostics: record.diagnostics,
        artifacts: Vec::new(), witness: Some(record.witness.wire()),
    })
}
