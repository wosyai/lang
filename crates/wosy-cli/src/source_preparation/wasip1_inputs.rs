//! One ordinary source and watch basis for an opted-in WASIp1 continuation.
use super::{prepare_from_observation, verify_live_source, ComptimeAttachment, Files, LiveSourceReader,
    ObservationError, PreparedComptimeWatches, PreparedSources};
use crate::comptime_fragment::write_comptime_partition_ir;
use std::{collections::BTreeMap, io, path::{Path, PathBuf}, rc::Rc};
use tokio::time::Instant;
use wosy_compiler::{prepare_wasip1_comptime_continuation, PreparedWasip1ComptimeContinuation, ScalarNamespaceBinding};
use wosy_project::{packages::{observe_comptime_watches, ComptimeWatchLimits}, ParsedProjectManifest, ProjectConfiguration,
    ObservedClosedComptimeProfile, SelectedComptimeTools, SourceGraph};
use wosy_protocol::{FileKey, NodeId};
use wosy_syntax::{ByteSpan, FreshParseResult};

#[derive(Clone, Copy)]
pub struct Wasip1ComptimeInputSelection<'a> {
    pub target: &'a str,
    pub profile: &'a str,
    pub id: &'a str,
    pub max_authored_source_bytes: usize,
    pub max_stdout_bytes: usize,
    pub watch_limits: ComptimeWatchLimits,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ComptimeInputsFreshness {
    SourceOrConfigurationChanged,
    WatchesChanged,
    Unchanged,
}

/// Owner of the actual once-parsed authored namespace graph and selected
/// evaluator. Neither stdout supplied by a caller nor matching watch bytes
/// authorizes a result, an execution, persistent data, or a cache hit.
pub struct PreparedWasip1ComptimeInputs {
    basis: Wasip1InputsBasis,
    files: Rc<Files>,
}

pub(super) struct Wasip1InputsBasis {
    common: Rc<Wasip1SourceBasis>,
    max_stdout: usize,
    watches: PreparedComptimeWatches,
    continuation: PreparedWasip1ComptimeContinuation,
    max_authored_source_bytes: usize,
    watch_limits: ComptimeWatchLimits,
}

struct Wasip1SourceBasis {
    project: PathBuf,
    configuration: ProjectConfiguration,
    manifest: ParsedProjectManifest,
    package: String,
    root: NodeId,
    authored_cst: NodeId,
    config_inputs: NodeId,
    profile: ObservedClosedComptimeProfile,
}

pub fn prepare_wasip1_comptime_inputs(
    root: &Path, selection: Wasip1ComptimeInputSelection<'_>,
) -> Result<(PreparedSources, PreparedWasip1ComptimeInputs), String> {
    let (prepared, files, _, attachment) =
        prepare_from_observation(root, Some(selection.target), None, None, None, None, Some(selection), wosy_protocol::CheckRootScope::MainFlow)
            .map_err(|error| match error {
                ObservationError::Source(message) => message,
                ObservationError::LiveRead(_) | ObservationError::Changed =>
                    unreachable!("a WASI continuation starts with fresh authored source"),
            })?;
    let Some(ComptimeAttachment::Wasip1(basis)) = attachment else { unreachable!("selected WASI basis") };
    Ok((prepared, PreparedWasip1ComptimeInputs { basis, files: Rc::new(files) }))
}

impl Wasip1InputsBasis {
    pub(super) fn assemble(
        project: PathBuf, configuration: ProjectConfiguration, manifest: ParsedProjectManifest,
        package: String, root: NodeId, authored_cst: NodeId, config_inputs: NodeId, graph: SourceGraph,
        mut fresh: BTreeMap<FileKey, FreshParseResult>, profile: ObservedClosedComptimeProfile,
        selection: Wasip1ComptimeInputSelection<'_>,
    ) -> Result<Self, String> {
        let mut ordered = Vec::with_capacity(graph.nodes.len());
        for node in &graph.nodes {
            ordered.push(fresh.remove(&FileKey::from(&node.source)).expect("ordinary source graph parse"));
        }
        let order = graph.initialization_order.iter().map(|id| ordered[id.0].result().source.clone()).collect();
        let namespaces: Vec<_> = graph.nodes.iter().map(|node| node.namespace_edges.iter().map(|edge| {
            ScalarNamespaceBinding { binding: edge.binding.clone(), target: ordered[edge.target.0].result().source.clone(),
                span: ByteSpan::new(edge.span.range.start, edge.span.range.end) }
        }).collect()).collect();
        let continuation = prepare_wasip1_comptime_continuation(ordered.into_iter().zip(namespaces).collect(), order,
            selection.id, selection.max_authored_source_bytes, selection.max_stdout_bytes)
            .map_err(|error| format!("WASI comptime continuation: {error:?}"))?;
        let common = Rc::new(Wasip1SourceBasis {
            project, configuration, manifest, package, root, authored_cst, config_inputs, profile,
        });
        Self::for_site(common, continuation, selection.max_stdout_bytes, selection.max_authored_source_bytes,
            selection.id, selection.watch_limits)
    }

    fn for_site(common: Rc<Wasip1SourceBasis>, continuation: PreparedWasip1ComptimeContinuation,
        max_stdout: usize, max_authored_source_bytes: usize, id: &str, watch_limits: ComptimeWatchLimits,
    ) -> Result<Self, String> {
        let files = observe_comptime_watches(&common.project, &common.package, &common.configuration,
            &common.manifest, &common.package, id, watch_limits)?;
        let tools = common.profile.tools();
        let watches = PreparedComptimeWatches { target: tools.target().to_owned(),
            profile: tools.profile().to_owned(), id: id.to_owned(),
            site: continuation.evaluator().output().site().clone(), files };
        Ok(Self { common, max_stdout, watches, continuation, max_authored_source_bytes, watch_limits })
    }
}

impl PreparedWasip1ComptimeInputs {
    #[cfg(target_os = "linux")]
    pub(crate) fn prepare_peer(&self, id: &str) -> Result<Self, String> {
        let basis = &self.basis;
        let continuation = basis.continuation.prepare_peer(id, basis.max_authored_source_bytes, basis.max_stdout)
            .map_err(|error| format!("WASI comptime continuation: {error:?}"))?;
        let basis = Wasip1InputsBasis::for_site(basis.common.clone(), continuation,
            basis.max_stdout, basis.max_authored_source_bytes, id, basis.watch_limits)?;
        Ok(Self { basis, files: self.files.clone() })
    }

    #[cfg(target_os = "linux")]
    pub(crate) fn project(&self) -> &Path { &self.basis.common.project }
    pub fn source_root(&self) -> NodeId { self.basis.common.root }
    pub fn authored_cst(&self) -> NodeId { self.basis.common.authored_cst }
    pub fn watches(&self) -> &PreparedComptimeWatches { &self.basis.watches }
    pub fn declared_tools(&self) -> &SelectedComptimeTools { self.basis.common.profile.tools() }
    #[cfg(target_os = "linux")]
    pub(crate) fn has_declared_parameters(&self) -> bool { !self.basis.common.profile.parameters().is_empty() }
    pub fn continuation(&self) -> &PreparedWasip1ComptimeContinuation { &self.basis.continuation }
    #[cfg(target_os = "linux")]
    pub(crate) fn configuration_inputs(&self) -> NodeId { self.basis.common.config_inputs }
    #[cfg(target_os = "linux")]
    pub(crate) fn max_stdout(&self) -> usize { self.basis.max_stdout }
    #[cfg(target_os = "linux")]
    pub(crate) fn watch_limits(&self) -> ComptimeWatchLimits { self.basis.watch_limits }

    pub fn write_evaluator_ir(&self, out: &mut impl io::Write, cap: usize) -> io::Result<crate::comptime_fragment::StagedEvaluatorIr> {
        write_comptime_partition_ir(self.basis.continuation.evaluator().llvm(), out, cap)
    }

    pub(crate) fn observe_source_current(&self, deadline: impl Into<Option<Instant>> + Copy)
        -> Result<bool, Box<dyn std::error::Error + Send + Sync>>
    {
        let basis = &self.basis;
        let reader = LiveSourceReader::new(basis.max_authored_source_bytes, deadline);
        Ok(verify_live_source(&basis.common.project, &basis.watches.target, &self.files, basis.common.root, reader, false)?.is_some())
    }

    /// Verify the same ordinary source/configuration without parsing it
    /// again, then compare the complete sorted watch observation. This is
    /// a live read cut, not an atomic filesystem snapshot or execution proof.
    pub fn observe_current(&self, deadline: impl Into<Option<Instant>> + Copy) -> Result<ComptimeInputsFreshness, Box<dyn std::error::Error + Send + Sync>> {
        if !self.observe_source_current(deadline)? {
            return Ok(ComptimeInputsFreshness::SourceOrConfigurationChanged);
        }
        Ok(if self.observe_watches_current(deadline)? { ComptimeInputsFreshness::Unchanged }
            else { ComptimeInputsFreshness::WatchesChanged })
    }

    /// Call only after validating the equivalent source/configuration cut.
    /// Each independently selected comptime site keeps its own watch list.
    pub(crate) fn observe_watches_current(&self, deadline: impl Into<Option<Instant>> + Copy)
        -> Result<bool, Box<dyn std::error::Error + Send + Sync>>
    {
        let basis = &self.basis;
        let now = observe_comptime_watches(&basis.common.project, &basis.common.package, &basis.common.configuration, &basis.common.manifest,
            &basis.common.package, &basis.watches.id, basis.watch_limits)?;
        if deadline.into().is_some_and(|deadline| Instant::now() >= deadline) {
            return Err(io::Error::new(io::ErrorKind::TimedOut, "comptime live observation deadline elapsed").into());
        }
        Ok(now == basis.watches.files)
    }
}
