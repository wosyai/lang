//! Closed evaluator IR candidates, not specialization or result authority.
use super::{
    build_session::BuildRequestRejection, read_index_using, read_verified_node_with,
    retention_plan::SourceLease, rooted_llvm::bounded_partition_bytes,
    source_proposal::{take, verified_authored_parse},
    source_reconciliation::{bounded_source_records, checked_source_header_using},
    validate_file_using, BaseCstAdmissionLimits, FileTree, Result, SourceStore,
};
use surrealkv::{Mode, Transaction};
use wosy_compiler::{
    derive_closed_comptime_fragment, derive_direct_function_comptime_fragment,
    derive_first_source_initializer_comptime, derive_forwarded_pair_startup_comptime_plan, ClosedComptimeFragment,
    ClosedComptimeRejection, ComptimeParameter, ComptimeParameterRejection, DirectStartupComptimePlan,
    derive_pair_startup_call_graph_comptime_plan, derive_pair_startup_call_graph_wasip1_stdout,
    DirectStartupComptimeUse, InspectedDirectComptimeCall,
    BoundedPairStartupWasip1Output, PairStartupCallGraphEvidence, PairStartupForwarding, ScalarTargetLayout, ScalarType,
};
use wosy_protocol::{source_preparation_parts, CstKindEncoding, FileKey, NodeId};
use wosy_syntax::{FreshParseResult, SourceSpan};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SiteScope {
    AuthoredFile,
    FirstTargetInitializer,
    DirectTargetCall,
    #[cfg(target_os = "linux")]
    OrdinarySelected,
}

pub struct RootedClosedComptimeRequest {
    pub profile: String,
    pub file: FileKey,
    pub id: String,
    /// Explicit projection layout, not the ordinary artifact layout and
    /// not a granted or resolved evaluator backend.
    pub evaluator_layout: ScalarTargetLayout,
    pub source_limits: BaseCstAdmissionLimits,
    pub output_bytes: usize,
}

#[derive(Debug)]
pub enum RootedClosedComptimeProjection {
    Refused(RootedClosedComptimeRefusal),
    Emitted(RootedClosedComptimeFragment),
}

#[derive(Debug)]
pub enum RootedClosedComptimeRefusal {
    ProfileNotSelected,
    ProfileNotWasip1,
    FileNotRooted,
    MultipleComptimeSites,
    NotTargetEntry,
    DirectCallRequiresSingleModule,
    UnsupportedSourceEpoch,
    CompilerImageUnavailable,
    AuthoredGrammarNotVerified,
    ParameterAuthorityUnavailable { site: SourceSpan, name: String },
    Compiler(ClosedComptimeRejection),
}

/// Exact evaluator IR from the leased authored file and local compiler image.
/// The calling route defines placement. This is not a whole-program
/// reachability verdict, an execution command, a result, or a cache entry.
#[derive(Debug)]
pub struct RootedClosedComptimeFragment {
    pub source_root: NodeId,
    pub authored_cst: NodeId,
    pub compiler_image: NodeId,
    pub target: String,
    pub profile: String,
    pub id: String,
    pub site: SourceSpan,
    pub evaluator_layout: ScalarTargetLayout,
    pub result_type: ScalarType,
    pub bytes: Vec<u8>,
    pub digest: NodeId,
}

/// Read-only association of the direct typed call and LLVM with the exact
/// source lease, selected profile and compiler image. No result or cache key.
#[derive(Debug)]
pub struct RootedDirectFunctionComptimeFragment {
    rooted: RootedClosedComptimeFragment,
    call: InspectedDirectComptimeCall,
}

impl RootedDirectFunctionComptimeFragment {
    pub fn rooted(&self) -> &RootedClosedComptimeFragment { &self.rooted }
    pub fn call(&self) -> &InspectedDirectComptimeCall { &self.call }
}

#[derive(Debug)]
pub enum RootedDirectFunctionComptimeProjection {
    Refused(RootedClosedComptimeRefusal),
    Emitted(RootedDirectFunctionComptimeFragment),
}

/// One source-authorized in-memory plan. Its ordered calls and evaluator
/// indices are only meaningful together, for this exact root and profile.
#[derive(Debug)]
pub struct RootedDirectStartupComptimePlan<const ARITY: usize = 1> {
    source: RootedComptimeIdentity,
    id: String,
    evaluator_layout: ScalarTargetLayout,
    calls: Vec<DirectStartupComptimeUse<ARITY>>,
    evaluators: Vec<RootedStartupComptimeEvaluator>,
}

impl<const ARITY: usize> RootedDirectStartupComptimePlan<ARITY> {
    pub fn source_root(&self) -> NodeId { self.source.root }
    pub fn authored_cst(&self) -> NodeId { self.source.authored_cst }
    pub fn compiler_image(&self) -> NodeId { self.source.compiler_image }
    pub fn target(&self) -> &str { &self.source.target }
    pub fn profile(&self) -> &str { &self.source.profile }
    pub fn id(&self) -> &str { &self.id }
    pub fn evaluator_layout(&self) -> ScalarTargetLayout { self.evaluator_layout }
    pub fn calls(&self) -> &[DirectStartupComptimeUse<ARITY>] { &self.calls }
    pub fn evaluators(&self) -> &[RootedStartupComptimeEvaluator] { &self.evaluators }
}

#[derive(Debug)]
pub struct RootedStartupComptimeEvaluator {
    bytes: StartupEvaluatorBytes,
    digest: NodeId,
}

#[derive(Debug)]
enum StartupEvaluatorBytes {
    Detached(Vec<u8>),
    Wasip1(std::sync::Arc<Vec<u8>>),
}

impl RootedStartupComptimeEvaluator {
    pub fn bytes(&self) -> &[u8] {
        match &self.bytes {
            StartupEvaluatorBytes::Detached(bytes) => bytes,
            StartupEvaluatorBytes::Wasip1(bytes) => bytes.as_slice(),
        }
    }
    pub fn digest(&self) -> NodeId { self.digest }
}

#[derive(Debug)]
pub enum RootedDirectStartupComptimeProjection<const ARITY: usize = 1> {
    Refused(RootedClosedComptimeRefusal),
    Emitted(RootedDirectStartupComptimePlan<ARITY>),
}

/// Exact retained entry/ordinary route evidence. The wrapped plan owns all
/// admitted partitions, so no forwarding receipt exists on partial egress.
#[derive(Debug)]
pub struct RootedForwardedPairStartupComptimePlan {
    plan: RootedDirectStartupComptimePlan<2>,
    forwarding: PairStartupForwarding,
}

impl RootedForwardedPairStartupComptimePlan {
    pub fn plan(&self) -> &RootedDirectStartupComptimePlan<2> { &self.plan }
    pub fn forwarding(&self) -> &PairStartupForwarding { &self.forwarding }
}

#[derive(Debug)]
pub enum RootedForwardedPairStartupComptimeProjection {
    Refused(RootedClosedComptimeRefusal),
    Emitted(RootedForwardedPairStartupComptimePlan),
}

/// The compiler's ordered typed startup slots and candidate evaluator
/// text for one pending source scope, not a whole-program or result receipt.
#[derive(Debug)]
pub struct RootedPairCallGraphComptimePlan {
    source: RootedComptimeIdentity,
    typed: PairCallGraphDelivery,
    evaluators: Vec<RootedStartupComptimeEvaluator>,
}

#[derive(Debug)]
enum PairCallGraphDelivery {
    Detached(PairStartupCallGraphEvidence),
    Wasip1(BoundedPairStartupWasip1Output),
}

impl RootedPairCallGraphComptimePlan {
    pub fn source_root(&self) -> NodeId { self.source.root }
    pub fn authored_cst(&self) -> NodeId { self.source.authored_cst }
    pub fn compiler_image(&self) -> NodeId { self.source.compiler_image }
    pub fn target(&self) -> &str { &self.source.target }
    pub fn profile(&self) -> &str { &self.source.profile }
    pub fn id(&self) -> &str { self.evidence().site_id() }
    pub fn evidence(&self) -> &PairStartupCallGraphEvidence {
        match &self.typed {
            PairCallGraphDelivery::Detached(evidence) => evidence,
            PairCallGraphDelivery::Wasip1(plan) => plan.evidence(),
        }
    }
    /// Present only for the explicitly requested preview1 stdout delivery.
    pub fn max_wasip1_stdout(&self) -> Option<usize> { self.wasip1_output().map(|plan| plan.max_stdout()) }
    pub fn wasip1_output(&self) -> Option<&BoundedPairStartupWasip1Output> {
        match &self.typed {
            PairCallGraphDelivery::Wasip1(plan) => Some(plan),
            PairCallGraphDelivery::Detached(_) => None,
        }
    }
    pub fn evaluators(&self) -> &[RootedStartupComptimeEvaluator] { &self.evaluators }
}

#[derive(Debug)]
pub enum RootedPairCallGraphComptimeProjection {
    Refused(RootedClosedComptimeRefusal),
    Emitted(RootedPairCallGraphComptimePlan),
}

type StartupComptimeDerivation<const ARITY: usize> =
    fn(&FreshParseResult, &str, ScalarTargetLayout)
        -> std::result::Result<DirectStartupComptimePlan<ARITY>, ClosedComptimeRejection>;

type SelectedComptime<T> = std::result::Result<T, RootedClosedComptimeRefusal>;

#[derive(Debug)]
struct RootedComptimeIdentity {
    root: NodeId,
    authored_cst: NodeId,
    compiler_image: NodeId,
    target: String,
    profile: String,
}

#[cfg(target_os = "linux")]
pub(super) enum RootedSelectedComptime {
    Pair(RootedPairCallGraphComptimePlan),
    Ordered(RootedOrderedComptime),
    Exports(RootedExportedComptime),
    ProjectTyped,
    NoSites,
}

#[cfg(target_os = "linux")]
pub struct RootedExportedComptime {
    source: RootedComptimeIdentity,
    pub(crate) evaluator: wosy_compiler::ExportedPairWasip1,
}

#[cfg(target_os = "linux")]
impl RootedExportedComptime {
    pub fn source_root(&self) -> NodeId { self.source.root }
    pub fn authored_cst(&self) -> NodeId { self.source.authored_cst }
    pub fn compiler_image(&self) -> NodeId { self.source.compiler_image }
    pub fn target(&self) -> &str { &self.source.target }
    pub fn profile(&self) -> &str { &self.source.profile }
    pub fn project(&self) -> &str { &self.evaluator.site().source.project }
    pub fn id(&self) -> &str { self.evaluator.id() }
    pub fn evaluators(&self) -> &[wosy_compiler::BoundedStartupWasip1Evaluator] { self.evaluator.evaluators() }
}

#[cfg(target_os = "linux")]
pub struct RootedOrderedComptime {
    source: RootedComptimeIdentity,
    pub(crate) evaluator: wosy_compiler::OrderedClosedWasip1,
}

#[cfg(target_os = "linux")]
impl RootedOrderedComptime {
    pub fn project(&self) -> &str { &self.evaluator.evaluators()[0].source_span().source.project }
    pub fn source_root(&self) -> NodeId { self.source.root }
    pub fn authored_cst(&self) -> NodeId { self.source.authored_cst }
    pub fn compiler_image(&self) -> NodeId { self.source.compiler_image }
    pub fn target(&self) -> &str { &self.source.target }
    pub fn profile(&self) -> &str { &self.source.profile }
    pub fn evaluators(&self) -> &[wosy_compiler::OrderedClosedWasip1Site] { self.evaluator.evaluators() }
}

impl RootedComptimeIdentity {
    fn fragment(self, fragment: ClosedComptimeFragment, output_bytes: usize) -> Result<RootedClosedComptimeFragment> {
        let (bytes, digest) = bounded_partition_bytes(fragment.llvm(), output_bytes)?;
        Ok(RootedClosedComptimeFragment {
            source_root: self.root, authored_cst: self.authored_cst, compiler_image: self.compiler_image,
            target: self.target, profile: self.profile, id: fragment.id().into(), site: fragment.site().clone(),
            evaluator_layout: fragment.layout(), result_type: fragment.result_type().clone(), bytes, digest,
        })
    }
}

struct VerifiedComptimeSource {
    configuration_inputs: NodeId,
    artifact: wosy_project::ArtifactProfile,
    source: RootedComptimeIdentity,
    fresh: FreshParseResult,
    #[cfg(target_os = "linux")]
    multi_module: bool,
}

fn compiler_refusal(reason: ClosedComptimeRejection) -> RootedClosedComptimeRefusal {
    match reason {
        ClosedComptimeRejection::Parameter { site, name, reason: ComptimeParameterRejection::UnsupportedProfileValue } =>
            RootedClosedComptimeRefusal::ParameterAuthorityUnavailable { site, name },
        other => RootedClosedComptimeRefusal::Compiler(other),
    }
}

fn first_entry_candidate(
    identity: RootedComptimeIdentity, fresh: &FreshParseResult, request: &RootedClosedComptimeRequest,
) -> Result<SelectedComptime<RootedClosedComptimeFragment>> {
    Ok(match derive_first_source_initializer_comptime(fresh, &request.id, request.evaluator_layout) {
        Ok(fragment) => Ok(identity.fragment(fragment, request.output_bytes)?),
        Err(reason) => Err(compiler_refusal(reason)),
    })
}

fn closed_projection(answer: SelectedComptime<RootedClosedComptimeFragment>) -> RootedClosedComptimeProjection {
    match answer {
        Ok(fragment) => RootedClosedComptimeProjection::Emitted(fragment),
        Err(reason) => RootedClosedComptimeProjection::Refused(reason),
    }
}

fn bounded_evaluators(
    fragments: Vec<ClosedComptimeFragment>, output_bytes: usize,
) -> Result<Vec<RootedStartupComptimeEvaluator>> {
    let mut evaluators = Vec::with_capacity(fragments.len());
    let mut remaining = output_bytes;
    for fragment in fragments {
        let (bytes, digest) = bounded_partition_bytes(fragment.llvm(), remaining)?;
        remaining -= bytes.len();
        evaluators.push(RootedStartupComptimeEvaluator { bytes: StartupEvaluatorBytes::Detached(bytes), digest });
    }
    Ok(evaluators)
}

impl SourceStore {
    fn pending_comptime_identity(
        &self, root: NodeId, authored_cst: NodeId, target: String, request: &RootedClosedComptimeRequest,
    ) -> Option<RootedComptimeIdentity> {
        let compiler_image = self.derivation_image()?;
        Some(RootedComptimeIdentity { root, authored_cst, compiler_image, target, profile: request.profile.clone() })
    }

    /// Textual evaluator projection from the selected file's already-verified
    /// parse. The caller owns the exact proposal transaction and selector checks.
    pub(super) fn project_first_comptime_from_pending_parse(
        &self, root: NodeId, authored_cst: NodeId, target: String,
        request: &RootedClosedComptimeRequest, fresh: &FreshParseResult,
    ) -> Result<RootedClosedComptimeProjection> {
        let Some(identity) = self.pending_comptime_identity(root, authored_cst, target, request) else {
            return Ok(RootedClosedComptimeProjection::Refused(RootedClosedComptimeRefusal::CompilerImageUnavailable));
        };
        first_entry_candidate(identity, fresh, request).map(closed_projection)
    }

    /// Project the ordinary finite graph from the same verified pending CST.
    pub(super) fn project_pair_call_graph_from_verified_parse(
        &self, root: NodeId, authored_cst: NodeId, target: String,
        request: &RootedClosedComptimeRequest, fresh: &FreshParseResult, max_wasip1_stdout: Option<usize>,
    ) -> Result<RootedPairCallGraphComptimeProjection> {
        let Some(source) = self.pending_comptime_identity(root, authored_cst, target, request) else {
            return Ok(RootedPairCallGraphComptimeProjection::Refused(RootedClosedComptimeRefusal::CompilerImageUnavailable));
        };
        let derived = match max_wasip1_stdout {
            Some(max_stdout) if request.evaluator_layout == ScalarTargetLayout::WASM32 =>
                derive_pair_startup_call_graph_wasip1_stdout(fresh, &request.id, max_stdout),
            Some(_) => Err(ClosedComptimeRejection::UnsupportedLayout),
            None => derive_pair_startup_call_graph_comptime_plan(fresh, &request.id, request.evaluator_layout),
        };
        let plan = match derived {
            Ok(plan) => plan,
            Err(reason) => return Ok(RootedPairCallGraphComptimeProjection::Refused(compiler_refusal(reason))),
        };
        let (typed, evaluators) = if max_wasip1_stdout.is_some() {
            let plan = plan.into_bounded_wasip1_output(request.output_bytes)?;
            let evaluators = plan.evaluators().iter().map(|evaluator| RootedStartupComptimeEvaluator {
                bytes: StartupEvaluatorBytes::Wasip1(evaluator.shared_ir()),
                digest: NodeId(*blake3::hash(evaluator.bytes()).as_bytes()),
            }).collect();
            (PairCallGraphDelivery::Wasip1(plan), evaluators)
        } else {
            let (evidence, fragments) = plan.into_parts();
            (PairCallGraphDelivery::Detached(evidence), bounded_evaluators(fragments, request.output_bytes)?)
        };
        Ok(RootedPairCallGraphComptimeProjection::Emitted(RootedPairCallGraphComptimePlan {
            source, typed, evaluators,
        }))
    }

    /// Same closed pair producer for a committed selected source. The
    /// source lease is the authority; no pending predecessor is fabricated.
    #[cfg(target_os = "linux")]
    pub(super) fn project_selected_pair_wasip1_for_lease(
        &self, lease: &SourceLease, request: RootedClosedComptimeRequest, max_stdout: usize,
        infer_site: bool,
    ) -> Result<SelectedComptime<(NodeId, RootedPairCallGraphComptimePlan)>> {
        self.project_comptime_for_lease(lease, request, SiteScope::DirectTargetCall, |input, request| {
            if input.artifact.backend != "llvm" || input.artifact.output != "wasm-wasip1"
                || input.artifact.exports.is_some()
            {
                return Ok(Err(RootedClosedComptimeRefusal::ProfileNotWasip1));
            }
            let automatic;
            let request = if infer_site {
                let mut sites = input.fresh.result().canonical_cst().root.descendants()
                    .filter_map(|node| wosy_syntax::ComptimeCst::from_node(&node));
                let Some(site) = sites.next() else {
                    return Ok(Err(RootedClosedComptimeRefusal::Compiler(ClosedComptimeRejection::SiteNotFound)));
                };
                if sites.next().is_some() {
                    return Ok(Err(RootedClosedComptimeRefusal::MultipleComptimeSites));
                }
                automatic = RootedClosedComptimeRequest {
                    profile: request.profile.clone(), file: request.file.clone(), id: site.id.text().to_owned(),
                    evaluator_layout: request.evaluator_layout, source_limits: request.source_limits,
                    output_bytes: request.output_bytes,
                };
                &automatic
            } else {
                request
            };
            let scoped = self.project_pair_call_graph_from_verified_parse(
                input.source.root, input.source.authored_cst, input.source.target,
                request, &input.fresh, Some(max_stdout),
            )?;
            Ok(match scoped {
                RootedPairCallGraphComptimeProjection::Emitted(plan) => Ok((input.configuration_inputs, plan)),
                RootedPairCallGraphComptimeProjection::Refused(reason) => Err(reason),
            })
        })
    }

    #[cfg(target_os = "linux")]
    pub(super) fn project_unique_selected_pair_for_lease(
        &self, lease: &SourceLease, profile: String, limits: BaseCstAdmissionLimits,
        output_bytes: usize, max_stdout: usize,
    ) -> Result<SelectedComptime<(NodeId, RootedPairCallGraphComptimePlan)>> {
        let (tx, _read) = self.begin_leased_source(lease.grant(), Mode::ReadOnly)?
            .ok_or(BuildRequestRejection::Expired)?;
        let mut records = bounded_source_records(&tx, limits);
        let (_, config) = checked_source_header_using(lease.grant().root, &mut records)?;
        let request = RootedClosedComptimeRequest {
            profile, file: config.entry, id: String::new(), evaluator_layout: ScalarTargetLayout::WASM32,
            source_limits: limits, output_bytes,
        };
        self.project_selected_pair_wasip1_for_lease(lease, request, max_stdout, true)
    }

    #[cfg(target_os = "linux")]
    pub(super) fn project_selected_wasip1_for_lease(
        &self, lease: &SourceLease, profile: String, limits: BaseCstAdmissionLimits, output_bytes: usize,
    ) -> Result<SelectedComptime<(NodeId, RootedSelectedComptime)>> {
        self.project_comptime_with_request_for_lease(lease, limits, SiteScope::OrdinarySelected, |config| {
            let request = RootedClosedComptimeRequest {
                profile, file: config.entry.clone(), id: String::new(), evaluator_layout: ScalarTargetLayout::WASM32,
                source_limits: limits, output_bytes,
            };
            Ok(request)
        }, |input, request| {
            if input.artifact.backend != "llvm" || input.artifact.output != "wasm-wasip1" {
                return Ok(Err(RootedClosedComptimeRefusal::ProfileNotWasip1));
            }
            if input.multi_module {
                let view = self.leased_source_snapshot(lease.grant())?
                    .ok_or("selected comptime source lease expired before project routing")?;
                let plan = if self.ordinary_view_has_no_comptime(&view)? {
                    RootedSelectedComptime::NoSites
                } else {
                    RootedSelectedComptime::ProjectTyped
                };
                return Ok(Ok((input.configuration_inputs, plan)));
            }
            if !input.fresh.result().canonical_cst().root.descendants()
                .any(|node| wosy_syntax::ComptimeCst::from_node(&node).is_some())
            {
                return Ok(Ok((input.configuration_inputs, RootedSelectedComptime::NoSites)));
            }
            if let Some(exports) = &input.artifact.exports {
                return Ok(match wosy_compiler::prepare_exported_pair_wasip1(&input.fresh, exports, request.output_bytes) {
                    Ok(evaluator) => Ok((input.configuration_inputs,
                        RootedSelectedComptime::Exports(RootedExportedComptime { source: input.source, evaluator }))),
                    Err(reason) => Err(compiler_refusal(reason)),
                });
            }
            let mut sites = input.fresh.result().canonical_cst().root.descendants().filter_map(|node| {
                let site = wosy_syntax::ComptimeCst::from_node(&node)?;
                Some((node, site.id.text().to_owned()))
            });
            let Some((first, id)) = sites.next() else {
                return Err("verified computable roster changed during selection".into());
            };
            if wosy_compiler::OrderedClosedWasip1::is_root_initializer(&first) || sites.next().is_some() {
                return Ok(match wosy_compiler::prepare_ordered_closed_wasip1(&input.fresh, request.output_bytes) {
                    Ok(evaluator) => Ok((input.configuration_inputs, RootedSelectedComptime::Ordered(
                        RootedOrderedComptime { source: input.source, evaluator },
                    ))),
                    Err(reason) => Err(compiler_refusal(reason)),
                });
            }
            let automatic = RootedClosedComptimeRequest {
                profile: request.profile.clone(), file: request.file.clone(), id,
                evaluator_layout: request.evaluator_layout, source_limits: request.source_limits,
                output_bytes: request.output_bytes,
            };
            Ok(match self.project_pair_call_graph_from_verified_parse(
                input.source.root, input.source.authored_cst, input.source.target, &automatic,
                &input.fresh, Some(wosy_compiler::OrderedClosedWasip1::MAX_STDOUT),
            )? {
                RootedPairCallGraphComptimeProjection::Emitted(plan) =>
                    Ok((input.configuration_inputs, RootedSelectedComptime::Pair(plan))),
                RootedPairCallGraphComptimeProjection::Refused(reason) => Err(reason),
            })
        })
    }

    pub(super) fn project_closed_comptime_for_lease(
        &self, lease: &SourceLease, request: RootedClosedComptimeRequest, scope: SiteScope,
    ) -> Result<RootedClosedComptimeProjection> {
        let answer = self.project_comptime_for_lease(lease, request, scope, |input, request| {
            let derived = match scope {
                // A profile named in SourceConfig is not an authoritative
                // parameter table. Even source defaults cannot be selected.
                SiteScope::AuthoredFile => derive_closed_comptime_fragment(&input.fresh, &request.id,
                    request.evaluator_layout, |_| Some(ComptimeParameter::UnsupportedValue)),
                SiteScope::FirstTargetInitializer => return first_entry_candidate(input.source, &input.fresh, request),
                SiteScope::DirectTargetCall => return Err("direct comptime requires its typed route".into()),
                #[cfg(target_os = "linux")]
                SiteScope::OrdinarySelected => return Err("ordinary comptime requires its selected route".into()),
            };
            Ok(match derived {
                Ok(fragment) => Ok(input.source.fragment(fragment, request.output_bytes)?),
                Err(reason) => Err(compiler_refusal(reason)),
            })
        })?;
        Ok(closed_projection(answer))
    }

    pub(super) fn project_direct_function_comptime_for_lease(
        &self, lease: &SourceLease, request: RootedClosedComptimeRequest,
    ) -> Result<RootedDirectFunctionComptimeProjection> {
        let answer = self.project_comptime_for_lease(lease, request, SiteScope::DirectTargetCall, |input, request| {
            let plan = match derive_direct_function_comptime_fragment(&input.fresh, &request.id, request.evaluator_layout) {
                Ok(plan) => plan,
                Err(reason) => return Ok(Err(compiler_refusal(reason))),
            };
            let (call, fragment) = plan.into_parts();
            let rooted = input.source.fragment(fragment, request.output_bytes)?;
            Ok(Ok(RootedDirectFunctionComptimeFragment { rooted, call }))
        })?;
        Ok(match answer {
            Ok(fragment) => RootedDirectFunctionComptimeProjection::Emitted(fragment),
            Err(reason) => RootedDirectFunctionComptimeProjection::Refused(reason),
        })
    }

    pub(super) fn project_direct_startup_comptime_for_lease<const ARITY: usize>(
        &self, lease: &SourceLease, request: RootedClosedComptimeRequest, derive: StartupComptimeDerivation<ARITY>,
    ) -> Result<RootedDirectStartupComptimeProjection<ARITY>> {
        let answer = self.project_startup_comptime_for_lease(lease, request, |fresh, id, layout| {
            derive(fresh, id, layout).map(|plan| ((), plan))
        })?;
        Ok(match answer {
            Ok(((), plan)) => RootedDirectStartupComptimeProjection::Emitted(plan),
            Err(reason) => RootedDirectStartupComptimeProjection::Refused(reason),
        })
    }

    pub(super) fn project_forwarded_pair_startup_comptime_for_lease(
        &self, lease: &SourceLease, request: RootedClosedComptimeRequest,
    ) -> Result<RootedForwardedPairStartupComptimeProjection> {
        let answer = self.project_startup_comptime_for_lease(lease, request, |fresh, id, layout| {
            derive_forwarded_pair_startup_comptime_plan(fresh, id, layout).map(|plan| plan.into_parts())
        })?;
        Ok(match answer {
            Ok((forwarding, plan)) => RootedForwardedPairStartupComptimeProjection::Emitted(
                RootedForwardedPairStartupComptimePlan { plan, forwarding }),
            Err(reason) => RootedForwardedPairStartupComptimeProjection::Refused(reason),
        })
    }

    fn project_startup_comptime_for_lease<const ARITY: usize, Evidence>(
        &self, lease: &SourceLease, request: RootedClosedComptimeRequest,
        derive: impl FnOnce(&FreshParseResult, &str, ScalarTargetLayout)
            -> std::result::Result<(Evidence, DirectStartupComptimePlan<ARITY>), ClosedComptimeRejection>,
    ) -> Result<SelectedComptime<(Evidence, RootedDirectStartupComptimePlan<ARITY>)>> {
        self.project_comptime_for_lease(lease, request, SiteScope::DirectTargetCall, |input, request| {
            let (evidence, plan) = match derive(&input.fresh, &request.id, request.evaluator_layout) {
                Ok(derived) => derived,
                Err(reason) => return Ok(Err(compiler_refusal(reason))),
            };
            let (calls, fragments) = plan.into_parts();
            let evaluators = bounded_evaluators(fragments, request.output_bytes)?;
            Ok(Ok((evidence, RootedDirectStartupComptimePlan {
                source: input.source, id: request.id.clone(), evaluator_layout: request.evaluator_layout,
                calls, evaluators,
            })))
        })
    }

    fn project_comptime_for_lease<T>(
        &self, lease: &SourceLease, request: RootedClosedComptimeRequest, scope: SiteScope,
        project: impl FnOnce(VerifiedComptimeSource, &RootedClosedComptimeRequest) -> Result<SelectedComptime<T>>,
    ) -> Result<SelectedComptime<T>> {
        self.project_comptime_with_request_for_lease(lease, request.source_limits, scope, |_| Ok(request), project)
    }

    fn project_comptime_with_request_for_lease<T>(
        &self, lease: &SourceLease, limits: BaseCstAdmissionLimits, scope: SiteScope,
        select: impl FnOnce(&wosy_protocol::SourceConfig) -> Result<RootedClosedComptimeRequest>,
        project: impl FnOnce(VerifiedComptimeSource, &RootedClosedComptimeRequest) -> Result<SelectedComptime<T>>,
    ) -> Result<SelectedComptime<T>> {
        let grant = lease.grant();
        let (tx, _read) = self.begin_leased_source(grant, Mode::ReadOnly)?
            .ok_or(BuildRequestRejection::Expired)?;
        let answer = (|| {
            let mut records = bounded_source_records(&tx, limits);
            let (top, config) = checked_source_header_using(grant.root, &mut records)?;
            let request = select(&config)?;
            match self.verified_comptime_source(&tx, grant.root, top, config, records, &request, scope)? {
                Ok(input) => project(input, &request),
                Err(reason) => Ok(Err(reason)),
            }
        })();
        lease.finish_current(|| ()).ok_or(BuildRequestRejection::Expired)?;
        answer
    }

    fn verified_comptime_source(
        &self, tx: &Transaction, root: NodeId, top: wosy_protocol::Node, config: wosy_protocol::SourceConfig,
        records: impl FnMut(NodeId) -> Result<wosy_protocol::Node>,
        request: &RootedClosedComptimeRequest, scope: SiteScope,
    ) -> Result<SelectedComptime<VerifiedComptimeSource>> {
        use RootedClosedComptimeRefusal as Refusal;

        let limits = request.source_limits;
        let parts = source_preparation_parts(&top).expect("checked source preparation");
        if parts.kind_encoding() != CstKindEncoding::Current {
            return Ok(Err(Refusal::UnsupportedSourceEpoch));
        }
        let Some(artifact) = config.profiles.get(&request.profile).cloned() else {
            return Ok(Err(Refusal::ProfileNotSelected));
        };
        let Some(image) = self.derivation_image() else {
            return Ok(Err(Refusal::CompilerImageUnavailable));
        };
        let mut imports = limits.graph_edges;
        let index = read_index_using(top, records, |count| {
            take(&mut imports, count, "closed comptime source index exceeds the import budget")
        })?;
        let Some(file) = index.files.get(&request.file) else { return Ok(Err(Refusal::FileNotRooted)) };
        if scope != SiteScope::AuthoredFile && request.file != config.entry {
            return Ok(Err(Refusal::NotTargetEntry));
        }
        if scope == SiteScope::DirectTargetCall && index.files.len() != 1 {
            return Ok(Err(Refusal::DirectCallRequiresSingleModule));
        }
        let mut work = limits.cst_work();
        let checked = validate_file_using(file, &config.parser.categories, FileTree::Authored,
            CstKindEncoding::Current, Some(&mut work), |id, work| {
                read_verified_node_with(tx, id, |bytes| work.expect("bounded authored expansion").read(bytes))
            })?;
        let Some((fresh, _)) = verified_authored_parse(file, &config.parser.categories, &checked)? else {
            return Ok(Err(Refusal::AuthoredGrammarNotVerified));
        };
        Ok(Ok(VerifiedComptimeSource {
            configuration_inputs: config.inputs, artifact,
            source: RootedComptimeIdentity {
                root, authored_cst: file.authored, compiler_image: image,
                target: config.target, profile: request.profile.clone(),
            },
            fresh,
            #[cfg(target_os = "linux")]
            multi_module: index.files.len() != 1,
        }))
    }
}
