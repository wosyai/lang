//! Adapter for a real in-process Check evaluator. A fixture or process is
//! not part of this contract, and no default backend is selected here.
use super::{
    EmbeddedMainFlowChecker, MainFlowCheckCoordinator, MainFlowEvaluation, MainFlowPartialProofContext, MainFlowSemanticEpoch,
    MainFlowSourceInput, Result, SourceStorageWorker,
};
use std::sync::Arc;
use wosy_compiler::{
    NativeCheckProgress, NativeCheckReport, NativeMainFlowChecker, NativeMainFlowEdge, NativeMainFlowSource, ScalarTargetLayout, SelectedNativeGraphModule,
};
use wosy_protocol::NodeId;

impl SourceStorageWorker {
    /// Attach an explicitly linked native checker to this daemon's existing
    /// worker lifetime. No transport discovery or default checker selection
    /// occurs. Keep the returned coordinator for repeat requests.
    pub fn attach_native_main_flow<C: NativeMainFlowChecker>(
        self: &Arc<Self>, checker: C,
    ) -> Arc<MainFlowCheckCoordinator<NativeMainFlowBinding<C>>> {
        Arc::new(MainFlowCheckCoordinator::new(Arc::clone(self), NativeMainFlowBinding { checker }))
    }
}

pub struct NativeMainFlowBinding<C> {
    checker: C,
}

fn verify_source(input: &MainFlowSourceInput, local_graphs: bool) -> Option<NativeMainFlowSource> {
    let layout = ScalarTargetLayout {
        pointer_size: input.layout().pointer_size,
        pointer_alignment: input.layout().pointer_alignment,
    };
    if let Some(modules) = input.modules() {
        if !local_graphs { return None; }
        let entries = modules.iter().map(|module| SelectedNativeGraphModule {
            source: module.source(), text: module.text(), roles: module.role_stamp().0,
        }).collect::<Vec<_>>();
        let edges = modules.iter().map(|module| module.edges().iter().map(|edge| {
            let import = edge.import();
            Some(NativeMainFlowEdge {
                origin: import.origin.clone(), path: import.path.as_path().to_str()?.to_owned(),
                binding: import.binding.clone(),
                span: wosy_syntax::ByteSpan::new(import.span.start, import.span.end), target: edge.target(),
            })
        }).collect::<Option<Vec<_>>>()).collect::<Option<Vec<_>>>()?;
        return NativeMainFlowSource::verify_local_graph(
            input.source(), &entries, edges, input.categories(), input.shape().0, input.profile(), layout,
        );
    }
    NativeMainFlowSource::verify(
        input.source(), input.text(), input.categories(), input.shape().0, input.profile(), layout,
    )
}

impl<C: NativeMainFlowChecker> NativeMainFlowBinding<C> {
    fn verified_source(&self, input: &MainFlowSourceInput) -> Option<NativeMainFlowSource> {
        let verified = verify_source(input, self.checker.accepts_verified_local_graphs())?;
        let Some(codec) = self.checker.exact_checkpoint_codec() else { return Some(verified); };
        let epoch = self.semantic_epoch();
        let mut key = blake3::Hasher::new_derive_key("Wosy exact native Check continuation v1");
        key.update(&input.identity().0)
            .update(&epoch.checker_image.0)
            .update(&epoch.semantic_policy.0)
            .update(&epoch.result_schema.0)
            .update(&codec);
        Some(verified.with_exact_checkpoint_key(*key.finalize().as_bytes()))
    }
}

impl<C: NativeMainFlowChecker> EmbeddedMainFlowChecker for NativeMainFlowBinding<C> {
    type Report = NativeCheckReport<C::Evidence>;

    fn accepts_local_graphs(&self) -> bool { self.checker.accepts_verified_local_graphs() }

    fn semantic_epoch(&self) -> MainFlowSemanticEpoch {
        let version = self.checker.version();
        let mut semantic = blake3::Hasher::new_derive_key("Wosy native MainFlow binding policy v1");
        semantic.update(wosy_syntax::MAIN_FLOW_SOURCE_CONTRACT.as_bytes())
            .update(wosy_syntax::base_cst_schema())
            .update(&version.semantics);
        if self.checker.accepts_verified_local_graphs() {
            semantic.update(b"\0verified native graph contract\0")
                .update(wosy_syntax::LOCAL_MAIN_FLOW_ROLES.as_bytes());
        }
        let mut schema = blake3::Hasher::new_derive_key("Wosy rooted native MainFlow ordered report ABI v1");
        schema.update(&version.evidence_schema);
        // The native extent of an owned partial includes its codec. Treat
        // replacing or disabling it as retirement of an already attached
        // instance, not permission to resume a process-local old report.
        if let Some(codec) = self.checker.exact_checkpoint_codec() {
            schema.update(b"\0native exact continuation codec v1\0").update(&codec);
        }
        MainFlowSemanticEpoch {
            checker_image: NodeId(version.image),
            semantic_policy: NodeId(*semantic.finalize().as_bytes()),
            result_schema: NodeId(*schema.finalize().as_bytes()),
        }
    }

    fn partial_proof_context(&self, _: &MainFlowSourceInput) -> Option<MainFlowPartialProofContext> {
        self.checker.exact_checkpoint_codec().map(|codec| MainFlowPartialProofContext::ExactRevision(NodeId(codec)))
    }

    fn encode_partial(&self, partial: &Self::Report) -> Result<Option<Vec<u8>>> {
        if self.checker.exact_checkpoint_codec().is_none() { return Ok(None); }
        self.checker.encode_exact_checkpoint(partial)
    }

    fn decode_partial(&self, input: &MainFlowSourceInput, bytes: &[u8]) -> Result<Option<Self::Report>> {
        if self.checker.exact_checkpoint_codec().is_none() { return Ok(None); }
        let Some(source) = self.verified_source(input) else { return Ok(None); };
        let Some(previous) = self.checker.decode_exact_checkpoint(&source, bytes)? else { return Ok(None); };
        if !source.admits(&previous) {
            return Err("native Check checkpoint contains locations outside its exact authored source".into());
        }
        Ok(Some(previous))
    }

    fn evaluate(
        &self, input: &MainFlowSourceInput, previous: Option<&Self::Report>,
    ) -> Result<MainFlowEvaluation<Self::Report>> {
        self.evaluate_with_receipt(input, previous, &[]).map(|(result, _, _)| result)
    }

    fn evaluate_with_receipt(
        &self, input: &MainFlowSourceInput, previous: Option<&Self::Report>,
        _modules: &[Option<Vec<u8>>],
    ) -> Result<(MainFlowEvaluation<Self::Report>, bool, Vec<usize>)> {
        let Some(source) = self.verified_source(input) else { return Ok((MainFlowEvaluation::Unavailable, false, Vec::new())); };
        let (progress, consumed) = self.checker.check_with_receipt(&source, previous)?;
        let report = match &progress {
            NativeCheckProgress::Complete(report) | NativeCheckProgress::Partial(report)
                | NativeCheckProgress::Unsupported(report) => report,
        };
        if !source.admits(report) {
            return Err("native Check report contains locations outside its verified authored source".into());
        }
        Ok((match progress {
            NativeCheckProgress::Complete(report) => MainFlowEvaluation::Complete(report),
            NativeCheckProgress::Partial(report) => MainFlowEvaluation::Partial(report),
            NativeCheckProgress::Unsupported(report) => MainFlowEvaluation::Unsupported(report),
        }, consumed, Vec::new()))
    }
}
