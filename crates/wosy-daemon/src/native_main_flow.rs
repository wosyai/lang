//! Adapter for a real in-process Check evaluator. A fixture or process is
//! not part of this contract, and no default backend is selected here.
use super::{
    EmbeddedMainFlowChecker, MainFlowCheckCoordinator, MainFlowEvaluation, MainFlowSemanticEpoch,
    MainFlowSourceInput, Result, SourceStorageWorker,
};
use std::sync::Arc;
use wosy_compiler::{
    NativeCheckProgress, NativeCheckReport, NativeMainFlowChecker, NativeMainFlowSource, ScalarTargetLayout,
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

impl<C: NativeMainFlowChecker> EmbeddedMainFlowChecker for NativeMainFlowBinding<C> {
    type Report = NativeCheckReport<C::Evidence>;

    fn semantic_epoch(&self) -> MainFlowSemanticEpoch {
        let version = self.checker.version();
        let mut semantic = blake3::Hasher::new_derive_key("Wosy native MainFlow binding policy v1");
        semantic.update(wosy_syntax::MAIN_FLOW_SOURCE_CONTRACT.as_bytes())
            .update(wosy_syntax::base_cst_schema())
            .update(&version.semantics);
        let mut schema = blake3::Hasher::new_derive_key("Wosy rooted native MainFlow ordered report ABI v1");
        schema.update(&version.evidence_schema);
        MainFlowSemanticEpoch {
            checker_image: NodeId(version.image),
            semantic_policy: NodeId(*semantic.finalize().as_bytes()),
            result_schema: NodeId(*schema.finalize().as_bytes()),
        }
    }

    fn accepts_local_graphs(&self)->bool {self.checker.accepts_graph()}
    fn accepts_locked_git_graphs(&self)->bool {self.checker.accepts_locked_git_graph()}

    fn check_scope(&self)->wosy_protocol::CheckRootScope {
        use wosy_protocol::CheckRootScope;
        if self.checker.accepts_dependency_roots() {CheckRootScope::Dependencies}
        else if self.checker.accepts_primary_roots() {CheckRootScope::Package}
        else {CheckRootScope::MainFlow}
    }

    fn evaluate(
        &self, input: &MainFlowSourceInput, previous: Option<&Self::Report>,
    ) -> Result<MainFlowEvaluation<Self::Report>> {
        let layout = ScalarTargetLayout {
            pointer_size: input.layout().pointer_size,
            pointer_alignment: input.layout().pointer_alignment,
        };
        let source=if let Some(modules)=input.modules() {
            let authored=modules.iter().map(|module|wosy_compiler::NativeMainFlowModule {
                source:module.source(),text:module.text(),roles:module.role_stamp().0,namespace_root:module.namespace_root(),
                edges:module.edges().iter().map(|edge|wosy_compiler::NativeMainFlowEdge{
                    target:edge.target(),binding:edge.import().binding.clone(),
                    authored_path:edge.import().path.as_path().to_string_lossy().into_owned(),
                    span:wosy_syntax::ByteSpan::new(edge.import().span.start,edge.import().span.end),
                }).collect(),
            }).collect();
            NativeMainFlowSource::verify_graph_with_dependencies(authored,input.categories(),input.shape().0,input.profile(),layout,input.primary_roots(),input.dependency_roots(),input.dependency_entries())
        } else {
            NativeMainFlowSource::verify(input.source(),input.text(),input.categories(),input.shape().0,input.profile(),layout)
        };
        let Some(source)=source else {return Ok(MainFlowEvaluation::Unavailable);};
        let progress = self.checker.check(&source, previous)?;
        let report = match &progress {
            NativeCheckProgress::Complete(report) | NativeCheckProgress::Partial(report)
                | NativeCheckProgress::Unsupported(report) => report,
        };
        if !source.admits(report) {
            return Err("native Check report contains locations outside its verified authored source".into());
        }
        Ok(match progress {
            NativeCheckProgress::Complete(report) => MainFlowEvaluation::Complete(report),
            NativeCheckProgress::Partial(report) => MainFlowEvaluation::Partial(report),
            NativeCheckProgress::Unsupported(report) => MainFlowEvaluation::Unsupported(report),
        })
    }
}
