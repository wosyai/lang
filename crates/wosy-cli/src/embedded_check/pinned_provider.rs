//! Local, one-shot official Check provider. Only an explicitly selected
//! immutable build identity may be attached by the command owner.
use super::*;
use std::{fs::File, os::fd::{AsRawFd, OwnedFd}, os::unix::net::UnixStream as StdStream,
    process::{Child, Command, Stdio}, time::Duration};
use tokio::{net::UnixStream, runtime::Handle};
use wosy_compiler::{NativeMainFlowEdge, NativeMainFlowSource, ScalarTargetLayout, SelectedNativeGraphModule};
use wosy_daemon::{MainFlowEvaluation, MainFlowPartialProofContext, MainFlowSemanticEpoch, MainFlowSourceInput};
use wosy_protocol::{NodeId, main_flow_check::{
    MainFlowCheckBinding, MainFlowProviderResult, read_main_flow_report, write_main_flow_payload,
}};

type Report = NativeCheckReport<serde_json::Value>;

struct OwnedChild(Child);
impl Drop for OwnedChild {
    fn drop(&mut self) {
        if self.0.try_wait().ok().flatten().is_none() {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

/// Run an exact main-flow/all-errors check with an evaluator selected by a
/// trusted caller, not by searched PATH, source files, or a check request.
pub async fn run_pinned_main_flow_provider(
    executable: &Path, epoch: MainFlowSemanticEpoch, codec: NodeId,
    target: Option<String>, profile: String, start: &Path, limits: ClientSourceLimits,
    deadline: Instant, stdout: &mut impl Write, stderr: &mut impl Write,
) -> Result<NativeCheckCommandOutcome> {
    run_pinned_main_flow_provider_file(File::open(executable)?, epoch, codec, target, profile,
        start, limits, deadline, stdout, stderr).await
}

/// Same pinned loader, with the executable already opened by the installed owner.
pub async fn run_pinned_main_flow_provider_file(
    binary: File, epoch: MainFlowSemanticEpoch, codec: NodeId,
    target: Option<String>, profile: String, start: &Path, limits: ClientSourceLimits,
    deadline: Instant, stdout: &mut impl Write, stderr: &mut impl Write,
) -> Result<NativeCheckCommandOutcome> {
    let provider = Provider { binary, epoch, codec, deadline, runtime: Handle::current() };
    run_owned_main_flow_all_errors(target, profile, start, limits, deadline, stdout, stderr,
        |worker| Arc::new(MainFlowCheckCoordinator::new(worker.clone(), provider))).await
}

struct Provider {
    binary: File,
    epoch: MainFlowSemanticEpoch,
    codec: NodeId,
    deadline: Instant,
    runtime: Handle,
}

impl EmbeddedMainFlowChecker for Provider {
    type Report = Report;
    fn semantic_epoch(&self) -> MainFlowSemanticEpoch { self.epoch }
    fn accepts_local_graphs(&self) -> bool { true }
    fn accepts_opaque_exact_checkpoint(&self) -> bool { true }
    fn partial_proof_context(&self, _: &MainFlowSourceInput) -> Option<MainFlowPartialProofContext> {
        Some(MainFlowPartialProofContext::ExactRevision(self.codec))
    }
    fn evaluate(&self, input: &MainFlowSourceInput, _: Option<&Self::Report>)
        -> Result<MainFlowEvaluation<Self::Report>> {
        self.evaluate_with_opaque_checkpoint(input, None).map(|(result, _, _)| result)
    }
    fn evaluate_with_opaque_checkpoint(&self, source: &MainFlowSourceInput, previous: Option<&[u8]>)
        -> Result<(MainFlowEvaluation<Self::Report>, bool, Option<Vec<u8>>)> {
        let binding = MainFlowCheckBinding {
            root: source.selection().root, input: source.identity(), checker_image: self.epoch.checker_image,
            semantic_policy: self.epoch.semantic_policy, result_schema: self.epoch.result_schema,
        };
        let mut key = blake3::Hasher::new_derive_key("Wosy exact native Check continuation v1");
        key.update(&binding.input.0).update(&binding.checker_image.0)
            .update(&binding.semantic_policy.0).update(&binding.result_schema.0).update(&self.codec.0);
        let offered = previous.is_some();
        let input = source.provider_input(binding, *key.finalize().as_bytes(), previous.map(<[u8]>::to_vec))
            .ok_or("no canonical authored graph for Check provider")?;

        let mut file = &self.binary;
        use std::io::{Seek, SeekFrom};
        file.seek(SeekFrom::Start(0))?;
        let actual = blake3::Hasher::new().update_reader(file)?.finalize();
        if actual.as_bytes() != &binding.checker_image.0 { return Err("Check provider image differs from the pin".into()); }

        let (local, peer) = StdStream::pair()?;
        local.set_nonblocking(true)?;
        let mut child = OwnedChild(Command::new(format!("/proc/self/fd/{}", self.binary.as_raw_fd()))
            .arg("main-flow-provider").env_clear().stderr(Stdio::null())
            .stdin(Stdio::from(OwnedFd::from(peer.try_clone()?))).stdout(Stdio::from(OwnedFd::from(peer))).spawn()?);
        let outcome = self.runtime.block_on(async {
            let mut stream = UnixStream::from_std(local)?;
            write_main_flow_payload(&mut stream, binding, &input, self.deadline).await?;
            let result = read_main_flow_report::<MainFlowProviderResult<Report>>(
                &mut stream, binding, self.deadline,
            ).await?.ok_or("Check provider supplied no bound result")?;
            let status = tokio::time::timeout_at(self.deadline, async {
                loop {
                    if let Some(status) = child.0.try_wait()? { break Ok::<_, std::io::Error>(status); }
                    tokio::time::sleep(Duration::from_millis(2)).await;
                }
            }).await??;
            if !status.success() { return Err("Check provider exited unsuccessfully".into()); }
            Ok::<_, Box<dyn std::error::Error + Send + Sync>>(result)
        })?;
        outcome.validate_checkpoint_receipt(offered)?;
        match outcome {
            MainFlowProviderResult::Complete { report, consumed_previous, checkpoint } => {
                let entries = input.modules.iter().map(|module| SelectedNativeGraphModule {
                    source: &module.source, text: &module.text, roles: module.roles.0,
                }).collect::<Vec<_>>();
                let edges = input.modules.iter().map(|module| module.edges.iter().map(|edge| NativeMainFlowEdge {
                    origin: edge.origin.clone(), path: edge.path.clone(), binding: edge.binding.clone(),
                    span: edge.span, target: edge.target,
                }).collect()).collect();
                let root = entries.first().ok_or("missing Check entry module")?.source;
                let canonical = NativeMainFlowSource::verify_local_graph(root, &entries, edges,
                    &input.categories, input.binding.root.0, &input.profile, ScalarTargetLayout {
                        pointer_size: input.layout.pointer_size, pointer_alignment: input.layout.pointer_alignment,
                    }).ok_or("invalid authored source from the Check owner")?;
                if !canonical.admits(&report) { return Err("provider report is outside the authored graph".into()); }
                Ok((MainFlowEvaluation::Complete(report), consumed_previous, checkpoint))
            }
            MainFlowProviderResult::Unavailable => Ok((MainFlowEvaluation::Unavailable, false, None)),
            MainFlowProviderResult::Suspended { .. } => Err("all-errors Check provider did not finish".into()),
        }
    }
}
