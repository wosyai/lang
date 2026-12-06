//! The explicitly paired in-process CLI entry. The standalone binary does not
//! discover, register, or select a checker.
use std::{collections::BTreeSet, io::{self,Write}, path::{Component,Path}, sync::Arc};
use clap::{Parser,Subcommand};
use codespan_reporting::term::termcolor::NoColor;
use tokio::time::Instant;
use wosy_compiler::{NativeCheckEntry,NativeCheckReport,DeferredCheckFile};
use wosy_daemon::{EmbeddedMainFlowChecker,MainFlowCheckCompletion,MainFlowCheckCoordinator};

use crate::{
    diagnostic_output::emit_project_diagnostic,
    source_recovery::ClientSourceLimits,
    source_state::{CurrentMainFlowCheck,ReplaySource,SelectedMainFlowCheck,SelectedMainFlowInput,SelectedMainFlowPreparation,SqliteSourceState},
};

#[cfg(target_os="linux")]
mod files;
#[cfg(target_os="linux")]
pub mod owned_process;
#[cfg(target_os="linux")]
pub mod pinned_provider;
#[cfg(target_os="linux")]
pub mod retained_host;

type Result<T>=std::result::Result<T,Box<dyn std::error::Error+Send+Sync>>;

#[derive(Parser)]
#[command(name="wosy")]
struct PairedArgs {
    #[command(subcommand)]
    command: PairedCommand,
}

#[derive(Subcommand)]
enum PairedCommand {
    Check {
        target: Option<String>,
        #[arg(long,default_value="dev")]
        profile:String,
        /// Required: this embedding does not advertise CurrentPackage.
        #[arg(long,required=true)]
        main_flow_only:bool,
        /// Required: the paired provider enumerates the full selected flow.
        #[arg(long,required=true)]
        all_errors:bool,
    },
}

/// Runs a complete, explicitly injected MainFlowOnly invocation. It stages
/// authored inputs through the ordinary client codec and acknowledges only
/// an accepted store root. Check computation itself never publishes effects.
pub async fn run_explicit_check<E,C>(
    args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
    start:&Path, coordinator:&Arc<MainFlowCheckCoordinator<C>>,
    limits:ClientSourceLimits, deadline:Instant,
    stdout:&mut impl Write, stderr:&mut impl Write,
)->Result<u8>
where C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>, E:Send+Sync+'static {
    prepare_explicit_check(args,start,coordinator,limits,deadline,None).await?.publish(stdout,stderr)
}

/// Outcome of one normal command invocation. A saved continuation is not
/// an exit-success verdict and never publishes the checker’s deferred effects.
#[cfg(target_os = "linux")]
#[derive(Debug, Eq, PartialEq)]
pub enum NativeCheckCommandOutcome {
    Complete { status: u8, origin: wosy_daemon::MainFlowCheckOrigin },
    Suspended { origin: wosy_daemon::MainFlowCheckOrigin },
}

/// Run one independently opened project command with the compiler's own
/// native evaluator. Capture and publication use the existing canonical
/// selected-input protocol; only the evaluator can claim it resumed.
#[cfg(target_os = "linux")]
pub async fn run_native_check_command<C>(
    args: impl IntoIterator<Item = impl Into<std::ffi::OsString> + Clone>,
    start: &Path,
    checker: C,
    limits: ClientSourceLimits,
    deadline: Instant,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> Result<NativeCheckCommandOutcome>
where
    C: wosy_compiler::NativeMainFlowChecker,
{
    let PairedCommand::Check { target, profile, .. } = PairedArgs::try_parse_from(args)?.command;
    run_native_main_flow_all_errors(target, profile, start, checker, limits, deadline, stdout, stderr).await
}

/// Typed entry for the standard CLI's exact MainFlowOnly/all-errors mode.
/// The caller must already have checked the command scope and error policy.
/// This entry does not accept package scope, dependency scope or capped reports.
#[cfg(target_os = "linux")]
pub async fn run_native_main_flow_all_errors<C>(
    target: Option<String>,
    profile: String,
    start: &Path,
    checker: C,
    limits: ClientSourceLimits,
    deadline: Instant,
    stdout: &mut impl Write,
    stderr: &mut impl Write,
) -> Result<NativeCheckCommandOutcome>
where
    C: wosy_compiler::NativeMainFlowChecker,
{
    run_owned_main_flow_all_errors(target, profile, start, limits, deadline, stdout, stderr,
        |worker| worker.attach_native_main_flow(checker)).await
}

#[cfg(target_os = "linux")]
async fn run_owned_main_flow_all_errors<E, C>(
    target: Option<String>, profile: String, start: &Path, limits: ClientSourceLimits,
    deadline: Instant, stdout: &mut impl Write, stderr: &mut impl Write,
    attach: impl FnOnce(&Arc<wosy_daemon::SourceStorageWorker>) -> Arc<MainFlowCheckCoordinator<C>>,
) -> Result<NativeCheckCommandOutcome>
where E: Send + Sync + 'static, C: EmbeddedMainFlowChecker<Report = NativeCheckReport<E>>,
{
    use crate::local_build_daemon::SourceStoreCustody;
    use std::num::NonZeroUsize;
    use wosy_daemon::SourceStorageWorker;

    let root = wosy_project::discover_root(start)?.canonicalize()?;
    let custody = SourceStoreCustody::try_acquire(&root)?.ok_or("Check store is already reserved")?;
    let store = Arc::new(custody.open_store()?);
    let result = async {
        let worker = Arc::new(SourceStorageWorker::new(
            store.clone(), tokio::runtime::Handle::current(),
            NonZeroUsize::MIN, NonZeroUsize::MAX, NonZeroUsize::MAX,
        )?);
        let coordinator = attach(&worker);
        let mut captured = capture_selected_check(target, profile, &root, &coordinator, limits, deadline, None).await?;
        let SelectedMainFlowCheck::Evaluated(result) = captured.owner.check(
            &mut captured.client, Some(&coordinator), deadline, captured.max_authored_source_bytes,
        ).await? else {
            return Err("no current Check result for the selected input".into());
        };
        let origin = result.checked().origin();
        match result.checked().completion() {
            MainFlowCheckCompletion::Complete => {
                let status = captured.preflight(&coordinator, ObservedReport::Local(result))?
                    .publish(stdout, stderr)?;
                Ok(NativeCheckCommandOutcome::Complete { status, origin })
            }
            MainFlowCheckCompletion::Partial => Ok(NativeCheckCommandOutcome::Suspended { origin }),
            MainFlowCheckCompletion::Unsupported => Err("the selected Check has no verdict or continuation".into()),
        }
    }.await;
    Arc::into_inner(store).ok_or("Check worker retained project store")?.close().await?;
    drop(custody);
    result
}

/// Sequential opt-in command session for an explicitly injected checker.
/// The previous selected input is an accelerator only; it carries no delivery authority.
pub struct ExplicitCheckSession<E:Send+Sync+'static,C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>> {
    coordinator:Arc<MainFlowCheckCoordinator<C>>,
    previous:Option<SelectedMainFlowInput>,
}

impl<E:Send+Sync+'static,C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>> ExplicitCheckSession<E,C>{
    pub fn new(coordinator:Arc<MainFlowCheckCoordinator<C>>)->Self {
        Self{coordinator,previous:None}
    }

    pub async fn run(&mut self,
        args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
        project:&Path, limits:ClientSourceLimits, deadline:Instant,
        stdout:&mut impl Write,stderr:&mut impl Write,
    )->Result<u8>{
        self.prepare(args,project,limits,deadline).await?.publish(stdout,stderr)
    }

    /// Hold a command through the client delivery boundary. The existing
    /// framed Build operations return diagnostics or LLVM, not the complete
    /// ordered Check report; this is a local typed handoff, not a wire format.
    pub async fn prepare(&mut self,
        args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
        project:&Path, limits:ClientSourceLimits, deadline:Instant,
    )->Result<SessionCheckDelivery<'_,E,C>>{
        let command=prepare_explicit_check(args,project,&self.coordinator,limits,deadline,
            self.previous.as_ref()).await?;
        Ok(SessionCheckDelivery{command,previous:&mut self.previous,retention:None})
    }
}

#[cfg(target_os="linux")]
impl<E,C> ExplicitCheckSession<E,C>
where E:Send+Sync+serde::Serialize+serde::de::DeserializeOwned+'static,
      C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>> {
    /// Explicit same-host socket pair. Neither endpoint is published; the
    /// client creates both and binds the server to its exact selected input.
    pub async fn prepare_via_socket(&mut self,
        args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
        project:&Path, limits:ClientSourceLimits, deadline:Instant,
    )->Result<SessionCheckDelivery<'_,E,C>>{
        self.prepare_socket(args,project,limits,deadline,false).await
    }

    async fn prepare_socket(&mut self,
        args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
        project:&Path, limits:ClientSourceLimits, deadline:Instant, scoped_retention:bool,
    )->Result<SessionCheckDelivery<'_,E,C>>{
        let captured=capture_check_input(args,project,&self.coordinator,limits,deadline,
            self.previous.as_ref()).await?;
        let epoch=self.coordinator.epoch();
        let input=captured.owner.shared_input();
        let retention=scoped_retention.then(||{
            let previous=self.previous.as_ref().map(|old|old.input().identity());
            self.coordinator.retain_check_reports_for(previous.into_iter().chain([input.identity()]).collect());
            ReportRetention{coordinator:self.coordinator.clone(),previous}
        });
        let expected=wosy_protocol::main_flow_check::MainFlowCheckBinding{
            root:input.selection().root,input:input.identity(),checker_image:epoch.checker_image,
            semantic_policy:epoch.semantic_policy,result_schema:epoch.result_schema,
        };
        use wosy_protocol::{encode_session_frame,write_encoded_session_frame,
            main_flow_check::{MainFlowCheckRequest,read_main_flow_report,MAIN_FLOW_CHECK_WIRE_VERSION}};
        let (mut client,peer)=tokio::net::UnixStream::pair()?;
        let serve=self.coordinator.serve_selected_main_flow(peer,input,deadline.into_std());
        let receive=async move {
            let frame=encode_session_frame(&MainFlowCheckRequest{version:MAIN_FLOW_CHECK_WIRE_VERSION})?;
            if !tokio::time::timeout_at(deadline,write_encoded_session_frame(&mut client,&frame,
                || Instant::now()<deadline)).await?? {
                return Err::<NativeCheckReport<E>,_>("Check socket request deadline elapsed".into());
            }
            read_main_flow_report(client,expected,deadline).await?
                .ok_or_else(||"no current complete Check verdict".into())
        };
        let (_,report)=tokio::try_join!(serve,receive)?;
        let command=captured.preflight(&self.coordinator,ObservedReport::Socket{epoch,report})?;
        Ok(SessionCheckDelivery{command,previous:&mut self.previous,retention})
    }
}

struct ReportRetention<C:EmbeddedMainFlowChecker>{
    coordinator:Arc<MainFlowCheckCoordinator<C>>,
    previous:Option<wosy_protocol::NodeId>,
}
impl<C:EmbeddedMainFlowChecker> Drop for ReportRetention<C>{
    fn drop(&mut self){
        self.coordinator.retain_check_reports_for(self.previous.into_iter().collect());
    }
}

/// One exclusive command awaiting client publication. Dropping it leaves the
/// previous session selection unchanged. The selected source can still change
/// outside the session, so publication always reobserves it.
pub struct SessionCheckDelivery<'a,E:Send+Sync+'static,C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>>{
    command:PendingCheckDelivery<'a,E,C>,
    previous:&'a mut Option<SelectedMainFlowInput>,
    retention:Option<ReportRetention<C>>,
}

impl<E:Send+Sync+'static,C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>> SessionCheckDelivery<'_,E,C>{
    pub fn selected_input(&self)->&SelectedMainFlowInput { self.command.selected_input() }

    pub fn publish(self,stdout:&mut impl Write,stderr:&mut impl Write)->Result<u8>{
        let Self{command,previous,mut retention}=self;
        let (status,selected)=command.publish_and_retain(stdout,stderr)?;
        if let Some(guard)=retention.as_mut(){guard.previous=Some(selected.input().identity())}
        *previous=Some(selected);
        Ok(status)
    }
}

/// A checked and preflighted request, not authority to bypass the final
/// observation. Embeddings can cancel by dropping it without publishing.
pub struct PendingCheckDelivery<'a,E:Send+Sync+'static,C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>>{
    coordinator:&'a Arc<MainFlowCheckCoordinator<C>>,
    client:SqliteSourceState,
    owner:SelectedMainFlowInput,
    result:ObservedReport<E>,
    plan:Plan,
    deadline:Instant,
    max_authored_source_bytes:usize,
}

pub async fn prepare_explicit_check<'a,E,C>(
    args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
    start:&Path, coordinator:&'a Arc<MainFlowCheckCoordinator<C>>,
    limits:ClientSourceLimits, deadline:Instant, prior:Option<&SelectedMainFlowInput>,
)->Result<PendingCheckDelivery<'a,E,C>>
where C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>, E:Send+Sync+'static {
    let mut captured=capture_check_input(args,start,coordinator,limits,deadline,prior).await?;
    let SelectedMainFlowCheck::Evaluated(result)=captured.owner.check(
        &mut captured.client,Some(coordinator),deadline,captured.max_authored_source_bytes,
    ).await? else {return Err("no current complete Check verdict".into())};
    if result.checked().completion()!=MainFlowCheckCompletion::Complete{
        return Err("partial Check cannot publish effects".into())
    }
    captured.preflight(coordinator,ObservedReport::Local(result))
}

async fn publish_pending_check<C:EmbeddedMainFlowChecker>(
    client: &SqliteSourceState, coordinator: &MainFlowCheckCoordinator<C>, target: &str,
    attempt: crate::source_state::SourceAttempt,
    proposal: Option<(wosy_protocol::BaseCstProposalBinding, wosy_protocol::BaseCstProposal)>,
    limits: ClientSourceLimits, deadline: Instant,
) -> Result<()> {
    use crate::source_state::PendingBasePublication;
    if let Some((binding, proposal)) = proposal {
        let admission = wosy_daemon::BaseCstAdmissionLimits {
            records: limits.nodes, record_bytes: limits.encoded_bytes, graph_edges: usize::MAX,
            expanded_record_bytes: usize::MAX, cst_occurrences: usize::MAX, cst_depth: usize::MAX,
            authored_bytes: limits.encoded_bytes,
        };
        let pending = client.publish_local_proposal(binding, proposal, |binding, proposal| async move {
            if Instant::now() >= deadline { return Err("Check invocation deadline elapsed".into()); }
            let reply = coordinator.publish_check_source_delta(binding, proposal, admission, deadline.into_std()).await?;
            if Instant::now() >= deadline { return Err("Check invocation deadline elapsed".into()); }
            Ok(reply)
        }).await;
        match pending {
            Ok(PendingBasePublication::Applied(_)) => return Ok(()),
            Ok(PendingBasePublication::PredecessorMissing) => {},
            Ok(PendingBasePublication::StaleAttempt) => return Err("pending source lost delivery authority".into()),
            Err(error) => { client.abandon(target, attempt)?; return Err(error); }
        }
    }
    let pending=client.replay(target,ReplaySource::Pending)?.ok_or("missing pending source")?;
    if pending.source.root!=attempt.root() || pending.attempt!=Some(attempt) {
        return Err("pending source changed".into());
    }
    if let Err(error)=coordinator.publish_check_source(attempt.root(),&pending.source.delta).await {
        client.abandon(target,attempt)?;
        return Err(error);
    }
    if Instant::now()>=deadline {
        client.abandon(target,attempt)?;
        return Err("Check invocation deadline elapsed".into());
    }
    if !client.acknowledge(target,attempt)? { return Err("pending source lost delivery authority".into()); }
    Ok(())
}

enum ObservedReport<E>{
    Local(CurrentMainFlowCheck<NativeCheckReport<E>>),
    #[cfg(target_os="linux")]
    Socket{epoch:wosy_daemon::MainFlowSemanticEpoch,report:NativeCheckReport<E>},
}
impl<E> ObservedReport<E>{
    fn epoch(&self)->wosy_daemon::MainFlowSemanticEpoch{
        match self{
            Self::Local(result)=>result.checked().epoch(),
            #[cfg(target_os="linux")]
            Self::Socket{epoch,..}=>*epoch,
        }
    }
    fn report(&self)->&NativeCheckReport<E>{
        match self{
            Self::Local(result)=>result.checked().report(),
            #[cfg(target_os="linux")]
            Self::Socket{report,..}=>report,
        }
    }
}

struct CapturedCheck{
    root:std::path::PathBuf,
    client:SqliteSourceState,
    owner:SelectedMainFlowInput,
    deadline:Instant,
    max_authored_source_bytes:usize,
}
impl CapturedCheck{
    fn preflight<'a,E,C>(self,coordinator:&'a Arc<MainFlowCheckCoordinator<C>>,
        result:ObservedReport<E>)->Result<PendingCheckDelivery<'a,E,C>>
    where C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>, E:Send+Sync+'static {
        // The local route already reobserved this exact generation inside
        // owner.check. A remote result has not yet received that check.
        #[cfg(target_os="linux")]
        let mut this=self;
        #[cfg(not(target_os="linux"))]
        let this=self;
        #[cfg(target_os="linux")]
        if matches!(&result,ObservedReport::Socket{..})
            && (!this.owner.is_current_live(&mut this.client,this.deadline,this.max_authored_source_bytes)?
                || !coordinator.accepts_epoch(result.epoch())){
            return Err("Check response is no longer current".into());
        }
        let plan=Plan::prepare(&this.root,this.owner.input(),result.report())?;
        let Self{client,owner,deadline,max_authored_source_bytes,..}=this;
        Ok(PendingCheckDelivery{coordinator,client,owner,result,plan,deadline,max_authored_source_bytes})
    }
}

async fn capture_check_input<C:EmbeddedMainFlowChecker>(
    args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
    start:&Path, coordinator:&Arc<MainFlowCheckCoordinator<C>>, limits:ClientSourceLimits,
    deadline:Instant, prior:Option<&SelectedMainFlowInput>,
)->Result<CapturedCheck>{
    let PairedCommand::Check{target,profile,..}=PairedArgs::try_parse_from(args)?.command;
    capture_selected_check(target,profile,start,coordinator,limits,deadline,prior).await
}

async fn capture_selected_check<C:EmbeddedMainFlowChecker>(
    target: Option<String>, profile: String,
    start:&Path, coordinator:&Arc<MainFlowCheckCoordinator<C>>, limits:ClientSourceLimits,
    deadline:Instant, prior:Option<&SelectedMainFlowInput>,
)->Result<CapturedCheck>{
    if Instant::now()>=deadline{return Err("Check invocation deadline elapsed".into())}
    let root=wosy_project::discover_root(start)?.canonicalize()?;
    let config=wosy_project::ProjectConfiguration::load(&root)?;
    let target=config.resolve_target(target.as_deref())?;
    // Reject a nonselected profile without accepting an unrelated source.
    config.artifact_profile(&target,&profile)?;
    let max_authored_source_bytes=limits.encoded_bytes;
    let mut client=SqliteSourceState::open(&root,limits)?;
    if let Some(attempt)=client.selection(&target)?.pending {
        let proposal = if client.pending_has_current_predecessor(&target, attempt)? {
            let Some(bound) = client.proposal_if_current(&target, attempt)? else {
                return Err("pending source changed".into());
            };
            Some(bound)
        } else { None };
        publish_pending_check(&client, coordinator, &target, attempt, proposal, limits, deadline).await?;
    }
    let stage=client.stage_local_proposal(&target)?;
    if let Some(attempt)=stage.pending{
        publish_pending_check(&client, coordinator, &target, attempt, stage.proposal, limits, deadline).await?;
    }
    let mut prepared=client.prepare_selected_embedded_main_flow(
        coordinator,&target,&profile,deadline,max_authored_source_bytes,prior,
    ).await?;
    if matches!(prepared,SelectedMainFlowPreparation::Refused(wosy_daemon::MainFlowInputRefusal::SourceUnavailable)){
        let selected=client.capture_acknowledged_source(&target)?.ok_or("missing retained Check selection")?;
        let replay=client.replay_acknowledged_source(selected.selection())?.ok_or("stale retained Check selection")?;
        coordinator.publish_check_source(replay.source.root,&replay.source.delta).await?;
        prepared=client.prepare_selected_embedded_main_flow(
            coordinator,&target,&profile,deadline,max_authored_source_bytes,prior,
        ).await?;
    }
    let SelectedMainFlowPreparation::Ready(owner)=prepared
        else {return Err("no current supported Check input".into())};
    Ok(CapturedCheck{root,client,owner,deadline,max_authored_source_bytes})
}

impl<E:Send+Sync+'static,C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>> PendingCheckDelivery<'_,E,C>{
    /// Reusable authored preparation; no effect permission travels with it.
    pub fn selected_input(&self)->&SelectedMainFlowInput { &self.owner }

    /// Publish and return the selected input for a subsequent command. Failed
    /// authority checks or output delivery never promote the selection.
    pub fn publish_and_retain(self, stdout:&mut impl Write,stderr:&mut impl Write)
        ->Result<(u8,SelectedMainFlowInput)> {
        self.publish_current(stdout,stderr)
    }

    /// No named output precedes this final check. After publication starts a
    /// late filesystem or stream error can leave earlier effects visible.
    pub fn publish(self, stdout:&mut impl Write,stderr:&mut impl Write)->Result<u8>{
        self.publish_current(stdout,stderr).map(|(status,_)|status)
    }

    fn publish_current(mut self, stdout:&mut impl Write,stderr:&mut impl Write)->Result<(u8,SelectedMainFlowInput)>{
        if !self.owner.is_current_live(&mut self.client,self.deadline,self.max_authored_source_bytes)?
            || !self.coordinator.accepts_epoch(self.result.epoch()){
            return Err("Check delivery authority expired before publication".into())
        }
        let status=self.plan.publish(self.result.report(),self.owner.input(),stdout,stderr)?;
        Ok((status,self.owner))
    }
}

struct Plan{
    status:u8,
    #[cfg(target_os="linux")]
    files:Option<files::FilePreflight>,
}

fn filename(request:&DeferredCheckFile)->Result<&Path>{
    let path=Path::new(&request.path);
    let mut parts=path.components();
    match (parts.next(),parts.next()){
        (Some(Component::Normal(name)),None)
            if name==path.as_os_str() && !request.path.as_bytes().contains(&0)=>Ok(path),
        _=>Err("Check output needs a single relative filename".into()),
    }
}

fn captured<'a>(input:&'a wosy_daemon::MainFlowSourceInput,owner:&wosy_syntax::SourceIdentity)->Option<&'a str>{
    if owner==input.source(){return Some(input.text())}
    input.modules()?.iter().find(|m|m.source()==owner).map(|m|m.text())
}

impl Plan{
    fn prepare<E>(root:&Path,input:&wosy_daemon::MainFlowSourceInput,report:&NativeCheckReport<E>)->Result<Self>{
        let owns=|span:&wosy_syntax::SourceSpan| captured(input,&span.source).is_some_and(|text|{
            text.get(span.range.start as usize..span.range.end as usize).is_some()
        });
        let mut first_nonzero=None;
        let mut files=Vec::new();
        let mut names=BTreeSet::new();
        let mut diagnostics_failed=false;
        let mut has_effects=false;
        for entry in report.ordered(){
            if let NativeCheckEntry::Diagnostic(d)=entry{
                if d.labels.iter().any(|label|!owns(&label.span)){return Err("foreign Check diagnostic".into())}
                diagnostics_failed|=matches!(d.severity,wosy_compiler::DiagnosticSeverity::Error);
            }
            if let NativeCheckEntry::Evidence{origin,..}=entry{
                if !owns(origin){return Err("foreign Check evidence".into())}
            }
            if let NativeCheckEntry::Effects{origin,deferred}=entry{
                has_effects=true;
                if !owns(origin) || [&deferred.stdout_span,&deferred.stderr_span,&deferred.code_span,&deferred.files_span]
                    .into_iter().flatten().any(|span|!owns(span)){
                    return Err("foreign Check effect".into())
                }
                // Transport can represent only the selected process code,
                // not necessarily every authored integer in the report.
                if first_nonzero.is_none() && deferred.code.bits() != 0 {
                    first_nonzero = Some(&deferred.code);
                }
                for file in &deferred.files{
                    if [&file.path_span,&file.bytes_span].into_iter().flatten().any(|span|!owns(span)){
                        return Err("foreign Check file".into())
                    }
                    let path=filename(file)?;
                    if !names.insert(path){return Err("duplicate Check output".into())}
                    files.push((path,file.bytes.as_slice()));
                }
            }
        }
        if diagnostics_failed && has_effects {return Err("invalid Check cannot publish effects".into())}
        let status = first_nonzero.map(u8::try_from).transpose()
            .map_err(|_| "Check status outside byte range")?.unwrap_or(0);
        #[cfg(not(target_os="linux"))]
        {
            let _=root;
            if !files.is_empty(){return Err("Check file publication unavailable on this platform".into());}
        }
        Ok(Self{status,
            #[cfg(target_os="linux")]
            files:if files.is_empty(){None}else{Some(files::FilePreflight::new(root,&files)?)},
        })
    }

    fn publish<E>(self,report:&NativeCheckReport<E>,input:&wosy_daemon::MainFlowSourceInput,
        stdout:&mut impl Write,stderr:&mut impl Write)->Result<u8>{
        let mut status=self.status;
        #[cfg(target_os="linux")]
        let prepared = self.files.map(|preflight|{
            let mut requests=Vec::new();
            for entry in report.ordered(){
                if let NativeCheckEntry::Effects{deferred,..}=entry{
                    for file in &deferred.files{requests.push((filename(file)?,file.bytes.as_slice()));}
                }
            }
            Ok::<_,Box<dyn std::error::Error+Send+Sync>>(preflight.begin(&requests)?)
        }).transpose()?;
        #[cfg(target_os="linux")]
        let mut staged=prepared.as_ref().map(|f|f.payloads.iter());
        for entry in report.ordered(){
            match entry{
                NativeCheckEntry::Diagnostic(d)=>{
                    emit_project_diagnostic(&mut NoColor::new(&mut *stderr),d,|owner|captured(input,owner))?;
                    if matches!(d.severity,wosy_compiler::DiagnosticSeverity::Error) && status==0 {status=1;}
                }
                NativeCheckEntry::Evidence{..}=>{}
                NativeCheckEntry::Effects{deferred,..}=>{
                    stdout.write_all(&deferred.stdout)?;
                    stdout.flush()?;
                    stderr.write_all(&deferred.stderr)?;
                    stderr.flush()?;
                    for file in &deferred.files{
                        #[cfg(target_os="linux")]
                        {
                            let files=prepared.as_ref().ok_or_else(||io::Error::other("missing staged Check files"))?;
                            let payload=staged.as_mut().and_then(Iterator::next)
                                .ok_or_else(||io::Error::other("missing staged Check payload"))?;
                            files.publish(payload,filename(file)?)?;
                        }
                        #[cfg(not(target_os="linux"))]
                        let _=file;
                    }
                }
            }
        }
        Ok(status)
    }
}

#[cfg(all(test, target_os = "linux"))]
#[tokio::test]
async fn paired_check_admits_changed_file_and_refuses_expired_acknowledgement() {
    use std::{fs, num::NonZeroUsize, time::{Duration, SystemTime, UNIX_EPOCH}};
    use wosy_daemon::{MainFlowEvaluation, MainFlowSemanticEpoch, MainFlowSourceInput, SourceStorageWorker, SourceStore};
    use wosy_protocol::NodeId;
    struct NeverEvaluate;
    impl EmbeddedMainFlowChecker for NeverEvaluate {
        type Report = ();
        fn semantic_epoch(&self) -> MainFlowSemanticEpoch {
            let zero = NodeId([0; 32]);
            MainFlowSemanticEpoch { checker_image: zero, semantic_policy: zero, result_schema: zero }
        }
        fn evaluate(&self, _: &MainFlowSourceInput, _: Option<&()>) -> Result<MainFlowEvaluation<()>> {
            panic!("publishing authored source must not invoke a checker")
        }
    }
    let nonce=SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_nanos();
    let path=std::env::temp_dir().join(format!("wosy-paired-check-delta-{}-{nonce}",std::process::id()));
    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch { fn drop(&mut self) { let _=fs::remove_dir_all(&self.0); } }
    let root=Scratch(path);
    fs::create_dir(&root.0).unwrap();
    fs::write(root.0.join("wosy.toml"), r#"[package]
name="app"
default_target="app"
[comments]
categories=[]
[builders.unused]
command=["fixture-unused"]
toolchain_identity="source fixture"
[runners.unused]
command=["fixture-unused"]
[targets.app]
root="main.w"
[targets.app.artifacts.main]
artifact="App"
[targets.app.artifacts.main.profiles.dev]
backend="llvm"
output="native"
builder="unused"
run_runner="unused"
[targets.app.profiles.dev]
main_artifact="main"
"#).unwrap();
    fs::write(root.0.join("main.w"), "%%start\ni32 answer = 7;\n%%end\n").unwrap();
    let store=Arc::new(SourceStore::open(&root.0.join("graph"),8<<20).unwrap());
    let one=NonZeroUsize::MIN;
    let worker=Arc::new(SourceStorageWorker::new(Arc::clone(&store),tokio::runtime::Handle::current(),one,one,one).unwrap());
    let coordinator=MainFlowCheckCoordinator::new(worker,NeverEvaluate);
    let limits=ClientSourceLimits{nodes:10000,encoded_bytes:2<<20};
    let mut client=SqliteSourceState::open(&root.0,limits).unwrap();
    let first=client.stage_local_proposal("app").unwrap();
    let deadline=|| Instant::now()+Duration::from_secs(15);
    publish_pending_check(&client,&coordinator,"app",first.pending.unwrap(),first.proposal,limits,deadline()).await.unwrap();
    fs::write(root.0.join("main.w"), "%%start\ni32 answer = 13;\n%%end\n").unwrap();
    let second=client.stage_local_proposal("app").unwrap();
    assert_eq!(second.proposal.as_ref().unwrap().1.files.len(),1);
    publish_pending_check(&client,&coordinator,"app",second.pending.unwrap(),second.proposal,limits,deadline()).await.unwrap();
    assert_eq!(client.selection("app").unwrap().selected,Some(second.root));
    assert!(store.snapshot(second.root).unwrap().is_some());
    fs::write(root.0.join("main.w"), "%%start\ni32 answer = 17;\n%%end\n").unwrap();
    let expired=client.stage_local_proposal("app").unwrap();
    let error=publish_pending_check(&client,&coordinator,"app",expired.pending.unwrap(),expired.proposal,limits,Instant::now()).await.unwrap_err();
    assert!(error.to_string().contains("deadline elapsed"), "{error}");
    assert_eq!(client.selection("app").unwrap().selected,Some(second.root));
    assert_eq!(client.selection("app").unwrap().pending,None);
}
