//! Same-image, private one-shot Check child. The parent closes its graph
//! before granting the child its duplicated project reservation descriptor.
use super::*;
use crate::local_build_daemon::{authenticate_parent,open_running_image,parent_pid,same_image,SourceStoreCustody};
use std::{fs::File,num::NonZeroUsize,os::fd::{AsFd,OwnedFd},os::unix::net::UnixStream as StdStream,
    process::{Child,Command,Stdio},time::Duration};
use tokio::{io::AsyncWriteExt,net::UnixStream,time::timeout_at};
use wosy_daemon::SourceStorageWorker;
use wosy_protocol::{encode_session_frame,write_encoded_session_frame,SessionFrameReader,
    main_flow_check::{MainFlowCheckActivation,MainFlowCheckBinding,MainFlowCheckRequest,
        read_main_flow_report,read_session_main_flow_report,MAIN_FLOW_CHECK_WIRE_VERSION}};

pub const CHILD_ARG:&str="__wosy-paired-check-child";
pub const RETAINED_CHILD_ARG:&str="__wosy-paired-check-retained-child";

#[derive(serde::Serialize,serde::Deserialize)]
#[serde(tag="operation",rename_all="snake_case",deny_unknown_fields)]
enum Control {
    Initialize { remaining:Duration },
    Select { activation:MainFlowCheckActivation },
    Release { binding:MainFlowCheckBinding },
}

struct OwnedChild(Child);
impl Drop for OwnedChild{
    fn drop(&mut self){
        if self.0.try_wait().ok().flatten().is_none(){
            let _=self.0.kill();
            let _=self.0.wait();
        }
    }
}

fn open<C:EmbeddedMainFlowChecker>(custody:&SourceStoreCustody,provider:C)
    ->Result<(Arc<wosy_daemon::SourceStore>,Arc<MainFlowCheckCoordinator<C>>)>{
    let store=Arc::new(custody.open_store()?);
    let worker=Arc::new(SourceStorageWorker::new(store.clone(),tokio::runtime::Handle::current(),
        NonZeroUsize::MIN,NonZeroUsize::MAX,NonZeroUsize::MAX)?);
    Ok((store,Arc::new(MainFlowCheckCoordinator::new(worker,provider))))
}

async fn close(store:Arc<wosy_daemon::SourceStore>)->Result<()>{
    Arc::into_inner(store).ok_or("Check worker retained project store")?.close().await
}

async fn send(stream:&mut UnixStream, value:&impl serde::Serialize, deadline:Instant)->Result<()>{
    let frame=encode_session_frame(value)?;
    if !write_encoded_session_frame(stream,&frame,||Instant::now()<deadline).await?{
        return Err("Check child activation expired".into())
    }
    Ok(())
}

/// A private project-owned process spanning independently submitted calls.
/// Calls are serial. A canceled or failed request poisons this host; only
/// finish can publish, and only after both the terminal frame and successful
/// process exit. There is no external socket path.
pub struct OwnedCheckHost<E,C,F>
where C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>, F:Fn()->C {
    child:Option<OwnedChild>,
    stream:UnixStream,
    reader:SessionFrameReader,
    // The child must be reaped before releasing the cooperative reservation.
    custody:SourceStoreCustody,
    root:std::path::PathBuf,
    make_checker:F,
    limits:ClientSourceLimits,
    lifetime:Instant,
    initialized:bool,
    selected:Option<(CapturedCheck,MainFlowCheckBinding)>,
    report:Option<NativeCheckReport<E>>,
    epoch:Option<wosy_daemon::MainFlowSemanticEpoch>,
    poisoned:bool,
}

impl<E,C,F> OwnedCheckHost<E,C,F>
where E:Send+Sync+serde::Serialize+serde::de::DeserializeOwned+'static,
    C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>,F:Fn()->C {
    pub fn start(start:&Path,make_checker:F,limits:ClientSourceLimits,lifetime:Instant)->Result<Self>{
        let root=wosy_project::discover_root(start)?.canonicalize()?;
        let custody=SourceStoreCustody::try_acquire(&root)?.ok_or("Check store is already reserved")?;
        if Instant::now()>=lifetime{return Err("Check host expired before startup".into())}
        let image=open_running_image()?.metadata()?;
        let (local,peer)=StdStream::pair()?;
        local.set_nonblocking(true)?;
        let stream=UnixStream::from_std(local)?;
        let child=OwnedChild(Command::new("/proc/self/exe").arg(RETAINED_CHILD_ARG)
            .current_dir(&root).stdin(Stdio::from(OwnedFd::from(peer))).stderr(Stdio::null())
            .stdout(Stdio::from(custody.descriptor().try_clone()?)).spawn()?);
        if !same_image(&File::open(format!("/proc/{}/exe",child.0.id()))?.metadata()?,&image){
            return Err("Check child is not the selected executable".into())
        }
        Ok(Self{child:Some(child),stream,reader:SessionFrameReader::default(),custody,root,
            make_checker,limits,lifetime,initialized:false,selected:None,report:None,epoch:None,poisoned:false})
    }

    pub async fn request(&mut self,command:NextCheck,deadline:Instant)->Result<()>{
        if self.poisoned{return Err("Check host requires disposal after an interrupted request".into())}
        self.poisoned=true;
        self.report=None;
        let deadline=deadline.min(self.lifetime);
        timeout_at(deadline,self.request_inner(command,deadline)).await??;
        self.poisoned=false;
        Ok(())
    }

    async fn request_inner(&mut self,command:NextCheck,deadline:Instant)->Result<()>{
        self.custody.verify_owned_path()?;
        if !self.initialized{
            let remaining=self.lifetime.saturating_duration_since(Instant::now());
            if remaining.is_zero(){return Err("Check host expired before initialization".into());}
            send(&mut self.stream,&Control::Initialize{remaining},deadline).await?;
            self.initialized=true;
        }
        if let NextCheck::Select(args)=command{
            if let Some((_,binding))=self.selected.take(){
                send(&mut self.stream,&Control::Release{binding},deadline).await?;
                if self.reader.read::<_,MainFlowCheckBinding>(&mut self.stream).await?!=Some(binding){
                    return Err("Check child did not release selected generation".into())
                }
            }
            let (store,coordinator)=open(&self.custody,(self.make_checker)())?;
            let capture=capture_check_input(args,&self.root,&coordinator,self.limits,deadline,None,false).await;
            let epoch=coordinator.epoch();
            let current=coordinator.accepts_epoch(epoch);
            drop(coordinator);
            close(store).await?;
            if !current || self.epoch.is_some_and(|original|original!=epoch){
                return Err("parent Check epoch changed during retained session".into())
            }
            self.epoch=Some(epoch);
            let capture=capture?;
            let input=capture.owner.input();
            let binding=MainFlowCheckBinding{
                root:input.selection().root,input:input.identity(),checker_image:epoch.checker_image,
                semantic_policy:epoch.semantic_policy,result_schema:epoch.result_schema,
            };
            self.selected=Some((capture,binding));
        }
        let (capture,binding)=self.selected.as_mut().ok_or("first Check request must select a command")?;
        // A new request can set a shorter deadline, never extend the host.
        capture.deadline=deadline;
        if !capture.owner.is_current_live(&mut capture.client,deadline,capture.max_authored_source_bytes)?{
            return Err("Check source changed between child requests".into())
        }
        let activation=MainFlowCheckActivation{
            version:MAIN_FLOW_CHECK_WIRE_VERSION,binding:*binding,target:capture.owner.input().selection().target.clone(),
            profile:capture.owner.input().profile().to_owned(),remaining:deadline.saturating_duration_since(Instant::now()),
        };
        send(&mut self.stream,&Control::Select{activation},deadline).await?;
        if self.reader.read::<_,MainFlowCheckBinding>(&mut self.stream).await?!=Some(*binding){
            return Err("Check child did not acknowledge the selected binding".into())
        }
        send(&mut self.stream,&MainFlowCheckRequest{version:MAIN_FLOW_CHECK_WIRE_VERSION},deadline).await?;
        self.report=Some(read_session_main_flow_report(&mut self.stream,&mut self.reader,*binding,deadline)
            .await?.ok_or("no complete child Check report")?);
        Ok(())
    }

    pub async fn finish(mut self,stdout:&mut impl Write,stderr:&mut impl Write)->Result<u8>{
        if self.poisoned{return Err("cannot publish after an interrupted Check request".into())}
        let (capture,binding)=self.selected.take().ok_or("no selected request to deliver")?;
        let report=self.report.take().ok_or("no complete report to deliver")?;
        timeout_at(capture.deadline.min(self.lifetime),async{
            self.stream.shutdown().await?;
            if self.reader.read::<_,MainFlowCheckBinding>(&mut self.stream).await?.is_some(){
                return Err("unexpected frame after final Check response".into())
            }
            let mut child=self.child.take().ok_or("Check host lost its child")?;
            loop{
                if let Some(status)=child.0.try_wait()?{
                    if !status.success(){return Err("Check child failed after report delivery".into())}
                    break;
                }
                tokio::time::sleep(Duration::from_millis(5)).await;
            }
            self.custody.verify_owned_path()?;
            let (store,coordinator)=open(&self.custody,(self.make_checker)())?;
            let epoch=wosy_daemon::MainFlowSemanticEpoch{checker_image:binding.checker_image,
                semantic_policy:binding.semantic_policy,result_schema:binding.result_schema};
            let delivered=capture.preflight(&coordinator,ObservedReport::Socket{epoch,report})
                .and_then(|pending|pending.publish(stdout,stderr));
            drop(coordinator);
            close(store).await?;
            delivered
        }).await?
    }
}

pub async fn run<E,C>(
    args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
    start:&Path,make_checker:impl Fn()->C,limits:ClientSourceLimits,deadline:Instant,
    stdout:&mut impl Write,stderr:&mut impl Write,
)->Result<u8>
where E:Send+Sync+serde::Serialize+serde::de::DeserializeOwned+'static,
      C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>{
    run_selected(args,start,make_checker,limits,deadline,NonZeroUsize::MIN,stdout,stderr).await
}

/// Qualify repeated independent requests for the same selected, still-live
/// generation. Publishing a changed generation requires a separate store
/// handoff and is not inferred from an existing activation.
pub async fn run_selected<E,C>(
    args:impl IntoIterator<Item=impl Into<std::ffi::OsString>+Clone>,
    start:&Path,make_checker:impl Fn()->C,limits:ClientSourceLimits,deadline:Instant,
    requests:NonZeroUsize,stdout:&mut impl Write,stderr:&mut impl Write,
)->Result<u8>
where E:Send+Sync+serde::Serialize+serde::de::DeserializeOwned+'static,
    C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>> {
    run_transitions(args.into_iter().map(Into::into),start,make_checker,limits,deadline,requests,|_|Ok(false),stdout,stderr).await
}

/// The embedding may request a fresh capture between completed commands.
/// A changed generation never inherits the old coordinator's store lease.
pub async fn run_transitions<E,C,A>(
    args:A,start:&Path,make_checker:impl Fn()->C,limits:ClientSourceLimits,deadline:Instant,
    requests:NonZeroUsize,mut recapture:impl FnMut(usize)->Result<bool>,
    stdout:&mut impl Write,stderr:&mut impl Write,
)->Result<u8>
where E:Send+Sync+serde::Serialize+serde::de::DeserializeOwned+'static,
    C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>>,
    A:IntoIterator<Item=std::ffi::OsString> {
    let args:Vec<_>=args.into_iter().collect();
    run_commands(args.clone(),start,make_checker,limits,deadline,requests,|index|{
        Ok(if recapture(index)?{NextCheck::Select(args.clone())}else{NextCheck::Repeat})
    },stdout,stderr).await
}

/// A trusted embedding supplies independent commands while the child
/// remains reserved to the original project. Explicit repeat preserves
/// the previous command only if its live source is still exact.
pub enum NextCheck {
    Repeat,
    Select(Vec<std::ffi::OsString>),
}

pub async fn run_commands<E,C>(
    args:Vec<std::ffi::OsString>,start:&Path,make_checker:impl Fn()->C,
    limits:ClientSourceLimits,deadline:Instant,requests:NonZeroUsize,
    mut next:impl FnMut(usize)->Result<NextCheck>,stdout:&mut impl Write,stderr:&mut impl Write,
)->Result<u8>
where E:Send+Sync+serde::Serialize+serde::de::DeserializeOwned+'static,
    C:EmbeddedMainFlowChecker<Report=NativeCheckReport<E>> {
    if requests.get()>1{
        let mut host=OwnedCheckHost::start(start,make_checker,limits,deadline)?;
        host.request(NextCheck::Select(args),deadline).await?;
        for index in 1..requests.get(){host.request(next(index)?,deadline).await?}
        return host.finish(stdout,stderr).await
    }
    let root=wosy_project::discover_root(start)?.canonicalize()?;
    let custody=SourceStoreCustody::try_acquire(&root)?.ok_or("Check store is already reserved")?;
    timeout_at(deadline,async{
        let (store,coordinator)=open(&custody,make_checker())?;
        let capture=capture_check_input(args.clone(),&root,&coordinator,limits,deadline,None,false).await;
        let epoch=coordinator.epoch();
        if !coordinator.accepts_epoch(epoch){return Err("parent Check epoch retired".into())}
        drop(coordinator);
        close(store).await?;
        let capture=capture?;
        let input=capture.owner.input();
        let expected=MainFlowCheckBinding{
            root:input.selection().root,input:input.identity(),checker_image:epoch.checker_image,
            semantic_policy:epoch.semantic_policy,result_schema:epoch.result_schema,
        };
        let image=open_running_image()?.metadata()?;
        let (local,peer)=StdStream::pair()?;
        local.set_nonblocking(true)?;
        let mut local=UnixStream::from_std(local)?;
        let mut child=OwnedChild(Command::new("/proc/self/exe").arg(CHILD_ARG).current_dir(&root)
            .stdin(Stdio::from(OwnedFd::from(peer))).stderr(Stdio::null())
            .stdout(Stdio::from(custody.descriptor().try_clone()?)).spawn()?);
        if !same_image(&File::open(format!("/proc/{}/exe",child.0.id()))?.metadata()?,&image){
            return Err("Check child is not the selected executable".into())
        }
        let activation=MainFlowCheckActivation{
            version:MAIN_FLOW_CHECK_WIRE_VERSION,binding:expected,target:capture.owner.input().selection().target.clone(),
            profile:capture.owner.input().profile().to_owned(),remaining:deadline.saturating_duration_since(Instant::now()),
        };
        send(&mut local,&activation,deadline).await?;
        let ready=SessionFrameReader::default().read::<_,MainFlowCheckBinding>(&mut local).await?;
        if ready!=Some(expected){return Err("Check child did not acknowledge the selected binding".into())}
        send(&mut local,&MainFlowCheckRequest{version:MAIN_FLOW_CHECK_WIRE_VERSION},deadline).await?;
        let report=read_main_flow_report(local,expected,deadline).await?.ok_or("no complete child Check report")?;
        loop{
            if let Some(status)=child.0.try_wait()?{
                if !status.success(){return Err("Check child failed after report delivery".into())}
                break;
            }
            tokio::time::sleep(Duration::from_millis(5)).await;
        }
        let (store,coordinator)=open(&custody,make_checker())?;
        let delivered=capture.preflight(&coordinator,ObservedReport::Socket{epoch,report})
            .and_then(|pending|pending.publish(stdout,stderr));
        drop(coordinator);
        close(store).await?;
        delivered
    }).await?
}

pub async fn serve<C>(make_checker:impl Fn()->C)->Result<()>
where C:EmbeddedMainFlowChecker, C::Report:serde::Serialize{
    serve_mode(make_checker,false).await
}

pub async fn serve_mode<C>(make_checker:impl Fn()->C,retained:bool)->Result<()>
where C:EmbeddedMainFlowChecker, C::Report:serde::Serialize{
    let socket=StdStream::from(std::io::stdin().as_fd().try_clone_to_owned()?);
    socket.set_nonblocking(true)?;
    let mut socket=UnixStream::from_std(socket)?;
    let parent=parent_pid().ok_or("Check child has no direct parent")?;
    authenticate_parent(&socket,parent)?;
    let mut reader=SessionFrameReader::default();
    let (deadline,mut initial)=read_owner_deadline(&mut socket,&mut reader,retained).await?;
    timeout_at(deadline,async {
        let root=std::env::current_dir()?.canonicalize()?;
        let custody=SourceStoreCustody::inherited(root.clone(),File::from(std::io::stdout().as_fd().try_clone_to_owned()?))?;
        let mut owner=None;
        let mut last_binding=None;
        let session_result:Result<()>=async{
            loop{
                let control=if retained{
                    reader.read::<_,Control>(&mut socket).await?
                }else{
                    initial.take().map(|activation|Control::Select{activation})
                };
                let Some(control)=control else{
                    if retained && last_binding.is_some(){break}
                    return Err("missing Check activation".into())
                };
                if parent_pid()!=Some(parent){return Err("invalid Check child owner".into())}
                custody.verify_owned_path()?;
                let activation=match control{
                    Control::Initialize{..}=>return Err("duplicate Check host initialization".into()),
                    Control::Select{activation}=>activation,
                    Control::Release{binding}=>{
                        if last_binding!=Some(binding){
                            return Err("Check lease release has a different binding".into())
                        }
                        let (store,coordinator)=owner.take().ok_or("Check lease already released")?;
                        drop(coordinator);
                        close(store).await?;
                        send(&mut socket,&binding,deadline).await?;
                        last_binding=None;
                        continue
                    }
                };
                let cutoff=deadline.min(checked_owner_cutoff(activation.remaining)?);
                let binding=activation.binding;
                if last_binding.is_some_and(|previous|previous!=binding){
                    return Err("retained child activation changed generation without release".into())
                }
                if owner.is_none(){owner=Some(open(&custody,make_checker())?)}
                let (_,coordinator)=owner.as_ref().ok_or("missing Check store owner")?;
                let activated=coordinator.prepare_activated_main_flow(activation,
                    root.to_str().ok_or("Check project is not UTF-8")?,cutoff.into_std()).await?;
                last_binding=Some(binding);
                send(&mut socket,&binding,cutoff).await?;
                coordinator.serve_activated_main_flow(&mut socket,activated).await?;
                if !retained{break}
            }
            Ok(())
        }.await;
        if let Some((store,coordinator))=owner{
            drop(coordinator);
            close(store).await?;
        }
        // stdin still owns the inherited socket.
        socket.shutdown().await?;
        session_result
    }).await?
}

/// Called only after the inherited stream authenticates the direct parent.
/// A retained owner declares its lifetime once; a one-shot owner nominates
/// it in the activation already needed to select the trusted source.
async fn read_owner_deadline(
    stream:&mut (impl tokio::io::AsyncRead+Unpin),reader:&mut SessionFrameReader,retained:bool,
)->Result<(Instant,Option<MainFlowCheckActivation>)>{
    if retained {
        let Some(Control::Initialize{remaining})=reader.read::<_,Control>(stream).await? else {
            return Err("missing explicit Check host initialization".into());
        };
        Ok((checked_owner_cutoff(remaining)?,None))
    }else{
        let activation=reader.read::<_,MainFlowCheckActivation>(stream).await?
            .ok_or("missing Check activation")?;
        Ok((checked_owner_cutoff(activation.remaining)?,Some(activation)))
    }
}

fn checked_owner_cutoff(remaining:Duration)->Result<Instant>{
    if remaining.is_zero(){return Err("Check owner deadline already expired".into());}
    Instant::now().checked_add(remaining).ok_or_else(||"Check owner deadline overflow".into())
}

#[cfg(test)]
mod owner_deadline_tests {
    use super::*;
    use wosy_protocol::NodeId;

    #[test]
    fn authenticated_owner_lifetime_is_not_capped_and_preserves_coalesced_frames(){
        let runtime=tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap();
        runtime.block_on(async{
            let mut wire=Vec::new();
            let remaining=Duration::from_secs(240);
            let activation=MainFlowCheckActivation{
                version:MAIN_FLOW_CHECK_WIRE_VERSION,
                binding:MainFlowCheckBinding{root:NodeId([1;32]),input:NodeId([2;32]),checker_image:NodeId([3;32]),
                    semantic_policy:NodeId([4;32]),result_schema:NodeId([5;32])},
                target:"app".into(),profile:"dev".into(),remaining,
            };
            wire.extend_from_slice(&encode_session_frame(&Control::Initialize{remaining}).unwrap());
            wire.extend_from_slice(&encode_session_frame(&Control::Select{activation}).unwrap());
            let mut retained=wire.as_slice();
            let mut reader=SessionFrameReader::default();
            let sample=Instant::now();
            let (until,initial)=read_owner_deadline(&mut retained,&mut reader,true).await.unwrap();
            assert!(until>=sample+remaining && initial.is_none());
            let Some(Control::Select{activation})=reader.read::<_,Control>(&mut retained).await.unwrap()
                else{panic!("initialization discarded a coalesced selected command")};
            let one_shot=encode_session_frame(&activation).unwrap();
            let sample=Instant::now();
            let (until,initial)=read_owner_deadline(&mut one_shot.as_ref(),&mut SessionFrameReader::default(),false).await.unwrap();
            assert!(until>=sample+remaining && initial.unwrap().binding==activation.binding);
            assert!(checked_owner_cutoff(Duration::ZERO).is_err());
            assert!(checked_owner_cutoff(Duration::MAX).is_err());
        });
    }
}
