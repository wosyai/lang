//! Host-owned stream: no listener, path authentication, or peer-supplied root.
use std::{io::{self,Write},sync::{Arc,Weak},time::Instant};

use serde::Serialize;
use tokio::{io::{AsyncRead,AsyncWrite},sync::mpsc,time::timeout_at};
use wosy_protocol::{encode_session_frame,write_encoded_session_frame,SessionFrameReader,NodeId,
    main_flow_check::{MainFlowCheckActivation,MainFlowCheckBinding,MainFlowCheckReply,MainFlowCheckRequest,
        MAIN_FLOW_CHECK_CHUNK_BYTES,MAIN_FLOW_CHECK_WIRE_VERSION}};

use crate::{EmbeddedMainFlowChecker,MainFlowCheck,MainFlowCheckCompletion,
    MainFlowCheckCoordinator,MainFlowInputPreparation,MainFlowSourceInput,Result};

struct Chunks {
    tx:mpsc::Sender<Vec<u8>>,
    part:Vec<u8>,
}
impl Write for Chunks {
    fn write(&mut self,bytes:&[u8])->io::Result<usize>{
        let n=bytes.len().min(MAIN_FLOW_CHECK_CHUNK_BYTES-self.part.len());
        self.part.extend_from_slice(&bytes[..n]);
        if self.part.len()==MAIN_FLOW_CHECK_CHUNK_BYTES {self.flush()?}
        Ok(n)
    }
    fn flush(&mut self)->io::Result<()>{
        if !self.part.is_empty() {
            self.tx.blocking_send(std::mem::take(&mut self.part))
                .map_err(|_|io::Error::new(io::ErrorKind::BrokenPipe,"Check report receiver closed"))?;
        }
        Ok(())
    }
}

async fn send(
    stream:&mut (impl AsyncWrite+Unpin), reply:MainFlowCheckReply, current:impl Fn()->bool,
)->Result<()>{
    let frame=encode_session_frame(&reply)?;
    if !write_encoded_session_frame(stream,&frame,current).await?{
        return Err("Check authority expired before frame delivery".into());
    }
    Ok(())
}

/// Passed only to the coordinator that reconstructed it after the host
/// authenticates the connected child and transfers the store reservation.
pub struct ActivatedMainFlow<C:EmbeddedMainFlowChecker> {
    owner:Weak<MainFlowCheckCoordinator<C>>,
    input:Arc<MainFlowSourceInput>,
    binding:MainFlowCheckBinding,
    cutoff:Instant,
}

impl<C:EmbeddedMainFlowChecker> MainFlowCheckCoordinator<C> where C::Report:Serialize {
    /// Called only after the process host authenticates both peers and
    /// transfers exclusive source-store custody. The child canonicalizes
    /// its own project; neither project path nor an input packet comes
    /// from the stream. Build's existing child does not link this checker.
    pub async fn prepare_activated_main_flow(
        self:&Arc<Self>, activation:MainFlowCheckActivation, authenticated_project:&str,
        deadline:Instant,
    )->Result<ActivatedMainFlow<C>>{
        if activation.version!=MAIN_FLOW_CHECK_WIRE_VERSION || activation.target.is_empty()
            || activation.profile.is_empty() || activation.remaining.is_zero(){
            return Err("invalid Check process activation".into());
        }
        let now=Instant::now();
        let cutoff=now.checked_add(activation.remaining).ok_or("Check activation deadline overflow")?.min(deadline);
        if cutoff<=now{return Err("Check activation expired".into())}
        let epoch=self.epoch();
        if !self.accepts_epoch(epoch) || activation.binding.checker_image!=epoch.checker_image
            || activation.binding.semantic_policy!=epoch.semantic_policy
            || activation.binding.result_schema!=epoch.result_schema {
            return Err("Check process checker differs from activation".into());
        }
        let selection=wosy_protocol::BuildSourceSelection{
            root:activation.binding.root,project:authenticated_project.to_owned(),target:activation.target,
        };
        let MainFlowInputPreparation::Ready(input)=self.prepare_input(selection,activation.profile,None,cutoff).await?
            else {return Err("Check activation has no retained source".into())};
        if input.identity()!=activation.binding.input || Instant::now()>=cutoff || !self.accepts_epoch(epoch){
            return Err("Check source binding differs from activation or expired".into());
        }
        Ok(ActivatedMainFlow{owner:Arc::downgrade(self),input,binding:activation.binding,cutoff})
    }

    pub async fn serve_activated_main_flow<T:AsyncRead+AsyncWrite+Unpin>(
        self:&Arc<Self>, stream:T, activated:ActivatedMainFlow<C>,
    )->Result<()>{
        if !activated.owner.ptr_eq(&Arc::downgrade(self)){
            return Err("Check activation has a different coordinator owner".into());
        }
        let epoch=self.epoch();
        if activated.binding.checker_image!=epoch.checker_image
            || activated.binding.semantic_policy!=epoch.semantic_policy
            || activated.binding.result_schema!=epoch.result_schema {
            return Err("Check activation has a different checker epoch".into());
        }
        self.serve_selected_main_flow(stream,activated.input,activated.cutoff).await
    }

    /// One preconnected peer, consumed on every outcome. No frame prefix or
    /// report chunk alone authorizes output. The final frame seals the report.
    pub async fn serve_selected_main_flow<T:AsyncRead+AsyncWrite+Unpin>(
        self:&Arc<Self>, mut stream:T, selected:Arc<MainFlowSourceInput>, deadline:Instant,
    )->Result<()> {
        timeout_at(deadline.into(),async {
            let request:MainFlowCheckRequest=SessionFrameReader::default().read(&mut stream).await?
                .ok_or("missing MainFlow Check request")?;
            let version=MAIN_FLOW_CHECK_WIRE_VERSION;
            if request.version!=version {return Err("unsupported MainFlow Check wire version".into())}
            let result=match self.check(selected,deadline).await?{
                MainFlowCheck::Evaluated(result) if result.completion()==MainFlowCheckCompletion::Complete=>result,
                _=>return send(&mut stream,MainFlowCheckReply::NoCompleteResult{version},||Instant::now()<deadline).await,
            };
            let epoch=result.epoch();
            let current=|| Instant::now()<deadline && self.accepts_epoch(epoch);
            send(&mut stream,MainFlowCheckReply::Begin{version,binding:MainFlowCheckBinding{
                root:result.root(),input:result.input(),checker_image:epoch.checker_image,
                semantic_policy:epoch.semantic_policy,result_schema:epoch.result_schema,
            }},current).await?;
            // A stalled peer cannot make serialization allocate all wire
            // bytes. Dropping the receiver on any exit wakes its producer.
            let (tx,mut rx)=mpsc::channel(1);
            let work=tokio::task::spawn_blocking(move || -> Result<()> {
                let mut writer=Chunks{tx,part:Vec::new()};
                serde_json::to_writer(&mut writer,result.report())?;
                writer.flush()?;
                Ok(())
            });
            let mut hash=blake3::Hasher::new();
            let mut offset=0u64;
            while let Some(bytes)=rx.recv().await{
                hash.update(&bytes);
                let n=u64::try_from(bytes.len())?;
                send(&mut stream,MainFlowCheckReply::Chunk{offset,bytes},current).await?;
                offset=offset.checked_add(n).ok_or("Check report length cannot be represented")?;
            }
            work.await??;
            send(&mut stream,MainFlowCheckReply::End{bytes:offset,digest:NodeId(*hash.finalize().as_bytes())},current).await
        }).await?
    }
}
