//! Private MainFlowOnly wire value model. An inherited host-selected
//! connection supplies its authority; these values cannot select a root.
use serde::{Deserialize, Serialize};

use crate::NodeId;

pub const MAIN_FLOW_CHECK_WIRE_VERSION: u16 = 2;
/// Payload budget per frame, not a limit on ordered evidence.
pub const MAIN_FLOW_CHECK_CHUNK_BYTES: usize = 64 * 1024;

/// The only query supported by this scope is the complete ordered flow.
/// A deployer must not advertise CurrentPackage through this request.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MainFlowCheckRequest {
    pub version: u16,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MainFlowCheckBinding {
    pub root: NodeId,
    pub input: NodeId,
    pub checker_image: NodeId,
    pub semantic_policy: NodeId,
    pub result_schema: NodeId,
}

/// Private activation carried after same-image connected-peer authentication.
/// The child must reconstruct and match the full binding from its owned store.
#[derive(Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MainFlowCheckActivation {
    pub version:u16,
    pub binding:MainFlowCheckBinding,
    pub target:String,
    pub profile:String,
    pub remaining:std::time::Duration,
}

#[derive(Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum MainFlowCheckReply {
    Begin { version: u16, binding: MainFlowCheckBinding },
    Chunk { offset: u64, bytes: Vec<u8> },
    End { bytes: u64, digest: NodeId },
    NoCompleteResult { version: u16 },
}

/// Exact selected-source packet for a separate compiler provider. The host
/// builds it exclusively from its acknowledged graph. Provider evaluates
/// these bytes rather than reopening a mutable checkout or a database.
#[derive(Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MainFlowProviderInput {
    pub binding: MainFlowCheckBinding,
    pub profile: String,
    pub layout: wosy_project::TargetLayout,
    pub categories: Vec<String>,
    pub checkpoint_key: [u8; 32],
    pub previous: Option<Vec<u8>>,
    /// Entry first; edges index the same canonical module list.
    pub modules: Vec<MainFlowProviderModule>,
}

#[derive(Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MainFlowProviderModule {
    pub source: wosy_syntax::SourceIdentity,
    pub text: String,
    pub roles: NodeId,
    pub edges: Vec<MainFlowProviderEdge>,
}

#[derive(Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MainFlowProviderEdge {
    pub origin: String,
    pub path: String,
    pub binding: String,
    pub span: wosy_syntax::ByteSpan,
    pub target: usize,
}

/// Reply payload for an explicitly linked compiler provider. The existing
/// MainFlow frame binding supplies selected-input and evaluator authority;
/// this value cannot select a project or publish authored effects.
#[derive(Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "state", rename_all = "snake_case", deny_unknown_fields)]
pub enum MainFlowProviderResult<E> {
    /// An exact saved state, with no terminal report or effects.
    Suspended { checkpoint: Vec<u8>, consumed_previous: bool },
    /// Ordered evidence, not a permission to apply authored effects.
    Complete { report: E, consumed_previous: bool, checkpoint: Option<Vec<u8>> },
    /// The provider could not evaluate this request.
    Unavailable,
}

impl<E> MainFlowProviderResult<E> {
    /// Validate cross-request facts before handing the reply to the owner.
    /// An offered continuation is not evidence that it was consumed.
    pub fn validate_checkpoint_receipt(&self, offered: bool) -> Result<(), &'static str> {
        let consumed = match self {
            Self::Suspended { checkpoint, consumed_previous } => {
                if checkpoint.is_empty() { return Err("empty Check continuation"); }
                *consumed_previous
            }
            Self::Complete { consumed_previous, checkpoint, .. } => {
                if checkpoint.as_ref().is_some_and(Vec::is_empty) { return Err("empty Check continuation"); }
                *consumed_previous
            },
            Self::Unavailable => false,
        };
        if consumed && !offered { return Err("Check provider consumed no offered continuation"); }
        Ok(())
    }
}

// One fixed-size wire chunk at a time. A canceled async consumer drops the
// channel; a blocked decoder then wakes with an unsealed-stream error.
enum DecodeInput { Chunk(Vec<u8>), Sealed }

struct ReportReader {
    source:tokio::sync::mpsc::Receiver<DecodeInput>,
    current:std::io::Cursor<Vec<u8>>,
    sealed:bool,
}

impl std::io::Read for ReportReader {
    fn read(&mut self,output:&mut [u8])->std::io::Result<usize>{
        if output.is_empty(){return Ok(0)}
        loop{
            let read=self.current.read(output)?;
            if read!=0 || self.sealed{return Ok(read)}
            match self.source.blocking_recv(){
                Some(DecodeInput::Chunk(chunk))=>self.current=std::io::Cursor::new(chunk),
                Some(DecodeInput::Sealed)=>self.sealed=true,
                None=>return Err(std::io::Error::new(std::io::ErrorKind::UnexpectedEof,"unsealed Check stream")),
            }
        }
    }
}

/// Send one owner-bound exchange over an already authenticated local pipe.
/// The private provider uses the same sealed frame sequence in both directions.
pub async fn write_main_flow_payload(
    mut stream: impl tokio::io::AsyncWrite + Unpin,
    binding: MainFlowCheckBinding,
    payload: &impl Serialize,
    deadline: tokio::time::Instant,
) -> Result<(), Box<dyn std::error::Error + Send + Sync>> {
    use tokio::io::AsyncWriteExt;
    let payload = serde_json::to_vec(payload)?;
    tokio::time::timeout_at(deadline, async {
        let begin = MainFlowCheckReply::Begin { version: MAIN_FLOW_CHECK_WIRE_VERSION, binding };
        stream.write_all(&crate::encode_session_frame(&begin)?).await?;
        let mut hash = blake3::Hasher::new();
        let mut offset = 0u64;
        for chunk in payload.chunks(MAIN_FLOW_CHECK_CHUNK_BYTES) {
            hash.update(chunk);
            let frame = MainFlowCheckReply::Chunk { offset, bytes: chunk.to_vec() };
            stream.write_all(&crate::encode_session_frame(&frame)?).await?;
            offset = offset.checked_add(chunk.len() as u64).ok_or("MainFlow offset overflow")?;
        }
        let end = MainFlowCheckReply::End { bytes: offset, digest: NodeId(*hash.finalize().as_bytes()) };
        stream.write_all(&crate::encode_session_frame(&end)?).await?;
        stream.shutdown().await?;
        Ok::<_, Box<dyn std::error::Error + Send + Sync>>(())
    }).await?
}

/// Validate the complete transport before returning the report. JSON
/// decoding is off the async executor and retains no second full raw copy.
/// The decoded R itself necessarily owns its report data.
pub async fn read_main_flow_report<R: serde::de::DeserializeOwned + Send + 'static>(
    mut stream: impl tokio::io::AsyncRead + Unpin,
    expected: MainFlowCheckBinding,
    deadline:tokio::time::Instant,
) -> Result<Option<R>, Box<dyn std::error::Error + Send + Sync>> {
    read_report(&mut stream,&mut crate::SessionFrameReader::default(),expected,deadline,true).await
}

/// One response on an already authenticated serial control connection.
/// The retained decoder keeps any read-ahead; the caller must discard the
/// connection on every error and must not pipeline further requests.
pub async fn read_session_main_flow_report<R:serde::de::DeserializeOwned+Send+'static>(
    stream:&mut (impl tokio::io::AsyncRead+Unpin),reader:&mut crate::SessionFrameReader,
    expected:MainFlowCheckBinding,deadline:tokio::time::Instant,
)->Result<Option<R>,Box<dyn std::error::Error+Send+Sync>>{
    read_report(stream,reader,expected,deadline,false).await
}

async fn read_report<R:serde::de::DeserializeOwned+Send+'static>(
    stream:&mut (impl tokio::io::AsyncRead+Unpin),reader:&mut crate::SessionFrameReader,
    expected:MainFlowCheckBinding,deadline:tokio::time::Instant,require_eof:bool,
)->Result<Option<R>,Box<dyn std::error::Error+Send+Sync>>{
    tokio::time::timeout_at(deadline,async move {
        match reader.read(stream).await? {
            Some(MainFlowCheckReply::Begin{version:MAIN_FLOW_CHECK_WIRE_VERSION,binding}) if binding==expected => {},
            Some(MainFlowCheckReply::NoCompleteResult{version:MAIN_FLOW_CHECK_WIRE_VERSION}) => {
                if require_eof && reader.read::<_,MainFlowCheckReply>(stream).await?.is_some(){
                    return Err("trailing MainFlow Check response".into());
                }
                return Ok(None);
            },
            _=>return Err("missing or mismatched MainFlow Check binding".into()),
        }
        let (sender,source)=tokio::sync::mpsc::channel(1);
        let decode=tokio::task::spawn_blocking(move || {
            serde_json::from_reader::<_,R>(std::io::BufReader::new(ReportReader{
                source,current:std::io::Cursor::default(),sealed:false,
            }))
        });
        let mut offset=0u64;
        let mut hash=blake3::Hasher::new();
        loop {
            match reader.read(stream).await? {
                Some(MainFlowCheckReply::Chunk{offset:claimed,bytes:part})
                    if claimed==offset && !part.is_empty() && part.len()<=MAIN_FLOW_CHECK_CHUNK_BYTES =>
                {
                    offset=offset.checked_add(u64::try_from(part.len())?).ok_or("Check report length cannot be represented")?;
                    hash.update(&part);
                    sender.send(DecodeInput::Chunk(part)).await.map_err(|_|"invalid Check report JSON")?;
                }
                Some(MainFlowCheckReply::End{bytes:count,digest})
                    if count==offset && digest.0==*hash.finalize().as_bytes() =>
                {
                    if require_eof && reader.read::<_,MainFlowCheckReply>(stream).await?.is_some(){
                        return Err("trailing MainFlow Check response".into());
                    }
                    sender.send(DecodeInput::Sealed).await.map_err(|_|"invalid Check report JSON")?;
                    return Ok(Some(decode.await??));
                }
                _=>return Err("incomplete or corrupt MainFlow Check report".into()),
            }
        }
    }).await?
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode_session_frame, write_encoded_session_frame, MAX_SESSION_FRAME_BYTES};

    #[test]
    fn ordered_report_crosses_frame_limit_and_requires_its_seal() {
        tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap().block_on(async {
            let id=NodeId([0;32]);
            let expected=MainFlowCheckBinding{
                root:id,input:id,checker_image:id,semantic_policy:id,result_schema:id,
            };
            let value=vec!["ordem".repeat(MAX_SESSION_FRAME_BYTES/4),"fim".into()];
            let bytes=serde_json::to_vec(&value).unwrap();
            assert!(bytes.len()>MAX_SESSION_FRAME_BYTES);
            for complete in [true,false]{
                let (mut sender,receiver)=tokio::io::duplex(4096);
                let bytes=bytes.clone();
                let write=tokio::spawn(async move {
                    let send=async |sender:&mut tokio::io::DuplexStream,reply| {
                        let frame=encode_session_frame(&reply).unwrap();
                        assert!(write_encoded_session_frame(sender,&frame,||true).await.unwrap());
                    };
                    send(&mut sender,MainFlowCheckReply::Begin{
                        version:MAIN_FLOW_CHECK_WIRE_VERSION,binding:expected,
                    }).await;
                    let mut offset=0;
                    for part in bytes.chunks(MAIN_FLOW_CHECK_CHUNK_BYTES){
                        send(&mut sender,MainFlowCheckReply::Chunk{offset,bytes:part.to_vec()}).await;
                        offset+=part.len() as u64;
                    }
                    if complete{
                        send(&mut sender,MainFlowCheckReply::End{
                            bytes:offset,digest:NodeId(*blake3::hash(&bytes).as_bytes()),
                        }).await;
                    }
                    drop(sender);
                });
                let result=read_main_flow_report::<Vec<String>>(receiver,expected,tokio::time::Instant::now()+std::time::Duration::from_secs(15)).await;
                write.await.unwrap();
                if complete {assert_eq!(result.unwrap(),Some(value.clone()));}
                else {assert!(result.is_err());}
            }
        });
    }

    #[test]
    fn a_valid_seal_without_peer_close_cannot_deliver_a_report() {
        tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap().block_on(async {
            let id=NodeId([42;32]);
            let expected=MainFlowCheckBinding{
                root:id,input:id,checker_image:id,semantic_policy:id,result_schema:id,
            };
            let (mut sender,receiver)=tokio::io::duplex(4096);
            let bytes=b"[]";
            for reply in [
                MainFlowCheckReply::Begin{version:MAIN_FLOW_CHECK_WIRE_VERSION,binding:expected},
                MainFlowCheckReply::Chunk{offset:0,bytes:bytes.to_vec()},
                MainFlowCheckReply::End{bytes:bytes.len() as u64,digest:NodeId(*blake3::hash(bytes).as_bytes())},
            ] {
                let frame=encode_session_frame(&reply).unwrap();
                assert!(write_encoded_session_frame(&mut sender,&frame,||true).await.unwrap());
            }
            let cutoff=tokio::time::Instant::now()+std::time::Duration::from_millis(100);
            let error=read_main_flow_report::<Vec<String>>(receiver,expected,cutoff).await.unwrap_err();
            assert!(error.is::<tokio::time::error::Elapsed>());
            drop(sender);
        });
    }

}


#[cfg(test)]
mod provider_result_tests {
    use super::*;

    #[test]
    fn provider_state_crosses_individual_frame_limit_on_the_bound_stream() {
        tokio::runtime::Builder::new_current_thread().enable_time().build().unwrap().block_on(async {
            let id = NodeId([51; 32]);
            let binding = MainFlowCheckBinding {
                root: id, input: id, checker_image: id, semantic_policy: id, result_schema: id,
            };
            let (sender, receiver) = tokio::io::duplex(4096);
            let deadline = tokio::time::Instant::now() + std::time::Duration::from_secs(10);
            let bytes = crate::MAX_SESSION_FRAME_BYTES + 1;
            let send = tokio::spawn(async move {
                let payload = MainFlowProviderResult::<Vec<u8>>::Complete {
                    report: vec![5], consumed_previous: false, checkpoint: Some(vec![23; bytes]),
                };
                write_main_flow_payload(sender, binding, &payload, deadline).await.unwrap();
            });
            let payload = read_main_flow_report::<MainFlowProviderResult<Vec<u8>>>(
                receiver, binding, deadline,
            ).await.unwrap().unwrap();
            send.await.unwrap();
            assert!(payload.validate_checkpoint_receipt(false).is_ok());
            assert_eq!(payload, MainFlowProviderResult::Complete {
                report: vec![5], consumed_previous: false, checkpoint: Some(vec![23; bytes]),
            });
        });
    }

    #[test]
    fn provider_cannot_claim_missing_state_or_attach_effects_to_suspend() {
        let completed = MainFlowProviderResult::Complete { report: vec![5], consumed_previous: true, checkpoint: None };
        assert!(completed.validate_checkpoint_receipt(false).is_err());
        assert!(completed.validate_checkpoint_receipt(true).is_ok());
        let suspended = MainFlowProviderResult::<Vec<u8>>::Suspended {
            checkpoint: Vec::new(), consumed_previous: false,
        };
        assert!(suspended.validate_checkpoint_receipt(false).is_err());
        assert!(serde_json::from_str::<MainFlowProviderResult<Vec<u8>>>(
            r#"{"state":"suspended","checkpoint":[7],"consumed_previous":false,"report":[5]}"#
        ).is_err());
    }
}
