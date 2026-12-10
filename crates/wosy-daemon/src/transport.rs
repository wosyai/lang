//! Unix connection handling. The daemon's rooted dispatcher holds the
//! session capability and authenticates the requested snapshot.
use bytes::Bytes;
use futures_util::{SinkExt, StreamExt};
use std::{io, time::Duration};
use tokio::net::UnixStream;
use tokio_util::codec::{Framed, LengthDelimitedCodec};
use wosy_protocol::{decode, encode, Envelope, Request, Response, PROTOCOL_VERSION};

pub(crate) type LocalFrames = Framed<UnixStream, LengthDelimitedCodec>;

pub(crate) fn frames(stream: UnixStream, max_payload_bytes: usize) -> LocalFrames {
    let codec = LengthDelimitedCodec::builder()
        .big_endian()
        .length_field_length(4)
        .max_frame_length(max_payload_bytes)
        .new_codec();
    Framed::new(stream, codec)
}

/// A client that quits reading must not hold a connection slot forever.
/// This deadline is for frame I/O only, not for compiler work.
pub(crate) async fn send_frame(
    stream: &mut LocalFrames, limit: Duration, response: &Envelope<Response>,
) -> io::Result<()> {
    let bytes = Bytes::from(encode(response)?);
    tokio::time::timeout(limit, stream.send(bytes)).await
        .map_err(|_| io::Error::new(io::ErrorKind::TimedOut, "incremental client did not read response"))?
}

pub async fn serve_connection<C>(
    stream: UnixStream, max_payload_bytes: usize, max_idle: Duration, request: C,
) -> io::Result<()>
where
    C: AsyncFnMut(Request, usize) -> io::Result<Response>,
{
    serve_frames(frames(stream, max_payload_bytes), max_idle, request).await
}

async fn serve_frames<C>(mut stream: LocalFrames, max_idle: Duration, mut request: C) -> io::Result<()>
where
    C: AsyncFnMut(Request, usize) -> io::Result<Response>,
{
    while let Some(frame) = tokio::time::timeout(max_idle, stream.next()).await
        .map_err(|_| io::Error::new(io::ErrorKind::TimedOut, "incremental client idle timeout"))?
    {
        let frame = frame?;
        let envelope = decode::<Request>(&frame)?;
        let bytes = frame.len();
        drop(frame);
        let body = request(envelope.body, bytes).await?;
        let response = Envelope {
            version: PROTOCOL_VERSION,
            request: envelope.request,
            body,
        };
        send_frame(&mut stream, max_idle, &response).await?;
    }
    Ok(())
}

/// The listener/supervisor supplies an authenticated stream and active host
/// policy. This adapter never binds a socket or grants a root to a peer.
#[cfg(feature = "compiler-kernel")]
pub async fn serve_session<P: crate::session::CompilerProducers + Send + 'static>(
    stream: UnixStream,
    max_payload_bytes: usize,
    max_idle: Duration,
    session: crate::session::Session<P>,
    cas: std::sync::Arc<crate::graph::CasStore>,
    storage: &crate::resources::StoragePool,
    working_bytes: impl FnMut(&Request, usize) -> Option<usize>,
    selected_scope: impl FnMut() -> io::Result<crate::prepare::PreparationScope>,
    record_error: impl FnMut(&crate::graph::Error),
) -> io::Result<()> {
    serve_registered(frames(stream, max_payload_bytes), max_payload_bytes, max_idle,
        session, cas, storage, working_bytes, selected_scope, record_error).await
}

#[cfg(feature = "compiler-kernel")]
pub(crate) async fn serve_registered<P: crate::session::CompilerProducers + Send + 'static>(
    stream: LocalFrames,
    max_payload_bytes: usize,
    max_idle: Duration,
    session: crate::session::Session<P>,
    cas: std::sync::Arc<crate::graph::CasStore>,
    storage: &crate::resources::StoragePool,
    mut working_bytes: impl FnMut(&Request, usize) -> Option<usize>,
    mut selected_scope: impl FnMut() -> io::Result<crate::prepare::PreparationScope>,
    mut record_error: impl FnMut(&crate::graph::Error),
) -> io::Result<()> {
    use std::sync::Arc;
    use crate::resources::RetainedBudget;
    let session = Arc::new(tokio::sync::Mutex::new(session));
    let mut parked = None;
    serve_frames(stream, max_idle, async |request, frame_bytes| {
        let transfer_bytes = match &request {
            Request::ReadPartition { maximum_bytes, .. } | Request::ReadWitness { maximum_bytes, .. } => {
                let size = *maximum_bytes as usize;
                if size == 0 || size > max_payload_bytes.saturating_sub(256) {
                    return Ok(Response::Failed { message: "requested graph payload chunk exceeds frame capacity".into() });
                }
                size
            }
            _ => 0,
        };
        let Some(estimated) = working_bytes(&request, frame_bytes).map(|n| n.max(frame_bytes).max(transfer_bytes))
            .filter(|&n| storage.can_fit(n))
        else {
            return Ok(Response::Failed { message: "command exceeds configured daemon working memory".into() });
        };
        let scope = selected_scope()?;
        let session = Arc::clone(&session);
        let cas = Arc::clone(&cas);
        let compilation = matches!(request, Request::Prepare { .. } | Request::ReportComptimeWatches { .. } | Request::Derive { .. });
        let mut retention_budget = None;
        let previous = if compilation { &mut parked } else { &mut retention_budget };
        if !storage.can_fit_with_preparation(estimated, previous.as_ref()) {
            return Ok(Response::Failed { message:
                "command and its prepared compiler inputs exceed configured daemon working memory".into() });
        }
        let submitted = storage.submit(estimated, previous, false, move || async move {
            let mut session = session.lock().await;
            let was_prepared = session.has_preparation();
            let outcome = match request {
                Request::ReadPartition { root, artifact, partition, offset, maximum_bytes: _ } =>
                    session.read_partition(&cas, scope.now_unix_millis, crate::partition::Selection {
                        root, artifact, partition, offset, bytes: transfer_bytes,
                    }).await,
                Request::ReadWitness { root, witness, offset, maximum_bytes: _ } =>
                    session.read_witness(&cas, scope.now_unix_millis, crate::witness::Selection {
                        root, witness, offset, bytes: transfer_bytes,
                    }).await,
                request @ (Request::Renew { .. } | Request::Pin { .. } | Request::Unpin { .. } | Request::ListPins | Request::SetAutomaticPin { .. }) =>
                    session.retain(request, &cas, scope.now_unix_millis, scope.result.expires_unix_millis).await,
                request => session.compile(scope, request).await,
            };
            let retained = if !compilation || !session.has_preparation() {
                RetainedBudget::Release
            } else if was_prepared {
                RetainedBudget::PreviousPreparation
            } else {
                RetainedBudget::NewPreparation
            };
            (outcome, retained)
        }).map_err(io::Error::other)?;
        let Some(completed) = submitted else { return Ok(Response::Busy); };
        let (result, previous_preparation) = completed.await;
        if compilation { parked = previous_preparation; }

        match result {
            Ok(response) => Ok(response),
            Err(error) => {
                record_error(&error);
                let message = match error {
                    crate::graph::Error::Invalid(message) => message,
                    _ => "incremental compilation service could not complete this command",
                };
                Ok(Response::Failed { message: message.to_owned() })
            }
        }
    }).await
}
