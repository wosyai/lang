//! Unix connection handling. The daemon's rooted dispatcher holds the
//! session capability and authenticates the requested snapshot.
use bytes::Bytes;
use futures_util::{SinkExt, StreamExt};
use std::io;
use tokio::net::UnixStream;
use tokio_util::codec::{Framed, LengthDelimitedCodec};
use wosy_protocol::{decode, encode, Envelope, Request, Response, PROTOCOL_VERSION};

pub async fn serve_connection<C>(
    stream: UnixStream,
    max_payload_bytes: usize,
    mut request: C,
) -> io::Result<()>
where
    C: AsyncFnMut(Request, usize) -> io::Result<Response>,
{
    let codec = LengthDelimitedCodec::builder()
        .big_endian()
        .length_field_length(4)
        .max_frame_length(max_payload_bytes)
        .new_codec();
    let mut stream = Framed::new(stream, codec);
    while let Some(frame) = stream.next().await {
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
        stream.send(Bytes::from(encode(&response)?)).await?;
    }
    Ok(())
}

/// The listener/supervisor supplies an authenticated stream and active host
/// policy. This adapter never binds a socket or grants a root to a peer.
#[cfg(feature = "compiler-kernel")]
pub async fn serve_session<P: crate::session::CompilerProducers + Send + 'static>(
    stream: UnixStream,
    max_payload_bytes: usize,
    session: crate::session::Session<P>,
    cas: std::sync::Arc<crate::graph::CasStore>,
    storage: &crate::resources::StoragePool,
    mut working_bytes: impl FnMut(&Request, usize) -> Option<usize>,
    mut selected_scope: impl FnMut() -> io::Result<crate::prepare::PreparationScope>,
    mut record_error: impl FnMut(&crate::graph::Error),
) -> io::Result<()> {
    use std::sync::Arc;
    let session = Arc::new(tokio::sync::Mutex::new(session));
    serve_connection(stream, max_payload_bytes, async |request, frame_bytes| {
        let Some(estimated) = working_bytes(&request, frame_bytes).map(|n| n.max(frame_bytes))
            .filter(|&n| storage.can_fit(n))
        else {
            return Ok(Response::Failed { message: "command exceeds configured daemon working memory".into() });
        };
        let scope = selected_scope()?;
        let session = Arc::clone(&session);
        let cas = Arc::clone(&cas);
        let submitted = storage.submit(estimated, move || async move {
            let mut session = session.lock().await;
            match request {
                request @ (Request::Renew { .. } | Request::Pin { .. } | Request::Unpin { .. } | Request::ListPins) =>
                    session.retain(request, &cas, scope.now_unix_millis, scope.result.expires_unix_millis).await,
                request => session.compile(scope, request).await,
            }
        }).map_err(io::Error::other)?;
        let Some(completed) = submitted else { return Ok(Response::Busy); };
        let result = completed.await;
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
