//! Unix connection handling. The daemon's rooted dispatcher holds the
//! session capability and authenticates the requested snapshot.
use bytes::Bytes;
use futures_util::{SinkExt, StreamExt};
use std::{future::Future, io};
use tokio::net::UnixStream;
use tokio_util::codec::{Framed, LengthDelimitedCodec};
use wosy_protocol::{decode, encode, Envelope, Request, Response, PROTOCOL_VERSION};

pub async fn serve_connection<C, F>(
    stream: UnixStream,
    max_payload_bytes: usize,
    mut request: C,
) -> io::Result<()>
where
    C: FnMut(Request) -> F,
    F: Future<Output = io::Result<Response>>,
{
    let codec = LengthDelimitedCodec::builder()
        .big_endian()
        .length_field_length(4)
        .max_frame_length(max_payload_bytes)
        .new_codec();
    let mut stream = Framed::new(stream, codec);
    while let Some(frame) = stream.next().await {
        let envelope = decode::<Request>(&frame?)?;
        let body = request(envelope.body).await?;
        let response = Envelope {
            version: PROTOCOL_VERSION,
            request: envelope.request,
            body,
        };
        stream.send(Bytes::from(encode(&response)?)).await?;
    }
    Ok(())
}
