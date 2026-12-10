use bytes::Bytes;
use futures_util::{SinkExt, StreamExt};
use std::{io, path::Path};
use tokio::net::UnixStream;
use tokio_util::codec::{Framed, LengthDelimitedCodec};
use wosy_protocol::{decode, encode, Envelope, Request, Response, PROTOCOL_VERSION};

pub struct DaemonClient {
    stream: Framed<UnixStream, LengthDelimitedCodec>,
    next_request: u64,
}

impl DaemonClient {
    pub async fn connect(path: &Path, max_payload_bytes: usize) -> io::Result<Self> {
        let socket = UnixStream::connect(path).await?;
        let codec = LengthDelimitedCodec::builder()
            .big_endian()
            .length_field_length(4)
            .max_frame_length(max_payload_bytes)
            .new_codec();
        Ok(Self { stream: Framed::new(socket, codec), next_request: 0 })
    }

    pub async fn request(&mut self, body: Request) -> io::Result<Response> {
        self.request_ref(&body).await
    }

    pub async fn request_ref(&mut self, body: &Request) -> io::Result<Response> {
        let id = self.next_request;
        self.next_request = id.checked_add(1).ok_or_else(|| io::Error::other("request sequence exhausted"))?;
        let envelope = Envelope { version: PROTOCOL_VERSION, request: id, body };
        self.stream.send(Bytes::from(encode(&envelope)?)).await?;
        let frame = self.stream.next().await
            .ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "daemon closed the connection"))??;
        let response = decode::<Response>(&frame)?;
        if response.request != id {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "response does not match request"));
        }
        if matches!(response.body, Response::Busy) {
            return Err(io::Error::new(io::ErrorKind::WouldBlock, "incremental daemon storage workers are occupied"));
        }
        Ok(response.body)
    }
}
