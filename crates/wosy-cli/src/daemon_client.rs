use bytes::Bytes;
use futures_util::{SinkExt, StreamExt};
use std::{io, path::Path};
use tokio::net::UnixStream;
use tokio_util::codec::{Framed, LengthDelimitedCodec};
use wosy_protocol::{decode, encode, Envelope, Identity, Request, Response, PROTOCOL_VERSION};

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

/// Stream a previously selected Build partition into caller-owned staging.
/// Staging is committed by the builder only after this digest verifies.
pub async fn copy_partition(
    daemon: &mut DaemonClient,
    root: Identity,
    artifact: Identity,
    partition: Identity,
    chunk: u32,
    maximum: u64,
    mut staged: impl io::Write,
) -> io::Result<Identity> {
    if chunk == 0 { return Err(io::Error::new(io::ErrorKind::InvalidInput, "partition chunk size is zero")); }
    let mut offset = 0;
    let mut expected = None;
    let mut hash = blake3::Hasher::new();
    loop {
        let response = daemon.request(Request::ReadPartition {
            root, artifact, partition, offset, maximum_bytes: chunk,
        }).await?;
        let (reported, digest, received_offset, size, bytes) = match response {
            Response::PartitionChunk { partition, digest, offset, total_bytes, bytes } =>
                (partition, digest, offset, total_bytes, bytes),
            Response::MissingBase => return Err(io::Error::new(io::ErrorKind::NotFound, "selected Build root is no longer retained")),
            Response::Failed { message } => return Err(io::Error::other(message)),
            _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "daemon returned a different partition response")),
        };
        let count = u64::try_from(bytes.len()).map_err(io::Error::other)?;
        let next = offset.checked_add(count).ok_or_else(|| io::Error::other("partition length overflow"))?;
        if reported != partition || received_offset != offset || count > u64::from(chunk)
            || size > maximum || next > size || (count == 0 && offset != size)
            || expected.is_some_and(|prior| prior != (digest, size))
        {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "partition chunk disagrees with selected transfer"));
        }
        expected = Some((digest, size));
        staged.write_all(&bytes)?;
        hash.update(&bytes);
        offset = next;
        if offset == size {
            if hash.finalize().as_bytes() != &digest.0 {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "retained partition digest mismatch"));
            }
            staged.flush()?;
            return Ok(digest);
        }
    }
}
