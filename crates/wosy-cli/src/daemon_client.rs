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

    pub async fn connect_workspace(path: &Path, max_payload_bytes: usize, workspace: Identity) -> io::Result<Self> {
        let mut daemon = Self::connect(path, max_payload_bytes).await?;
        match daemon.request(Request::OpenWorkspace { workspace }).await? {
            Response::WorkspaceAccepted { workspace: accepted } if accepted == workspace => Ok(daemon),
            Response::Failed { message } => Err(io::Error::new(io::ErrorKind::PermissionDenied, message)),
            _ => Err(io::Error::new(io::ErrorKind::InvalidData, "daemon did not select the requested workspace")),
        }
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

#[derive(Clone, Copy)]
enum Payload {
    Build { artifact: Identity, partition: Identity },
    Check { witness: Identity },
}

impl Payload {
    fn request(self, root: Identity, offset: u64, maximum_bytes: u32) -> Request {
        match self {
            Self::Build { artifact, partition } => Request::ReadPartition {
                root, artifact, partition, offset, maximum_bytes,
            },
            Self::Check { witness } => Request::ReadWitness { root, witness, offset, maximum_bytes },
        }
    }

    fn expected_id(self) -> Identity {
        match self {
            Self::Build { partition, .. } => partition,
            Self::Check { witness } => witness,
        }
    }

    fn unpack(self, response: Response) -> io::Result<Chunk> {
        match (self, response) {
            (Self::Build { .. }, Response::PartitionChunk { partition, digest, offset, total_bytes, bytes }) =>
                Ok(Chunk { id: partition, digest, offset, total_bytes, bytes }),
            (Self::Check { .. }, Response::WitnessChunk { witness, digest, offset, total_bytes, bytes }) =>
                Ok(Chunk { id: witness, digest, offset, total_bytes, bytes }),
            (_, Response::MissingBase) =>
                Err(io::Error::new(io::ErrorKind::NotFound, "selected compiler output is no longer retained")),
            (_, Response::Failed { message }) => Err(io::Error::other(message)),
            _ => Err(io::Error::new(io::ErrorKind::InvalidData, "daemon returned a different compiler output kind")),
        }
    }
}

struct Chunk {
    id: Identity,
    digest: Identity,
    offset: u64,
    total_bytes: u64,
    bytes: Vec<u8>,
}

/// Read the exact Build partition into private staging. The builder should
/// not consume this stream until its complete digest has been verified.
pub async fn copy_partition(
    daemon: &mut DaemonClient, root: Identity, artifact: Identity, partition: Identity,
    chunk: u32, maximum: u64, staged: impl io::Write,
) -> io::Result<Identity> {
    copy_payload(daemon, root, Payload::Build { artifact, partition }, chunk, maximum, staged).await
}

/// Read the single witness selected by a published Check. The compiler's
/// canonical witness serializer defines its content; the client verifies
/// the bytes before exposing it to any requested file/analysis output.
pub async fn copy_witness(
    daemon: &mut DaemonClient, root: Identity, witness: Identity,
    chunk: u32, maximum: u64, staged: impl io::Write,
) -> io::Result<Identity> {
    copy_payload(daemon, root, Payload::Check { witness }, chunk, maximum, staged).await
}

async fn copy_payload(
    daemon: &mut DaemonClient, root: Identity, selected: Payload,
    chunk: u32, maximum: u64, mut staged: impl io::Write,
) -> io::Result<Identity> {
    if chunk == 0 {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "compiler output chunk size is zero"));
    }
    let mut offset = 0;
    let mut expected = None;
    let mut hash = blake3::Hasher::new();
    loop {
        let Chunk { id, digest, offset: received_offset, total_bytes: size, bytes } =
            selected.unpack(daemon.request(selected.request(root, offset, chunk)).await?)?;
        let count = u64::try_from(bytes.len()).map_err(io::Error::other)?;
        let next = offset.checked_add(count).ok_or_else(|| io::Error::other("compiler output length overflow"))?;
        if id != selected.expected_id() || received_offset != offset || count > u64::from(chunk)
            || size > maximum || next > size || (count == 0 && offset != size)
            || expected.is_some_and(|prior| prior != (digest, size))
        {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "compiler output chunk disagrees with selected transfer"));
        }
        expected = Some((digest, size));
        staged.write_all(&bytes)?;
        hash.update(&bytes);
        offset = next;
        if offset == size {
            if hash.finalize().as_bytes() != &digest.0 {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "retained compiler output digest mismatch"));
            }
            staged.flush()?;
            return Ok(digest);
        }
    }
}
