//! Versioned client/daemon message boundary for incremental compilation.
//! ASTs, compiler facts, partitioned IR and database handles are not inputs.
#![forbid(unsafe_code)]

use serde::{de::DeserializeOwned, Deserialize, Serialize};
use std::io::{self, Read, Write};
use wosy_syntax::SyntaxKind;

pub mod comptime_key;
pub mod source;

pub const PROTOCOL_VERSION: u16 = 12;

/// Base input can project the original source exactly from the executable
/// CST and its annotation plane. Other lowerings need their own source map.
pub fn base_syntax_schema() -> (Identity, Identity) {
    let grammar = Identity(*blake3::hash(wosy_syntax::BASE_GRAMMAR).as_bytes());
    let mut lowering = blake3::Hasher::new_derive_key("Wosy base canonical CST schema v1");
    lowering.update(&wosy_syntax::CANONICAL_CST_CONTRACT.to_be_bytes());
    (grammar, Identity(*lowering.finalize().as_bytes()))
}

/// Both the client and daemon select the declared artifact by this identity;
/// it never depends on a binary, an installation path or an invocation nonce.
pub fn artifact_variant(package: &[u8; 32], target: &str, artifact: &str, profile: &str) -> io::Result<Identity> {
    let mut hash = blake3::Hasher::new_derive_key("Wosy declared artifact variant v2");
    hash.update(&serde_json::to_vec(&(package, target, artifact, profile)).map_err(io::Error::other)?);
    Ok(Identity(*hash.finalize().as_bytes()))
}

/// Wire identities are opaque. A daemon resolves them only in the supplied
/// snapshot/workspace context, not as permission for global graph traversal.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct Identity(pub [u8; 32]);

#[derive(Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Envelope<T> {
    pub version: u16,
    pub request: u64,
    pub body: T,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct GitSource {
    pub origin: String,
    pub revision: String,
    pub tree: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum StructuralElement {
    Token { kind: SyntaxKind, text: String },
    Node { kind: SyntaxKind, children: Vec<Identity> },
    Annotation { ordinal: u32, path: Vec<u32>, payload: String },
    AnnotationRoot { entries: Vec<Identity> },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CstAddition {
    pub id: Identity,
    pub element: StructuralElement,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SourcePlane { Executable, Annotation }

/// Reuse is proved by a tree position relative to the exact old file, not
/// by a content digest alone. This proves storage membership, not semantic
/// continuity of a source occurrence.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CstReference {
    pub id: Identity,
    pub plane: SourcePlane,
    pub path: Vec<u32>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CstDelta {
    pub package: Identity,
    pub path: String,
    pub previous_file: Option<Identity>,
    /// None removes the file; Some names its new lowered CST root.
    pub file: Option<Identity>,
    pub annotations: Option<Identity>,
    pub additions: Vec<CstAddition>,
    pub reused: Vec<CstReference>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct CommandTarget {
    pub target: String,
    pub profile: String,
    pub dependency_check: Option<DependencyCheck>,
}

/// A separately scheduled Check under the consumer's installed resolution.
/// Selectors are compared against the host's package resolver before Prepare.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct DependencyCheck {
    pub binding: String,
    pub manifest: Identity,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct WorkspaceRevision {
    /// Revision event is not the hash of file bytes; A→B→A are three events.
    pub event: Identity,
    /// Immediate local observation, including syntax rejected before a daemon
    /// request. It may differ from the last usable daemon base revision.
    pub previous_observation: Option<Identity>,
    pub executable_inputs: Identity,
    pub git: Option<GitSource>,
    pub project_config: Identity,
    pub dependencies: Identity,
    pub grammar: Identity,
    pub lowering: Identity,
    pub profile: Identity,
    pub target: Option<CommandTarget>,
    /// Authored command overrides. The resolver applies and validates these
    /// against real declarations before confirming the effective profile.
    pub parameter_overrides: std::collections::BTreeMap<String, String>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ComptimeResult {
    pub preparation: Identity,
    pub fragment: Identity,
    pub specialization: Identity,
    pub effective_inputs: Identity,
    pub value: Vec<u8>,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
pub struct CheckOptions {
    pub main_flow_only: bool,
    pub dependencies: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Projection {
    Parse,
    Build,
    Check(CheckOptions),
}

/// Client-managed durable retention slots, separate from user-named pins.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum AutomaticPin {
    LatestBuild { branch: String },
    DirtyWorktree { worktree: String },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Request {
    /// An opaque, host-registered workspace capability, never a path.
    OpenWorkspace { workspace: Identity },
    Prepare {
        base: Option<Identity>,
        revision: WorkspaceRevision,
        lowered: Vec<CstDelta>,
        projection: Projection,
    },
    Derive {
        preparation: Identity,
        comptime: Vec<ComptimeResult>,
        projection: Projection,
    },
    Renew { root: Identity, lease: Identity },
    Pin { root: Identity, name: String },
    Unpin { name: String },
    ListPins,
    SetAutomaticPin { slot: AutomaticPin, previous: Option<Identity>, root: Option<Identity> },
    /// The client has recognized the canonical CST. This does not ask
    /// for type checks, comptime or a compiler projection.
    PublishSyntax {
        base: Option<Identity>,
        revision: WorkspaceRevision,
        lowered: Vec<CstDelta>,
    },
    ReadPartition {
        root: Identity,
        artifact: Identity,
        partition: Identity,
        offset: u64,
        maximum_bytes: u32,
    },
    ReadWitness { root: Identity, witness: Identity, offset: u64, maximum_bytes: u32 },
    ReportComptimeWatches { batch: comptime_key::WatchBatch },
}

/// A named declaration in the consuming project's installed resolution.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct ComptimeDeclaration {
    pub package: Identity,
    pub dependency_binding: Option<String>,
    pub identifier: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ComptimeFragment {
    pub fragment: Identity,
    pub declaration: ComptimeDeclaration,
    pub specialization: Identity,
    pub evaluator_ir: Vec<u8>,
    pub compiler_inputs: comptime_key::CompilerInputs,
    pub parameter_values_json: Vec<u8>,
    pub expected_inputs: Identity,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Outcome {
    Accepted,
    Rejected,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct RootLease {
    pub id: Identity,
    pub expires_unix_millis: u64,
}

/// Responses return command data, never a connection to the compiler graph.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Response {
    WorkspaceAccepted { workspace: Identity },
    Prepared {
        preparation: Identity,
        lease: RootLease,
        fragments: Vec<ComptimeFragment>,
    },
    Published {
        snapshot: Identity,
        lease: RootLease,
        projection: Projection,
        outcome: Outcome,
        diagnostics: Vec<Diagnostic>,
        artifacts: Vec<Artifact>,
        witness: Option<Identity>,
    },
    MissingBase,
    MissingPreparation,
    ObservationChanged,
    Busy,
    Retained,
    PinChanged { current: Option<Identity> },
    Pins(Vec<(String, Identity)>),
    Failed { message: String },
    PreparationRejected { source_snapshot: Identity, lease: RootLease, diagnostics: Vec<Diagnostic> },
    PartitionChunk {
        partition: Identity,
        digest: Identity,
        offset: u64,
        total_bytes: u64,
        bytes: Vec<u8>,
    },
    WitnessChunk {
        witness: Identity, digest: Identity, offset: u64, total_bytes: u64, bytes: Vec<u8>,
    },
    ComptimeWatchesNeeded { challenge: comptime_key::WatchChallenge, lease: RootLease },

}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: String,
    pub message: String,
    pub severity: Severity,
    pub labels: Vec<DiagnosticLabel>,
    pub notes: Vec<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum Severity { Error, Warning, Note }

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct DiagnosticLabel {
    pub primary: bool,
    pub canonical_base_span: wosy_syntax::SourceSpan,
    pub message: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Artifact {
    pub variant: Identity,
    pub key: Identity,
    pub partition: Identity,
    pub codegen: Identity,
    pub build_ir: Option<Vec<u8>>,
}

fn data_error(error: impl Into<Box<dyn std::error::Error + Send + Sync>>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, error)
}

/// Encode the versioned binary payload; the Unix transport owns its frame.
pub fn encode<T: Serialize>(message: &Envelope<T>) -> io::Result<Vec<u8>> {
    if message.version != PROTOCOL_VERSION {
        return Err(data_error("unsupported protocol version"));
    }
    postcard::to_allocvec(message).map_err(|error| data_error(error.to_string()))
}

pub fn decode<T: DeserializeOwned>(payload: &[u8]) -> io::Result<Envelope<T>> {
    let (envelope, remainder) = postcard::take_from_bytes::<Envelope<T>>(payload)
        .map_err(|error| data_error(error.to_string()))?;
    if envelope.version != PROTOCOL_VERSION {
        return Err(data_error("unsupported protocol version"));
    }
    if !remainder.is_empty() {
        return Err(data_error("unexpected trailing protocol payload"));
    }
    Ok(envelope)
}

/// Fixed big-endian frame length; maximum is a deployment resource setting,
/// not an analysis or language limit. Reject the length before allocating.
pub fn read_frame<T: DeserializeOwned>(
    mut stream: impl Read,
    max_bytes: u32,
) -> io::Result<Envelope<T>> {
    let mut len = [0u8; 4];
    stream.read_exact(&mut len)?;
    let len = u32::from_be_bytes(len);
    if len == 0 || len > max_bytes {
        return Err(data_error("frame length exceeds negotiated capacity"));
    }
    let mut payload = vec![0; len as usize];
    stream.read_exact(&mut payload)?;
    decode(&payload)
}

pub fn write_frame<T: Serialize>(
    mut stream: impl Write,
    message: &Envelope<T>,
    max_bytes: u32,
) -> io::Result<()> {
    let data = encode(message)?;
    let len = u32::try_from(data.len()).map_err(data_error)?;
    if len > max_bytes {
        return Err(data_error("frame length exceeds negotiated capacity"));
    }
    stream.write_all(&len.to_be_bytes())?;
    stream.write_all(&data)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_messages_preserve_boundaries_and_sequence_identity() {
        let mut stream = Vec::new();
        let first = Envelope { version: PROTOCOL_VERSION, request: 17, body: Request::ListPins };
        let second = Envelope { version: PROTOCOL_VERSION, request: 18, body: Request::Unpin { name: "old".to_owned() } };
        write_frame(&mut stream, &first, 4096).unwrap();
        write_frame(&mut stream, &second, 4096).unwrap();
        let mut bytes = stream.as_slice();
        assert_eq!(read_frame::<Request>(&mut bytes, 4096).unwrap(), first);
        assert_eq!(read_frame::<Request>(&mut bytes, 4096).unwrap(), second);
        assert!(bytes.is_empty());
    }
}
