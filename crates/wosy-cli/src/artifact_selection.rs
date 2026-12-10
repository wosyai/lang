//! The compiled artifact selected by the client is independently indexed by
//! code-producing inputs and by the full signed provenance requested now.
use std::{fs, io::{self, Read}, path::Path};
use wosy_project::incremental_state::{ArtifactSelection, ClientState, Revision};
use wosy_protocol::{Artifact, Identity};

pub struct LocalArtifact {
    pub binary: Identity,
    pub codegen: Identity,
    pub partition: Identity,
}

impl From<ArtifactSelection> for LocalArtifact {
    fn from(row: ArtifactSelection) -> Self {
        Self { binary: Identity(row.binary), codegen: Identity(row.codegen), partition: Identity(row.partition) }
    }
}

pub fn remember<'a>(
    state: &mut ClientState, worktree: &str, revision: &Revision, root: Identity,
    materialized: impl IntoIterator<Item = (&'a Artifact, Identity)>, manifest: Identity,
) -> io::Result<()> {
    let selections = materialized.into_iter().map(|(artifact, verified_binary)| ArtifactSelection {
        variant: artifact.variant.0, graph_key: artifact.key.0,
        codegen: artifact.codegen.0, partition: artifact.partition.0, binary: verified_binary.0,
    }).collect::<Vec<_>>();
    if !state.remember_artifacts_and_manifest(worktree, revision, root.0, &selections, manifest.0).map_err(io::Error::other)? {
        return Err(io::Error::new(io::ErrorKind::Interrupted,
            "Build was superseded or did not materialize its entire artifact set"));
    }
    Ok(())
}

pub enum Selection<'a> {
    RetainLocal { binary: Identity, new_provenance_key: Identity },
    Build { ir: &'a [u8] },
    RequestPartition { partition: Identity },
}

pub fn select<'a>(
    request: &'a Artifact,
    existing: Option<&LocalArtifact>,
    binary_path: &Path,
) -> io::Result<Selection<'a>> {
    if let Some(existing) = existing.filter(|saved| {
        saved.codegen == request.codegen
    }) {
        if matches_digest(binary_path, existing.binary)? {
            return Ok(Selection::RetainLocal { binary: existing.binary, new_provenance_key: request.key });
        }
    }
    // An artifact missing from the client's own filesystem is a build or
    // fetch, even when the daemon did not derive a new partition.
    Ok(if let Some(ir) = &request.build_ir {
        Selection::Build { ir }
    } else {
        Selection::RequestPartition { partition: request.partition }
    })
}

fn matches_digest(path: &Path, expected: Identity) -> io::Result<bool> {
    match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.file_type().is_file() => {}
        Ok(_) => return Ok(false),
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(error) => return Err(error),
    }
    let mut file = match fs::File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(error) => return Err(error),
    };
    let mut hash = blake3::Hasher::new();
    let mut chunk = [0u8; 64 * 1024];
    loop {
        let n = file.read(&mut chunk)?;
        if n == 0 { break; }
        hash.update(&chunk[..n]);
    }
    Ok(hash.finalize().as_bytes() == &expected.0)
}
