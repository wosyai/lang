//! The compiled artifact selected by the client is independently indexed by
//! code-producing inputs and by the full signed provenance requested now.
use std::{fs, io::{self, Read}, path::Path};
use wosy_protocol::{Artifact, Identity};

pub struct LocalArtifact {
    pub binary: Identity,
    pub codegen: Identity,
    pub partition: Identity,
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
        saved.codegen == request.codegen && saved.partition == request.partition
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
