//! A complete target manifest is immutable on disk and selected only with
//! the verified binaries in the client's atomic Build publication.
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    fs::{self, File, OpenOptions}, io::{self, Write}, path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};
use wosy_project::{comptime_config::ComptimeMount, RunnerConfig};
use wosy_protocol::{CommandTarget, Identity};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ExecutionPlan {
    pub backend: String,
    pub output: String,
    pub builder_identity: String,
    pub runner: RunnerConfig,
    pub permissions: Vec<String>,
    pub mounts: Vec<ComptimeMount>,
    /// Exact resolved runner inputs, not the raw CLI override table.
    pub parameters: BTreeMap<String, serde_json::Value>,
}

impl ExecutionPlan {
    pub fn selected(
        config: &wosy_project::ProjectConfiguration, profile: &wosy_project::ArtifactProfile,
        permissions: Vec<String>, mounts: Vec<ComptimeMount>, parameters: BTreeMap<String, serde_json::Value>,
    ) -> io::Result<Self> {
        let builder = config.builders.get(&profile.builder).ok_or_else(|| io::Error::new(
            io::ErrorKind::InvalidInput, "artifact profile has no configured builder"))?;
        let runner = config.runners.get(&profile.run_runner).cloned().ok_or_else(|| io::Error::new(
            io::ErrorKind::InvalidInput, "artifact profile has no configured runner"))?;
        let builder_identity = blake3::Hash::from_bytes(wosy_project::compilation_selection::builder_identity(builder)
            .map_err(io::Error::other)?).to_hex().to_string();
        Ok(Self {
            backend: profile.backend.clone(), output: profile.output.clone(), builder_identity,
            runner, permissions, mounts, parameters,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Binary {
    pub variant: Identity,
    pub recipe: Identity,
    pub codegen: Identity,
    pub partition: Identity,
    pub digest: Identity,
    /// Exact immutable artifact path relative to the selected project.
    pub executable: PathBuf,
    pub plan: ExecutionPlan,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Manifest {
    pub target: CommandTarget,
    pub build_root: Identity,
    pub event: Identity,
    pub input: Identity,
    pub executable_source: Identity,
    pub variants: Vec<Binary>,
}

const SCHEMA: &str = "wosy-incremental-target-manifest-v1";

#[derive(Serialize)]
struct Document<'a> {
    schema: &'static str,
    #[serde(flatten)]
    manifest: &'a Manifest,
}

#[derive(Deserialize)]
struct LoadedDocument {
    schema: String,
    #[serde(flatten)]
    manifest: Manifest,
}

fn location(project: &Path, id: Identity) -> PathBuf {
    let hash = blake3::Hash::from_bytes(id.0).to_hex();
    project.join(".wosy/artifacts/target-manifests").join(format!("{hash}.json"))
}

/// Outputs are content addressed. A file written by an obsolete Build
/// cannot replace a current selection even across concurrent processes.
pub fn stage(project: &Path, manifest: &Manifest) -> io::Result<Identity> {
    if manifest.variants.is_empty()
        || manifest.variants.windows(2).any(|pair| pair[0].variant >= pair[1].variant)
        || manifest.target.dependency_check.is_some()
    {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "manifest does not contain a complete Build target"));
    }
    let bytes = serde_json::to_vec(&Document { schema: SCHEMA, manifest }).map_err(io::Error::other)?;
    let id = Identity(*blake3::hash(&bytes).as_bytes());
    let destination = location(project, id);
    let directory = destination.parent().ok_or_else(|| io::Error::other("target manifest folder missing"))?;
    fs::create_dir_all(directory)?;
    static SERIAL: AtomicU64 = AtomicU64::new(0);
    let temp = directory.join(format!(".manifest-{}-{}", std::process::id(), SERIAL.fetch_add(1, Ordering::Relaxed)));
    let mut file = OpenOptions::new().write(true).create_new(true).open(&temp)?;
    struct Staged(PathBuf);
    impl Drop for Staged { fn drop(&mut self) { let _ = fs::remove_file(&self.0); } }
    let staged = Staged(temp);
    file.write_all(&bytes)?;
    file.sync_all()?;
    match fs::hard_link(&staged.0, &destination) {
        Ok(()) => {},
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
            load(project, id)?;
        },
        Err(error) => return Err(error),
    }
    File::open(directory)?.sync_all()?;
    Ok(id)
}

pub fn load(project: &Path, id: Identity) -> io::Result<(PathBuf, Manifest)> {
    let path = location(project, id);
    if !fs::symlink_metadata(&path)?.file_type().is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "target manifest is not a regular file"));
    }
    let bytes = fs::read(&path)?;
    if blake3::hash(&bytes).as_bytes() != &id.0 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "target manifest is not its selected digest"));
    }
    let archived: LoadedDocument = serde_json::from_slice(&bytes).map_err(io::Error::other)?;
    if archived.schema != SCHEMA {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "target manifest has another format"));
    }
    Ok((path, archived.manifest))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stages_one_addressed_document_for_the_whole_target() {
        let project = std::env::temp_dir().join(format!("wosy-target-manifest-{}", std::process::id()));
        fs::create_dir(&project).unwrap();
        struct Remove(PathBuf);
        impl Drop for Remove { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }
        let _remove = Remove(project.clone());
        let variant = |n| Binary {
            variant: Identity([n; 32]), recipe: Identity([3; 32]), codegen: Identity([4; 32]),
            partition: Identity([5; 32]), digest: Identity([6; 32]), executable: ".wosy/bin/app".into(),
            plan: ExecutionPlan {
                backend: "llvm".into(), output: "native".into(), builder_identity: "fixture".into(),
                runner: RunnerConfig { command: vec!["run-local".into()], args: vec![], argv_transport: None },
                permissions: vec![], mounts: vec![], parameters: BTreeMap::new(),
            },
        };
        let mut built = Manifest {
            target: CommandTarget { target: "app".into(), profile: "release".into(), dependency_check: None },
            build_root: Identity([7; 32]), event: Identity([8; 32]), input: Identity([9; 32]),
            executable_source: Identity([10; 32]), variants: vec![variant(1), variant(2)],
        };
        let key = stage(&project, &built).unwrap();
        assert_eq!(stage(&project, &built).unwrap(), key);
        let (path, selected) = load(&project, key).unwrap();
        assert_eq!(selected, built);
        built.variants.swap(0, 1);
        assert!(stage(&project, &built).is_err());
        fs::write(path, b"unselected version").unwrap();
        assert!(load(&project, key).is_err());
    }
}
