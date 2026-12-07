//! Generation storage for an explicitly selected controlled artifact.
//!
//! The caller must own the parent namespace, handle source/configuration and
//! driver custody, and exclude non-participating writers. Ordinary artifacts
//! do not use this store. Creation grants no permission to launch a process.
use super::GitDirectory;
use crate::{ArtifactManifest, CommittedBuilderOutput};
use std::{
    fs::{self, File, Metadata, OpenOptions},
    io::{self, Read, Seek, Write},
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
};

const MANIFEST: &str = "artifact-manifest.json";
const OUTPUT: &str = "main";
const CACHE_RECEIPT: &str = "artifact-cache-v1";
const COMPILER_PARTITION: &str = "compiler-partition-v1";
const STAGE_FILES: [&str; 7] = [
    "partition.ll",
    "runtime.ll",
    "artifact-manifest.pending.json",
    OUTPUT,
    MANIFEST,
    CACHE_RECEIPT,
    COMPILER_PARTITION,
];

#[doc(hidden)]
pub struct StagedArtifactGeneration {
    parent: GitDirectory,
    _writer: File,
    _generation_writer: File,
    dir: GitDirectory,
    descriptor: PathBuf,
    parent_descriptor: PathBuf,
    parent_path: PathBuf,
    name: PathBuf,
    published: bool,
    recorded_cache_receipt: bool,
    recorded_compiler_partition: bool,
    pending_pointer: Option<PathBuf>,
    publication: Option<HeldPublication>,
    builder_inputs: Option<HeldBuilderInputs>,
}

/// A materialized manifest and pointer candidate, not yet visible as current.
#[doc(hidden)]
pub struct PreparedArtifactGeneration(StagedArtifactGeneration, StagedOutput);

/// Holds the actual completed output inode, not an open-by-name promise.
#[doc(hidden)]
pub struct StagedOutput { file: File, identity: OutputIdentity, observation: Option<CommittedBuilderOutput> }

/// Two names which must still carry the same bytes at the visibility cut.
struct HeldPublication {
    manifest: StagedOutput,
    pointer: StagedOutput,
}

/// Direct Builder ABI inputs; configured processes may read, not replace them.
struct HeldBuilderInputs {
    partition: StagedOutput,
    runtime: StagedOutput,
    pending: Option<StagedOutput>,
}

#[derive(Eq, PartialEq)]
struct OutputIdentity {
    device: u64, inode: u64, size: u64, mode: u32, uid: u32, links: u64,
    modified: (i64, i64), changed: (i64, i64),
}

impl OutputIdentity {
    fn from_metadata(meta: &Metadata) -> Self {
        Self { device: meta.dev(), inode: meta.ino(), size: meta.size(), mode: meta.mode(),
            uid: meta.uid(), links: meta.nlink(), modified: (meta.mtime(), meta.mtime_nsec()),
            changed: (meta.ctime(), meta.ctime_nsec()) }
    }
}

impl StagedOutput {
    /// Measure exactly the descriptor captured after a successful
    /// configured builder, rejecting a concurrent change during hashing.
    pub fn committed_observation(&mut self) -> io::Result<CommittedBuilderOutput> {
        let before = self.file.metadata()?;
        if self.identity != OutputIdentity::from_metadata(&before) {
            return Err(io::Error::other("completed artifact output changed before hashing"));
        }
        self.file.rewind()?;
        let mut reader = (&self.file).take(self.identity.size);
        let digest = blake3::Hasher::new().update_reader(&mut reader)?.finalize();
        if reader.limit() != 0 || self.identity != OutputIdentity::from_metadata(&self.file.metadata()?) {
            return Err(io::Error::other("completed artifact output changed during hashing"));
        }
        let observation = CommittedBuilderOutput { bytes: self.identity.size, digest: *digest.as_bytes() };
        self.observation = Some(observation.clone());
        Ok(observation)
    }

    fn verify_at(&self, directory: &GitDirectory, path: &Path) -> io::Result<()> {
        let current = directory.source(path).map_err(io::Error::other)?
            .ok_or_else(|| io::Error::other("completed artifact output disappeared"))?;
        if self.identity != OutputIdentity::from_metadata(&self.file.metadata()?)
            || self.identity != OutputIdentity::from_metadata(&current.metadata()?) {
            return Err(io::Error::other("completed artifact output changed before publication"));
        }
        Ok(())
    }
}

/// A reader's selected generation. Committed generations are retained by
/// this storage protocol; this handle is not a GC lease or a tool authority.
#[doc(hidden)]
pub struct SelectedArtifactGeneration {
    _directory: GitDirectory,
    manifest_path: PathBuf,
    manifest: ArtifactManifest,
    manifest_digest: blake3::Hash,
}

/// Keeps the selected generation available to a synchronous runner while
/// participating writers use the corresponding exclusive directory lock.
/// This is not inherited by arbitrary runners and does not protect against
/// changes by software that ignores the reservation.
#[doc(hidden)]
pub struct HeldSelectedArtifactRun<'a> {
    selected: &'a SelectedArtifactGeneration,
    _reservation: File,
}

impl HeldSelectedArtifactRun<'_> {
    pub fn manifest_path(&self) -> &Path { self.selected.manifest_path() }
}

impl SelectedArtifactGeneration {
    /// Resolve the controlled store's current pointer once. Ignore any next
    /// pointer update, then pass this generation's path to a controlled runner.
    /// The caller still validates source, configuration and runner identity.
    pub fn open(parent_path: &Path) -> io::Result<Option<Self>> {
        Self::open_pointer(parent_path, Path::new(MANIFEST), false).map(|item| item.map(|(selected, _)| selected))
    }

    /// A missing recomputable generation is a cold Build, not authority
    /// to execute an older artifact or to accept an unverified pointer.
    pub fn open_for_build(parent_path: &Path) -> io::Result<Option<Self>> {
        Self::open_pointer(parent_path, Path::new(MANIFEST), true).map(|item| item.map(|(selected, _)| selected))
    }

    /// A historical pointer is only a compiler-input candidate. Run must
    /// continue to use the current generation and its normal validation.
    pub fn open_compiler_history(parent_path: &Path, key: &blake3::Hash) -> io::Result<Option<Self>> {
        Self::open_pointer(parent_path, &compiler_history_name(key), false).map(|item| item.map(|(selected, _)| selected))
    }

    fn open_pointer(parent_path: &Path, name: &Path, allow_missing_generation: bool) -> io::Result<Option<(Self, Vec<u8>)>> {
        let file = open_parent(parent_path)?;
        let parent = GitDirectory::new(file).map_err(io::Error::other)?;
        let Some(pointer) = parent.source(name).map_err(io::Error::other)? else {
            return Ok(None);
        };
        let mut bytes = Vec::new();
        read_manifest_file(pointer, &mut bytes, ManifestLink::Current)?;
        let manifest: ArtifactManifest = serde_json::from_slice(&bytes).map_err(io::Error::other)?;
        let relative = manifest.executable.strip_prefix(parent_path).map_err(io::Error::other)?;
        let mut components = relative.components();
        let name = match (components.next(), components.next(), components.next()) {
            (Some(std::path::Component::Normal(name)), Some(std::path::Component::Normal(binary)), None)
                if binary == OUTPUT => name,
            _ => return Err(io::Error::other("current artifact pointer does not identify a generation")),
        };
        let id = name.to_str().and_then(|name| name.strip_prefix("build-"))
            .and_then(|value| uuid::Uuid::parse_str(value).ok())
            .filter(|id| id.get_version_num() == 7)
            .ok_or_else(|| io::Error::other("current artifact pointer has an invalid generation name"))?;
        if name != std::ffi::OsStr::new(&format!("build-{id}")) {
            return Err(io::Error::other("current artifact pointer has a noncanonical generation name"));
        }
        let Some(directory) = parent.directory(Path::new(name)).map_err(io::Error::other)? else {
            if allow_missing_generation { return Ok(None); }
            return Err(io::Error::other("current artifact generation is missing"));
        };
        let Some(mut generation) = directory.source(Path::new(MANIFEST)).map_err(io::Error::other)? else {
            if allow_missing_generation { return Ok(None); }
            return Err(io::Error::other("current artifact generation manifest is missing"));
        };
        require_manifest_file(&generation, ManifestLink::Retained)?;
        let differs = || io::Error::other("current artifact pointer differs from its generation manifest");
        let mut buffer = [0; 8192];
        for expected in bytes.chunks(buffer.len()) {
            let actual = &mut buffer[..expected.len()];
            if let Err(error) = generation.read_exact(actual) {
                return Err(if error.kind() == io::ErrorKind::UnexpectedEof { differs() } else { error });
            }
            if &*actual != expected { return Err(differs()); }
        }
        if generation.read(&mut buffer[..1])? != 0 { return Err(differs()); }
        Ok(Some((Self {
            _directory: directory,
            manifest_path: parent_path.join(name).join(MANIFEST),
            manifest, manifest_digest: blake3::hash(&bytes),
        }, bytes)))
    }

    /// Reuse compiler-owned LLVM only if its exact selection key and bytes
    /// match. This method never admits the generated executable to reuse.
    pub fn retained_compiler_partition(&self, key: &blake3::Hash) -> io::Result<Option<Vec<u8>>> {
        if self.compiler_partition_key()?.as_ref() != Some(key) { return Ok(None); }
        let Some(mut partition) = self._directory.source(Path::new("partition.ll")).map_err(io::Error::other)? else {
            return Ok(None);
        };
        let meta = partition.metadata()?;
        if meta.uid() != owner() || meta.nlink() != 1 { return Ok(None); }
        let mut bytes = Vec::new();
        partition.read_to_end(&mut bytes)?;
        if blake3::hash(&bytes).to_hex().as_str() != self.manifest.identity.llvm_input_identity {
            return Ok(None);
        }
        Ok(Some(bytes))
    }

    fn compiler_partition_key(&self) -> io::Result<Option<blake3::Hash>> {
        read_compiler_partition_key(&self._directory)
    }

    /// Hold a cache candidate only if a controlled producer recorded an
    /// independently recomputed key and the committed output still matches.
    /// The caller supplies provenance and current source authority: a receipt
    /// authenticates neither a toolchain nor a workspace selection.
    #[doc(hidden)]
    pub fn hold_for_cached_build(&self, key: &blake3::Hash) -> io::Result<Option<HeldSelectedArtifactRun<'_>>> {
        let Some(expected) = &self.manifest.committed_builder_output else { return Ok(None); };
        let Some(mut receipt) = self._directory.source(Path::new(CACHE_RECEIPT)).map_err(io::Error::other)?
            else { return Ok(None); };
        let metadata = receipt.metadata()?;
        if metadata.uid() != owner() || metadata.nlink() != 1 || metadata.len() != 64 {
            return Ok(None);
        }
        let mut bytes = [0; 64];
        receipt.read_exact(&mut bytes)?;
        if &bytes[..32] != key.as_bytes() || bytes[32..] != expected.digest { return Ok(None); }
        // Verify the output and committed generation manifest under shared custody.
        self.hold_for_run().map(Some)
    }

    /// A persisted receipt without owned output custody cannot authorize reuse.
    pub fn matches_cache_receipt(&self, key: &blake3::Hash) -> io::Result<bool> {
        self.hold_for_cached_build(key).map(|held| held.is_some())
    }

    /// Reserve the exact selected directory and verify outputs once just
    /// before handing the runner its ordinary on-disk manifest pathname.
    /// Parent publication does not require this generation's lock.
    #[doc(hidden)]
    pub fn hold_for_run(&self) -> io::Result<HeldSelectedArtifactRun<'_>> {
        let directory = self.generation_directory_path()?;
        // A fresh open file description, so dropping this lease cannot
        // release a reservation held by a different Run in this process.
        let lock = GitDirectory::open_absolute(directory)?;
        lock.lock_shared()?;
        self.require_generation_directory(lock.try_clone()?)?;
        if self.manifest.committed_builder_output.is_some() {
            self.verify_committed_builder_output()?;
        } else {
            self.require_generation_directory(GitDirectory::open_absolute(directory)?)?;
        }
        Ok(HeldSelectedArtifactRun { selected: self, _reservation: lock })
    }

    fn generation_directory_path(&self) -> io::Result<&Path> {
        self.manifest_path.parent().ok_or_else(|| io::Error::other("missing generation path"))
    }

    fn require_generation_directory(&self, file: File) -> io::Result<GitDirectory> {
        let current = GitDirectory::new(file).map_err(io::Error::other)?;
        if current != self._directory {
            return Err(io::Error::other("committed builder output directory changed"));
        }
        Ok(current)
    }

    /// Run's restart readback checks exact bytes in the selected owned
    /// generation. Older generations have no assertion to verify. This
    /// does not lock an external runner against unrelated namespace writes.
    pub fn verify_committed_builder_output(&self) -> io::Result<()> {
        let Some(expected) = &self.manifest.committed_builder_output else { return Ok(()); };
        let file = self._directory.source(Path::new(OUTPUT)).map_err(io::Error::other)?
            .ok_or_else(|| io::Error::other("committed builder output is missing"))?;
        let meta = file.metadata()?;
        if !meta.is_file() || meta.uid() != owner() || meta.nlink() != 1 || expected.bytes != meta.len() {
            return Err(io::Error::other("committed builder output custody changed"));
        }
        let mut output = StagedOutput { file, identity: OutputIdentity::from_metadata(&meta), observation: None };
        if output.committed_observation()?.ne(expected) {
            return Err(io::Error::other("committed builder output bytes changed"));
        }
        output.verify_at(&self._directory, Path::new(OUTPUT))?;
        let current = self.require_generation_directory(GitDirectory::open_absolute(self.generation_directory_path()?)?)?;
        let manifest = current.source(Path::new(MANIFEST)).map_err(io::Error::other)?
            .ok_or_else(|| io::Error::other("committed builder manifest is missing"))?;
        let mut bytes = Vec::new();
        read_manifest_file(manifest, &mut bytes, ManifestLink::Retained)?;
        if blake3::hash(&bytes) != self.manifest_digest {
            return Err(io::Error::other("committed builder manifest changed"));
        }
        Ok(())
    }

    pub fn manifest_path(&self) -> &Path { &self.manifest_path }

    pub fn manifest(&self) -> &ArtifactManifest { &self.manifest }
}

impl StagedArtifactGeneration {
    /// Open a preselected, owner-private directory exclusive to this service.
    /// Hold its cooperative writer reservation for this generation.
    pub fn create(parent_path: &Path) -> io::Result<Self> {
        let writer = open_parent(parent_path)?;
        writer.lock()?;
        let parent = GitDirectory::new(writer.try_clone()?).map_err(io::Error::other)?;
        let parent_descriptor = parent.descriptor_path()?;
        let name = PathBuf::from(format!("build-{}", uuid::Uuid::now_v7()));
        parent.mkdir_private(&name)?;
        let opened = (|| {
            let generation_writer = parent.open(&name).map_err(io::Error::other)?
                .ok_or_else(|| io::Error::other("new artifact generation is missing"))?;
            if !generation_writer.metadata()?.is_dir() {
                return Err(io::Error::other("new artifact generation is not a directory"));
            }
            generation_writer.lock()?;
            let dir = GitDirectory::new(generation_writer.try_clone()?).map_err(io::Error::other)?;
            if parent.directory(&name).map_err(io::Error::other)?.as_ref() != Some(&dir) {
                return Err(io::Error::other("artifact generation changed during reservation"));
            }
            let descriptor = dir.descriptor_path()?;
            Ok::<_, io::Error>((dir, descriptor, generation_writer))
        })();
        let (dir, descriptor, generation_writer) = match opened {
            Ok(opened) => opened,
            Err(error) => {
                let _ = parent.remove_empty_directory(&name);
                return Err(error);
            }
        };
        let stage = Self {
            parent, _writer: writer, _generation_writer: generation_writer, dir, descriptor, parent_descriptor,
            parent_path: parent_path.to_owned(), name, published: false, recorded_cache_receipt: false, recorded_compiler_partition: false, pending_pointer: None, publication: None, builder_inputs: None,
        };
        require_private(&fs::metadata(&stage.descriptor)?)?;
        Ok(stage)
    }

    pub fn output_dir(&self) -> PathBuf {
        self.parent_path.join(&self.name)
    }

    /// The controlled store must be a separate private directory within
    /// the selected project, not an alias of the project owner lock.
    pub fn is_workspace_subdirectory(&self, project: &Path) -> io::Result<bool> {
        let project_dir = GitDirectory::new(GitDirectory::open_absolute(project)?)
            .map_err(io::Error::other)?;
        let resolved_parent = self.parent_path.canonicalize()?;
        let current_parent = GitDirectory::new(GitDirectory::open_absolute(&self.parent_path)?)
            .map_err(io::Error::other)?;
        Ok(resolved_parent != project
            && resolved_parent.starts_with(project)
            && self.parent != project_dir
            && self.parent == current_parent)
    }

    /// Materialize the existing Builder ABI's two LLVM inputs in this held
    /// directory. The ordinary invocation still owns the pending manifest.
    /// This neither selects nor runs a driver.
    pub fn materialize_llvm_inputs(&self, partition: &[u8], runtime: &[u8]) -> io::Result<()> {
        write_new(&self.descriptor.join("partition.ll"), partition)?;
        write_new(&self.descriptor.join("runtime.ll"), runtime)
    }

    /// Create the direct builder ABI inputs through generation custody.
    /// Keep the exact inodes across the external tool invocation.
    #[doc(hidden)]
    pub fn materialize_owned_builder_inputs(
        &mut self, partition: &[u8], runtime: &[u8], manifest: &[u8],
    ) -> io::Result<()> {
        if self.builder_inputs.is_some() { return Err(io::Error::other("builder inputs already materialized")); }
        self.builder_inputs = Some(HeldBuilderInputs {
            partition: write_held_new(&self.descriptor.join("partition.ll"), partition)?,
            runtime: write_held_new(&self.descriptor.join("runtime.ll"), runtime)?,
            pending: Some(write_held_new(&self.descriptor.join("artifact-manifest.pending.json"), manifest)?),
        });
        self.verify_owned_builder_inputs()?;
        Ok(())
    }

    fn verify_owned_builder_inputs(&self) -> io::Result<()> {
        let Some(inputs) = &self.builder_inputs else { return Ok(()); };
        let verify = |held: &StagedOutput, name: &str| held.verify_at(&self.dir, Path::new(name))
            .map_err(|error| io::Error::other(format!("staged builder input {name} changed: {error}")));
        verify(&inputs.partition, "partition.ll")?;
        verify(&inputs.runtime, "runtime.ll")?;
        if let Some(pending) = &inputs.pending {
            verify(pending, "artifact-manifest.pending.json")?;
        }
        Ok(())
    }

    /// Only after successful return, exclude modified ABI inputs and
    /// retire the pending manifest from the held directory.
    #[doc(hidden)]
    pub fn finish_owned_builder_inputs(&mut self) -> io::Result<()> {
        self.verify_owned_builder_inputs()?;
        let inputs = self.builder_inputs.as_mut().ok_or_else(|| io::Error::other("missing held builder inputs"))?;
        if inputs.pending.is_none() { return Err(io::Error::other("builder inputs already finished")); }
        fs::remove_file(self.descriptor.join("artifact-manifest.pending.json"))?;
        inputs.pending = None;
        Ok(())
    }

    /// Record a compiler-owned result key, only after the external builder
    /// has returned. The caller verifies the source cut and the input bytes.
    pub fn record_compiler_partition(
        &mut self, key: &blake3::Hash, expected: &str,
    ) -> io::Result<bool> {
        let Some(file) = self.dir.source(Path::new("partition.ll")).map_err(io::Error::other)? else {
            return Ok(false);
        };
        let meta = file.metadata()?;
        if meta.uid() != owner() || meta.nlink() != 1
            || blake3::Hasher::new().update_reader(file)?.finalize().to_hex().as_str() != expected
        {
            return Ok(false);
        }
        write_new(&self.descriptor.join(COMPILER_PARTITION), key.as_bytes())?;
        self.recorded_compiler_partition = true;
        Ok(true)
    }

    /// Bind the already returned local builder output to the selected input
    /// key. Only the builder's caller can establish that input provenance.
    pub fn record_cache_receipt(&mut self, key: &blake3::Hash) -> io::Result<()> {
        let binary = self.dir.source(Path::new(OUTPUT)).map_err(io::Error::other)?
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "artifact generation has no executable"))?;
        let metadata = binary.metadata()?;
        if metadata.uid() != owner() || metadata.nlink() != 1 {
            return Err(io::Error::other("expected an artifact owned only by this generation"));
        }
        let digest = blake3::Hasher::new().update_reader(binary)?.finalize();
        let mut bytes = [0; 64];
        bytes[..32].copy_from_slice(key.as_bytes());
        bytes[32..].copy_from_slice(digest.as_bytes());
        write_new(&self.descriptor.join(CACHE_RECEIPT), &bytes)?;
        self.recorded_cache_receipt = true;
        Ok(())
    }

    pub fn capture_output(&self) -> io::Result<StagedOutput> {
        let file = self.dir.source(Path::new(OUTPUT)).map_err(io::Error::other)?
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "artifact generation has no executable"))?;
        let identity = OutputIdentity::from_metadata(&file.metadata()?);
        if identity.uid != owner() || identity.links != 1 {
            return Err(io::Error::other("expected an artifact owned only by this generation"));
        }
        Ok(StagedOutput { file, identity, observation: None })
    }

    pub fn prepare(self, manifest: &ArtifactManifest) -> io::Result<PreparedArtifactGeneration> {
        let output = self.capture_output()?;
        self.prepare_with_output(manifest, output)
    }

    /// Carry the completed output descriptor through pointer preparation.
    pub fn prepare_with_output(mut self, manifest: &ArtifactManifest, output: StagedOutput) -> io::Result<PreparedArtifactGeneration> {
        if manifest.executable != self.output_dir().join(OUTPUT) {
            return Err(io::Error::other("artifact executable path does not match its reservation"));
        }
        self.verify_owned_builder_inputs()?;
        if self.builder_inputs.as_ref().is_some_and(|inputs| inputs.pending.is_some()) {
            return Err(io::Error::other("builder did not finish its held inputs"));
        }
        output.verify_at(&self.dir, Path::new(OUTPUT))?;
        if output.observation != manifest.committed_builder_output {
            return Err(io::Error::other("artifact manifest does not match the held builder observation"));
        }
        if !self.recorded_cache_receipt {
            match fs::remove_file(self.descriptor.join(CACHE_RECEIPT)) {
                Ok(()) => {}
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => return Err(error),
            }
        }
        if !self.recorded_compiler_partition {
            match fs::remove_file(self.descriptor.join(COMPILER_PARTITION)) {
                Ok(()) => {}
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => return Err(error),
            }
        }
        let bytes = serde_json::to_vec_pretty(manifest).map_err(io::Error::other)?;
        let manifest = write_held_new(&self.descriptor.join(MANIFEST), &bytes)?;
        let pointer = self.parent_descriptor.join(self.name.with_extension("manifest"));
        let file = open_new(&pointer)?;
        // Arm rollback immediately after successful exclusive creation, even
        // when writing or reading metadata subsequently fails.
        self.pending_pointer = Some(pointer);
        let pointer = fill_held(file, &bytes)?;
        self.publication = Some(HeldPublication { manifest, pointer });
        Ok(PreparedArtifactGeneration(self, output))
    }
}

fn read_compiler_partition_key(directory: &GitDirectory) -> io::Result<Option<blake3::Hash>> {
    let Some(mut file) = directory.source(Path::new(COMPILER_PARTITION)).map_err(io::Error::other)? else {
        return Ok(None);
    };
    let metadata = file.metadata()?;
    if metadata.uid() != owner() || metadata.nlink() != 1 || metadata.len() != 32 { return Ok(None); }
    let mut bytes = [0; 32];
    file.read_exact(&mut bytes)?;
    Ok(Some(blake3::Hash::from(bytes)))
}

fn compiler_history_name(key: &blake3::Hash) -> PathBuf {
    PathBuf::from(format!("compiler-history-{}", key.to_hex()))
}

impl StagedArtifactGeneration {
    // Called while the writer reservation is held, before replacing the
    // current pointer. Only generations witnessed as current enter history.
    // Cache failure is a miss, not a reason to deny a fresh publication.
    fn archive_current_compiler_pointer(&self) -> io::Result<()> {
        let Some((current, bytes)) = SelectedArtifactGeneration::open_pointer(&self.parent_path, Path::new(MANIFEST), true)?
            else { return Ok(()); };
        let Some(key) = current.compiler_partition_key()? else { return Ok(()); };
        // The successor itself will serve the same key on the hot path.
        if read_compiler_partition_key(&self.dir)?.as_ref() == Some(&key) {
            return Ok(());
        }
        let pending = self.parent_descriptor.join(self.name.with_extension("history"));
        let name = self.parent_descriptor.join(compiler_history_name(&key));
        let created = open_new(&pending)?;
        let result = (|| {
            fill_held(created, &bytes)?;
            fs::rename(&pending, &name)
        })();
        if result.is_err() { let _ = fs::remove_file(&pending); }
        result
    }
}

impl PreparedArtifactGeneration {
    /// The caller holds its final selected source/configuration reservation
    /// around this short cut. Return the specific generation manifest, not
    /// the mutable current path. Atomic replacement, not crash durability.
    pub fn publish(self) -> io::Result<PathBuf> {
        let mut stage = self.0;
        let current_parent = GitDirectory::new(GitDirectory::open_absolute(&stage.parent_path)?)
            .map_err(io::Error::other)?;
        if current_parent != stage.parent
            || stage.parent.directory(&stage.name).map_err(io::Error::other)?.as_ref() != Some(&stage.dir)
        {
            return Err(io::Error::other("artifact generation path does not match its reservation"));
        }
        let generation_path = stage.output_dir().join(MANIFEST);
        let pointer = stage.pending_pointer.as_ref().expect("prepared generation pointer");
        stage.verify_owned_builder_inputs()?;
        let publication = stage.publication.as_ref().expect("held publication files");
        publication.manifest.verify_at(&stage.dir, Path::new(MANIFEST))
            .map_err(|error| io::Error::other(format!("prepared generation manifest changed: {error}")))?;
        publication.pointer.verify_at(&stage.parent, &stage.name.with_extension("manifest"))
            .map_err(|error| io::Error::other(format!("prepared generation pointer changed: {error}")))?;
        self.1.verify_at(&stage.dir, Path::new(OUTPUT))?;
        let _ = stage.archive_current_compiler_pointer();
        fs::rename(pointer, stage.parent_descriptor.join(MANIFEST))?;
        // No operations that can fail after visibility.
        stage.published = true;
        Ok(generation_path)
    }
}

impl Drop for StagedArtifactGeneration {
    fn drop(&mut self) {
        if self.published {
            return;
        }
        if let Some(pointer) = &self.pending_pointer {
            let _ = fs::remove_file(pointer);
        }
        // Only the controlled contract's reserved files, not arbitrary
        // scratch contents or a replacement directory.
        for name in STAGE_FILES {
            let _ = fs::remove_file(self.descriptor.join(name));
        }
        if self.parent.directory(&self.name).ok().flatten().as_ref() == Some(&self.dir) {
            let _ = self.parent.remove_empty_directory(&self.name);
        }
    }
}

fn open_parent(path: &Path) -> io::Result<File> {
    if !path.is_absolute() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "artifact generation parent must be absolute"));
    }
    let file = GitDirectory::open_absolute(path)?;
    require_private(&file.metadata()?)?;
    Ok(file)
}

enum ManifestLink { Current, Retained }

fn read_manifest_file(mut file: File, bytes: &mut Vec<u8>, link: ManifestLink) -> io::Result<()> {
    require_manifest_file(&file, link)?;
    file.read_to_end(bytes)?;
    Ok(())
}

fn require_manifest_file(file: &File, link: ManifestLink) -> io::Result<()> {
    let meta = file.metadata()?;
    let valid_links = match link {
        // A concurrent committed selection can unlink the old current
        // pointer while its open descriptor still supplies the old bytes.
        ManifestLink::Current => meta.nlink() <= 1,
        ManifestLink::Retained => meta.nlink() == 1,
    };
    if meta.uid() != owner() || !valid_links {
        return Err(io::Error::other("expected a manifest owned only by this artifact store"));
    }
    Ok(())
}

fn write_new(path: &Path, bytes: &[u8]) -> io::Result<()> {
    OpenOptions::new().write(true).create_new(true).mode(0o600)
        .custom_flags(libc::O_NOFOLLOW).open(path)?.write_all(bytes)
}

fn open_new(path: &Path) -> io::Result<File> {
    OpenOptions::new().read(true).write(true).create_new(true).mode(0o600)
        .custom_flags(libc::O_NOFOLLOW).open(path)
}

fn write_held_new(path: &Path, bytes: &[u8]) -> io::Result<StagedOutput> {
    fill_held(open_new(path)?, bytes)
}

fn fill_held(mut file: File, bytes: &[u8]) -> io::Result<StagedOutput> {
    file.write_all(bytes)?;
    let identity = OutputIdentity::from_metadata(&file.metadata()?);
    if identity.uid != owner() || identity.links != 1 || identity.size != bytes.len() as u64 {
        return Err(io::Error::other("written file lost generation custody"));
    }
    Ok(StagedOutput { file, identity, observation: None })
}

fn owner() -> u32 {
    // SAFETY: the effective UID syscall takes no argument.
    unsafe { libc::geteuid() }
}

fn require_private(meta: &Metadata) -> io::Result<()> {
    if meta.is_dir() && meta.uid() == owner() && meta.mode() & 0o777 == 0o700 {
        Ok(())
    } else {
        Err(io::Error::new(io::ErrorKind::PermissionDenied, "artifact generation requires an owner-private 0700 directory"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{load_artifact_manifest, ArtifactIdentity};
    use std::os::unix::fs::DirBuilderExt;

    struct Scratch(PathBuf);

    impl Scratch {
        fn new() -> Self {
            let path = std::env::temp_dir().join(format!("wosy-generation-{}", uuid::Uuid::now_v7()));
            fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
            Self(path)
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn manifest(stage: &StagedArtifactGeneration, revision: &str) -> ArtifactManifest {
        ArtifactManifest {
            identity: ArtifactIdentity {
                source_identity: revision.to_owned(),
                configuration_identity: "fixture".into(),
                artifact_identity: "fixture".into(),
                backend: "llvm".into(),
                output: "wasm-wasip1".into(),
                builder_identity: "fixture".into(),
                runner_identity: "fixture".into(),
                llvm_input_identity: revision.to_owned(),
                compiler_identity: "fixture".into(),
                llvm_identity: "fixture".into(),
                builder_toolchain_identity: "fixture".into(),
            },
            executable: stage.output_dir().join(OUTPUT),
            source_observations: Vec::new(),
            comptime: None,
            committed_builder_output: None,
        }
    }

    #[test]
    fn publication_refuses_either_changed_manifest_without_advancing_selection() {
        let scratch = Scratch::new();
        let first = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let before = manifest(&first, "before");
        fs::write(&before.executable, b"original").unwrap();
        let baseline = first.prepare(&before).unwrap().publish().unwrap();
        let current = scratch.0.join(MANIFEST);
        let previous = fs::read(&current).unwrap();
        for pointer in [false, true] {
            let candidate = StagedArtifactGeneration::create(&scratch.0).unwrap();
            let next = manifest(&candidate, "candidate");
            fs::write(&next.executable, b"candidate").unwrap();
            let manifest_path = candidate.output_dir().join(MANIFEST);
            let pointer_path = scratch.0.join(candidate.name.with_extension("manifest"));
            let dir = candidate.output_dir();
            let prepared = candidate.prepare(&next).unwrap();
            if pointer {
                let bytes = fs::read(&pointer_path).unwrap();
                let replacement = scratch.0.join("replacement");
                fs::write(&replacement, bytes).unwrap();
                fs::rename(replacement, &pointer_path).unwrap();
            } else {
                // Preserve the inode and file length; the change still invalidates custody.
                let mut file = OpenOptions::new().write(true).open(&manifest_path).unwrap();
                file.write_all(b"x").unwrap();
            }
            let error = prepared.publish().unwrap_err();
            assert!(error.to_string().contains(if pointer { "prepared generation pointer changed" }
                else { "prepared generation manifest changed" }), "{error}");
            assert_eq!(fs::read(&current).unwrap(), previous);
            assert_eq!(SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap().manifest_path(), baseline);
            assert!(!dir.exists());
            assert!(!pointer_path.exists());
        }
        let next = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let after = manifest(&next, "after");
        fs::write(&after.executable, b"recovered").unwrap();
        let recovered = next.prepare(&after).unwrap().publish().unwrap();
        assert_eq!(SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap().manifest_path(), recovered);
        assert_eq!(fs::read(before.executable).unwrap(), b"original");
    }

    #[test]
    fn shared_run_lease_blocks_exclusive_writer_for_selected_generation_only() {
        let scratch = Scratch::new();
        let initial = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let first = manifest(&initial, "legacy");
        fs::write(&first.executable, b"one").unwrap();
        initial.prepare(&first).unwrap().publish().unwrap();
        let selected = SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap();

        let a = selected.hold_for_run().unwrap();
        let b = selected.hold_for_run().unwrap();
        let contender = GitDirectory::open_absolute(a.manifest_path().parent().unwrap()).unwrap();
        assert!(matches!(contender.try_lock(), Err(std::fs::TryLockError::WouldBlock)));
        drop(a);
        assert!(matches!(contender.try_lock(), Err(std::fs::TryLockError::WouldBlock)));

        let next = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let candidate = manifest(&next, "next");
        fs::write(&candidate.executable, b"two").unwrap();
        let next_path = next.prepare(&candidate).unwrap().publish().unwrap();
        assert_ne!(b.manifest_path(), next_path);
        assert!(matches!(contender.try_lock(), Err(std::fs::TryLockError::WouldBlock)));
        drop(b);
        contender.try_lock().unwrap();
    }

    #[test]
    fn committed_run_observation_rejects_foreign_receipt_and_late_mutation() {
        let scratch = Scratch::new();
        let initial = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let mut first = manifest(&initial, "valid");
        fs::write(&first.executable, b"stable").unwrap();
        let mut output = initial.capture_output().unwrap();
        first.committed_builder_output = Some(output.committed_observation().unwrap());
        let previous = initial.prepare_with_output(&first, output).unwrap().publish().unwrap();
        SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap().verify_committed_builder_output().unwrap();

        let invalid = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let mut forged = manifest(&invalid, "foreign");
        fs::write(&forged.executable, b"forged").unwrap();
        let mut output = invalid.capture_output().unwrap();
        output.committed_observation().unwrap();
        forged.committed_builder_output = first.committed_builder_output.clone();
        assert!(invalid.prepare_with_output(&forged, output).is_err());

        let pending = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let mut stale = manifest(&pending, "late-edit");
        fs::write(&stale.executable, b"before").unwrap();
        let mut output = pending.capture_output().unwrap();
        stale.committed_builder_output = Some(output.committed_observation().unwrap());
        let prepared = pending.prepare_with_output(&stale, output).unwrap();
        fs::write(&stale.executable, b"edited").unwrap();
        assert!(prepared.publish().is_err());
        let selected = SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap();
        assert_eq!(selected.manifest_path(), previous);
        selected.verify_committed_builder_output().unwrap();
    }

    #[test]
    fn cache_receipt_requires_committed_output_and_retains_the_verified_generation() {
        let scratch = Scratch::new();
        let expected = blake3::hash(b"independently selected fixture tool and inputs");
        let wrong = blake3::hash(b"changed toolchain");
        let mut stage = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let mut current = manifest(&stage, "opaque");
        fs::write(&current.executable, b"opaque output").unwrap();
        let mut output = stage.capture_output().unwrap();
        current.committed_builder_output = Some(output.committed_observation().unwrap());
        stage.prepare_with_output(&current, output).unwrap().publish().unwrap();
        let opaque = SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap();
        assert!(opaque.hold_for_cached_build(&expected).unwrap().is_none());

        stage = StagedArtifactGeneration::create(&scratch.0).unwrap();
        current = manifest(&stage, "controlled fixture");
        fs::write(&current.executable, b"controlled output").unwrap();
        stage.record_cache_receipt(&expected).unwrap();
        let output = stage.capture_output().unwrap();
        stage.prepare_with_output(&current, output).unwrap().publish().unwrap();
        let uncommitted = SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap();
        assert!(uncommitted.hold_for_cached_build(&expected).unwrap().is_none(),
            "receipts from an uncommitted legacy generation do not qualify");

        stage = StagedArtifactGeneration::create(&scratch.0).unwrap();
        current = manifest(&stage, "approved fixture");
        fs::write(&current.executable, b"controlled output").unwrap();
        stage.record_cache_receipt(&expected).unwrap();
        let mut output = stage.capture_output().unwrap();
        current.committed_builder_output = Some(output.committed_observation().unwrap());
        let approved = stage.prepare_with_output(&current, output).unwrap().publish().unwrap();
        let selected = SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap();
        assert!(selected.hold_for_cached_build(&wrong).unwrap().is_none());
        let held = selected.hold_for_cached_build(&expected).unwrap().expect("exact cached binary");
        assert_eq!(held.manifest_path(), approved);
        let contender = GitDirectory::open_absolute(approved.parent().unwrap()).unwrap();
        assert!(matches!(contender.try_lock(), Err(std::fs::TryLockError::WouldBlock)));
        drop(held);

        fs::write(&current.executable, b"substitute bytes!").unwrap();
        assert!(selected.hold_for_cached_build(&expected).is_err());
        assert_eq!(SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap().manifest_path(), approved,
            "refusing corrupted bytes never publishes a fallback");
    }

    #[test]
    fn materializes_exact_llvm_inputs_without_pending_manifest_or_publication() {
        let scratch = Scratch::new();
        let stage = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let output = stage.output_dir();
        assert!(!stage.is_workspace_subdirectory(&scratch.0).unwrap());
        stage.materialize_llvm_inputs(b"partition bytes", b"runtime bytes").unwrap();
        assert_eq!(fs::read(output.join("partition.ll")).unwrap(), b"partition bytes");
        assert_eq!(fs::read(output.join("runtime.ll")).unwrap(), b"runtime bytes");
        assert_eq!(stage.materialize_llvm_inputs(b"other", b"other").unwrap_err().kind(), io::ErrorKind::AlreadyExists);
        assert_eq!(fs::read(output.join("partition.ll")).unwrap(), b"partition bytes");
        assert!(!output.join("artifact-manifest.pending.json").exists());
        assert!(!scratch.0.join(MANIFEST).exists());
        drop(stage);
        assert!(!output.exists());
    }

    #[test]
    fn atomic_pointer_keeps_old_generation_and_discards_unpublished_candidate() {
        let scratch = Scratch::new();
        let pointer = scratch.0.join(MANIFEST);
        let one = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let first = manifest(&one, "first");
        fs::write(&first.executable, b"first fixture output").unwrap();
        let prepared = one.prepare(&first).unwrap();
        assert!(!pointer.exists());
        assert!(SelectedArtifactGeneration::open(&scratch.0).unwrap().is_none());
        let old_path = prepared.publish().unwrap();
        let first_selection = SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap();
        assert_eq!(first_selection.manifest_path(), old_path);
        assert_eq!(first_selection.manifest(), &first);
        let old_bytes = fs::read(&pointer).unwrap();
        assert_eq!(load_artifact_manifest(&old_path).unwrap(), first);
        assert_eq!(fs::read(&old_path).unwrap(), old_bytes);
        let mut old_reader = File::open(&first.executable).unwrap();

        let discarded = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let failed = manifest(&discarded, "failed");
        assert_eq!(discarded.prepare(&failed).err().unwrap().kind(), io::ErrorKind::NotFound);
        assert!(!failed.executable.parent().unwrap().exists());
        assert_eq!(fs::read(&pointer).unwrap(), old_bytes);

        let abandoned = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let stale = manifest(&abandoned, "stale");
        fs::write(&stale.executable, b"unselected").unwrap();
        drop(abandoned.prepare(&stale).unwrap());
        assert!(!stale.executable.parent().unwrap().exists());
        assert_eq!(fs::read(&pointer).unwrap(), old_bytes);

        let two = StagedArtifactGeneration::create(&scratch.0).unwrap();
        let next = manifest(&two, "next");
        fs::write(&next.executable, b"second fixture output").unwrap();
        let prepared = two.prepare(&next).unwrap();
        assert_eq!(fs::read(&pointer).unwrap(), old_bytes);
        let opened_pointer = File::open(&pointer).unwrap();
        assert_eq!(opened_pointer.metadata().unwrap().nlink(), 1);
        let new_path = prepared.publish().unwrap();
        assert_eq!(opened_pointer.metadata().unwrap().nlink(), 0);
        let mut held_bytes = Vec::new();
        read_manifest_file(opened_pointer, &mut held_bytes, ManifestLink::Current).unwrap();
        assert_eq!(held_bytes, old_bytes);
        assert_ne!(old_path, new_path);
        assert_eq!(load_artifact_manifest(&pointer).unwrap(), next);
        let next_selection = SelectedArtifactGeneration::open(&scratch.0).unwrap().unwrap();
        assert_eq!(next_selection.manifest_path(), new_path);
        assert_eq!(next_selection.manifest(), &next);
        assert_eq!(first_selection.manifest_path(), old_path);
        assert_eq!(first_selection.manifest(), &first);
        assert_eq!(load_artifact_manifest(&old_path).unwrap(), first);
        let mut old_output = Vec::new();
        old_reader.read_to_end(&mut old_output).unwrap();
        assert_eq!(old_output, b"first fixture output");
        assert_eq!(fs::read(&first.executable).unwrap(), old_output);
    }
}
