//! The ordinary local cache surface. It operates on activated semantic
//! snapshots only; there is no Build, Check, or source-only pin fallback.

use super::CacheCommand;
use std::{env, fs, io::{self, Write}};
use wosy_cli::{local_build_daemon::SourceStoreCustody, source_recovery::ClientSourceLimits,
    source_state::{AcknowledgedSourceGeneration, SqliteSourceState}};
use wosy_daemon::{SemanticPinKey, SemanticPinReflection};
use wosy_protocol::SemanticSnapshotRoot;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;

pub(super) fn run(command: CacheCommand) -> Result<()> {
    let root = wosy_project::discover_root(&env::current_dir()?)?.canonicalize()?;
    if matches!(command, CacheCommand::List) {
        let pins = SqliteSourceState::readonly_semantic_pins(&root)?;
        let mut out = io::stdout().lock();
        for pin in pins {
            let name = match &pin.key {
                SemanticPinKey::Named(name) => format!("named {name}"),
                SemanticPinKey::LatestCompiledBranch(reference) => format!("branch {reference}"),
                SemanticPinKey::DirtyWorktree => "worktree dirty".to_owned(),
            };
            writeln!(out, "{} {} {} {}", name, pin.target, pin.profile, pin.snapshot.hex())?;
        }
        return Ok(());
    }

    // Invalid operation on a project without a selected root must not
    // initialize a cache merely to report the missing selection.
    match fs::symlink_metadata(root.join(".wosy/client.sqlite")) {
        Ok(metadata) if metadata.is_file() => {}
        Ok(_) => return Err("invalid local semantic cache database".into()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => return match command {
            CacheCommand::Pin { .. } => Err("no active semantic SnapshotRoot to pin".into()),
            CacheCommand::Unpin { .. } => Err("no named semantic pin with that name".into()),
            CacheCommand::List => unreachable!("list is read-only"),
        },
        Err(error) => return Err(error.into()),
    }
    let custody = SourceStoreCustody::try_acquire(&root)?
        .ok_or("local semantic cache is busy; retry the command")?;
    let mut client = SqliteSourceState::open(&root, ClientSourceLimits {
        nodes: usize::MAX, encoded_bytes: usize::MAX,
    })?;
    enum Mutation {
        Pin { name: String, source: AcknowledgedSourceGeneration, profile: String, snapshot: SemanticSnapshotRoot },
        Unpin { name: String, generation: i64 },
    }
    let mutation = match command {
        CacheCommand::Pin { name } => {
            let (source, profile, snapshot) = client.capture_current_semantic_selection()?
                .ok_or("no active semantic SnapshotRoot to pin")?;
            Mutation::Pin { name, source, profile, snapshot }
        }
        CacheCommand::Unpin { name } => {
            let generation = client.read_named_semantic_generation(&name)?
                .ok_or("no named semantic pin with that name")?;
            Mutation::Unpin { name, generation }
        }
        CacheCommand::List => unreachable!("list is read-only"),
    };
    match fs::symlink_metadata(custody.store_path()) {
        Ok(metadata) if metadata.is_dir() => {}
        Ok(_) => return Err("invalid local daemon graph path".into()),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            return Err("the retained local daemon graph is missing".into());
        }
        Err(error) => return Err(error.into()),
    }
    let runtime = tokio::runtime::Builder::new_current_thread().enable_time().build()?;
    runtime.block_on(async {
        let store = custody.open_store()?;
        let result: Result<()> = async {
            let intent = match mutation {
                Mutation::Pin { name, source, profile, snapshot } => {
                    if store.read_semantic_snapshot(snapshot)?.is_none() {
                        return Err("the selected semantic SnapshotRoot is not retained by the local daemon".into());
                    }
                    client.retain_current_named_semantic_selection(&source, &profile, snapshot, &name)?
                        .ok_or("the current semantic SnapshotRoot changed before the pin")?
                }
                Mutation::Unpin { name, generation } => {
                    client.release_named_semantic_selection(&name, generation)?
                        .ok_or("the named semantic pin changed before release")?
                }
            };
            match store.reflect_semantic_pin(&intent).await? {
                SemanticPinReflection::Durable => Ok(()),
                SemanticPinReflection::MissingSnapshot => Err("semantic pin was not reflected: snapshot is missing".into()),
                SemanticPinReflection::Superseded => Err("semantic pin was superseded by a newer local intent".into()),
                SemanticPinReflection::RetryAfterConflict => Err("semantic pin has a pending reflection after a storage conflict".into()),
            }
        }.await;
        let close = store.close().await;
        result?;
        close?;
        Ok(())
    })
}
