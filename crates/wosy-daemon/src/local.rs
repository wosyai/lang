//! Startup of one local persisted cache. A transport supervisor owns the
//! endpoint and session credential policy. This opens and reconciles storage
//! before the first request; no old process's job leases are carried forward.
use crate::{
    graph::{CasStore, Error, GraphStore},
    resources::{Limits, StoragePool},
};
use std::{io, path::Path, sync::Arc};

pub struct Settings {
    pub block_cache_bytes: u64,
    pub memtable_bytes: usize,
    pub startup_budget_bytes: usize,
    pub worker_limits: Limits,
}

pub struct LocalCache {
    pub graph: Arc<GraphStore>,
    pub cas: Arc<CasStore>,
    pub storage: StoragePool,
    pub restored_job_changes: usize,
}

impl LocalCache {
    pub async fn start(root: &Path, settings: Settings, now_unix_millis: u64) -> Result<Self, Error> {
        if !root.is_absolute() {
            return Err(Error::Invalid("local daemon cache directory must be resolved"));
        }
        let storage = StoragePool::install(settings.worker_limits)?;
        let root = root.to_path_buf();
        let mut held = None;
        let Some(task) = storage.submit(settings.startup_budget_bytes, &mut held, move || async move {
            let ready = async {
                private_directory(&root)?;
                let graph = GraphStore::open(
                    &root.join("graph"), settings.block_cache_bytes, settings.memtable_bytes,
                ).await?;
                let cas = CasStore::open(&root.join("cas"), &graph)?;
                let retained = graph.retained_roots(now_unix_millis)?;
                let changed = graph.recover_jobs(&retained).await?;
                Ok::<_, Error>((Arc::new(graph), Arc::new(cas), changed))
            }.await;
            (ready, false)
        })? else { return Err(Error::Invalid("daemon startup exceeds configured storage budget")); };
        let (result, _) = task.await;
        let (graph, cas, restored_job_changes) = result?;
        Ok(Self { graph, cas, storage, restored_job_changes })
    }
}

fn private_directory(path: &Path) -> io::Result<()> {
    let mut builder = std::fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(path)?;
    let metadata = std::fs::symlink_metadata(path)?;
    if !metadata.file_type().is_dir() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "daemon cache root is not a real directory"));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if metadata.permissions().mode() & 0o077 != 0 {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, "daemon cache directory is accessible to other users"));
        }
    }
    Ok(())
}
