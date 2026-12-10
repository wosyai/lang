//! Startup of one local persisted cache. A transport supervisor owns the
//! endpoint and session credential policy. This opens and reconciles storage
//! before the first request; no old process's job leases are carried forward.
use crate::{
    graph::{CasStore, Collection, Error, GraphStore},
    resources::{Limits, StoragePool},
};
use std::{io, path::Path, sync::Arc, time::{Duration, Instant}};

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

pub struct MaintenancePolicy {
    pub now_unix_millis: u64,
    pub graph_record_budget: usize,
    pub blob_deletion_budget: usize,
    pub blob_scan_budget: usize,
    pub worker_budget_bytes: usize,
    /// The host has checked space for temporary LSM output. Do not schedule
    /// this as an ordinary foreground compilation step.
    pub permit_physical_compaction: bool,
}

pub struct MaintenanceReport {
    pub graph: Collection,
    pub blobs_reclaimed: usize,
    pub compacted: bool,
    pub elapsed: Duration,
}

impl LocalCache {
    pub async fn try_maintenance(&self, policy: MaintenancePolicy) -> Result<Option<MaintenanceReport>, Error> {
        let graph = Arc::clone(&self.graph);
        let cas = Arc::clone(&self.cas);
        let mut held = None;
        let Some(task) = self.storage.submit(policy.worker_budget_bytes, &mut held, true, move || async move {
            let started = Instant::now();
            let completed = async {
                let collected = graph.collect_graph(policy.now_unix_millis, policy.graph_record_budget).await?;
                let blobs_reclaimed = graph.collect_cas(
                    &cas, policy.blob_deletion_budget, policy.blob_scan_budget,
                ).await?;
                let compacted = policy.permit_physical_compaction && matches!(
                    collected, Collection::Swept { nodes_reclaimed: 1.., .. },
                );
                if compacted { graph.compact_retired_records()?; }
                Ok::<_, Error>(MaintenanceReport {
                    graph: collected, blobs_reclaimed, compacted, elapsed: started.elapsed(),
                })
            }.await;
            (completed, crate::resources::RetainedBudget::Release)
        })? else { return Ok(None); };
        let (result, _) = task.await;
        result.map(Some)
    }

    pub async fn start(root: &Path, settings: Settings, now_unix_millis: u64) -> Result<Self, Error> {
        if !root.is_absolute() {
            return Err(Error::Invalid("local daemon cache directory must be resolved"));
        }
        let storage = StoragePool::install(settings.worker_limits)?;
        let root = root.to_path_buf();
        let mut held = None;
        let Some(task) = storage.submit(settings.startup_budget_bytes, &mut held, true, move || async move {
            let ready = async {
                private_directory(&root)?;
                let graph = GraphStore::open(
                    &root.join("graph"), settings.block_cache_bytes, settings.memtable_bytes,
                ).await?;
                let cas = CasStore::open(&root.join("cas"), &graph)?;
                let changed = graph.recover_jobs(now_unix_millis).await?;
                Ok::<_, Error>((Arc::new(graph), Arc::new(cas), changed))
            }.await;
            (ready, crate::resources::RetainedBudget::Release)
        })? else { return Err(Error::Invalid("daemon startup exceeds configured storage budget")); };
        let (result, _) = task.await;
        let (graph, cas, restored_job_changes) = result?;
        Ok(Self { graph, cas, storage, restored_job_changes })
    }
}

pub(crate) fn private_directory(path: &Path) -> io::Result<()> {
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
