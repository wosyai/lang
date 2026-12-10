//! Client-owned revision state, synchronization and pending publications.
//! Compiler facts and derivations never enter this database.

use rusqlite::{params, Connection, OptionalExtension, TransactionBehavior};
use std::{path::Path, time::Duration};
use uuid::Uuid;

const SCHEMA: &str = "
CREATE TABLE IF NOT EXISTS incremental_worktree_v1 (
    name TEXT PRIMARY KEY,
    lineage TEXT NOT NULL UNIQUE,
    event INTEGER NOT NULL,
    input BLOB NOT NULL,
    executable BLOB NOT NULL,
    annotations BLOB NOT NULL,
    daemon_root BLOB,
    delta_base BLOB,
    CHECK (event > 0)
);
CREATE TABLE IF NOT EXISTS incremental_base_lease_v1 (
    workspace TEXT PRIMARY KEY,
    root BLOB NOT NULL,
    lease BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS incremental_pending_v1 (
    id BLOB PRIMARY KEY,
    worktree TEXT NOT NULL,
    lineage TEXT NOT NULL,
    event INTEGER NOT NULL,
    manifest BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS incremental_branch_root_v1 (
    branch TEXT PRIMARY KEY,
    root BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS incremental_dirty_root_v1 (
    worktree TEXT PRIMARY KEY,
    root BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS incremental_file_base_v3 (
    workspace TEXT NOT NULL,
    package BLOB NOT NULL,
    path TEXT NOT NULL,
    executable BLOB NOT NULL,
    annotations BLOB NOT NULL,
    statements INTEGER NOT NULL CHECK(statements >= 0),
    raw_content BLOB NOT NULL,
    syntax_context BLOB NOT NULL,
    PRIMARY KEY (workspace, package, path)
);
CREATE TABLE IF NOT EXISTS incremental_observed_revision_v1 (
    workspace TEXT PRIMARY KEY,
    lineage TEXT NOT NULL,
    event INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS incremental_observed_file_v1 (
    workspace TEXT NOT NULL,
    package BLOB NOT NULL,
    path TEXT NOT NULL,
    executable BLOB NOT NULL,
    annotations BLOB NOT NULL,
    statements INTEGER NOT NULL CHECK(statements >= 0),
    raw_content BLOB NOT NULL,
    syntax_context BLOB NOT NULL,
    PRIMARY KEY(workspace,package,path)
);
CREATE TABLE IF NOT EXISTS incremental_build_candidate_v1 (
    worktree TEXT PRIMARY KEY,
    lineage TEXT NOT NULL,
    event INTEGER NOT NULL,
    root BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS incremental_target_manifest_v1 (
    worktree TEXT PRIMARY KEY,
    lineage TEXT NOT NULL,
    event INTEGER NOT NULL,
    root BLOB NOT NULL,
    manifest BLOB NOT NULL
);
CREATE TABLE IF NOT EXISTS incremental_build_member_v1 (
    worktree TEXT NOT NULL,
    variant BLOB NOT NULL,
    graph_key BLOB NOT NULL,
    codegen BLOB NOT NULL,
    partition BLOB NOT NULL,
    PRIMARY KEY(worktree,variant)
);
CREATE TABLE IF NOT EXISTS incremental_artifact_v2 (
    worktree TEXT NOT NULL,
    variant BLOB NOT NULL,
    lineage TEXT NOT NULL,
    event INTEGER NOT NULL,
    graph_key BLOB NOT NULL,
    codegen BLOB NOT NULL,
    partition BLOB NOT NULL,
    binary BLOB NOT NULL,
    PRIMARY KEY(worktree,variant)
);
CREATE TABLE IF NOT EXISTS incremental_explicit_pin_v1 (
    name TEXT PRIMARY KEY,
    root BLOB NOT NULL
);
";

pub type Identity = [u8; 32];

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceRoots {
    /// Includes all effective inputs (not just source bytes).
    pub input: Identity,
    pub executable: Identity,
    pub annotations: Identity,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Revision {
    pub lineage: String,
    pub event: i64,
    pub roots: SourceRoots,
    /// Root published for the current local revision, if acknowledged.
    pub daemon_root: Option<Identity>,
    /// Last selected daemon root. This remains the delta base while a newer
    /// local revision is in flight.
    pub delta_base: Option<Identity>,
}

impl Revision {
    pub fn event_id(&self) -> Identity { self.identity_at(self.event) }

    pub fn previous_observation(&self) -> Option<Identity> {
        (self.event > 1).then(|| self.identity_at(self.event - 1))
    }

    fn identity_at(&self, event: i64) -> Identity {
        let mut hash = blake3::Hasher::new_derive_key("Wosy workspace revision event v1");
        hash.update(self.lineage.as_bytes());
        hash.update(&event.to_be_bytes());
        *hash.finalize().as_bytes()
    }
}

#[derive(Debug)]
pub enum Error {
    Io(std::io::Error),
    Sql(rusqlite::Error),
    Exhausted,
}

impl From<rusqlite::Error> for Error { fn from(err: rusqlite::Error) -> Self { Self::Sql(err) } }
impl From<std::io::Error> for Error { fn from(err: std::io::Error) -> Self { Self::Io(err) } }

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io(err) => write!(f, "client state filesystem: {err}"),
            Self::Sql(err) => write!(f, "client state SQLite: {err}"),
            Self::Exhausted => write!(f, "workspace revision identity exhausted"),
        }
    }
}
impl std::error::Error for Error {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PendingUpload {
    pub id: Identity,
    pub manifest: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileRoots {
    pub package: Identity,
    pub path: String,
    pub executable: Identity,
    pub annotations: Identity,
    pub statements: i64,
    pub raw_content: Identity,
    pub syntax_context: Identity,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArtifactExpectation {
    pub variant: Identity,
    pub graph_key: Identity,
    pub codegen: Identity,
    pub partition: Identity,
}

pub enum BuildAcknowledgement<'a> {
    Preserve,
    Rejected,
    Accepted(&'a [ArtifactExpectation]),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArtifactSelection {
    pub variant: Identity,
    pub graph_key: Identity,
    pub codegen: Identity,
    pub partition: Identity,
    pub binary: Identity,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RetainedRoot {
    Branch { branch: String, root: Identity },
    Dirty { worktree: String, root: Identity },
    Explicit { name: String, root: Identity },
}

pub struct ManifestSelection {
    pub root: Identity,
    pub bytes: Identity,
}

pub struct ClientState {
    db: Connection,
}

impl ClientState {
    pub fn open(project: &Path) -> Result<Self, Error> {
        let metadata = project.join(".wosy");
        std::fs::create_dir_all(&metadata)?;
        let db = Connection::open(metadata.join("client.sqlite"))?;
        db.busy_timeout(Duration::from_secs(5))?;
        db.execute_batch(SCHEMA)?;
        Ok(Self { db })
    }

    pub fn current(&self, worktree: &str) -> Result<Option<Revision>, Error> {
        Ok(self.db.query_row(SELECT, params![worktree], read_revision).optional()?)
    }

    /// Serialize workspace event selection across client processes. An unchanged
    /// active revision is not a new event, but returning to earlier identical
    /// bytes after another observation *is* a new event.
    pub fn observe(&mut self, worktree: &str, roots: SourceRoots) -> Result<Revision, Error> {
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let previous = tx.query_row(SELECT, params![worktree], read_revision).optional()?;
        if let Some(old) = &previous {
            if old.roots == roots { return Ok(old.clone()); }
        }
        let (lineage, event, delta_base) = match previous {
            Some(old) => (old.lineage, old.event.checked_add(1).ok_or(Error::Exhausted)?, old.delta_base),
            None => (Uuid::now_v7().to_string(), 1, None),
        };
        tx.execute(
            "INSERT INTO incremental_worktree_v1
             (name,lineage,event,input,executable,annotations,daemon_root,delta_base)
             VALUES (?1,?2,?3,?4,?5,?6,NULL,?7)
             ON CONFLICT(name) DO UPDATE SET
             event=excluded.event,input=excluded.input,executable=excluded.executable,
             annotations=excluded.annotations,daemon_root=NULL",
            params![worktree, &lineage, event, &roots.input, &roots.executable, &roots.annotations, &delta_base],
        )?;
        tx.commit()?;
        Ok(Revision { lineage, event, roots, daemon_root: None, delta_base })
    }

    /// Raw input observation precedes syntax. An invalid revision between
    /// two equal valid files still ends the previous occurrence continuity.
    /// The known daemon base is retained separately for structural deltas.
    pub fn begin_cst_observation(&mut self, worktree: &str, input: Identity) -> Result<Revision, Error> {
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let previous = tx.query_row(SELECT, params![worktree], read_revision).optional()?;
        if let Some(old) = previous.as_ref().filter(|item| item.roots.input == input) {
            return Ok(old.clone());
        }
        let (lineage, event, delta_base) = match previous {
            Some(old) => (old.lineage, old.event.checked_add(1).ok_or(Error::Exhausted)?, old.delta_base),
            None => (Uuid::now_v7().to_string(), 1, None),
        };
        let roots = SourceRoots { input, executable: [0; 32], annotations: [0; 32] };
        tx.execute(
            "INSERT INTO incremental_worktree_v1
             (name,lineage,event,input,executable,annotations,daemon_root,delta_base)
             VALUES (?1,?2,?3,?4,?5,?6,NULL,?7)
             ON CONFLICT(name) DO UPDATE SET
             event=excluded.event,input=excluded.input,executable=excluded.executable,
             annotations=excluded.annotations,daemon_root=NULL",
            params![worktree, &lineage, event, &input, &roots.executable, &roots.annotations, &delta_base],
        )?;
        tx.commit()?;
        Ok(Revision { lineage, event, roots, daemon_root: None, delta_base })
    }

    /// Store a transport result only if its request still concerns the same
    /// observation. A late result cannot attach to newer equal-content bytes.
    pub fn acknowledge(
        &self,
        worktree: &str,
        revision: &Revision,
        root: Identity,
    ) -> Result<bool, Error> {
        let count = self.db.execute(
            "UPDATE incremental_worktree_v1 SET daemon_root=?1,delta_base=?1 WHERE name=?2
             AND lineage=?3 AND event=?4 AND input=?5 AND executable=?6 AND annotations=?7",
            params![
                &root, worktree, &revision.lineage, revision.event, &revision.roots.input,
                &revision.roots.executable, &revision.roots.annotations
            ],
        )?;
        Ok(count == 1)
    }

    /// The file roots are exactly what the daemon accepted. An older response
    /// must not update any file base, even on unchanged source bytes.
    pub fn acknowledge_files(
        &mut self, worktree: &str, revision: &Revision, root: Identity,
        edited_files: &[FileRoots], removed: &[(Identity, String)],
        lease: Identity,
        build: BuildAcknowledgement<'_>,
    ) -> Result<bool, Error> {
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let count = tx.execute(
            "UPDATE incremental_worktree_v1 SET daemon_root=?1,delta_base=?1 WHERE name=?2
             AND lineage=?3 AND event=?4 AND input=?5 AND executable=?6 AND annotations=?7
             AND delta_base IS ?8",
            params![
                &root, worktree, &revision.lineage, revision.event, &revision.roots.input,
                &revision.roots.executable, &revision.roots.annotations, &revision.delta_base
            ],
        )?;
        if count != 1 { return Ok(false); }
        tx.execute(
            "INSERT INTO incremental_base_lease_v1(workspace,root,lease) VALUES(?1,?2,?3)
             ON CONFLICT(workspace) DO UPDATE SET root=excluded.root,lease=excluded.lease",
            params![worktree, &root, &lease],
        )?;
        if revision.delta_base.is_none() {
            tx.execute("DELETE FROM incremental_file_base_v3 WHERE workspace=?1", params![worktree])?;
        }
        for (package, path) in removed {
            tx.execute(
                "DELETE FROM incremental_file_base_v3 WHERE workspace=?1 AND package=?2 AND path=?3",
                params![worktree, package, path],
            )?;
        }
        for file in edited_files {
            tx.execute(
                "INSERT INTO incremental_file_base_v3 (workspace,package,path,executable,annotations,statements,raw_content,syntax_context)
                 VALUES(?1,?2,?3,?4,?5,?6,?7,?8) ON CONFLICT(workspace,package,path) DO UPDATE SET
                 executable=excluded.executable,annotations=excluded.annotations,statements=excluded.statements,
                 raw_content=excluded.raw_content,syntax_context=excluded.syntax_context",
                params![worktree, &file.package, &file.path, &file.executable, &file.annotations, file.statements, &file.raw_content, &file.syntax_context],
            )?;
        }
        if !matches!(build, BuildAcknowledgement::Preserve) {
            tx.execute("DELETE FROM incremental_build_member_v1 WHERE worktree=?1", params![worktree])?;
            tx.execute("DELETE FROM incremental_build_candidate_v1 WHERE worktree=?1", params![worktree])?;
            tx.execute("DELETE FROM incremental_target_manifest_v1 WHERE worktree=?1", params![worktree])?;
            if let BuildAcknowledgement::Accepted(artifacts) = build {
                if artifacts.is_empty() {
                    return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "successful Build has no selected artifacts").into());
                }
                tx.execute(
                    "INSERT INTO incremental_build_candidate_v1 (worktree,lineage,event,root) VALUES (?1,?2,?3,?4)",
                    params![worktree, &revision.lineage, revision.event, &root],
                )?;
                for item in artifacts {
                    tx.execute("INSERT INTO incremental_build_member_v1
                        (worktree,variant,graph_key,codegen,partition) VALUES (?1,?2,?3,?4,?5)",
                        params![worktree, item.variant, item.graph_key, item.codegen, item.partition])?;
                }
            }
        }
        tx.commit()?;
        Ok(true)
    }

    pub fn base_lease(&self, worktree: &str, selected_root: Identity) -> Result<Option<Identity>, Error> {
        Ok(self.db.query_row(
            "SELECT l.lease FROM incremental_base_lease_v1 l
             JOIN incremental_worktree_v1 w ON w.name=l.workspace AND w.delta_base=l.root
             WHERE l.workspace=?1 AND l.root=?2",
            params![worktree, &selected_root], |row| row.get(0),
        ).optional()?)
    }

    pub fn accepted_files(&self, worktree: &str, delta_base: Identity) -> Result<Vec<FileRoots>, Error> {
        accepted_files(&self.db, worktree, delta_base)
    }

    /// Serialize updating the local tool-facing view with new observations.
    /// The caller writes its view of an already committed selection; a newer
    /// event cannot race the filesystem replacement.
    pub fn with_acknowledged_files(
        &mut self,
        worktree: &str,
        event: Identity,
        publish: impl FnOnce(Identity, &[FileRoots]) -> std::io::Result<()>,
    ) -> Result<bool, Error> {
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let Some(current) = tx.query_row(SELECT, params![worktree], read_revision).optional()?
            else { return Ok(false); };
        let Some(root) = current.daemon_root.filter(|_| current.event_id() == event)
            else { return Ok(false); };
        let files = accepted_files(&tx, worktree, root)?;
        publish(root, &files)?;
        tx.commit()?;
        Ok(true)
    }

    /// A local Parse may render recovery diagnostics without asking the
    /// daemon to accept malformed syntax. Serialize its view replacement with
    /// newer local observations, but do not manufacture a daemon receipt.
    pub fn publish_local_tools(
        &mut self, worktree: &str, event: Identity, publish: impl FnOnce() -> std::io::Result<()>,
    ) -> Result<bool, Error> {
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let current = tx.query_row(SELECT, params![worktree], read_revision).optional()?;
        if !current.is_some_and(|revision| revision.event_id() == event) { return Ok(false); }
        publish()?;
        tx.commit()?;
        Ok(true)
    }

    /// The latest complete observed CST catalog is separate from daemon
    /// acknowledgements, so restart can resume an unacknowledged source edit.
    pub fn observed_files(&self, worktree: &str) -> Result<Vec<FileRoots>, Error> {
        let mut query = self.db.prepare(
            "SELECT f.package,f.path,f.executable,f.annotations,f.statements,f.raw_content,f.syntax_context
             FROM incremental_observed_file_v1 f
             JOIN incremental_observed_revision_v1 observed ON observed.workspace=f.workspace
             JOIN incremental_worktree_v1 current ON current.name=f.workspace
             WHERE f.workspace=?1 AND observed.event=current.event AND observed.lineage=current.lineage
             ORDER BY f.package,f.path",
        )?;
        let files = query.query_map(params![worktree], read_file)?;
        Ok(files.collect::<rusqlite::Result<_>>()?)
    }

    /// The CST nodes are installed before the catalog. A newer observation
    /// may supersede this caller; never overwrite that caller's catalog.
    pub fn stage_observed_files<'a>(
        &mut self, worktree: &str, revision: &Revision, files: impl IntoIterator<Item = &'a FileRoots>,
    ) -> Result<bool, Error> {
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let Some(current) = tx.query_row(SELECT, params![worktree], read_revision).optional()?
            else { return Ok(false); };
        if current.event_id() != revision.event_id() || current.delta_base != revision.delta_base
            || current.roots.input != revision.roots.input
        {
            return Ok(false);
        }
        tx.execute(
            "UPDATE incremental_worktree_v1 SET executable=?2,annotations=?3 WHERE name=?1",
            params![worktree, &revision.roots.executable, &revision.roots.annotations],
        )?;
        let mut stale = {
            let mut query = tx.prepare("SELECT package,path FROM incremental_observed_file_v1 WHERE workspace=?1")?;
            let keys = query.query_map(params![worktree], |row| Ok((row.get::<_, Identity>(0)?, row.get::<_, String>(1)?)))?;
            keys.collect::<rusqlite::Result<std::collections::BTreeSet<_>>>()?
        };
        for file in files {
            stale.remove(&(file.package, file.path.clone()));
            tx.execute(
                "INSERT INTO incremental_observed_file_v1
                 (workspace,package,path,executable,annotations,statements,raw_content,syntax_context)
                 VALUES(?1,?2,?3,?4,?5,?6,?7,?8) ON CONFLICT(workspace,package,path) DO UPDATE SET
                 executable=excluded.executable,annotations=excluded.annotations,statements=excluded.statements,
                 raw_content=excluded.raw_content,syntax_context=excluded.syntax_context
                 WHERE raw_content!=excluded.raw_content OR syntax_context!=excluded.syntax_context
                 OR executable!=excluded.executable OR annotations!=excluded.annotations OR statements!=excluded.statements",
                params![worktree, &file.package, &file.path, &file.executable, &file.annotations,
                    file.statements, &file.raw_content, &file.syntax_context],
            )?;
        }
        for (package, path) in stale {
            tx.execute("DELETE FROM incremental_observed_file_v1 WHERE workspace=?1 AND package=?2 AND path=?3",
                params![worktree, package, path])?;
        }
        tx.execute(
            "INSERT INTO incremental_observed_revision_v1 (workspace,lineage,event)
             VALUES(?1,?2,?3) ON CONFLICT(workspace) DO UPDATE SET lineage=excluded.lineage,event=excluded.event",
            params![worktree, &revision.lineage, revision.event],
        )?;
        tx.commit()?;
        Ok(true)
    }

    pub fn artifact_selection(&self, worktree: &str, variant: Identity) -> Result<Option<ArtifactSelection>, Error> {
        Ok(self.db.query_row(
            "SELECT graph_key,codegen,partition,binary FROM incremental_artifact_v2
             WHERE worktree=?1 AND variant=?2", params![worktree, &variant], |row| Ok(ArtifactSelection {
                variant, graph_key: row.get(0)?, codegen: row.get(1)?, partition: row.get(2)?, binary: row.get(3)?,
            })).optional()?)
    }

    /// Run never claims an old artifact slot merely because its declared
    /// variant is the same. Different projections may publish during the
    /// same source event without invalidating an already selected binary.
    pub fn runnable_artifact(
        &self, worktree: &str, observed: &Revision, variant: Identity,
    ) -> Result<Option<ArtifactSelection>, Error> {
        Ok(self.db.query_row(
            "SELECT a.graph_key,a.codegen,a.partition,a.binary FROM incremental_artifact_v2 a
             JOIN incremental_worktree_v1 w ON w.name=a.worktree AND w.lineage=a.lineage AND w.event=a.event
             JOIN incremental_build_candidate_v1 c ON c.worktree=w.name AND c.lineage=w.lineage AND c.event=w.event
             JOIN incremental_build_member_v1 m ON m.worktree=c.worktree AND m.variant=a.variant
                AND m.graph_key=a.graph_key AND m.codegen=a.codegen AND m.partition=a.partition
             WHERE a.worktree=?1 AND a.variant=?2 AND w.lineage=?3 AND w.event=?4 AND w.input=?5
                AND NOT EXISTS (
                    SELECT 1 FROM incremental_build_member_v1 required
                    LEFT JOIN incremental_artifact_v2 built ON built.worktree=required.worktree
                        AND built.lineage=c.lineage AND built.event=c.event AND built.variant=required.variant
                        AND built.graph_key=required.graph_key AND built.codegen=required.codegen AND built.partition=required.partition
                    WHERE required.worktree=c.worktree AND built.variant IS NULL
                )",
            params![worktree, &variant, &observed.lineage, observed.event, &observed.roots.input],
            |row| Ok(ArtifactSelection { variant, graph_key: row.get(0)?,
                codegen: row.get(1)?, partition: row.get(2)?, binary: row.get(3)? }),
        ).optional()?)
    }

    pub fn current_build_candidate(&self, worktree: &str, revision: &Revision, root: Identity) -> Result<bool, Error> {
        let selected: bool = self.db.query_row(
            "SELECT EXISTS(SELECT 1 FROM incremental_build_candidate_v1 c
              JOIN incremental_worktree_v1 w ON w.name=c.worktree AND w.lineage=c.lineage AND w.event=c.event
              WHERE c.worktree=?1 AND c.lineage=?2 AND c.event=?3 AND c.root=?4 AND w.input=?5)",
            params![worktree, &revision.lineage, revision.event, &root, &revision.roots.input], |row| row.get(0),
        )?;
        Ok(selected)
    }

    /// A target manifest is discoverable through its exact accepted Build
    /// event, not by reading whichever file a concurrent builder wrote last.
    pub fn runnable_manifest(&self, worktree: &str, observed: &Revision) -> Result<Option<ManifestSelection>, Error> {
        Ok(self.db.query_row(
            "SELECT m.root, m.manifest FROM incremental_target_manifest_v1 m
             JOIN incremental_build_candidate_v1 c ON c.worktree=m.worktree AND c.lineage=m.lineage
                AND c.event=m.event AND c.root=m.root
             JOIN incremental_worktree_v1 w ON w.name=c.worktree AND w.lineage=c.lineage AND w.event=c.event
             WHERE m.worktree=?1 AND m.lineage=?2 AND m.event=?3 AND w.input=?4",
            params![worktree, &observed.lineage, observed.event, &observed.roots.input], |row| Ok(ManifestSelection { root: row.get(0)?, bytes: row.get(1)? }),
        ).optional()?)
    }

    /// Expose all selected binaries in one SQLite transaction. A Check
    /// publication for the same event does not supersede a Build candidate.
    pub fn remember_artifacts_and_manifest(
        &mut self, worktree: &str, revision: &Revision, root: Identity, selected: &[ArtifactSelection],
        manifest: Identity,
    ) -> Result<bool, Error> {
        if selected.is_empty() { return Ok(false); }
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let candidate: bool = tx.query_row(
            "SELECT EXISTS(SELECT 1 FROM incremental_build_candidate_v1 c
              JOIN incremental_worktree_v1 w ON w.name=c.worktree AND w.lineage=c.lineage AND w.event=c.event
              WHERE c.worktree=?1 AND c.lineage=?2 AND c.event=?3 AND c.root=?4 AND w.input=?5)",
            params![worktree, &revision.lineage, revision.event, &root, &revision.roots.input], |row| row.get(0),
        )?;
        if !candidate { return Ok(false); }
        let expected: i64 = tx.query_row(
            "SELECT count(*) FROM incremental_build_member_v1 WHERE worktree=?1",
            params![worktree], |row| row.get(0),
        )?;
        if usize::try_from(expected).ok() != Some(selected.len()) { return Ok(false); }
        let mut variants = std::collections::BTreeSet::new();
        for item in selected {
            if !variants.insert(item.variant) { return Ok(false); }
            let changed = tx.execute(
                "INSERT INTO incremental_artifact_v2 (worktree,variant,lineage,event,graph_key,codegen,partition,binary)
                 SELECT worktree,variant,?6,?7,graph_key,codegen,partition,?8 FROM incremental_build_member_v1
                 WHERE worktree=?1 AND variant=?2 AND graph_key=?3 AND codegen=?4 AND partition=?5
                 ON CONFLICT(worktree,variant) DO UPDATE SET lineage=excluded.lineage,event=excluded.event,
                    graph_key=excluded.graph_key,codegen=excluded.codegen,partition=excluded.partition,binary=excluded.binary",
                params![worktree, item.variant, item.graph_key, item.codegen, item.partition,
                    &revision.lineage, revision.event, item.binary],
            )?;
            if changed != 1 { return Ok(false); }
        }
        tx.execute("INSERT INTO incremental_target_manifest_v1 (worktree,lineage,event,root,manifest)
            VALUES(?1,?2,?3,?4,?5) ON CONFLICT(worktree) DO UPDATE SET lineage=excluded.lineage,
            event=excluded.event,root=excluded.root,manifest=excluded.manifest",
            params![worktree, &revision.lineage, revision.event, &root, &manifest])?;
        tx.commit()?;
        Ok(true)
    }

    /// The daemon has lost an eventual publication after recovery. Resubmit
    /// the same source observation; do not manufacture a new revision event.
    pub fn daemon_root_missing(
        &self, worktree: &str, revision: &Revision, missing: Identity,
    ) -> Result<bool, Error> {
        let count = self.db.execute(
            "UPDATE incremental_worktree_v1
             SET daemon_root=CASE WHEN daemon_root=?4 THEN NULL ELSE daemon_root END,
                 delta_base=CASE WHEN delta_base=?4 THEN NULL ELSE delta_base END
             WHERE name=?1 AND lineage=?2 AND event=?3 AND (daemon_root=?4 OR delta_base=?4)",
            params![worktree, &revision.lineage, revision.event, &missing],
        )?;
        Ok(count == 1)
    }

    pub fn remember_pending(
        &self,
        worktree: &str,
        revision: &Revision,
        id: Identity,
        manifest: &[u8],
    ) -> Result<bool, Error> {
        let count = self.db.execute(
            "INSERT INTO incremental_pending_v1 (id,worktree,lineage,event,manifest)
             SELECT ?1,name,lineage,event,?5 FROM incremental_worktree_v1
             WHERE name=?2 AND lineage=?3 AND event=?4 ON CONFLICT(id) DO NOTHING",
            params![&id, worktree, &revision.lineage, revision.event, manifest],
        )?;
        Ok(count == 1)
    }

    /// A newer event supersedes old requests even if all bytes have reverted.
    pub fn current_uploads(&self, worktree: &str) -> Result<Vec<PendingUpload>, Error> {
        let mut stmt = self.db.prepare(
            "SELECT p.id,p.manifest FROM incremental_pending_v1 p
             JOIN incremental_worktree_v1 w ON w.name=p.worktree AND w.lineage=p.lineage AND w.event=p.event
             WHERE w.name=?1 ORDER BY p.id",
        )?;
        let rows = stmt.query_map(params![worktree], |row| Ok(PendingUpload {
            id: row.get(0)?, manifest: row.get(1)?,
        }))?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

    pub fn confirm_pending(&self, id: Identity) -> Result<(), Error> {
        self.db.execute("DELETE FROM incremental_pending_v1 WHERE id=?1", params![&id])?;
        Ok(())
    }

    /// Automatic branch selection is client state; the daemon must separately
    /// confirm its corresponding lease or durable pin.
    pub fn record_branch_root(&self, branch: &str, root: Identity) -> Result<(), Error> {
        self.db.execute(
            "INSERT INTO incremental_branch_root_v1 (branch,root) VALUES (?1,?2)
             ON CONFLICT(branch) DO UPDATE SET root=excluded.root",
            params![branch, &root],
        )?;
        Ok(())
    }
    /// Replace the daemon-acknowledged automatic pins after reconnect. A
    /// process may have died after daemon commit but before its local mirror.
    pub fn reconcile_automatic_pins(
        &mut self, branches: &[(String, Identity)], dirty: &[(String, Identity)],
    ) -> Result<(), Error> {
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        tx.execute("DELETE FROM incremental_branch_root_v1", [])?;
        tx.execute("DELETE FROM incremental_dirty_root_v1", [])?;
        for (branch, root) in branches {
            tx.execute("INSERT INTO incremental_branch_root_v1 (branch,root) VALUES (?1,?2)", params![branch, root])?;
        }
        for (worktree, root) in dirty {
            tx.execute("INSERT INTO incremental_dirty_root_v1 (worktree,root) VALUES (?1,?2)", params![worktree, root])?;
        }
        tx.commit()?;
        Ok(())
    }

    /// Ack from the daemon established the durable graph pin first.
    pub fn record_explicit_pin(&self, name: &str, root: Identity) -> Result<(), Error> {
        self.db.execute(
            "INSERT INTO incremental_explicit_pin_v1 (name,root) VALUES (?1,?2)
             ON CONFLICT(name) DO UPDATE SET root=excluded.root", params![name, &root],
        )?;
        Ok(())
    }

    pub fn remove_explicit_pin(&self, name: &str) -> Result<(), Error> {
        self.db.execute("DELETE FROM incremental_explicit_pin_v1 WHERE name=?1", params![name])?;
        Ok(())
    }

    pub fn retained_roots(&self) -> Result<Vec<RetainedRoot>, Error> {
        let mut stm = self.db.prepare(
            "SELECT branch,root,0 FROM incremental_branch_root_v1
             UNION ALL
             SELECT worktree,root,1 FROM incremental_dirty_root_v1
             UNION ALL SELECT name,root,2 FROM incremental_explicit_pin_v1 ORDER BY 3,1",
        )?;
        let rows = stm.query_map([], |row| {
            let name = row.get(0)?;
            let root = row.get(1)?;
            Ok(match row.get::<_, i64>(2)? {
                0 => RetainedRoot::Branch { branch: name, root },
                1 => RetainedRoot::Dirty { worktree: name, root },
                _ => RetainedRoot::Explicit { name, root },
            })
        })?;
        Ok(rows.collect::<rusqlite::Result<_>>()?)
    }

}

fn read_file(row: &rusqlite::Row<'_>) -> rusqlite::Result<FileRoots> {
    Ok(FileRoots {
        package: row.get(0)?, path: row.get(1)?, executable: row.get(2)?, annotations: row.get(3)?,
        statements: row.get(4)?, raw_content: row.get(5)?, syntax_context: row.get(6)?,
    })
}

fn accepted_files(db: &Connection, worktree: &str, root: Identity) -> Result<Vec<FileRoots>, Error> {
    let mut stmt = db.prepare(
        "SELECT f.package,f.path,f.executable,f.annotations,f.statements,f.raw_content,f.syntax_context FROM incremental_file_base_v3 f
         JOIN incremental_worktree_v1 w ON w.name=f.workspace
         WHERE f.workspace=?1 AND w.delta_base=?2 ORDER BY f.package,f.path",
    )?;
    let rows = stmt.query_map(params![worktree, &root], read_file)?;
    Ok(rows.collect::<rusqlite::Result<_>>()?)
}

const SELECT: &str = "SELECT lineage,event,input,executable,annotations,daemon_root,delta_base
                      FROM incremental_worktree_v1 WHERE name=?1";

fn read_revision(row: &rusqlite::Row<'_>) -> rusqlite::Result<Revision> {
    Ok(Revision {
        lineage: row.get(0)?,
        event: row.get(1)?,
        roots: SourceRoots { input: row.get(2)?, executable: row.get(3)?, annotations: row.get(4)? },
        daemon_root: row.get(5)?,
        delta_base: row.get(6)?,
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn run_needs_a_complete_verified_target_and_check_preserves_its_build_candidate() {
        let root = std::env::temp_dir().join(format!("wosy-target-selection-{}", uuid::Uuid::now_v7()));
        let _cleanup = Cleanup(root.clone());
        let mut state = ClientState::open(&root).unwrap();
        let input = SourceRoots { input: [1; 32], executable: [2; 32], annotations: [3; 32] };
        let observed = state.observe("working", input.clone()).unwrap();
        let expected = [1, 2].map(|id| ArtifactExpectation {
            variant: [id; 32], graph_key: [id + 10; 32], codegen: [id + 20; 32], partition: [id + 30; 32],
        });
        let built = expected.clone().map(|expected| ArtifactSelection {
            variant: expected.variant, graph_key: expected.graph_key, codegen: expected.codegen,
            partition: expected.partition, binary: [99; 32],
        });
        assert!(state.acknowledge_files("working", &observed, [4; 32], &[], &[], [6; 32],
            BuildAcknowledgement::Accepted(&expected)).unwrap());
        let prior = state.current("working").unwrap().unwrap();
        assert!(state.acknowledge_files("working", &prior, [5; 32], &[], &[], [7; 32],
            BuildAcknowledgement::Preserve).unwrap());
        assert!(!state.remember_artifacts_and_manifest("working", &observed, [4; 32], &built[..1], Some([14; 32])).unwrap());
        assert!(state.runnable_manifest("working", &observed).unwrap().is_none());
        assert!(state.runnable_artifact("working", &observed, built[0].variant).unwrap().is_none());
        assert!(state.remember_artifacts_and_manifest("working", &observed, [4; 32], &built, [16; 32]).unwrap());
        assert_eq!(state.runnable_artifact("working", &observed, built[0].variant).unwrap(), Some(built[0].clone()));
        let mut edited = input;
        edited.input = [8; 32];
        let current = state.observe("working", edited).unwrap();
        assert!(state.runnable_artifact("working", &current, built[0].variant).unwrap().is_none());
        assert!(state.runnable_manifest("working", &current).unwrap().is_none());
        assert!(!state.remember_artifacts_and_manifest("working", &observed, [4; 32], &built, [16; 32]).unwrap());
    }

    struct Cleanup(std::path::PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
    }


    use super::*;

    #[test]
    fn late_result_never_attaches_to_same_bytes_after_an_intervening_revision() {
        let dir = std::env::temp_dir().join(format!("wosy-client-state-{}", Uuid::now_v7()));
        let first = SourceRoots { input: [1; 32], executable: [2; 32], annotations: [3; 32] };
        let mut state = ClientState::open(&dir).unwrap();
        let a = state.observe("active", first.clone()).unwrap();
        assert!(state.acknowledge("active", &a, [7; 32]).unwrap());
        let mut edited = first.clone();
        edited.annotations = [4; 32];
        let b = state.observe("active", edited).unwrap();
        let a_again = state.observe("active", first).unwrap();
        assert_eq!(a_again.event, a.event + 2);
        assert_eq!(a_again.lineage, a.lineage);
        assert_eq!(a_again.roots.executable, b.roots.executable);
        assert_eq!(b.delta_base, Some([7; 32]));
        assert_eq!(a_again.delta_base, Some([7; 32]));
        assert!(a_again.daemon_root.is_none());
        assert!(!state.acknowledge("active", &a, [8; 32]).unwrap());
        assert!(state.acknowledge("active", &a_again, [9; 32]).unwrap());
        drop(state);
        let reopened = ClientState::open(&dir).unwrap();
        assert_eq!(reopened.current("active").unwrap().unwrap().daemon_root, Some([9; 32]));
        drop(reopened);
        std::fs::remove_dir_all(dir).unwrap();
    }
}
