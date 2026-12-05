//! Project-local intents to retain real semantic SnapshotRoots. None of these
//! keys grants source/Check/Build authority. Mutation belongs inside the
//! publishing client's transaction; reflection is a separate durable step.

use super::Result;
use rusqlite::{params, Connection, OptionalExtension, Transaction};
use wosy_protocol::{NodeId, SemanticSnapshotRoot};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Key<'a> {
    Named(&'a str),
    LatestCompiledBranch(&'a str),
    DirtyWorktree,
}

impl Key<'_> {
    fn coordinates(&self) -> Result<(i64, &str)> {
        match *self {
            Self::Named(name) if !name.trim().is_empty() && !name.chars().any(char::is_control) => Ok((0, name)),
            Self::LatestCompiledBranch(reference)
                if reference.starts_with("refs/heads/") && reference.len() > "refs/heads/".len() =>
            {
                Ok((1, reference))
            }
            Self::DirtyWorktree => Ok((2, "")),
            _ => Err("invalid semantic pin key".into()),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Exact {
    pub target: String,
    pub profile: String,
    pub source: NodeId,
    pub source_generation: i64,
    pub snapshot: SemanticSnapshotRoot,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Intent {
    pub exact: Exact,
    pub generation: i64,
    pub retained: bool,
}

pub(super) fn initialize(db: &Connection) -> Result<()> {
    db.execute_batch(
        "CREATE TABLE semantic_pin_intents (
             key_kind INTEGER NOT NULL CHECK (key_kind IN (0, 1, 2)),
             key_name TEXT NOT NULL CHECK ((key_kind = 2) = (key_name = '')),
             target TEXT NOT NULL,
             profile TEXT NOT NULL,
             source BLOB NOT NULL CHECK (length(source) = 32),
             source_generation INTEGER NOT NULL CHECK (source_generation > 0),
             snapshot BLOB NOT NULL CHECK (length(snapshot) = 32),
             pin_generation INTEGER NOT NULL CHECK (pin_generation > 0),
             retained INTEGER NOT NULL CHECK (retained IN (0, 1)),
             PRIMARY KEY(key_kind,key_name)
         ) STRICT, WITHOUT ROWID;
         PRAGMA main.user_version = 8;",
    )?;
    Ok(())
}

pub(super) fn read(conn: &Connection, key: Key<'_>) -> Result<Option<Intent>> {
    let (kind, name) = key.coordinates()?;
    Ok(conn
        .query_row(
            "SELECT target, profile, source, source_generation, snapshot, pin_generation, retained
             FROM semantic_pin_intents WHERE key_kind = ?1 AND key_name = ?2",
            params![kind, name],
            |row| {
                Ok(Intent {
                    exact: Exact {
                        target: row.get(0)?,
                        profile: row.get(1)?,
                        source: NodeId(row.get::<_, [u8; 32]>(2)?),
                        source_generation: row.get(3)?,
                        snapshot: SemanticSnapshotRoot::from_identity(NodeId(row.get::<_, [u8; 32]>(4)?)),
                    },
                    generation: row.get(5)?,
                    retained: row.get(6)?,
                })
            },
        )
        .optional()?)
}

/// Reobserving the same retained exact selection does not change the
/// generation (or write anything). New selection and release/re-retain
/// always advance it, even for an ABA back to the original snapshot.
pub(super) fn retain(tx: &Transaction<'_>, key: Key<'_>, exact: Exact) -> Result<Intent> {
    let old = read(tx, key)?;
    if let Some(intent) = old.as_ref() {
        if intent.retained && intent.exact == exact { return Ok(intent.clone()); }
    }
    let generation = old
        .map_or(0, |intent| intent.generation)
        .checked_add(1)
        .ok_or("semantic pin generation exhausted")?;
    let (kind, name) = key.coordinates()?;
    tx.execute(
        "INSERT INTO semantic_pin_intents VALUES (?1,?2,?3,?4,?5,?6,?7,?8,1)
         ON CONFLICT(key_kind,key_name) DO UPDATE SET target=excluded.target,
          profile=excluded.profile, source=excluded.source, source_generation=excluded.source_generation,
          snapshot=excluded.snapshot, pin_generation=excluded.pin_generation, retained=1",
        params![kind, name, exact.target, exact.profile, exact.source.0, exact.source_generation,
                exact.snapshot.identity().0, generation],
    )?;
    Ok(Intent { exact, generation, retained: true })
}

/// Same-generation release preserves the identity as a tombstone. Never
/// drop another writer's later pin or release a latest-compiled branch pin
/// as a side effect of cleaning a worktree.
pub(super) fn release(tx: &Transaction<'_>, key: Key<'_>, expected: &Intent) -> Result<bool> {
    if matches!(key, Key::LatestCompiledBranch(_)) {
        return Err("latest-compiled branch pin requires a compiled replacement".into());
    }
    if !expected.retained || read(tx, key)?.as_ref() != Some(expected) { return Ok(false); }
    let (kind, name) = key.coordinates()?;
    Ok(tx.execute(
        "UPDATE semantic_pin_intents SET retained=0
         WHERE key_kind=?1 AND key_name=?2 AND pin_generation=?3 AND retained=1",
        params![kind, name, expected.generation],
    )? == 1)
}


#[cfg(target_os = "linux")]
fn current_semantic(db: &Connection) -> Result<Option<Exact>> {
    Ok(db.query_row(
        "SELECT current.target,current.profile,current.source,current.generation,current.snapshot
         FROM current_semantic_selection AS current
         JOIN source_targets AS active ON active.target=current.target
          AND active.selected=current.source AND active.selected_generation=current.generation
         JOIN selected_semantic_snapshots AS selected ON selected.target=current.target
          AND selected.profile=current.profile AND selected.source=current.source
          AND selected.generation=current.generation AND selected.snapshot=current.snapshot
         WHERE current.singleton=0", [],
        |row| Ok(Exact {
            target: row.get(0)?, profile: row.get(1)?, source: NodeId(row.get::<_, [u8;32]>(2)?),
            source_generation: row.get(3)?,
            snapshot: SemanticSnapshotRoot::from_identity(NodeId(row.get::<_, [u8;32]>(4)?)),
        }),
    ).optional()?)
}

#[cfg(target_os = "linux")]
impl super::SqliteSourceState {
    /// Never choose a target/profile by default or by the order of rows.
    #[doc(hidden)]
    pub fn capture_current_semantic_selection(
        &mut self,
    ) -> Result<Option<(super::AcknowledgedSourceGeneration, String, SemanticSnapshotRoot)>> {
        let Some(current) = current_semantic(&self.db)? else { return Ok(None); };
        let Some(source) = self.capture_acknowledged_source(&current.target)? else { return Ok(None); };
        if source.generation() != current.source_generation || source.selection().root != current.source
            || !self.semantic_pin_source_is_live(&source, &current.profile)?
        {
            return Ok(None);
        }
        Ok(Some((source, current.profile, current.snapshot)))
    }

    #[doc(hidden)]
    pub fn retain_current_named_semantic_selection(
        &mut self, source: &super::AcknowledgedSourceGeneration, profile: &str,
        snapshot: SemanticSnapshotRoot, name: &str,
    ) -> Result<Option<wosy_daemon::SemanticPinIntent>> {
        let selected = source.selection();
        if self.project.to_str() != Some(selected.project.as_str())
            || !self.semantic_pin_source_is_live(source, profile)?
        {
            return Ok(None);
        }
        let tx = self.db.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
        let exact = Exact { target: selected.target.clone(), profile: profile.to_owned(),
            source: selected.root, source_generation: source.generation(), snapshot };
        if current_semantic(&tx)?.as_ref() != Some(&exact) { return Ok(None); }
        let pin = retain(&tx, Key::Named(name), exact)?;
        let reflection = named_reflection(selected.project.clone(), name, pin);
        tx.commit()?;
        Ok(Some(reflection))
    }

    #[doc(hidden)]
    pub fn read_named_semantic_generation(&self, name: &str) -> Result<Option<i64>> {
        Ok(read(&self.db, Key::Named(name))?.map(|intent| intent.generation))
    }

    /// Listing doesn't open the daemon or create or migrate a database.
    #[doc(hidden)]
    pub fn readonly_semantic_pins(project: &std::path::Path) -> Result<Vec<wosy_daemon::SemanticPinIntent>> {
        use rusqlite::OpenFlags;
        use std::os::unix::fs::MetadataExt;
        let root = project.canonicalize()?;
        let owner = root.to_str().ok_or("local project path is not UTF-8")?;
        let local = root.join(".wosy");
        let dir = match std::fs::symlink_metadata(&local) {
            Ok(meta) if meta.is_dir() => meta,
            Ok(_) => return Err("redirected local semantic pin directory".into()),
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
            Err(error) => return Err(error.into()),
        };
        let path = local.join("client.sqlite");
        let location = super::SqliteLocation { device: dir.dev() };
        location.check_file(&path, true)?;
        if !path.exists() { return Ok(Vec::new()); }
        for suffix in ["client.sqlite-journal","client.sqlite-wal","client.sqlite-shm"] {
            location.check_file(&local.join(suffix), true)?;
        }
        let db = Connection::open_with_flags(&path, OpenFlags::SQLITE_OPEN_READ_ONLY | OpenFlags::SQLITE_OPEN_NOFOLLOW)?;
        location.check_database(&path)?;
        let version: i64 = db.query_row("PRAGMA main.user_version", [], |row| row.get(0))?;
        if version < 8 { return Ok(Vec::new()); }
        if version != 8 && version != 9 { return Err("incompatible local semantic pin schema".into()); }
        let mut statement = db.prepare(
            "SELECT key_kind,key_name,target,profile,source,source_generation,snapshot,pin_generation
             FROM semantic_pin_intents WHERE retained=1 ORDER BY key_kind,key_name",
        )?;
        let mut rows = statement.query([])?;
        let mut result = Vec::new();
        while let Some(row) = rows.next()? {
            let key_name = row.get::<_,String>(1)?;
            let key = match row.get::<_,i64>(0)? {
                0 => wosy_daemon::SemanticPinKey::Named(key_name),
                1 => wosy_daemon::SemanticPinKey::LatestCompiledBranch(key_name),
                2 if key_name.is_empty() => wosy_daemon::SemanticPinKey::DirtyWorktree,
                _ => return Err("invalid persisted semantic pin key".into()),
            };
            result.push(wosy_daemon::SemanticPinIntent {
                key, project: owner.to_owned(), target: row.get(2)?, profile: row.get(3)?,
                source: NodeId(row.get::<_,[u8;32]>(4)?), source_generation: row.get(5)?,
                snapshot: NodeId(row.get::<_,[u8;32]>(6)?), generation: row.get(7)?, retained: true,
            });
        }
        Ok(result)
    }
}

#[cfg(target_os = "linux")]
impl super::SqliteSourceState {
    /// Name the exact current, already activated semantic selection. The
    /// resulting durable local intent must be reflected after committing.
    #[doc(hidden)]
    pub fn retain_named_semantic_selection(
        &mut self, source: &super::AcknowledgedSourceGeneration, profile: &str, name: &str,
    ) -> Result<Option<wosy_daemon::SemanticPinIntent>> {
        let selected = source.selection();
        if self.project.to_str() != Some(&selected.project) { return Ok(None); }
        let tx = self.db.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
        if !source.matches(super::read_selection(&tx, &selected.target)?) { return Ok(None); }
        let snapshot = tx.query_row(
            "SELECT snapshot FROM selected_semantic_snapshots
             WHERE target=?1 AND profile=?2 AND source=?3 AND generation=?4",
            params![selected.target, profile, selected.root.0, source.generation()],
            |row| row.get::<_, [u8;32]>(0),
        ).optional()?;
        let Some(snapshot) = snapshot else { return Ok(None); };
        let pin = retain(&tx, Key::Named(name), Exact {
            target: selected.target.clone(),
            profile: profile.to_owned(),
            source: selected.root,
            source_generation: source.generation(),
            snapshot: SemanticSnapshotRoot::from_identity(NodeId(snapshot)),
        })?;
        let reflection = named_reflection(selected.project.clone(), name, pin);
        tx.commit()?;
        Ok(Some(reflection))
    }

    /// The expected generation comes from an earlier exact local read; an
    /// ABA transition to a later root cannot be released by an old command.
    #[doc(hidden)]
    pub fn release_named_semantic_selection(
        &mut self, name: &str, expected_generation: i64,
    ) -> Result<Option<wosy_daemon::SemanticPinIntent>> {
        let project = self.project.to_str().ok_or("local project path is not UTF-8")?.to_owned();
        let tx = self.db.transaction_with_behavior(rusqlite::TransactionBehavior::Immediate)?;
        let key = Key::Named(name);
        let Some(mut pin) = read(&tx, key)? else { return Ok(None); };
        if pin.generation != expected_generation { return Ok(None); }
        if pin.retained && !release(&tx, key, &pin)? { return Ok(None); }
        pin.retained = false;
        let reflection = named_reflection(project, name, pin);
        tx.commit()?;
        Ok(Some(reflection))
    }
}

#[cfg(target_os = "linux")]
fn named_reflection(project: String, name: &str, pin: Intent) -> wosy_daemon::SemanticPinIntent {
    wosy_daemon::SemanticPinIntent {
        key: wosy_daemon::SemanticPinKey::Named(name.to_owned()),
        project, target: pin.exact.target, profile: pin.exact.profile,
        source: pin.exact.source, source_generation: pin.exact.source_generation,
        snapshot: pin.exact.snapshot.identity(), generation: pin.generation, retained: pin.retained,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn exact(version: u8) -> Exact {
        Exact {
            target: "app".to_owned(),
            profile: "dev".to_owned(),
            source: NodeId([version; 32]),
            source_generation: i64::from(version),
            snapshot: SemanticSnapshotRoot::from_identity(NodeId([version + 10; 32])),
        }
    }

    #[test]
    fn identities_and_tombstones_remain_separate_under_aba_and_failed_selection() {
        let mut db = Connection::open_in_memory().unwrap();
        initialize(&db).unwrap();
        let branch = Key::LatestCompiledBranch("refs/heads/dev");
        let explicit = Key::Named("refs/heads/dev");
        let dirty = Key::DirtyWorktree;
        let tx = db.transaction().unwrap();
        let first = retain(&tx, branch, exact(1)).unwrap();
        let named = retain(&tx, explicit, exact(2)).unwrap();
        let dirty_first = retain(&tx, dirty, exact(1)).unwrap();
        assert_eq!(retain(&tx, dirty, exact(1)).unwrap(), dirty_first);
        assert!(!release(&tx, dirty, &named).unwrap());
        assert!(release(&tx, dirty, &dirty_first).unwrap());
        assert_eq!(read(&tx, dirty).unwrap().unwrap(), Intent { retained: false, ..dirty_first.clone() });
        let dirty_later = retain(&tx, dirty, exact(1)).unwrap();
        assert_eq!(dirty_later.generation, dirty_first.generation + 1);
        assert!(!release(&tx, dirty, &dirty_first).unwrap());
        assert!(release(&tx, branch, &first).is_err());
        assert_eq!(read(&tx, branch).unwrap(), Some(first.clone()));
        assert_eq!(read(&tx, explicit).unwrap(), Some(named));
        tx.commit().unwrap();
        let tx = db.transaction().unwrap();
        retain(&tx, branch, exact(2)).unwrap();
        tx.rollback().unwrap();
        assert_eq!(read(&db, branch).unwrap(), Some(first));
    }
}
