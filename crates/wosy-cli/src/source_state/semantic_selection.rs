//! A client generation selector is mutable; it never changes immutable
//! history or carries permission to run effects.
use super::{read_selection, AcknowledgedSourceGeneration, Result, SqliteSourceState};
use rusqlite::{params, OptionalExtension, TransactionBehavior};
use wosy_protocol::{NodeId, SemanticSnapshotRoot};

impl SqliteSourceState {
    pub(super) fn select_durable_semantic(
        &mut self, source: &AcknowledgedSourceGeneration, profile: &str, snapshot: SemanticSnapshotRoot,
        authorize: impl FnOnce(rusqlite::Transaction<'_>) -> Result<bool>,
    ) -> Result<bool> {
        let chosen = source.selection();
        if self.project.to_str() != Some(chosen.project.as_str()) { return Ok(false); }
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        if !source.matches(read_selection(&tx, &chosen.target)?) { return Ok(false); }
        tx.execute(
            "INSERT INTO selected_semantic_snapshots(target, profile, source, generation, snapshot)
             VALUES (?1, ?2, ?3, ?4, ?5)
             ON CONFLICT(target,profile) DO UPDATE SET source=excluded.source,
                generation=excluded.generation, snapshot=excluded.snapshot
             WHERE source <> excluded.source OR generation <> excluded.generation OR snapshot <> excluded.snapshot",
            params![chosen.target, profile, chosen.root.0, source.generation(), snapshot.identity().0],
        )?;
        tx.execute(
            "INSERT INTO current_semantic_selection VALUES(0,?1,?2,?3,?4,?5)
             ON CONFLICT(singleton) DO UPDATE SET target=excluded.target,
                profile=excluded.profile, source=excluded.source,
                generation=excluded.generation, snapshot=excluded.snapshot
             WHERE target<>excluded.target OR profile<>excluded.profile OR source<>excluded.source
                OR generation<>excluded.generation OR snapshot<>excluded.snapshot",
            params![chosen.target, profile, chosen.root.0, source.generation(), snapshot.identity().0],
        )?;
        authorize(tx)
    }

    /// The row is a local reference only. It is meaningful for this exact
    /// acknowledgement, not a claim that external files have not changed or
    /// that the remote store still holds the referenced historical graph.
    pub fn acknowledged_semantic_snapshot(
        &self, source: &AcknowledgedSourceGeneration, profile: &str,
    ) -> Result<Option<SemanticSnapshotRoot>> {
        let chosen = source.selection();
        if self.project.to_str() != Some(chosen.project.as_str()) { return Ok(None); }
        let row = self.db.query_row(
            "SELECT stored.snapshot FROM selected_semantic_snapshots AS stored
             JOIN source_targets AS active ON active.target = stored.target
              AND active.selected = stored.source AND active.selected_generation = stored.generation
             WHERE stored.target = ?1 AND stored.profile = ?2 AND stored.source = ?3 AND stored.generation = ?4",
            params![chosen.target, profile, chosen.root.0, source.generation()],
            |row| row.get::<_, [u8; 32]>(0),
        ).optional()?;
        Ok(row.map(|id| SemanticSnapshotRoot::from_identity(NodeId(id))))
    }
}
