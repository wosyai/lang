//! Reclaim only unreferenced project-local SQLite source nodes. Named
//! daemon graph roots, artifacts, and the on-disk high-water mark are separate.
use super::{Result, SqliteSourceState};
use rusqlite::{params, TransactionBehavior};
use wosy_protocol::{Node, NodeId};

#[derive(Debug, Eq, PartialEq)]
pub struct LocalSourceRetirement {
    pub retained_roots: usize,
    pub retained_nodes: usize,
    pub removed_nodes: usize,
    pub removed_usage_receipts: usize,
}

impl SqliteSourceState {
    /// Run only in the project owner. Additional roots are borrowed owners'
    /// exact selected cuts, e.g. the last delivered and the active request.
    /// Selected/pending generations for all targets and live source or semantic pins
    /// are read in the same SQLite write transaction as the deletion.
    pub fn retire_unreferenced_local_source(&mut self, keep: &[NodeId]) -> Result<LocalSourceRetirement> {
        let tx = self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        // The transactional table is the visited set as well as the final
        // keep index. Do not mirror the entire retained graph in a Rust set.
        tx.execute_batch(
            "CREATE TEMP TABLE source_retained_nodes (
                 digest BLOB PRIMARY KEY,
                 root INTEGER NOT NULL
             ) WITHOUT ROWID;
             INSERT OR IGNORE INTO temp.source_retained_nodes (digest, root)
                 SELECT selected, 1 FROM source_targets WHERE selected IS NOT NULL
                 UNION ALL SELECT pending, 1 FROM source_targets WHERE pending IS NOT NULL
                 UNION ALL SELECT root, 1 FROM source_pins WHERE root IS NOT NULL
                 UNION ALL SELECT source, 1 FROM semantic_pin_intents WHERE retained=1;",
        )?;
        {
            let mut mark_root = tx.prepare("INSERT OR IGNORE INTO temp.source_retained_nodes VALUES (?1, 1)")?;
            for id in keep {
                mark_root.execute([id.0])?;
            }
        }
        let mut todo = {
            let mut roots = tx.prepare("SELECT digest FROM temp.source_retained_nodes")?;
            let ids = roots.query_map([], |row| row.get::<_, [u8; 32]>(0).map(NodeId))?;
            ids.collect::<rusqlite::Result<Vec<_>>>()?
        };
        let retained_roots = todo.len();
        let mut retained_nodes = retained_roots;
        {
            let mut get = tx.prepare("SELECT payload FROM cst.nodes WHERE digest = ?1")?;
            let mut mark = tx.prepare("INSERT OR IGNORE INTO temp.source_retained_nodes VALUES (?1, 0)")?;
            while let Some(id) = todo.pop() {
                let mut rows = get.query(params![id.0])?;
                let row = rows.next()?.ok_or("retained local source root is not closed")?;
                let bytes = row.get_ref(0)?.as_blob()?;
                if Node::id(bytes) != id {
                    return Err("retained local source node hash mismatch".into());
                }
                for child in Node::child_ids(bytes).ok_or("invalid retained local source node")? {
                    if mark.execute([child.0])? == 1 {
                        todo.push(child);
                        retained_nodes = retained_nodes.checked_add(1).ok_or("retained source count overflow")?;
                    }
                }
            }
        }
        let removed_nodes = tx.execute(
            "DELETE FROM cst.nodes WHERE digest NOT IN (SELECT digest FROM temp.source_retained_nodes)", [],
        )?;
        let removed_usage_receipts = tx.execute(
            "DELETE FROM source_root_usage WHERE root NOT IN (SELECT digest FROM temp.source_retained_nodes WHERE root = 1)", [],
        )?;
        tx.execute_batch("DROP TABLE temp.source_retained_nodes;")?;
        tx.commit()?;
        Ok(LocalSourceRetirement { retained_roots, retained_nodes, removed_nodes, removed_usage_receipts })
    }
}
