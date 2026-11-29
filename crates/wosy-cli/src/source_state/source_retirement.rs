//! Reclaim only unreferenced project-local SQLite source nodes. Named
//! daemon graph roots, artifacts, and the on-disk high-water mark are separate.
use super::{Result,SqliteSourceState};
use rusqlite::{params,TransactionBehavior};
use std::collections::HashSet;
use wosy_protocol::{Node,NodeId};

#[derive(Debug,Eq,PartialEq)]
pub struct LocalSourceRetirement {
    pub retained_roots:usize,
    pub retained_nodes:usize,
    pub removed_nodes:usize,
    pub removed_usage_receipts:usize,
}

impl SqliteSourceState{
    /// Run only in the project owner. Additional roots are borrowed owners'
    /// exact selected cuts, e.g. the last delivered and the active request.
    /// Selected/pending generations for all targets and active named pins
    /// are read in the same SQLite write transaction as the deletion.
    pub fn retire_unreferenced_local_source(&mut self,keep:&[NodeId])->Result<LocalSourceRetirement>{
        let tx=self.db.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let mut roots:HashSet<NodeId>=keep.iter().copied().collect();
        {
            let mut refs=tx.prepare(
                "SELECT selected FROM source_targets WHERE selected IS NOT NULL
                 UNION SELECT pending FROM source_targets WHERE pending IS NOT NULL
                 UNION SELECT root FROM source_pins WHERE root IS NOT NULL"
            )?;
            for id in refs.query_map([],|row|row.get::<_,[u8;32]>(0))?{
                roots.insert(NodeId(id?));
            }
        }
        // Trace/hash each immutable record once. No arbitrary graph size cut
        // is needed for retirement. Any absent/mismatched node rolls back.
        let mut seen=roots.clone();
        let mut todo:Vec<_>=roots.iter().copied().collect();
        tx.execute_batch("CREATE TEMP TABLE source_retained_nodes (digest BLOB PRIMARY KEY) WITHOUT ROWID;
                          CREATE TEMP TABLE source_retained_roots (digest BLOB PRIMARY KEY) WITHOUT ROWID;")?;
        {
            let mut root=tx.prepare("INSERT INTO source_retained_roots (digest) VALUES (?1)")?;
            for id in &roots{root.execute([id.0])?;}
            let mut get=tx.prepare("SELECT payload FROM cst.nodes WHERE digest = ?1")?;
            let mut mark=tx.prepare("INSERT INTO source_retained_nodes (digest) VALUES (?1)")?;
            while let Some(id)=todo.pop(){
                let mut rows=get.query(params![id.0])?;
                let row=rows.next()?.ok_or("retained local source root is not closed")?;
                let bytes=row.get_ref(0)?.as_blob()?;
                if Node::id(bytes)!=id{return Err("retained local source node hash mismatch".into())}
                for child in Node::child_ids(bytes).ok_or("invalid retained local source node")?{
                    if seen.insert(child){todo.push(child)}
                }
                mark.execute([id.0])?;
            }
        }
        let removed_nodes=tx.execute("DELETE FROM cst.nodes WHERE digest NOT IN (SELECT digest FROM source_retained_nodes)",[])?;
        let removed_usage_receipts=tx.execute("DELETE FROM source_root_usage WHERE root NOT IN (SELECT digest FROM source_retained_roots)",[])?;
        tx.execute_batch("DROP TABLE source_retained_nodes; DROP TABLE source_retained_roots;")?;
        tx.commit()?;
        Ok(LocalSourceRetirement{retained_roots:roots.len(),retained_nodes:seen.len(),
            removed_nodes,removed_usage_receipts})
    }
}
