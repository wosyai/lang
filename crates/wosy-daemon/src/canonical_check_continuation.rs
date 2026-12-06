//! Exact producer-owned startup state for an already loaded canonical Check graph.
//! Uses the shared project store without requiring a Build source-root / grammar
//! receipt. This namespace cannot be read as a Build artifact or a Check verdict.
use crate::{key,NodeId,Result,SourceStore};
use surrealkv::{Durability,Mode};
const CHECK_STARTUP_SLOT:u8=27;

#[derive(Clone,Copy)]
pub struct CanonicalCheckSlot { name:NodeId, exact:[u8;32] }
impl CanonicalCheckSlot {
    /// Store scope is one project. Only the latest checkpoint per (target,profile)
    /// survives; the independent exact key includes all evaluator inputs.
    pub fn new(target:&str,profile:&str,exact:[u8;32])->Self {
        let mut h=blake3::Hasher::new_derive_key("WOSY canonical Check target/profile slot v1");
        for value in [target,profile]{
            h.update(&(value.len() as u128).to_be_bytes()).update(value.as_bytes());
        }
        Self{name:NodeId(*h.finalize().as_bytes()),exact}
    }
}
impl SourceStore {
    pub fn canonical_check_continuation(&self, selection:CanonicalCheckSlot)->Result<Option<Vec<u8>>> {
        let tx=self.tree.begin_with_mode(Mode::ReadOnly)?;
        let Some(data)=tx.get(&key(CHECK_STARTUP_SLOT,selection.name))? else {return Ok(None)};
        if data.len()<=64 {return Err("incomplete canonical Check checkpoint".into())}
        if blake3::hash(&data[64..]).as_bytes()!=&data[32..64] {return Err("corrupt canonical Check checkpoint".into())}
        if selection.exact.as_slice()!=&data[..32]{return Ok(None)}
        Ok(Some(data[64..].to_vec()))
    }
    /// Only call after a completed canonical evaluator exchange, while holding the
    /// normal project Check custody. Absence of new/reusable state retires the slot.
    pub async fn replace_canonical_check_continuation(&self, selection:CanonicalCheckSlot, next:Option<&[u8]>)->Result<()> {
        let storage_key=key(CHECK_STARTUP_SLOT,selection.name);
        let mut tx=self.tree.begin_with_mode(Mode::ReadWrite)?;
        tx.set_durability(Durability::Immediate);
        match next {
            Some([])=>return Err("empty canonical Check checkpoint".into()),
            Some(bytes)=>{
                let mut record=Vec::with_capacity(64+bytes.len());
                record.extend_from_slice(&selection.exact);
                record.extend_from_slice(blake3::hash(bytes).as_bytes());
                record.extend_from_slice(bytes);
                if tx.get(&storage_key)?.as_deref()==Some(record.as_slice()){return Ok(())}
                tx.set(&storage_key,&record)?;
            }
            None=>{if tx.get(&storage_key)?.is_none(){return Ok(())} tx.delete(&storage_key)?;}
        }
        tx.commit().await?;
        Ok(())
    }
}
