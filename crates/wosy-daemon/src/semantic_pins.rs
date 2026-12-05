//! A local client's reflection of exact SnapshotRoot retention intents.
//! These are not remote authorization, source preparation, or Check results.

use super::{key, semantic_snapshot::semantic_catalog_row, Result, SourceStore};
use serde::{Deserialize, Serialize};
use surrealkv::{Durability, LSMIterator, Mode, Transaction};
use wosy_protocol::{NodeId, SemanticSnapshotRoot};

const SEMANTIC_PIN_INTENTS: u8 = 25;
const SEMANTIC_PINS_BY_ROOT: u8 = 26;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticPinKey {
    Named(String),
    LatestCompiledBranch(String),
    DirtyWorktree,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemanticPinIntent {
    pub key: SemanticPinKey,
    pub project: String,
    pub target: String,
    pub profile: String,
    pub source: NodeId,
    pub source_generation: i64,
    pub snapshot: NodeId,
    pub generation: i64,
    pub retained: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SemanticPinReflection {
    Durable,
    Superseded,
    MissingSnapshot,
    RetryAfterConflict,
}

impl SemanticPinIntent {
    fn validate(&self) -> Result<()> {
        let key = match &self.key {
            SemanticPinKey::Named(name) => !name.trim().is_empty() && !name.chars().any(char::is_control),
            SemanticPinKey::LatestCompiledBranch(reference) => {
                self.retained && reference.strip_prefix("refs/heads/").is_some_and(|name| !name.is_empty())
            }
            SemanticPinKey::DirtyWorktree => true,
        };
        if !key || self.project.is_empty() || self.target.is_empty() || self.profile.is_empty()
            || self.source_generation <= 0 || self.generation <= 0
        {
            return Err("invalid semantic pin intent".into());
        }
        Ok(())
    }

    fn identity(&self) -> Result<NodeId> {
        let mut hash = blake3::Hasher::new_derive_key("Wosy local semantic pin key v1");
        serde_json::to_writer(&mut hash, &(&self.project, &self.key))?;
        Ok(NodeId(*hash.finalize().as_bytes()))
    }

    fn decode(slot: NodeId, bytes: &[u8]) -> Result<Self> {
        let record: Self = serde_json::from_slice(bytes)?;
        record.validate()?;
        if record.identity()? != slot || serde_json::to_vec(&record)? != bytes {
            return Err("noncanonical semantic pin record or inconsistent slot".into());
        }
        Ok(record)
    }
}

fn reverse(root: NodeId, pin: NodeId) -> [u8; 65] {
    let mut result = [0; 65];
    result[..33].copy_from_slice(&key(SEMANTIC_PINS_BY_ROOT, root));
    result[33..].copy_from_slice(&pin.0);
    result
}

pub(super) fn is_retained(tx: &Transaction, snapshot: NodeId) -> Result<bool> {
    let prefix = key(SEMANTIC_PINS_BY_ROOT, snapshot);
    let mut rows = tx.range(prefix.as_slice(), [SEMANTIC_PINS_BY_ROOT + 1].as_slice())?;
    rows.seek_first()?;
    if !rows.valid() || !rows.key().user_key().starts_with(&prefix) {
        return Ok(false);
    }
    let encoded = rows.key();
    let slot = NodeId(encoded.user_key()[33..].try_into().map_err(|_| "malformed semantic pin reverse key")?);
    let intent = tx.get(&key(SEMANTIC_PIN_INTENTS, slot))?.ok_or("semantic pin reverse entry has no intent")?;
    let record = SemanticPinIntent::decode(slot, &intent)?;
    if rows.value()?.as_slice() != slot.0 || !record.retained || record.snapshot != snapshot {
        return Err("semantic pin reverse entry does not match the retained intent".into());
    }
    Ok(true)
}

impl SourceStore {
    /// Trusted in-process SQLite adapter only. Never accept this as an
    /// unauthenticated socket operation. Missing retained history cannot be
    /// reconstructed from a source preparation or a digest by this call.
    #[doc(hidden)]
    pub async fn reflect_semantic_pin(&self, intent: &SemanticPinIntent) -> Result<SemanticPinReflection> {
        intent.validate()?;
        let slot = intent.identity()?;
        let slot_key = key(SEMANTIC_PIN_INTENTS, slot);
        let (mut tx, _read, present) = if intent.retained {
            let (tx, guard, present) = self.begin_pin_update(intent.source)?;
            (tx, Some(guard), present)
        } else {
            (self.tree.begin_with_mode(Mode::ReadWrite)?, None, false)
        };
        let previous = tx.get_for_update(&slot_key)?.as_deref()
            .map(|bytes| SemanticPinIntent::decode(slot, bytes)).transpose()?;
        if let Some(old) = previous.as_ref() {
            if old.generation > intent.generation { return Ok(SemanticPinReflection::Superseded); }
            if old.generation == intent.generation {
                let mut requested = intent.clone();
                requested.retained = old.retained;
                if &requested != old { return Err("same semantic pin generation names a different selection".into()); }
                if !old.retained && intent.retained { return Ok(SemanticPinReflection::Superseded); }
            }
        }
        if intent.retained {
            let snapshot = SemanticSnapshotRoot::from_identity(intent.snapshot);
            let historical = present.then(|| semantic_catalog_row(&tx, snapshot)).transpose()?.flatten();
            let Some((scope, _)) = historical else { return Ok(SemanticPinReflection::MissingSnapshot); };
            if scope.authored != intent.source || scope.project != intent.project
                || scope.target != intent.target || scope.profile != intent.profile
            {
                return Err("semantic pin closure is outside its exact workspace/source/profile".into());
            }
        }
        if previous.as_ref() == Some(intent) {
            if intent.retained && tx.get(&reverse(intent.snapshot, slot))?.as_deref() != Some(slot.0.as_slice()) {
                return Err("retained semantic pin lost its reverse index".into());
            }
            return Ok(SemanticPinReflection::Durable);
        }
        if let Some(old) = previous.filter(|record| record.retained) {
            let prior = reverse(old.snapshot, slot);
            if tx.get_for_update(&prior)?.as_deref() != Some(slot.0.as_slice()) {
                return Err("semantic pin retirement contradicts its reverse index".into());
            }
            // Replacing a different source-generation that produced the
            // same root retains the same reverse entry throughout.
            if !intent.retained || old.snapshot != intent.snapshot { tx.delete(&prior)?; }
        }
        if intent.retained { tx.set(&reverse(intent.snapshot, slot), &slot.0)?; }
        tx.set(&slot_key, &serde_json::to_vec(intent)?)?;
        tx.set_durability(Durability::Immediate);
        match tx.commit().await {
            Ok(()) => Ok(SemanticPinReflection::Durable),
            Err(surrealkv::Error::TransactionWriteConflict) => Ok(SemanticPinReflection::RetryAfterConflict),
            Err(error) => Err(error.into()),
        }
    }
}
