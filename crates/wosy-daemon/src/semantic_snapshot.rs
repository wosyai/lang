//! Durable historical semantic snapshots, not publication of a current
//! client generation. A client still owns the exact acknowledged delivery cut.
use super::{
    child_edge, key, read_verified_node_with, retention_plan::SourceLease, write_edge,
    write_node, Result, RootedLlvmPartition, SourceStore, INTERN, NODES, SNAPSHOT_ROOTS,
};
use serde::{Deserialize, Serialize};
use surrealkv::{Durability, LSMIterator, Transaction};
use wosy_protocol::{
    source_preparation_parts, ComptimeResultRoot, Kind, Node, NodeId,
    SemanticSnapshotChildren, SemanticSnapshotRoot, SemanticSnapshotScope,
};

pub(super) const SEMANTIC_ROOTS: u8 = 16;
const SEMANTIC_QUERIES: u8 = 17;
// Source-attached queries are evictable with their exact authored root and
// are not durable pins. The key permits a bounded prefix scan for retirement.
pub(super) const INDEPENDENT_CHECKS: u8 = 19;
pub(super) const CHECK_PARTIAL_BY_SUPPORT: u8 = 20;
pub(super) const CHECK_PARTIAL_BY_OWNER: u8 = 21;

#[derive(Serialize, Deserialize)]
struct PartialCheckProjection {
    support_key: NodeId,
    owner: NodeId,
    bytes: Vec<u8>,
}

fn partial_context(input: &super::MainFlowSourceInput, epoch: super::MainFlowSemanticEpoch,
    proof: NodeId) -> Result<NodeId> {
    let mut hash = blake3::Hasher::new_derive_key("Wosy Check partial support v1");
    for component in input.checkpoint_support() {
        hash.update(&component.0);
    }
    hash.update(&epoch.checker_image.0).update(&epoch.semantic_policy.0)
        .update(&epoch.result_schema.0).update(&proof.0)
        .update(&input.layout().pointer_size.to_be_bytes())
        .update(&input.layout().pointer_alignment.to_be_bytes());
    serde_json::to_writer(&mut hash, &(&input.selection().project, &input.selection().target, input.profile()))?;
    Ok(NodeId(*hash.finalize().as_bytes()))
}

fn partial_index(namespace: u8, first: NodeId, last: NodeId) -> [u8; 65] {
    let mut index = [0; 65];
    index[..33].copy_from_slice(&key(namespace, first));
    index[33..].copy_from_slice(&last.0);
    index
}

fn read_partial_projection(tx: &Transaction, pointer: &[u8], support_key: NodeId,
    owner: NodeId) -> Result<(NodeId, Node, PartialCheckProjection)> {
    let id = NodeId(pointer.try_into().map_err(|_| "invalid Check partial index pointer")?);
    let node = read_verified_node_with(tx, id, |_| Ok(()))?;
    let record = check_partial_projection(&node, support_key, owner)?;
    Ok((id, node, record))
}

fn check_partial_projection(node: &Node, support_key: NodeId, owner: NodeId) -> Result<PartialCheckProjection> {
    if !matches!(node.kind, Kind::SemanticCheckPartial | Kind::SemanticCheckModulePartial) {
        return Err("invalid Check partial projection".into());
    }
    let record: PartialCheckProjection = serde_json::from_slice(&node.data)?;
    if record.owner != owner || record.support_key != support_key {
        return Err("Check partial projection index mismatch".into());
    }
    Ok(record)
}

pub(super) fn verify_partial_index(
    tx: &Transaction, forward: bool, index: &[u8], pointer: &[u8],
) -> Result<(NodeId, NodeId, NodeId)> {
    if index.len() != 65 { return Err("malformed Check partial index".into()); }
    let left = NodeId(index[1..33].try_into().expect("validated index"));
    let right = NodeId(index[33..].try_into().expect("validated index"));
    let (owner, support) = if forward { (left, right) } else { (right, left) };
    let reciprocal = if forward { partial_index(CHECK_PARTIAL_BY_SUPPORT, support, owner) }
        else { partial_index(CHECK_PARTIAL_BY_OWNER, owner, support) };
    if tx.get(&reciprocal)?.as_deref() != Some(pointer) {
        return Err("Check partial attachment index is not reciprocal".into());
    }
    let id = NodeId(pointer.try_into().map_err(|_| "invalid Check partial index pointer")?);
    Ok((owner, support, id))
}

pub(super) fn verify_partial_attachment(
    node: &Node, owner: NodeId, support: NodeId, owners: &mut PartialOwners,
    read: impl FnMut(NodeId) -> Result<Node>,
) -> Result<()> {
    check_partial_projection(node, support, owner)?;
    owners.verify(owner, node.kind, &node.children, read)
}

pub(super) fn retire_check_partials(tx: &mut Transaction, owner: NodeId) -> Result<()> {
    let prefix = key(CHECK_PARTIAL_BY_OWNER, owner);
    let mut removals = Vec::new();
    {
        let mut rows = tx.range(prefix.as_slice(), [CHECK_PARTIAL_BY_OWNER + 1].as_slice())?;
        rows.seek_first()?;
        while rows.valid() && rows.key().user_key().starts_with(&prefix) {
            let row = rows.key();
            let support_key = NodeId(row.user_key()[33..].try_into().map_err(|_| "invalid Check partial owner index")?);
            let value = rows.value_ref()?;
            let (id, node, _) = read_partial_projection(tx, value.as_ref(), support_key, owner)?;
            removals.push((support_key, id, node));
            rows.next()?;
        }
    }
    for (support_key, id, node) in removals {
        let reverse = partial_index(CHECK_PARTIAL_BY_SUPPORT, support_key, owner);
        if tx.get_for_update(&reverse)?.as_deref() != Some(id.0.as_slice()) {
            return Err("Check partial reverse index mismatch".into());
        }
        tx.delete(&reverse)?;
        tx.delete(&partial_index(CHECK_PARTIAL_BY_OWNER, owner, support_key))?;
        delete_semantic_node(tx, id, &node)?;
    }
    Ok(())
}

pub(super) fn independent_check_prefix(root: NodeId) -> [u8; 33] {
    key(INDEPENDENT_CHECKS, root)
}

fn independent_check_key(scope: &SemanticSnapshotScope, epoch: super::MainFlowSemanticEpoch,
    input: NodeId) -> Result<[u8; 65]> {
    let mut hash = blake3::Hasher::new_derive_key("Wosy independently retained Check projection v1");
    hash.update(&epoch.checker_image.0).update(&epoch.semantic_policy.0)
        .update(&epoch.result_schema.0).update(&input.0);
    serde_json::to_writer(&mut hash, scope)?;
    let mut index = [0; 65];
    index[..33].copy_from_slice(&independent_check_prefix(scope.authored));
    index[33..].copy_from_slice(hash.finalize().as_bytes());
    Ok(index)
}


fn query_identity(scope: &SemanticSnapshotScope, image: NodeId, epoch: super::MainFlowSemanticEpoch,
    input: NodeId) -> Result<NodeId> {
    let mut hash = blake3::Hasher::new_derive_key("Wosy durable common semantic query v1");
    hash.update(&image.0).update(&epoch.checker_image.0).update(&epoch.semantic_policy.0)
        .update(&epoch.result_schema.0).update(&input.0);
    hash.update(&serde_json::to_vec(scope)?);
    Ok(NodeId(*hash.finalize().as_bytes()))
}

#[derive(Deserialize, Serialize)]
struct BuildProjection {
    image: NodeId,
    ir: NodeId,
    payload: Vec<u8>,
}

#[derive(Deserialize, Serialize)]
struct CheckProjection {
    image: NodeId,
    policy: NodeId,
    schema: NodeId,
    input: NodeId,
    payload: Vec<u8>,
}

pub(super) fn component_payload_digest(node: &Node) -> Result<Option<NodeId>> {
    let payload = match node.kind {
        Kind::SemanticBuild => serde_json::from_slice::<BuildProjection>(&node.data)?.payload,
        Kind::SemanticCheck => serde_json::from_slice::<CheckProjection>(&node.data)?.payload,
        Kind::SemanticComptime => return Ok(None),
        _ => return Err("unexpected semantic snapshot component type".into()),
    };
    super::base_declarations::cas_digest(&payload)
}

/// This is issued internally from the owning checker, not parsed from a
/// request or accepted from another coordinator with the same epoch.
pub(super) struct CompleteCheck {
    pub(super) epoch: super::MainFlowSemanticEpoch,
    pub(super) input: NodeId,
    pub(super) bytes: Vec<u8>,
}

/// Validated references to a retained historical closure. This type does
/// not issue current-source authority or deliver any command effects.
pub struct StoredSemanticSnapshot {
    pub root: SemanticSnapshotRoot,
    pub scope: SemanticSnapshotScope,
    pub children: SemanticSnapshotChildren,
    pub checker_epoch: super::MainFlowSemanticEpoch,
    pub check_input: NodeId,
    pub compiler_image: NodeId,
}

pub(super) struct SnapshotPlan {
    pub(super) root: SemanticSnapshotRoot,
    pub(super) tx: Transaction,
    pub(super) _source: super::retention_plan::SourceRead,
}

fn intern(tx: &mut Transaction, id: NodeId, node: &Node) -> Result<()> {
    let bytes = node.encode();
    if Node::id(&bytes) != id { return Err("semantic node identity does not match its content".into()); }
    if let Some(old) = tx.get_for_update(&key(NODES, id))? {
        if old.as_slice() != bytes || tx.get(&key(INTERN, id))?.as_deref() != Some(id.0.as_slice()) {
            return Err("semantic node differs from its recorded immutable identity".into());
        }
    } else {
        write_node(tx, id, &bytes)?;
        for (i, &child) in node.children.iter().enumerate() {
            write_edge(tx, id, child_edge(node.kind, i).0, child)?;
        }
    }
    Ok(())
}

// A retained evaluator result is history, not a complete semantic snapshot
// or permission to skip the external tools.
const TYPED_COMPTIME_BY_SOURCE: u8 = 24;

pub(super) fn retire_typed_comptime(tx: &mut Transaction, source: NodeId) -> Result<()> {
    let prefix = key(TYPED_COMPTIME_BY_SOURCE, source);
    let mut stale = Vec::new();
    {
        let mut rows = tx.range(prefix.as_slice(), [TYPED_COMPTIME_BY_SOURCE + 1].as_slice())?;
        rows.seek_first()?;
        while rows.valid() && rows.key().user_key().starts_with(&prefix) {
            let value = rows.value_ref()?;
            let id = NodeId(value.as_ref().try_into().map_err(|_| "invalid typed comptime index")?);
            stale.push((rows.key().user_key().to_vec(), id));
            rows.next()?;
        }
    }
    for (index, id) in stale {
        let stored = read_verified_node_with(tx, id, |_| Ok(()))?;
        if stored.kind != Kind::SemanticComptime || stored.children != [source] {
            return Err("typed comptime index differs from its authored root".into());
        }
        delete_semantic_node(tx, id, &stored)?;
        tx.delete(&index)?;
    }
    Ok(())
}

#[cfg(target_os = "linux")]
impl SourceStore {
    pub(super) fn read_comptime_members(&self, lease: &SourceLease, requested: &[NodeId])
        -> Result<Option<std::collections::BTreeMap<NodeId, super::source_proposal::CachedComptimeMember>>> {
        use std::collections::{BTreeMap, BTreeSet};
        let grant = lease.grant();
        let Some((tx, _owner)) = self.begin_leased_source(grant, surrealkv::Mode::ReadOnly)?
            else { return Ok(None); };
        let wanted = requested.iter().copied().collect::<BTreeSet<_>>();
        let mut found = BTreeMap::new();
        let prefix = key(TYPED_COMPTIME_BY_SOURCE, grant.root);
        let mut rows = tx.range(prefix.as_slice(), [TYPED_COMPTIME_BY_SOURCE + 1].as_slice())?;
        rows.seek_first()?;
        while rows.valid() && rows.key().user_key().starts_with(&prefix) {
            let value = rows.value_ref()?;
            let id = NodeId(value.as_ref().try_into().map_err(|_| "invalid comptime member index")?);
            let node = read_verified_node_with(&tx, id, |_| Ok(()))?;
            if rows.key().user_key().get(prefix.len()..) != Some(id.0.as_slice())
                || node.kind != Kind::SemanticComptime || node.children != [grant.root] {
                return Err("retained evaluator belongs to a different source root".into());
            }
            if let Some((key, member)) = super::source_proposal::CachedComptimeMember::read(&node.data, &wanted)? {
                if found.insert(key, member.clone()).is_some_and(|prior| prior != member) {
                    return Err("conflicting results for one exact comptime key".into());
                }
            }
            rows.next()?;
        }
        Ok(lease.finish_current(|| found))
    }

    pub(super) fn retained_typed_comptime_count(&self, lease: &SourceLease) -> Result<Option<usize>> {
        let grant = lease.grant();
        let Some((tx, _owner)) = self.begin_leased_source(grant, surrealkv::Mode::ReadOnly)?
            else { return Ok(None); };
        let prefix = key(TYPED_COMPTIME_BY_SOURCE, grant.root);
        let mut rows = tx.range(prefix.as_slice(), [TYPED_COMPTIME_BY_SOURCE + 1].as_slice())?;
        rows.seek_first()?;
        let mut count = 0;
        while rows.valid() && rows.key().user_key().starts_with(&prefix) {
            let value = rows.value_ref()?;
            let id = NodeId(value.as_ref().try_into().map_err(|_| "invalid typed comptime index")?);
            let stored = read_verified_node_with(&tx, id, |_| Ok(()))?;
            if rows.key().user_key().get(prefix.len()..) != Some(id.0.as_slice())
                || stored.kind != Kind::SemanticComptime || stored.children != [grant.root] {
                return Err("typed comptime readback differs from its authored root".into());
            }
            count += 1;
            rows.next()?;
        }
        Ok(lease.finish_current(|| count))
    }

    pub(super) async fn retain_exact_typed_comptime(&self, lease: &SourceLease, data: Vec<u8>)
        -> Result<Option<bool>> {
        use std::{future::{poll_fn, Future}, task::Poll};
        let grant = lease.grant();
        let node = Node { kind: Kind::SemanticComptime, data, children: vec![grant.root] };
        let id = Node::id(&node.encode());
        let mut index = key(TYPED_COMPTIME_BY_SOURCE, grant.root).to_vec();
        index.extend_from_slice(&id.0);
        loop {
            let Some((mut tx, _owner)) = self.begin_leased_source(grant, surrealkv::Mode::ReadWrite)?
                else { return Ok(None); };
            if let Some(indexed) = tx.get(&index)? {
                if indexed.as_slice() != id.0
                    || read_verified_node_with(&tx, id, |_| Ok(()))?.encode() != node.encode() {
                    return Err("retained typed comptime evidence differs from its exact identity".into());
                }
                return Ok(lease.finish_current(|| true));
            }
            tx.set_durability(Durability::Immediate);
            intern(&mut tx, id, &node)?;
            tx.set(&index, &id.0)?;
            let mut commit = std::pin::pin!(tx.commit());
            let mut started = false;
            let committed = poll_fn(|context| {
                if started { return commit.as_mut().poll(context).map(Some); }
                lease.finish_current(|| {
                    started = true;
                    commit.as_mut().poll(context).map(Some)
                }).unwrap_or(Poll::Ready(None))
            }).await;
            match committed {
                Some(Err(surrealkv::Error::TransactionWriteConflict)) => continue,
                Some(result) => { result?; return Ok(lease.finish_current(|| false)); }
                None => return Ok(None),
            }
        }
    }
}

fn child(tx: &mut Transaction, source: NodeId, kind: Kind, data: Vec<u8>) -> Result<NodeId> {
    let node = Node { kind, data, children: vec![source] };
    let id = Node::id(&node.encode());
    intern(tx, id, &node)?;
    Ok(id)
}

pub(super) struct IndependentCheckPlan {
    pub(super) id: NodeId,
    pub(super) tx: Transaction,
    pub(super) _source: super::retention_plan::SourceRead,
}

pub(super) struct RetainedPartial {
    pub(super) inherited: bool,
    pub(super) bytes: Vec<u8>,
}

pub(super) struct PartialSupport {
    kind: Kind,
    key: NodeId,
    may_inherit: bool,
    children: Vec<NodeId>,
}

impl PartialSupport {
    pub(super) fn module(
        input: &super::MainFlowSourceInput, epoch: super::MainFlowSemanticEpoch, proof: NodeId,
        module: usize,
    ) -> Result<Self> {
        let module = input.modules().and_then(|modules| modules.get(module))
            .ok_or("checkpoint module is outside the selected source graph")?.checkpoint_module();
        let config = input.checkpoint_support()[0];
        let mut hash = blake3::Hasher::new_derive_key("Wosy local Check module partial support v1");
        hash.update(&config.0).update(&module.0)
            .update(&epoch.checker_image.0).update(&epoch.semantic_policy.0)
            .update(&epoch.result_schema.0).update(&proof.0)
            .update(&input.layout().pointer_size.to_be_bytes())
            .update(&input.layout().pointer_alignment.to_be_bytes());
        serde_json::to_writer(&mut hash, &(&input.selection().project, &input.selection().target, input.profile()))?;
        Ok(Self { kind: Kind::SemanticCheckModulePartial, key: NodeId(*hash.finalize().as_bytes()),
            may_inherit: true, children: vec![config, module] })
    }

    pub(super) fn whole(
        input: &super::MainFlowSourceInput, epoch: super::MainFlowSemanticEpoch,
        proof: super::MainFlowPartialProofContext,
    ) -> Result<Self> {
        use super::MainFlowPartialProofContext::{ExactRevision, Relocatable};
        let key = match proof {
            Relocatable(proof) => partial_context(input, epoch, proof)?,
            ExactRevision(proof) => {
                let support = partial_context(input, epoch, proof)?;
                let mut hash = blake3::Hasher::new_derive_key("Wosy exact Check continuation revision v1");
                hash.update(&support.0).update(&input.selection().root.0).update(&input.identity().0);
                NodeId(*hash.finalize().as_bytes())
            }
        };
        Ok(Self { kind: Kind::SemanticCheckPartial, key,
            may_inherit: matches!(proof, Relocatable(_)), children: input.checkpoint_support().into() })
    }

}

#[derive(Default)]
pub(super) struct PartialOwners(std::collections::BTreeMap<NodeId, PartialOwner>);

struct PartialOwner {
    components: [NodeId; 3],
    modules: Option<std::collections::BTreeSet<NodeId>>,
}

impl PartialOwners {
    fn verify(
        &mut self, owner: NodeId, kind: Kind, support: &[NodeId],
        mut read: impl FnMut(NodeId) -> Result<Node>,
    ) -> Result<()> {
        use std::collections::btree_map::Entry;
        let entry = match self.0.entry(owner) {
            Entry::Occupied(found) => found.into_mut(),
            Entry::Vacant(new) => {
                let root = read(owner)?;
                let parts = source_preparation_parts(&root).ok_or("malformed Check partial owner")?;
                new.insert(PartialOwner { components: [parts.config, parts.executable, parts.dependencies], modules: None })
            }
        };
        let valid = match kind {
            Kind::SemanticCheckPartial => support == entry.components,
            Kind::SemanticCheckModulePartial => {
                if entry.modules.is_none() {
                    let roster = read(entry.components[2])?;
                    if roster.kind != Kind::Dependencies { return Err("invalid Check partial module roster".into()); }
                    entry.modules = Some(roster.children.into_iter().collect());
                }
                support.first() == Some(&entry.components[0])
                    && support.get(1).is_some_and(|module| entry.modules.as_ref().unwrap().contains(module))
            }
            _ => false,
        };
        if !valid { return Err("Check partial support differs from its recorded derivation".into()); }
        Ok(())
    }
}

impl SourceStore {
    pub(super) fn find_check_partials<'a>(
        &self, input: &super::MainFlowSourceInput,
        proofs: impl IntoIterator<Item = &'a PartialSupport>,
    ) -> Result<Vec<Option<RetainedPartial>>> {
        let root = input.selection().root;
        let Some((tx, _read)) = self.begin_source_read(root)? else {
            return Ok(proofs.into_iter().map(|_| None).collect());
        };
        let mut owners = PartialOwners::default();
        proofs.into_iter().map(|proof| {
            owners.verify(root, proof.kind, &proof.children, |id| read_verified_node_with(&tx, id, |_| Ok(())))?;
            let (owner, bytes) = if let Some(bytes) = tx.get(&partial_index(CHECK_PARTIAL_BY_OWNER, root, proof.key))? {
                (root, bytes.to_vec())
            } else if proof.may_inherit {
                let prefix = key(CHECK_PARTIAL_BY_SUPPORT, proof.key);
                let mut rows = tx.range(prefix.as_slice(), [CHECK_PARTIAL_BY_SUPPORT + 1].as_slice())?;
                rows.seek_first()?;
                if !rows.valid() || !rows.key().user_key().starts_with(&prefix) { return Ok(None); }
                let row = rows.key();
                let owner = NodeId(row.user_key()[33..].try_into().map_err(|_| "invalid Check partial support index")?);
                (owner, rows.value_ref()?.as_ref().to_vec())
            } else {
                // Exact suspended frames have no successor owner. An
                // owner-index miss is final, even if reverse rows exist.
                return Ok(None);
            };
            let (id, node, partial) = read_partial_projection(&tx, &bytes, proof.key, owner)?;
            if tx.get(&partial_index(CHECK_PARTIAL_BY_OWNER, owner, proof.key))?.as_deref() != Some(id.0.as_slice())
                || tx.get(&partial_index(CHECK_PARTIAL_BY_SUPPORT, proof.key, owner))?.as_deref() != Some(id.0.as_slice())
                || node.kind != proof.kind || node.children != proof.children
            {
                return Err("Check partial was not derived from selected support".into());
            }
            let marker = tx.get(&key(SNAPSHOT_ROOTS, owner))?.ok_or("retired Check partial owner")?;
            super::check_source_marker(owner, &marker)?;
            owners.verify(owner, proof.kind, &proof.children, |id| read_verified_node_with(&tx, id, |_| Ok(())))?;
            Ok(Some(RetainedPartial { inherited: owner != root, bytes: partial.bytes }))
        }).collect()
    }

    pub(super) fn stage_check_partials(
        &self, input: &super::MainFlowSourceInput, artifacts: Vec<(PartialSupport, Vec<u8>, bool)>,
    ) -> Result<Option<IndependentCheckPlan>> {
        if artifacts.is_empty() { return Ok(None); }
        let owner = input.selection().root;
        let Some((read, source)) = self.begin_source_read(owner)? else { return Ok(None); };
        let mut keys = std::collections::BTreeSet::new();
        let mut owners = PartialOwners::default();
        for (proof, _, _) in &artifacts {
            if !keys.insert(proof.key) { return Err("duplicate Check partial support key".into()); }
            owners.verify(owner, proof.kind, &proof.children, |id| read_verified_node_with(&read, id, |_| Ok(())))?;
        }
        drop(read);
        let mut tx = self.tree.begin()?;
        tx.set_durability(Durability::Immediate);
        let Some(marker) = tx.get_for_update(&key(SNAPSHOT_ROOTS, owner))? else { return Ok(None); };
        super::check_source_marker(owner, &marker)?;
        let mut written = None;
        for (proof, bytes, adopt_only) in artifacts {
            if adopt_only && !proof.may_inherit {
                return Err("exact revision Check state cannot be adopted".into());
            }
            let node = Node {
                kind: proof.kind,
                data: serde_json::to_vec(&PartialCheckProjection { support_key: proof.key, owner, bytes })?,
                children: proof.children,
            };
            let id = Node::id(&node.encode());
            let reverse = partial_index(CHECK_PARTIAL_BY_SUPPORT, proof.key, owner);
            let primary = partial_index(CHECK_PARTIAL_BY_OWNER, owner, proof.key);
            let old = tx.get_for_update(&primary)?;
            if old != tx.get_for_update(&reverse)? { return Err("Check partial index mismatch".into()); }
            if (adopt_only && old.is_some()) || old.as_deref() == Some(id.0.as_slice()) { continue; }
            if let Some(old) = old {
                let (old, projection, _) = read_partial_projection(&tx, &old, proof.key, owner)?;
                delete_semantic_node(&mut tx, old, &projection)?;
            }
            intern(&mut tx, id, &node)?;
            tx.set(&primary, &id.0)?;
            tx.set(&reverse, &id.0)?;
            written = Some(id);
        }
        let Some(id) = written else { return Ok(None); };
        self.tree.flush_wal(true)?;
        Ok(Some(IndependentCheckPlan { id, tx, _source: source }))
    }

    /// A complete packet shares the exact historical Check component format,
    /// but needs no Build, builder, IR, or durable multi-query SnapshotRoot.
    pub(super) fn stage_independent_check(
        &self, grant: super::retention_plan::LeaseGrant, scope: SemanticSnapshotScope, check: CompleteCheck,
    ) -> Result<Option<IndependentCheckPlan>> {
        if grant.root != scope.authored { return Ok(None); }
        let Some((source_tx, read)) = self.begin_leased_source(grant, surrealkv::Mode::ReadOnly)?
            else { return Ok(None); };
        let config = super::source_reconciliation::checked_published_source_header(&source_tx, grant.root)?;
        let selected = wosy_protocol::BuildSourceSelection {
            root: scope.authored, project: scope.project.clone(), target: scope.target.clone(),
        };
        if !super::source_proposal::matches_source_scope(&config, &selected)
            || !config.profiles.contains_key(&scope.profile)
        { return Ok(None); }
        drop(source_tx);
        let mut tx = self.tree.begin()?;
        tx.set_durability(Durability::Immediate);
        let Some(marker) = tx.get_for_update(&key(SNAPSHOT_ROOTS, grant.root))? else { return Ok(None); };
        super::check_source_marker(grant.root, &marker)?;
        let index = independent_check_key(&scope, check.epoch, check.input)?;
        let payload = self.pack_payload(check.bytes, true)?;
        self.retained_semantic_payload(&payload, true)?;
        if super::base_declarations::cas_digest(&payload)?.is_some() {
            std::fs::File::open(&self.blobs)?.sync_all()?;
            std::fs::File::open(self.blobs.parent().expect("store CAS parent"))?.sync_all()?;
        }
        let id = child(&mut tx, grant.root, Kind::SemanticCheck, serde_json::to_vec(&CheckProjection {
            image: check.epoch.checker_image, policy: check.epoch.semantic_policy,
            schema: check.epoch.result_schema, input: check.input, payload,
        })?)?;
        if let Some(prior) = tx.get_for_update(&index)? {
            if prior.as_slice() != id.0 {
                return Err("same exact independent Check input yielded incompatible complete results".into());
            }
        } else {
            tx.set(&index, &id.0)?;
        }
        self.tree.flush_wal(true)?;
        Ok(Some(IndependentCheckPlan { id, tx, _source: read }))
    }

    pub(super) fn find_independent_check<R: serde::de::DeserializeOwned>(
        &self, grant: super::retention_plan::LeaseGrant, scope: &SemanticSnapshotScope,
        epoch: super::MainFlowSemanticEpoch, input: NodeId,
    ) -> Result<Option<(NodeId, R)>> {
        if grant.root != scope.authored { return Ok(None); }
        let Some((tx, _read)) = self.begin_leased_source(grant, surrealkv::Mode::ReadOnly)?
            else { return Ok(None); };
        let index = independent_check_key(scope, epoch, input)?;
        let Some(receipt) = tx.get(&index)? else { return Ok(None); };
        let (id, projection) = read_check_attachment(&tx, scope.authored, receipt.as_slice())?;
        if projection.image != epoch.checker_image || projection.policy != epoch.semantic_policy
            || projection.schema != epoch.result_schema || projection.input != input
        { return Err("independent Check index identity mismatch".into()); }
        let bytes = match super::base_declarations::cas_digest(&projection.payload)? {
            Some(digest) => {
                // Verify the held immutable payload before decoding. In
                // the owned graph store, publication replaces files by
                // rename and a live source lease protects this CAS file.
                use std::io::Seek;
                let mut held = std::fs::File::open(self.blob_path(digest))?;
                if blake3::Hasher::new().update_reader(&mut held)?.finalize().as_bytes() != &digest.0 {
                    return Err("independent Check CAS payload failed content verification".into());
                }
                held.seek(std::io::SeekFrom::Start(0))?;
                let mut decoder = serde_json::Deserializer::from_reader(std::io::BufReader::new(held));
                decoder.disable_recursion_limit();
                let result = R::deserialize(&mut decoder)?;
                decoder.end()?;
                result
            }
            None => {
                let mut decoder = serde_json::Deserializer::from_slice(&projection.payload[1..]);
                decoder.disable_recursion_limit();
                let result = R::deserialize(&mut decoder)?;
                decoder.end()?;
                result
            },
        };
        Ok(Some((id, bytes)))
    }
}

/// Remove only the source-scoped index and its otherwise unreferenced
/// immutable projection. Retention already excludes all active leases,
/// durable projections and pins before reaching this transaction.
pub(super) fn retire_independent_checks(tx: &mut Transaction, source: NodeId) -> Result<()> {
    let prefix = independent_check_prefix(source);
    let mut removals = std::collections::BTreeMap::new();
    {
        let mut rows = tx.range(prefix.as_slice(), [INDEPENDENT_CHECKS + 1].as_slice())?;
        rows.seek_first()?;
        while rows.valid() && rows.key().user_key().starts_with(&prefix) {
            let row = rows.key();
            let key = row.user_key();
            if key.len() != 65 { return Err("malformed independent Check index".into()); }
            let (id, _) = read_check_attachment(tx, source, rows.value_ref()?.as_ref())?;
            removals.insert(key.to_vec(), id);
            rows.next()?;
        }
    }
    let mut projections = std::collections::BTreeSet::new();
    for (index, id) in removals {
        tx.delete(&index)?;
        projections.insert(id);
    }
    for id in projections {
        if other_semantic_parent(tx, id, None)? { continue; }
        let node = read_verified_node_with(tx, id, |_| Ok(()))?;
        delete_semantic_node(tx, id, &node)?;
    }
    Ok(())
}

fn read_check_attachment(tx: &Transaction, source: NodeId, pointer: &[u8]) -> Result<(NodeId, CheckProjection)> {
    let id = NodeId(pointer.try_into().map_err(|_| "malformed independent Check attachment identity")?);
    let node = read_verified_node_with(tx, id, |_| Ok(()))?;
    if node.kind != Kind::SemanticCheck || node.children != [source] {
        return Err("independent Check attachment does not belong to its authored source".into());
    }
    Ok((id, serde_json::from_slice(&node.data)?))
}


impl SourceStore {
    pub(super) fn stage_common_snapshot(
        &self, lease: &SourceLease, scope: SemanticSnapshotScope,
        build: RootedLlvmPartition, check: CompleteCheck,
    ) -> Result<Option<SnapshotPlan>> {
        let grant = lease.grant();
        if grant.root != scope.authored || build.source_root != scope.authored || build.profile != scope.profile {
            return Err("semantic snapshot projections do not belong to the selected source/profile".into());
        }
        let Some(view) = self.leased_source_snapshot(grant)? else { return Ok(None); };
        if !self.ordinary_view_has_no_comptime(&view)? { return Ok(None); }
        let config = view.source_config()?;
        let entry = config.namespaces.get(&config.entry.package).ok_or("selected namespace missing")?;
        if entry.git.is_some() || entry.project != scope.project || config.target != scope.target
            || !config.profiles.contains_key(&scope.profile) {
            return Err("invalid authenticated semantic snapshot scope".into());
        }

        let query = query_identity(&scope, build.compiler_image, check.epoch, check.input)?;
        let complete = ComptimeResultRoot::identify(scope.authored, &scope.target, &scope.profile, [])?;
        let build_payload = self.pack_payload(build.bytes, true)?;
        let check_payload = self.pack_payload(check.bytes, true)?;
        if self.retained_semantic_payload(&build_payload, true)? != build.digest {
            return Err("emitted semantic Build projection does not match its IR digest".into());
        }
        self.retained_semantic_payload(&check_payload, true)?;
        if super::base_declarations::cas_digest(&build_payload)?.is_some()
            || super::base_declarations::cas_digest(&check_payload)?.is_some() {
            std::fs::File::open(&self.blobs)?.sync_all()?;
            // The first snapshot itself may have created the directory.
            std::fs::File::open(self.blobs.parent().expect("store CAS parent"))?.sync_all()?;
        }

        let mut tx = self.tree.begin()?;
        tx.set_durability(Durability::Immediate);
        let marker = tx.get_for_update(&key(SNAPSHOT_ROOTS, grant.root))?
            .ok_or("semantic snapshot lost its admitted authored root")?;
        super::check_source_marker(grant.root, &marker)?;
        let top = read_verified_node_with(&tx, grant.root, |_| Ok(()))?;
        let parts = source_preparation_parts(&top).ok_or("semantic source has no canonical shape")?;
        let comptime = child(&mut tx, grant.root, Kind::SemanticComptime, complete.identity().0.to_vec())?;
        let build = child(&mut tx, grant.root, Kind::SemanticBuild, serde_json::to_vec(&BuildProjection {
            image: build.compiler_image, ir: build.digest, payload: build_payload,
        })?)?;
        let check = child(&mut tx, grant.root, Kind::SemanticCheck, serde_json::to_vec(&CheckProjection {
            image: check.epoch.checker_image, policy: check.epoch.semantic_policy,
            schema: check.epoch.result_schema, input: check.input, payload: check_payload,
        })?)?;
        let (root, node) = SemanticSnapshotRoot::encode(&scope, &parts, comptime, build, check)?;
        let id = root.identity();
        intern(&mut tx, id, &node)?;
        tx.set(&key(SEMANTIC_ROOTS, id), &id.0)?;
        let indexed = key(SEMANTIC_QUERIES, query);
        if let Some(previous) = tx.get_for_update(&indexed)? {
            if previous.as_slice() != id.0 {
                return Err("same semantic query yielded incompatible immutable snapshots".into());
            }
        } else {
            tx.set(&indexed, &id.0)?;
        }
        // The previously admitted SourcePreparation can have eventual
        // durability. Flush it before this new historical root commits.
        self.tree.flush_wal(true)?;
        Ok(Some(SnapshotPlan { root, tx, _source: view.read }))
    }
}

impl SourceStore {
    fn retained_semantic_payload(&self, payload: &[u8], sync: bool) -> Result<NodeId> {
        let Some(digest) = super::base_declarations::cas_digest(payload)? else {
            return Ok(NodeId(*blake3::hash(&payload[1..]).as_bytes()));
        };
        let mut file = std::fs::File::open(self.blob_path(digest))?;
        if blake3::Hasher::new().update_reader(&mut file)?.finalize().as_bytes() != &digest.0 {
            return Err("semantic snapshot's CAS payload differs from its recorded digest".into());
        }
        if sync { file.sync_all()?; }
        Ok(digest)
    }

    /// Read exact history while holding the underlying authored lease.
    /// The initial metadata read does not open CAS files; retirement can
    /// win that race, in which case there is no current read to complete.
    pub fn read_semantic_snapshot(&self, id: SemanticSnapshotRoot) -> Result<Option<StoredSemanticSnapshot>> {
        let scope = {
            let metadata = self.tree.begin_with_mode(surrealkv::Mode::ReadOnly)?;
            let Some((scope, _)) = semantic_catalog_row(&metadata, id)? else { return Ok(None); };
            scope
        };
        let Some((tx, _read)) = self.begin_source_read(scope.authored)? else { return Ok(None); };
        self.read_semantic_snapshot_in(&tx, id)
    }

    pub(super) fn lookup_semantic_snapshot(
        &self, scope: &SemanticSnapshotScope, epoch: super::MainFlowSemanticEpoch, input: NodeId,
    ) -> Result<Option<StoredSemanticSnapshot>> {
        let Some(image) = self.derivation_image() else { return Ok(None); };
        let query = query_identity(scope, image, epoch, input)?;
        // A single guarded transaction reads both index and retained bytes.
        let Some((tx, _read)) = self.begin_source_read(scope.authored)? else { return Ok(None); };
        let Some(value) = tx.get(&key(SEMANTIC_QUERIES, query))? else { return Ok(None); };
        let id = SemanticSnapshotRoot::from_identity(NodeId(value.as_slice().try_into()?));
        let (indexed_scope, _) = semantic_catalog_row(&tx, id)?.ok_or("semantic query index names an unpublished root")?;
        if &indexed_scope != scope { return Err("semantic query index crossed its owned source".into()); }
        let result = self.read_semantic_snapshot_in(&tx, id)?
            .ok_or("semantic query index names an unpublished root")?;
        if &result.scope != scope || result.checker_epoch != epoch || result.check_input != input
            || result.compiler_image != image {
            return Err("semantic query index crossed its owned source or compiler/checker identities".into());
        }
        Ok(Some(result))
    }

    /// Remove one explicitly nominated obsolete semantic snapshot.
    /// The project client holds its SQLite source and semantic-reference
    /// cut. No external artifact or CAS blob is removed here.
    #[doc(hidden)]
    pub async fn evict_inactive_owned_semantic_snapshot(
        &self, owner: &wosy_protocol::BuildSourceSelection, obsolete_source: NodeId,
        id: SemanticSnapshotRoot,
    ) -> Result<Option<usize>> {
        use std::collections::BTreeSet;
        let mut nominated = BTreeSet::from([obsolete_source]);
        if obsolete_source == owner.root { return Ok(None); }
        let Some(_obsolete) = self.reserve_marker_retirement(nominated.clone()) else { return Ok(None); };
        let Some((_scoped, _scope_read)) = self.begin_source_read(owner.root)? else { return Ok(None); };
        let mut tx = self.tree.begin()?;
        let config = super::source_reconciliation::checked_published_source_header(&tx, owner.root)?;
        if !super::source_proposal::matches_source_scope(&config, owner) {
            return Err("semantic eviction is outside its authenticated anchor".into());
        }
        super::pins::exclude_named_source_roots(&tx, &owner.project, &mut nominated)?;
        if nominated.is_empty() { return Ok(None); }
        let Some(row) = self.read_semantic_snapshot_in(&tx, id)? else { return Ok(None); };
        if row.scope.project != owner.project || row.scope.target != owner.target || row.scope.authored != obsolete_source {
            return Err("semantic eviction crosses its selected scope".into());
        }
        let identity = id.identity();
        if super::semantic_pins::is_retained(&tx, identity)? { return Ok(None); }
        let query = query_identity(&row.scope, row.compiler_image, row.checker_epoch, row.check_input)?;
        if tx.get_for_update(&key(SEMANTIC_QUERIES, query))?.is_none_or(|stored| stored.as_slice() != identity.0)
            || tx.get_for_update(&key(SEMANTIC_ROOTS, identity))?.is_none_or(|stored| stored.as_slice() != identity.0)
        {
            return Err("semantic eviction found a contradictory marker or query index".into());
        }
        let node = read_verified_node_with(&tx, identity, |_| Ok(()))?;
        if other_semantic_parent(&tx, identity, None)? { return Ok(None); }
        let mut protected = other_catalog_components(&tx, identity, &row.children)?;
        let independent = independent_check_key(&row.scope, row.checker_epoch, row.check_input)?;
        if let Some(bound) = tx.get_for_update(&independent)? {
            let (independent, _) = read_check_attachment(&tx, row.scope.authored, bound.as_slice())?;
            if independent != row.children.check {
                return Err("independent and combined snapshots disagree about the exact Check result".into());
            }
            protected.insert(independent);
        }
        let mut removed_components = 0;
        for child in [row.children.comptime, row.children.build, row.children.check] {
            if protected.contains(&child) || other_semantic_parent(&tx, child, Some(identity))? { continue; }
            let component = read_verified_node_with(&tx, child, |_| Ok(()))?;
            delete_semantic_node(&mut tx, child, &component)?;
            removed_components += 1;
        }
        delete_semantic_node(&mut tx, identity, &node)?;
        tx.delete(&key(SEMANTIC_ROOTS, identity))?;
        tx.delete(&key(SEMANTIC_QUERIES, query))?;
        tx.set_durability(Durability::Immediate);
        match tx.commit().await {
            Ok(()) => Ok(Some(removed_components)),
            Err(surrealkv::Error::TransactionWriteConflict) => Ok(None),
            Err(error) => Err(error.into()),
        }
    }

    fn read_semantic_snapshot_in(
        &self, tx: &Transaction, id: SemanticSnapshotRoot,
    ) -> Result<Option<StoredSemanticSnapshot>> {
        let Some((scope, children)) = semantic_catalog_row(tx, id)? else { return Ok(None); };
        let root = id;
        let authored = tx.get(&key(SNAPSHOT_ROOTS, scope.authored))?
            .ok_or("semantic snapshot's authored marker is missing")?;
        super::check_source_marker(scope.authored, &authored)?;
        let source = read_verified_node_with(tx, scope.authored, |_| Ok(()))?;
        let parts = source_preparation_parts(&source).ok_or("bad semantic snapshot authored record")?;
        if [parts.config, parts.executable, parts.annotation, parts.dependencies]
            != [children.configuration, children.executable, children.annotations, children.dependencies] {
            return Err("semantic snapshot source children differ from its admitted authored graph".into());
        }
        let component = |expected, kind| -> Result<Node> {
            let node = read_verified_node_with(tx, expected, |_| Ok(()))?;
            if node.kind != kind || node.children != [scope.authored] {
                return Err("semantic snapshot projection belongs to another source".into());
            }
            Ok(node)
        };
        let comps = component(children.comptime, Kind::SemanticComptime)?;
        let empty = ComptimeResultRoot::identify(scope.authored, &scope.target, &scope.profile, [])?;
        if comps.data != empty.identity().0 { return Err("semantic snapshot comptime roots do not match".into()); }
        let build: BuildProjection = serde_json::from_slice(&component(children.build, Kind::SemanticBuild)?.data)?;
        if self.retained_semantic_payload(&build.payload, false)? != build.ir {
            return Err("semantic snapshot artifact IR provenance changed".into());
        }
        let check: CheckProjection = serde_json::from_slice(&component(children.check, Kind::SemanticCheck)?.data)?;
        self.retained_semantic_payload(&check.payload, false)?;
        let checker_epoch = super::MainFlowSemanticEpoch { checker_image: check.image,
            semantic_policy: check.policy, result_schema: check.schema };
        Ok(Some(StoredSemanticSnapshot { root, scope, children, checker_epoch,
            check_input: check.input, compiler_image: build.image }))
    }
}

pub(super) fn semantic_catalog_row(
    tx: &Transaction, id: SemanticSnapshotRoot,
) -> Result<Option<(SemanticSnapshotScope, SemanticSnapshotChildren)>> {
    let identity = id.identity();
    let Some(marker) = tx.get(&key(SEMANTIC_ROOTS, identity))? else { return Ok(None); };
    if marker.as_slice() != identity.0 { return Err("bad semantic snapshot catalog record".into()); }
    let node = read_verified_node_with(tx, identity, |_| Ok(()))?;
    let (root, scope, children) = SemanticSnapshotRoot::decode(&node).ok_or("bad semantic snapshot record")?;
    if root != id { return Err("semantic snapshot content does not match its marker".into()); }
    Ok(Some((scope, children)))
}

fn delete_semantic_node(tx: &mut Transaction, id: NodeId, node: &Node) -> Result<()> {
    use surrealkv::LSMIterator;
    if tx.get(&key(INTERN, id))?.is_none_or(|row| row.as_slice() != id.0) {
        return Err("semantic component has inconsistent interning authority".into());
    }
    let expected: std::collections::BTreeSet<_> = node.children.iter().enumerate().map(|(ordinal, &child)| {
        super::retention_plan::edge_raw(super::EDGES_OUT, id, child_edge(node.kind, ordinal).0 as u8, child)
    }).collect();
    let prefix = key(super::EDGES_OUT, id);
    let mut upper = prefix.to_vec();
    while upper.last() == Some(&u8::MAX) { upper.pop(); }
    *upper.last_mut().expect("edge namespace has a successor") += 1;
    {
        let mut seen = std::collections::BTreeSet::new();
        let mut rows = tx.range(prefix.as_slice(), upper.as_slice())?;
        rows.seek_first()?;
        while rows.valid() {
            let row: [u8; 66] = rows.key().user_key().try_into().map_err(|_| "invalid semantic edge key")?;
            if !expected.contains(&row) || !rows.value_ref()?.as_ref().is_empty() || !seen.insert(row) {
                return Err("semantic component has inconsistent outgoing edge".into());
            }
            rows.next()?;
        }
        if seen != expected { return Err("semantic component is missing an outgoing edge".into()); }
    }
    for (ordinal, &child) in node.children.iter().enumerate() {
        let role = child_edge(node.kind, ordinal).0;
        let reverse = super::retention_plan::edge_raw(super::EDGES_IN, child, role as u8, id);
        let forward = super::retention_plan::edge_raw(super::EDGES_OUT, id, role as u8, child);
        if tx.get(&reverse)?.is_none_or(|row| !row.as_slice().is_empty()) {
            return Err("semantic component is missing an exact incoming edge".into());
        }
        tx.delete(&reverse)?;
        tx.delete(&forward)?;
    }
    tx.delete(&key(INTERN, id))?;
    tx.delete(&key(NODES, id))?;
    Ok(())
}

fn other_semantic_parent(tx: &Transaction, id: NodeId, deleting: Option<NodeId>) -> Result<bool> {
    use surrealkv::LSMIterator;
    let prefix = key(super::EDGES_IN, id);
    let mut upper = prefix.to_vec();
    while upper.last() == Some(&u8::MAX) { upper.pop(); }
    *upper.last_mut().expect("edge namespace has a successor") += 1;
    let mut scan = tx.range(prefix.as_slice(), upper.as_slice())?;
    scan.seek_first()?;
    while scan.valid() {
        let row = scan.key().user_key();
        if row.len() != 66 || !row.starts_with(&prefix) || !scan.value_ref()?.as_ref().is_empty() {
            return Err("invalid semantic incoming edge".into());
        }
        if deleting.is_none_or(|parent| row[34..] != parent.0) { return Ok(true); }
        scan.next()?;
    }
    Ok(false)
}

fn other_catalog_components(
    tx: &Transaction, excluded: NodeId, candidates: &SemanticSnapshotChildren,
) -> Result<std::collections::BTreeSet<NodeId>> {
    use surrealkv::LSMIterator;
    let candidates = [candidates.comptime, candidates.build, candidates.check];
    let mut protected = std::collections::BTreeSet::new();
    let mut scan = tx.range([SEMANTIC_ROOTS].as_slice(), [SEMANTIC_ROOTS + 1].as_slice())?;
    scan.seek_first()?;
    while scan.valid() && protected.len() < candidates.len() {
        let key = scan.key().user_key();
        let id = NodeId(key.get(1..).ok_or("truncated semantic catalog key")?.try_into()?);
        if id != excluded {
            let (_, children) = semantic_catalog_row(tx, SemanticSnapshotRoot::from_identity(id))?
                .ok_or("incomplete retained semantic catalog")?;
            for child in [children.comptime, children.build, children.check] {
                if candidates.contains(&child) { protected.insert(child); }
            }
        }
        scan.next()?;
    }
    Ok(protected)
}

#[cfg(test)]
mod partial_owner_tests {
    use super::*;
    use std::collections::BTreeMap;

    #[test]
    fn each_owner_and_roster_is_verified_once_even_with_many_partial_states() {
        let id = |n| NodeId([n; 32]);
        let modules = (1..=64).map(id).collect::<Vec<_>>();
        let root = |roster| Node {
            kind: Kind::SourcePreparation,
            data: wosy_protocol::source_preparation_schema().to_vec(),
            children: vec![id(90), id(91), id(92), roster, id(93)],
        };
        let row = |children| Node { kind: Kind::Dependencies, data: Vec::new(), children };
        let graph = BTreeMap::from([
            (id(70), root(id(71))), (id(71), row(modules.clone())),
            (id(80), root(id(81))), (id(81), row(vec![id(1)])),
        ]);
        let mut reads = BTreeMap::new();
        let mut read = |node| -> Result<Node> {
            *reads.entry(node).or_insert(0) += 1;
            graph.get(&node).cloned().ok_or("unknown fixture node".into())
        };
        let mut owner = PartialOwners::default();
        owner.verify(id(70), Kind::SemanticCheckPartial, &[id(90), id(91), id(71)], &mut read).unwrap();
        for _ in 0..4 {
            for &module in &modules {
                owner.verify(id(70), Kind::SemanticCheckModulePartial, &[id(90), module], &mut read).unwrap();
            }
        }
        owner.verify(id(80), Kind::SemanticCheckModulePartial, &[id(90), id(1)], &mut read).unwrap();
        assert!(owner.verify(id(80), Kind::SemanticCheckModulePartial, &[id(90), id(2)], &mut read).is_err());
        assert_eq!(reads, BTreeMap::from([(id(70), 1), (id(71), 1), (id(80), 1), (id(81), 1)]));
    }
}
