//! Durable historical semantic snapshots, not publication of a current
//! client generation. A client still owns the exact acknowledged delivery cut.
use super::{
    child_edge, key, read_verified_node_with, retention_plan::SourceLease, write_edge,
    write_node, Result, RootedLlvmPartition, SourceStore, INTERN, NODES, SNAPSHOT_ROOTS,
};
use serde::{Deserialize, Serialize};
use surrealkv::{Durability, Transaction};
use wosy_protocol::{
    source_preparation_parts, ComptimeResultRoot, Kind, Node, NodeId,
    SemanticSnapshotChildren, SemanticSnapshotRoot, SemanticSnapshotScope,
};

pub(super) const SEMANTIC_ROOTS: u8 = 16;
const SEMANTIC_QUERIES: u8 = 17;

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

fn child(tx: &mut Transaction, source: NodeId, kind: Kind, data: Vec<u8>) -> Result<NodeId> {
    let node = Node { kind, data, children: vec![source] };
    let id = Node::id(&node.encode());
    intern(tx, id, &node)?;
    Ok(id)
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

    /// Read the exact previously admitted closure from one MVCC cut. Does
    /// not provide a current generation, issue effects or act on a selector.
    pub fn read_semantic_snapshot(&self, id: SemanticSnapshotRoot) -> Result<Option<StoredSemanticSnapshot>> {
        let tx = self.tree.begin_with_mode(surrealkv::Mode::ReadOnly)?;
        self.read_semantic_snapshot_in(&tx, id)
    }

    pub(super) fn lookup_semantic_snapshot(
        &self, scope: &SemanticSnapshotScope, epoch: super::MainFlowSemanticEpoch, input: NodeId,
    ) -> Result<Option<StoredSemanticSnapshot>> {
        // Exact running compiler image, not a version label, participates
        // even when the selected source and checker epoch stayed the same.
        let Some(image) = self.derivation_image() else { return Ok(None); };
        let query = query_identity(scope, image, epoch, input)?;
        let tx = self.tree.begin_with_mode(surrealkv::Mode::ReadOnly)?;
        let Some(value) = tx.get(&key(SEMANTIC_QUERIES, query))? else { return Ok(None); };
        let id = SemanticSnapshotRoot::from_identity(NodeId(value.as_slice().try_into()?));
        let result = self.read_semantic_snapshot_in(&tx, id)?
            .ok_or("semantic query index names an unpublished root")?;
        if &result.scope != scope || result.checker_epoch != epoch || result.check_input != input
            || result.compiler_image != image {
            return Err("semantic query index crossed its owned source or compiler/checker identities".into());
        }
        Ok(Some(result))
    }

    fn read_semantic_snapshot_in(
        &self, tx: &Transaction, id: SemanticSnapshotRoot,
    ) -> Result<Option<StoredSemanticSnapshot>> {
        let identity = id.identity();
        let Some(marker) = tx.get(&key(SEMANTIC_ROOTS, identity))? else { return Ok(None); };
        if marker.as_slice() != identity.0 { return Err("bad semantic snapshot catalog record".into()); }
        let node = read_verified_node_with(tx, identity, |_| Ok(()))?;
        let (root, scope, children) = SemanticSnapshotRoot::decode(&node).ok_or("bad semantic snapshot record")?;
        if root != id { return Err("semantic snapshot content does not match its marker".into()); }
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
