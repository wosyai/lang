//! The daemon selects fragments, never executes them. The client runs the
//! builder/runner and contributes immutable, context-bound result nodes.
mod rank;

use crate::graph::{Edge, EdgeKind, Error, Node, NodeId, NodeKind};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// The original authored region, before the real compiler closes a
/// specialization. This node is not an evaluator or a result.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct AuthoredFragment {
    pub package: wosy_protocol::Identity,
    pub identifier: String,
    pub source: wosy_syntax::SourceIdentity,
    pub birth: crate::graph::RevisionEvent,
    pub selector: Vec<u32>,
    pub span: wosy_syntax::ByteSpan,
}

/// Current source capability separate from the compiler's lexical AST.
pub struct FragmentAnchor {
    authored: AuthoredFragment,
    node: Node,
}

impl FragmentAnchor {
    pub fn authored(&self) -> &AuthoredFragment { &self.authored }
    pub fn node(&self) -> &Node { &self.node }
    pub fn into_node(self) -> Node { self.node }
}

pub struct DiscoveredFragment {
    authored: AuthoredFragment,
    node: Node,
    #[cfg(feature = "compiler-kernel")]
    body: wosy_compiler::ScalarBlock,
}

impl DiscoveredFragment {
    pub fn authored(&self) -> &AuthoredFragment { &self.authored }
    pub fn node(&self) -> &Node { &self.node }
    #[cfg(feature = "compiler-kernel")]
    pub fn body(&self) -> &wosy_compiler::ScalarBlock { &self.body }

    pub fn into_nodes(self) -> Result<Vec<Node>, Error> {
        #[cfg(feature = "compiler-kernel")]
        {
            let lexical_ast = Node::new(NodeKind::ComptimeLexicalAst,
                serde_json::to_vec(&("comptime-lexical-ast-v1", &self.body))?,
                vec![Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: self.node.id()? }])?;
            Ok(vec![self.node, lexical_ast])
        }
        #[cfg(not(feature = "compiler-kernel"))]
        { Ok(vec![self.node]) }
    }
}

impl AuthoredFragment {
    /// Resolve only files actually authorized by this project's current
    /// source root, using the canonical CST already stored there.
    pub fn selected_anchors(
        graph: &crate::graph::GraphRead<'_>, package: wosy_protocol::Identity,
        source: &wosy_syntax::SourceIdentity,
    ) -> Result<Vec<FragmentAnchor>, Error> {
        Self::anchor_nodes(graph, package, source).map(|nodes| nodes.into_iter().map(|(anchor, _)| anchor).collect())
    }

    pub fn selected(
        graph: &crate::graph::GraphRead<'_>, package: wosy_protocol::Identity,
        source: &wosy_syntax::SourceIdentity,
    ) -> Result<Vec<DiscoveredFragment>, Error> {
        Self::anchor_nodes(graph, package, source)?.into_iter().map(|(anchor, _syntax)| {
            #[cfg(feature = "compiler-kernel")]
            let body = wosy_compiler::derive_scalar_comptime_body(&_syntax)
                .ok_or(Error::Invalid("canonical compile-time body no longer derives"))?;
            Ok(DiscoveredFragment {
                authored: anchor.authored, node: anchor.node,
                #[cfg(feature = "compiler-kernel")] body,
            })
        }).collect()
    }

    fn anchor_nodes(
        graph: &crate::graph::GraphRead<'_>, package: wosy_protocol::Identity,
        source: &wosy_syntax::SourceIdentity,
    ) -> Result<Vec<(FragmentAnchor, wosy_syntax::CstNode)>, Error> {
        let file = graph.selected_executable(package, &source.path, source.project.clone(), source.package.clone())?
            .ok_or(Error::Invalid("compile-time region source is not selected"))?;
        if &file.source != source {
            return Err(Error::Invalid("compile-time fragment belongs to a different executable revision"));
        }
        let canonical = file.restore()?;
        let mut fragments = canonical.root.descendants().filter_map(|node| wosy_syntax::comptime_fragment_syntax(&node)
            .map(|block| (node, block))).peekable();
        if fragments.peek().is_none() { return Ok(Vec::new()); }
        let birth = match graph.selected_file_birth(package, &source.path)? {
            Some(birth) => birth,
            None => graph.selected_snapshot()?.event,
        };
        fragments.map(|(syntax, block)| {
            let selector = canonical.unique_executable_selector(block.span, wosy_syntax::SyntaxKind::ComptimeExpr)
                .ok_or(Error::Invalid("compile-time region is not uniquely anchored"))?;
            let fragment = Self { package, identifier: block.identifier.text().to_owned(),
                source: canonical.source.clone(), birth, selector, span: block.span };
            let node = Node::new(NodeKind::ComptimeSource, serde_json::to_vec(&fragment)?,
                vec![Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: file.id }])?;
            Ok((FragmentAnchor { authored: fragment, node }, syntax))
        }).collect()
    }
}

pub struct DuplicateIdentifier {
    pub earlier: AuthoredFragment,
    pub repeated: AuthoredFragment,
}

/// Source declaration identity is per package. No body hash or ordinal
/// can turn two declarations of the same identifier into specializations.
pub fn package_fragments(
    fragments: impl IntoIterator<Item = DiscoveredFragment>,
) -> Result<BTreeMap<(wosy_protocol::Identity, String), DiscoveredFragment>, DuplicateIdentifier> {
    let mut selected = BTreeMap::new();
    for fragment in fragments {
        let key = (fragment.authored.package, fragment.authored.identifier.clone());
        match selected.entry(key) {
            std::collections::btree_map::Entry::Vacant(entry) => { entry.insert(fragment); }
            std::collections::btree_map::Entry::Occupied(entry) => {
                return Err(DuplicateIdentifier { earlier: entry.get().authored.clone(), repeated: fragment.authored });
            }
        }
    }
    Ok(selected)
}

#[cfg(feature = "compiler-kernel")]
#[derive(Copy, Clone, Debug, Eq, PartialEq, Serialize)]
enum WatchSide { Owner, Consumer }

#[cfg(feature = "compiler-kernel")]
pub(crate) fn watch_policy(
    anchor: &FragmentAnchor, consumer: wosy_protocol::Identity,
    rules: &wosy_project::comptime_watch::WatchRules,
) -> Result<Node, Error> {
    let fragment = anchor.authored();
    Node::new(NodeKind::ComptimeWatchPolicy,
        serde_json::to_vec(&("comptime-watch-policy-v1", fragment.package, consumer, &fragment.identifier, rules))?,
        vec![])
}

/// Content identities observed by the client for an authenticated package
/// and identifier. This does not create mounts, copy watched files into the
/// daemon, or grant authority to re-read them.
#[cfg(feature = "compiler-kernel")]
pub struct WatchEvidence {
    pub rules: NodeId,
    pub files: BTreeMap<String, NodeId>,
    pub nodes: Vec<Node>,
    pub fingerprints: wosy_protocol::comptime_key::WatchIdentities,
}

#[cfg(feature = "compiler-kernel")]
pub fn watch_evidence(
    anchor: &FragmentAnchor, consumer: wosy_protocol::Identity, binding: Option<&str>,
    rules: &wosy_project::comptime_watch::WatchRules,
    observed: &wosy_project::comptime_watch::WatchObservation,
) -> Result<WatchEvidence, Error> {
    rules.validate_observation(observed)?;
    let authored = anchor.authored();
    let declaration = wosy_protocol::ComptimeDeclaration { package: authored.package,
        identifier: authored.identifier.clone(), dependency_binding: binding.map(str::to_owned) };
    let fingerprints = wosy_protocol::comptime_key::WatchIdentities::observed(&declaration,
        consumer, &rules.owner, &rules.consumer, &observed.owner, &observed.consumer)?;
    let policy = watch_policy(anchor, consumer, rules)?;
    let rules = policy.id()?;
    let mut nodes = vec![policy];
    let mut files = BTreeMap::new();
    for (prefix, side, package, entries) in [
        ("owner", WatchSide::Owner, authored.package, &observed.owner),
        ("consumer", WatchSide::Consumer, consumer, &observed.consumer),
    ] {
        for (path, identity) in entries {
            if path.is_empty() || path.split('/').any(|part| part.is_empty() || part == "." || part == "..") {
                return Err(Error::Invalid("observed comptime watch path is not canonical"));
            }
            let node = Node::new(NodeKind::ComptimeWatchedFile,
                serde_json::to_vec(&("comptime-watch-content-v1", side, package, path, identity))?, vec![])?;
            files.insert(format!("{prefix}/{path}"), node.id()?);
            nodes.push(node);
        }
    }
    Ok(WatchEvidence { rules, files, nodes, fingerprints })
}

/// Canonical compiled evaluator bytes and their compiler encoding identity.
/// Its outgoing relation is the ABI schema, not the current source
/// position. A reached invocation associates this node with its own
/// source evidence; editing another declaration need not change this IR.
#[cfg(feature = "compiler-kernel")]
pub struct EvaluatorCode { node: Node, id: NodeId, schema: NodeId }

#[cfg(feature = "compiler-kernel")]
impl EvaluatorCode {
    const HEADER: &'static [u8] = b"WOSY-COMPTIME-LLVM-1\0";

    pub fn from_partition(
        partition: &wosy_compiler::LlvmPartition, emitter: [u8; 32], schema: &Node,
    ) -> Result<Self, Error> {
        if schema.kind() != NodeKind::ComptimeResultSchema || partition.functions.is_empty() {
            return Err(Error::Invalid("comptime evaluator lacks an emitted function or typed result schema"));
        }
        let mut data = Vec::from(Self::HEADER);
        data.extend(emitter);
        partition.write_text(&mut data)?;
        let schema = schema.id()?;
        let node = Node::new(NodeKind::ComptimeEvaluatorIr, data, vec![
            Edge { kind: EdgeKind::DerivedFrom, slot: 0, to: schema },
        ])?;
        Ok(Self { id: node.id()?, node, schema })
    }

    pub fn id(&self) -> NodeId { self.id }

    pub fn node(&self) -> &Node { &self.node }

    pub fn into_node(self) -> Node { self.node }

    pub(crate) fn validate_selection(&self, anchor: &FragmentAnchor, expected: &ComptimeInputs) -> Result<(), Error> {
        if self.id != expected.fragment_ir || self.schema != expected.result_schema
            || anchor.authored.package.0 != expected.package
            || anchor.authored.identifier != expected.identifier
        {
            return Err(Error::Invalid("compiled evaluator does not match its admitted specialization"));
        }
        Ok(())
    }

    /// Produce executable wire IR from the exact graph node, never from a
    /// parallel source artifact supplied by the client.
    pub fn request(
        &self, anchor: &FragmentAnchor, expected: &ComptimeInputs, parameters: &Node,
    ) -> Result<wosy_protocol::ComptimeFragment, Error> {
        self.validate_selection(anchor, expected)?;
        let code = self.node.data().strip_prefix(Self::HEADER)
            .and_then(|bytes| bytes.get(32..)).filter(|bytes| !bytes.is_empty())
            .ok_or(Error::Invalid("compiled evaluator contains no canonical IR"))?;
        Ok(wosy_protocol::ComptimeFragment {
            fragment: anchor.node.id()?.wire(), declaration: expected.declaration(),
            specialization: wosy_protocol::Identity(expected.specialize),
            evaluator_ir: code.to_vec(), compiler_inputs: expected.compiler_inputs(),
            parameter_values_json: expected.parameter_values(parameters)?.to_vec(),
            expected_inputs: expected.key()?.wire(),
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ComptimeInputs {
    /// Stable package identity; changing an unrelated file should not
    /// replace it with a new package identity or hide the original owner.
    pub package: [u8; 32],
    pub dependency_binding: Option<String>,
    pub identifier: String,
    pub fragment_ir: NodeId,
    pub result_schema: NodeId,
    pub specialize: [u8; 32],
    pub consumed_values: NodeId,
    pub target_and_profile: NodeId,
    pub runner_and_toolchain: NodeId,
    pub compile_parameters: NodeId,
    pub build_permissions: NodeId,
    pub comptime_builder: NodeId,
    /// Includes both the package's watch policy and consumer watch_add, so a
    /// change of matching semantics cannot reuse a coincidentally equal set.
    pub watch_rules: NodeId,
    pub matching_files: BTreeMap<String, NodeId>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub watch_fingerprints: Option<wosy_protocol::comptime_key::WatchIdentities>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub command_fingerprints: Option<wosy_protocol::comptime_key::CommandIdentities>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parameter_fingerprint: Option<wosy_protocol::Identity>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct ComptimeKey([u8; 32]);

impl ComptimeKey {
    pub fn wire(self) -> wosy_protocol::Identity { wosy_protocol::Identity(self.0) }
}

impl ComptimeInputs {
    pub fn declaration(&self) -> wosy_protocol::ComptimeDeclaration {
        wosy_protocol::ComptimeDeclaration {
            package: wosy_protocol::Identity(self.package),
            dependency_binding: self.dependency_binding.clone(),
            identifier: self.identifier.clone(),
        }
    }

    /// Pair the client-observed wire identity with the canonical stored
    /// watch policy and watched-file edges. The staged nodes must accompany
    /// this admitted context so reinserting a warm result still owns them.
    #[cfg(feature = "compiler-kernel")]
    pub fn install_watches(&mut self, evidence: WatchEvidence) -> Vec<Node> {
        self.apply_watches(&evidence);
        evidence.nodes
    }

    #[cfg(feature = "compiler-kernel")]
    pub(crate) fn apply_watches(&mut self, evidence: &WatchEvidence) {
        self.watch_rules = evidence.rules;
        self.matching_files.clone_from(&evidence.files);
        self.watch_fingerprints = Some(evidence.fingerprints.clone());
    }

    #[cfg(feature = "compiler-kernel")]
    pub fn install_commands(
        &mut self, evidence: wosy_project::comptime_config::ComptimeCommandEvidence,
    ) -> Result<Vec<Node>, Error> {
        self.command_fingerprints = Some(evidence.fingerprints().into());
        let records = evidence.records.map(|data| Node::new(NodeKind::TargetInput, data, vec![]));
        let [target, runner, permissions, builder] = records;
        let (target, runner, permissions, builder) = (target?, runner?, permissions?, builder?);
        self.target_and_profile = target.id()?;
        self.runner_and_toolchain = runner.id()?;
        self.build_permissions = permissions.id()?;
        self.comptime_builder = builder.id()?;
        Ok(vec![target, runner, permissions, builder])
    }

    #[cfg(feature = "compiler-kernel")]
    pub(crate) fn validate_commands(&self, held: &BTreeMap<NodeId, Node>) -> Result<(), Error> {
        use wosy_project::comptime_config::ComptimeCommandEvidence;
        let actual = self.command_fingerprints
            .ok_or(Error::Invalid("comptime selection lacks current consuming commands"))?;
        for (node, fingerprint) in [
            (self.target_and_profile, actual.target_and_profile),
            (self.runner_and_toolchain, actual.runner_and_toolchain),
            (self.build_permissions, actual.build_permissions),
            (self.comptime_builder, actual.comptime_builder),
        ] {
            if !held.get(&node).is_some_and(|node| node.kind() == NodeKind::TargetInput
                && ComptimeCommandEvidence::fingerprint(node.data()) == fingerprint.0)
            {
                return Err(Error::Invalid("consuming comptime command does not match its own graph evidence"));
            }
        }
        Ok(())
    }

    #[cfg(feature = "compiler-kernel")]
    pub fn install_parameters(
        &mut self, values: &BTreeMap<String, serde_json::Value>, reads: Vec<Edge>,
    ) -> Result<Node, Error> {
        let canonical = serde_json::to_vec(values)?;
        self.parameter_fingerprint = Some(wosy_protocol::comptime_key::parameters_identity(&canonical));
        let node = Node::new(NodeKind::TargetInput, canonical, reads)?;
        self.compile_parameters = node.id()?;
        Ok(node)
    }

    #[cfg(feature = "compiler-kernel")]
    pub(crate) fn parameter_values<'a>(&self, selected: &'a Node) -> Result<&'a [u8], Error> {
        if selected.kind() != NodeKind::TargetInput || selected.id()? != self.compile_parameters
            || Some(wosy_protocol::comptime_key::parameters_identity(selected.data())) != self.parameter_fingerprint
        {
            return Err(Error::Invalid("comptime parameter values do not match their selected graph node"));
        }
        Ok(selected.data())
    }

    pub fn compiler_inputs(&self) -> wosy_protocol::comptime_key::CompilerInputs {
        wosy_protocol::comptime_key::CompilerInputs {
            fragment_ir: self.fragment_ir.wire(), result_schema: self.result_schema.wire(),
            consumed_values: self.consumed_values.wire(),
            compile_parameters: self.parameter_fingerprint.unwrap_or_else(|| self.compile_parameters.wire()),
        }
    }

    pub fn wire_inputs(&self) -> wosy_protocol::comptime_key::EffectiveComptimeInputs {
        let mut wire = wosy_protocol::comptime_key::EffectiveComptimeInputs {
            package: self.package,
            dependency_binding: self.dependency_binding.clone(),
            identifier: self.identifier.clone(),
            fragment_ir: self.fragment_ir.wire(),
            result_schema: self.result_schema.wire(),
            specialize: self.specialize,
            consumed_values: self.consumed_values.wire(),
            target_and_profile: self.target_and_profile.wire(),
            runner_and_toolchain: self.runner_and_toolchain.wire(),
            compile_parameters: self.parameter_fingerprint.unwrap_or_else(|| self.compile_parameters.wire()),
            build_permissions: self.build_permissions.wire(),
            comptime_builder: self.comptime_builder.wire(),
            watch_rules: self.watch_fingerprints.as_ref().map_or(self.watch_rules.wire(), |value| value.rules),
            matching_files: self.watch_fingerprints.as_ref().map_or_else(
                || self.matching_files.iter().map(|(path, id)| (path.clone(), id.wire())).collect(),
                |value| value.files.clone(),
            ),
        };
        if let Some(commands) = self.command_fingerprints { wire.select_commands(commands); }
        wire
    }

    pub fn key(&self) -> Result<ComptimeKey, Error> {
        if self.watch_fingerprints.as_ref().is_some_and(|value|
            !value.files.keys().eq(self.matching_files.keys()))
        {
            return Err(Error::Invalid("comptime watch evidence does not match its graph relation set"));
        }
        self.wire_inputs().identity().map(|identity| ComptimeKey(identity.0)).map_err(Error::Io)
    }

    fn edges(&self) -> Result<Vec<Edge>, Error> {
        [
            self.fragment_ir, self.consumed_values, self.target_and_profile,
            self.runner_and_toolchain, self.compile_parameters, self.build_permissions,
            self.comptime_builder, self.watch_rules, self.result_schema,
        ].into_iter().chain(self.matching_files.values().copied()).enumerate()
            .map(|(slot, to)| Ok(Edge {
                kind: EdgeKind::DerivedFrom,
                slot: u32::try_from(slot).map_err(|_| Error::Invalid("comptime input index exceeds format"))?,
                to,
            })).collect()
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct ComptimeValue {
    pub evaluated_key: ComptimeKey,
    pub value: Vec<u8>,
}

impl ComptimeValue {
    pub fn verify(&self, expected: &ComptimeInputs) -> Result<Node, Error> {
        if self.evaluated_key != expected.key()? {
            return Err(Error::Invalid("comptime result came from a different input context"));
        }
        let context = serde_json::to_vec(expected)?;
        let extent = u32::try_from(context.len()).map_err(|_| Error::Invalid("comptime value context exceeds graph format"))?;
        let mut data = Vec::with_capacity(RESULT_VALUE_PREFIX.len() + 4 + context.len() + self.value.len());
        data.extend_from_slice(RESULT_VALUE_PREFIX);
        data.extend_from_slice(&extent.to_be_bytes());
        data.extend_from_slice(&context);
        data.extend_from_slice(&self.value);
        Node::new(NodeKind::Comptime, data, expected.edges()?)
    }

    fn read_graph_value(node: &Node) -> Result<(ComptimeInputs, Self), Error> {
        if node.kind() != NodeKind::Comptime {
            return Err(Error::Invalid("indexed node is not an evaluator value"));
        }
        let (inputs, output): (ComptimeInputs, Self) = if let Some(data) =
            node.data().strip_prefix(RESULT_VALUE_PREFIX)
        {
            let header: [u8; 4] = data.get(..4).and_then(|bytes| bytes.try_into().ok())
                .ok_or(Error::Invalid("comptime result lacks its context extent"))?;
            let end = 4usize.checked_add(u32::from_be_bytes(header) as usize)
                .ok_or(Error::Invalid("comptime result context extent overflows"))?;
            let raw_inputs = data.get(4..end).ok_or(Error::Invalid("comptime result context is truncated"))?;
            let inputs: ComptimeInputs = serde_json::from_slice(raw_inputs)?;
            if serde_json::to_vec(&inputs)? != raw_inputs {
                return Err(Error::Invalid("noncanonical comptime result context"));
            }
            let output = Self { evaluated_key: inputs.key()?, value: data[end..].to_vec() };
            (inputs, output)
        } else {
            // Previously written immutable result nodes still validate
            // against their original deterministic encoding.
            let record: (ComptimeInputs, Self) = serde_json::from_slice(node.data())?;
            if serde_json::to_vec(&record)? != node.data() {
                return Err(Error::Invalid("noncanonical legacy comptime result"));
            }
            record
        };
        if output.evaluated_key != inputs.key()? || inputs.edges()? != node.edges() {
            return Err(Error::Invalid("comptime value disagrees with its typed dependency relations"));
        }
        Ok((inputs, output))
    }
}

// A graph value contains deterministic typed metadata once followed by the
// serialized evaluator value as bytes, not an expanded JSON integer array.
const RESULT_VALUE_PREFIX: &[u8] = b"WCV1\0";

/// Keep invocation identity separate from evaluator equivalence. Two sites
/// with the same IR, specialization and dependencies may share one value
/// without becoming the same occurrence or losing either binding.
type Invocation = ([u8; 32], [u8; 32]);

fn result_root(
    bindings: BTreeMap<Invocation, (ComptimeKey, NodeId)>,
    values: BTreeMap<[u8; 32], (NodeId, Node)>,
    source: &BTreeMap<[u8; 32], NodeId>,
) -> Result<(Node, Vec<Node>), Error> {
    let mut edges = Vec::new();
    let mut nodes = Vec::new();
    edges.extend(rank::build(values.iter().map(|(key, (id, _))| (*key, *id)),
        rank::Index::Value, &mut nodes)?);
    nodes.extend(values.into_values().map(|(_, value)| value));
    let mut by_invocation = BTreeMap::new();
    for (invocation, (key, id)) in bindings {
        let mut relations = vec![Edge { kind: EdgeKind::Uses, slot: 0, to: id }];
        if let Some(&to) = source.get(&invocation.0) {
            relations.push(Edge { kind: EdgeKind::AppliesTo, slot: 0, to });
        }
        let binding = Node::new(NodeKind::ComptimeInvocation, serde_json::to_vec(&(invocation, key))?, relations)?;
        if by_invocation.insert(rank::invocation_key(invocation.0, invocation.1), binding.id()?).is_some() {
            return Err(Error::Invalid("duplicate exact comptime invocation index key"));
        }
        nodes.push(binding);
    }
    edges.extend(rank::build(by_invocation, rank::Index::Invocation, &mut nodes)?);
    Ok((Node::new(NodeKind::Comptime, Vec::new(), edges)?, nodes))
}

/// Immutable accepted values are loaded from the projection's authorized
/// graph transaction, never from a caller-provided or previous pending root.
pub struct AcceptedComptime {
    bindings: BTreeMap<Invocation, ComptimeKey>,
    values: BTreeMap<ComptimeKey, (NodeId, ComptimeInputs, ComptimeValue)>,
}

impl AcceptedComptime {
    /// Select one exact value from an authenticated prior result root
    /// without loading unrelated invocations or payloads. Roots predating
    /// the value index are ordinary point-lookup misses.
    pub async fn rank(
        graph: &crate::graph::GraphRead<'_>, expected: &ComptimeInputs,
    ) -> Result<Option<ComptimeValue>, Error> {
        rank::read(graph, expected).await
    }

    /// Read a single bound invocation without scanning every occurrence or
    /// touching unrelated payloads. Unlike rank, this observes the actual
    /// occurrence's own immutable relation, not a reusable equal recipe.
    /// The caller must have independently reconstructed the current inputs.
    pub async fn read_invocation(
        graph: &crate::graph::GraphRead<'_>, fragment: wosy_protocol::Identity,
        expected: &ComptimeInputs,
    ) -> Result<Option<ComptimeValue>, Error> {
        let invocation = (fragment.0, expected.specialize);
        let Some(binding) = rank::lookup(graph, rank::Index::Invocation,
            rank::invocation_key(invocation.0, invocation.1)).await? else { return Ok(None); };
        if binding.kind() != NodeKind::ComptimeInvocation
            || binding.edges().iter().any(|edge| !matches!((edge.kind, edge.slot), (EdgeKind::Uses, 0) | (EdgeKind::AppliesTo, 0)))
        {
            return Err(Error::Invalid("indexed compile-time invocation has the wrong shape"));
        }
        let (recorded, key): (Invocation, ComptimeKey) = serde_json::from_slice(binding.data())?;
        if recorded != invocation {
            return Err(Error::Invalid("indexed compile-time invocation has a different authored anchor"));
        }
        let Some(anchor) = graph.selected_relation_async(&binding, EdgeKind::AppliesTo, 0).await? else {
            return Ok(None); // Older unauthored result evidence is not a current invocation.
        };
        if anchor.kind() != NodeKind::ComptimeSource || anchor.id()?.wire() != fragment {
            return Err(Error::Invalid("indexed compile-time invocation has a different authored anchor"));
        }
        if key != expected.key()? { return Ok(None); }
        let Some(node) = graph.selected_relation_async(&binding, EdgeKind::Uses, 0).await? else {
            return Err(Error::Invalid("indexed compile-time invocation did not retain its evaluator value"));
        };
        let (inputs, output) = ComptimeValue::read_graph_value(&node)?;
        if &inputs != expected || output.evaluated_key != key {
            return Err(Error::Invalid("indexed compile-time invocation has different selected inputs"));
        }
        Ok(Some(output))
    }

    /// Explicit full listing for recovery tools. Point readers do not
    /// allocate this list or read unrelated invocation values.
    pub(crate) async fn binding_records(
        graph: &crate::graph::GraphRead<'_>, root: &Node,
    ) -> Result<Vec<Node>, Error> {
        if root.edge(EdgeKind::About, rank::Index::Invocation as u32).is_some() {
            rank::invocations(graph, root).await
        } else {
            graph.selected_children_async(root, EdgeKind::Contains).await
        }
    }

    pub async fn read(graph: &crate::graph::GraphRead<'_>) -> Result<Self, Error> {
        let root = graph.component_async(crate::graph::RootKind::Comptime).await?
            .ok_or(Error::Invalid("projection has no accepted comptime values"))?;
        if !root.data().is_empty() {
            return Err(Error::Invalid("projection did not select a comptime result root"));
        }
        let mut values = BTreeMap::<ComptimeKey, (NodeId, ComptimeInputs, ComptimeValue)>::new();
        let mut bindings = BTreeMap::new();
        if root.edges().iter().any(|edge| !matches!((edge.kind, edge.slot), (EdgeKind::Contains, _) | (EdgeKind::About, 0 | 1))) {
            return Err(Error::Invalid("compile-time result root contains the wrong relation"));
        }
        for binding in Self::binding_records(graph, &root).await? {
            if binding.kind() != NodeKind::ComptimeInvocation || binding.edges().iter()
                .any(|edge| !matches!((edge.kind, edge.slot), (EdgeKind::Uses, 0) | (EdgeKind::AppliesTo, 0)))
            {
                return Err(Error::Invalid("invalid comptime invocation binding"));
            }
            let (invocation, key): (Invocation, ComptimeKey) = serde_json::from_slice(binding.data())?;
            let Some(value_edge) = binding.edge(EdgeKind::Uses, 0) else {
                return Err(Error::Invalid("comptime binding does not have one value edge"));
            };
            if binding.edge(EdgeKind::AppliesTo, 0).is_some_and(|edge| edge.to.wire().0 != invocation.0)
                || bindings.insert(invocation, key).is_some()
            {
                return Err(Error::Invalid("invalid comptime invocation value edge"));
            }
            if let Some((id, inputs, _)) = values.get(&key) {
                if *id != value_edge.to || inputs.specialize != invocation.1 {
                    return Err(Error::Invalid("comptime invocation changed the value of an existing key"));
                }
                continue;
            }
            let Some(value_node) = graph.selected_relation_async(&binding, EdgeKind::Uses, 0).await? else {
                return Err(Error::Invalid("comptime invocation did not select an evaluator value"));
            };
            if value_node.kind() != NodeKind::Comptime {
                return Err(Error::Invalid("comptime invocation selected the wrong node kind"));
            }
            let (inputs, output) = ComptimeValue::read_graph_value(&value_node)?;
            if inputs.specialize != invocation.1 || output.evaluated_key != key || value_node.id()? != value_edge.to {
                return Err(Error::Invalid("comptime invocation disagrees with its verified evaluator inputs"));
            }
            values.insert(key, (value_edge.to, inputs, output));
        }
        Ok(Self { bindings, values })
    }

    /// Rank an already authenticated value by the current, independently
    /// closed producer inputs, without claiming that any previous invocation
    /// identifies the current source occurrence. The next draft binds this
    /// immutable value to its own invocation through `accept_results`.
    pub fn reusable_value(&self, expected: &ComptimeInputs) -> Result<Option<&ComptimeValue>, Error> {
        let Some((_, recorded, output)) = self.values.get(&expected.key()?) else {
            return Ok(None);
        };
        Ok((recorded == expected).then_some(output))
    }

    pub fn get(
        &self, fragment: wosy_protocol::Identity, specialize: wosy_protocol::Identity, expected: &ComptimeInputs,
    ) -> Option<&ComptimeValue> {
        let key = self.bindings.get(&(fragment.0, specialize.0))?;
        let (_, inputs, value) = self.values.get(key)?;
        (inputs == expected).then_some(value)
    }
}

/// A preparation enumerates the invocations actually requested by its
/// compiler. A transport result cannot add an invocation of its own or
/// omit one. The prior graph supplies already validated retained values.
pub struct ExpectedInvocation {
    pub fragment: wosy_protocol::Identity,
    pub inputs: ComptimeInputs,
    pub retained: Option<std::sync::Arc<ComptimeValue>>,
}

/// Rebind exact retained values to new requested invocations. The caller
/// already checked that the producer's request/expected lists agree; this
/// graph capability is the request's authenticated preceding snapshot.
pub(crate) async fn bind_retained_values(
    graph: &crate::graph::GraphRead<'_>, expected: &mut [ExpectedInvocation],
) -> Result<(), Error> {
    let mut ranks = BTreeMap::new();
    for invocation in expected.iter_mut().filter(|row| row.retained.is_none()) {
        use std::collections::btree_map::Entry;
        let key = invocation.inputs.key()?;
        let (typed_inputs, rank) = match ranks.entry(key) {
            Entry::Occupied(found) => found.into_mut(),
            Entry::Vacant(open) => {
                let rank = AcceptedComptime::rank(graph, &invocation.inputs).await?;
                open.insert((&invocation.inputs, rank.map(std::sync::Arc::new)))
            }
        };
        if *typed_inputs != &invocation.inputs {
            return Err(Error::Invalid("equal comptime keys name different typed inputs"));
        }
        if let Some(value) = rank {
            invocation.retained = Some(value.clone());
        }
    }
    Ok(())
}

#[cfg(test)]
pub(crate) async fn retain_selected_prior(
    graph: &crate::graph::GraphRead<'_>, expected: &mut [ExpectedInvocation],
    missing: &mut Vec<wosy_protocol::ComptimeFragment>,
) -> Result<(), Error> {
    bind_retained_values(graph, expected).await?;
    let rebound: std::collections::BTreeSet<_> = expected.iter().filter(|row| row.retained.is_some())
        .map(|row| (row.fragment, wosy_protocol::Identity(row.inputs.specialize))).collect();
    missing.retain(|fragment| !rebound.contains(&(fragment.fragment, fragment.specialization)));
    Ok(())
}

pub fn accept_results(
    preparation: wosy_protocol::Identity,
    expected: Vec<ExpectedInvocation>,
    submitted: Vec<wosy_protocol::ComptimeResult>,
    validate: impl FnMut(&ExpectedInvocation, &ComptimeValue) -> Result<(), Error>,
) -> Result<(Node, Vec<Node>), Error> {
    accept_with_source(preparation, expected, submitted, &BTreeMap::new(), validate)
}

/// Live producer selection supplies exact current authored source
/// nodes separately from code and session data. Previous snapshots may
/// omit this relation but cannot stand in for the current source binding.
pub(crate) fn accept_with_source(
    preparation: wosy_protocol::Identity,
    expected: Vec<ExpectedInvocation>,
    submitted: Vec<wosy_protocol::ComptimeResult>,
    source: &BTreeMap<[u8; 32], NodeId>,
    mut validate: impl FnMut(&ExpectedInvocation, &ComptimeValue) -> Result<(), Error>,
) -> Result<(Node, Vec<Node>), Error> {
    let mut supplied = BTreeMap::new();
    for value in submitted {
        let invocation = (value.fragment.0, value.specialization.0);
        if value.preparation != preparation || supplied.insert(invocation, value).is_some() {
            return Err(Error::Invalid("unexpected or duplicate comptime result"));
        }
    }
    let mut bindings = BTreeMap::new();
    let mut verified = BTreeMap::<[u8; 32], (NodeId, Node, ComptimeInputs, std::sync::Arc<ComptimeValue>)>::new();
    for mut request in expected {
        let key = request.inputs.key()?;
        let invocation = (request.fragment.0, request.inputs.specialize);
        let sent = supplied.remove(&invocation);
        let value = match (request.retained.take(), sent) {
            (Some(value), None) => value,
            (None, Some(value)) => std::sync::Arc::new(ComptimeValue {
                evaluated_key: ComptimeKey(value.effective_inputs.0),
                value: value.value,
            }),
            (Some(_), Some(_)) => return Err(Error::Invalid("client supplied a retained comptime invocation")),
            (None, None) => {
                // The live scheduler only submits the first invocation for
                // each exact cold recipe. Later independent source bindings
                // can share its already validated immutable payload.
                verified.get(&key.0)
                    .filter(|(_, _, inputs, _)| source.contains_key(&invocation.0) && inputs == &request.inputs)
                    .map(|(_, _, _, value)| std::sync::Arc::clone(value))
                    .ok_or(Error::Invalid("missing comptime result for selected invocation"))?
            }
        };
        if value.evaluated_key != key {
            return Err(Error::Invalid("comptime result came from a different input context"));
        }
        validate(&request, &value)?;
        let id = match verified.entry(key.0) {
            std::collections::btree_map::Entry::Occupied(entry) => {
                let (id, _, inputs, prior_value) = entry.get();
                if inputs != &request.inputs
                    || (!std::sync::Arc::ptr_eq(prior_value, &value) && **prior_value != *value)
                {
                    return Err(Error::Invalid("one comptime evaluator context returned different values"));
                }
                *id
            }
            std::collections::btree_map::Entry::Vacant(entry) => {
                let node = value.verify(&request.inputs)?;
                let id = node.id()?;
                entry.insert((id, node, request.inputs, value));
                id
            }
        };
        if bindings.insert(invocation, (key, id)).is_some() {
            return Err(Error::Invalid("duplicate comptime invocation binding"));
        }
    }
    if !supplied.is_empty() {
        return Err(Error::Invalid("client supplied an invocation that Prepare did not request"));
    }
    result_root(bindings, verified.into_iter().map(|(key, (id, node, _, _))| (key, (id, node))).collect(), source)
}

/// Retain evaluator results under the exact authenticated draft that
/// requested them. This is only a compilation input: no Prepare, Build or
/// Check root is published by this transaction.
#[cfg(feature = "compiler-kernel")]
pub async fn retain_draft_results(
    store: &crate::graph::GraphStore,
    draft: crate::graph::SnapshotId,
    expected: Vec<ExpectedInvocation>,
    submitted: Vec<wosy_protocol::ComptimeResult>,
    retention: crate::graph::LeaseGrant,
    now: u64,
    validate: impl FnMut(&ExpectedInvocation, &ComptimeValue) -> Result<(), Error>,
) -> Result<crate::graph::SnapshotId, Error> {
    use crate::graph::RootKind;
    if retention.expires_unix_millis <= now {
        return Err(Error::Invalid("comptime result retention is already expired"));
    }
    let (_, scope) = store.read_authorized(draft.wire(), retention.principal, now).await?
        .ok_or(Error::Invalid("comptime input does not name a retained authorized draft"))?;
    let mut snapshot = scope.selected_snapshot()?;
    if scope.component_async(RootKind::ComptimeDraft).await?.is_none()
        || [RootKind::Preparation, RootKind::Comptime, RootKind::Build, RootKind::Check]
            .into_iter().any(|role| snapshot.roots.contains_key(&role))
    {
        return Err(Error::Invalid("evaluator results must descend from an unevaluated draft"));
    }
    drop(scope);
    let (result, mut nodes) = accept_results(draft.wire(), expected, submitted, validate)?;
    let root = result.id()?;
    snapshot.roots.insert(RootKind::Comptime, root);
    nodes.push(result);
    store.publish_comptime_draft_results(draft, now, &snapshot, nodes, retention).await.map(|batch| batch.snapshot())
}

#[cfg(test)]
mod tests {
    use super::*;
    use wosy_protocol::{ComptimeResult, Identity};

    fn inputs() -> ComptimeInputs {
        let id = Node::new(NodeKind::Lowered, vec![1], Vec::new()).unwrap().id().unwrap();
        ComptimeInputs {
            package: [14; 32],
            dependency_binding: None,
            identifier: "schema_bundle".into(),
            fragment_ir: id,
            result_schema: id,
            specialize: [9; 32],
            consumed_values: id,
            target_and_profile: id,
            runner_and_toolchain: id,
            compile_parameters: id,
            build_permissions: id,
            comptime_builder: id,
            watch_rules: id,
            matching_files: BTreeMap::new(), watch_fingerprints: None, command_fingerprints: None, parameter_fingerprint: None,
        }
    }

    #[test]
    fn wire_key_keeps_the_existing_canonical_hash() {
        let mut selected = inputs();
        selected.dependency_binding = Some("dep".into());
        selected.matching_files.insert("owner/schema".into(), selected.watch_rules);
        let mut old = blake3::Hasher::new_derive_key("Wosy comptime evaluator inputs v4");
        old.update(&serde_json::to_vec(&selected).unwrap());
        assert_eq!(selected.key().unwrap().0, *old.finalize().as_bytes());
        assert_eq!(selected.declaration(), selected.wire_inputs().declaration());
    }

    /// Fixture represents a canonical one-byte scalar, not an analysis
    /// producer. The live callback belongs to the real compiler.
    fn one_byte(_: &ExpectedInvocation, value: &ComptimeValue) -> Result<(), Error> {
        if value.value.len() == 1 { Ok(()) } else { Err(Error::Invalid("expected one-byte fixture value")) }
    }

    #[cfg(feature = "compiler-kernel")]
    #[test]
    fn resolved_watch_inputs_do_not_mix_ownership_or_invalidate_other_files() {
        use wosy_project::comptime_watch::{WatchObservation, WatchRules};
        let authored = AuthoredFragment {
            package: Identity([1; 32]), identifier: "table".into(),
            birth: crate::graph::RevisionEvent::from_producer_event([2; 32]),
            source: wosy_syntax::SourceIdentity::new("repo".into(), "dep".into(), "a.w".into(), "rev".into()),
            selector: vec![3], span: wosy_syntax::ByteSpan::new(40, 65),
        };
        let node = Node::new(NodeKind::ComptimeSource, serde_json::to_vec(&authored).unwrap(), vec![]).unwrap();
        let fragment = FragmentAnchor { authored, node };
        let rules = WatchRules { owner: vec!["table.bin".into()], consumer: vec!["table.bin".into()] };
        let mut observed = WatchObservation {
            owner: [("table.bin".into(), [3; 32])].into(),
            consumer: [("table.bin".into(), [3; 32])].into(),
        };
        let first = watch_evidence(&fragment, Identity([2; 32]), Some("dep"), &rules, &observed).unwrap();
        assert_ne!(first.files["owner/table.bin"], first.files["consumer/table.bin"]);
        observed.owner.insert("table.bin".into(), [5; 32]);
        let second = watch_evidence(&fragment, Identity([2; 32]), Some("dep"), &rules, &observed).unwrap();
        observed.consumer.insert("unselected.bin".into(), [5; 32]);
        assert!(watch_evidence(&fragment, Identity([2; 32]), Some("dep"), &rules, &observed).is_err());
        observed.consumer.remove("unselected.bin");
        assert_eq!(first.rules, second.rules);
        assert_eq!(first.files["consumer/table.bin"], second.files["consumer/table.bin"]);
        assert_ne!(first.files["owner/table.bin"], second.files["owner/table.bin"]);
        assert_ne!(first.rules.wire(), first.fingerprints.rules);
        let mut input = inputs();
        let expected = second.fingerprints.clone();
        let watch_nodes = input.install_watches(second);
        assert_eq!(watch_nodes.len(), 3);
        let wire = input.wire_inputs();
        assert_eq!(wire.watch_rules, expected.rules);
        assert_eq!(wire.matching_files, expected.files);
        assert!(input.key().is_ok());
        input.matching_files.clear();
        assert!(input.key().is_err());
    }

    #[cfg(feature = "compiler-kernel")]
    #[test]
    fn one_current_watch_report_admits_two_specializations_but_not_wrong_policy() {
        use crate::{prepare::PreparationRequest, project_route::CommandPlan};
        use wosy_project::compilation_selection::Selection;
        use wosy_protocol::{CommandTarget, Projection, WorkspaceRevision,
            comptime_key::{WatchIdentities, WatchReport}};
        struct Temp(std::path::PathBuf);
        impl Drop for Temp {
            fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); }
        }
        let temp = Temp(std::env::temp_dir().join(format!("wosy-comptime-round-{}", std::process::id())));
        std::fs::create_dir_all(temp.0.join("tests")).unwrap();
        std::fs::write(temp.0.join("tests/smoke.w"), b"%%start\n%%end").unwrap();
        std::fs::write(temp.0.join("table.bin"), b"known bytes").unwrap();
        let manifest = format!("{}\ncomptime_builder = 'llvm_wasm'\ncomptime_runner = 'wasmtime'\nbuild_permissions = []\nbuild_mounts = []\n[limits]\nmax_lowered_statements_per_file = 10000\n[comptime.table]\nwatch = ['table.bin']\n",
            include_str!("../../../stdlib/wosy.toml"));
        std::fs::write(temp.0.join("wosy.toml"), manifest).unwrap();
        let selection = Selection::load(&temp.0, None, None, &BTreeMap::new()).unwrap();
        let package = Identity(selection.local_package);
        let fill = Identity([6; 32]);
        let plan = CommandPlan::load(&temp.0, &PreparationRequest {
            projection: Projection::Build, base: None, deltas: vec![],
            revision: WorkspaceRevision {
                event: fill, previous_observation: None, executable_inputs: fill, git: None,
                project_config: Identity(selection.project_configuration),
                dependencies: Identity(selection.dependency_inputs), grammar: fill, lowering: fill,
                profile: Identity(selection.profile_inputs),
                target: Some(CommandTarget { target: selection.target.clone(), profile: selection.profile.clone(),
                    dependency_check: None }),
                parameter_overrides: BTreeMap::new(),
            },
        }).unwrap();
        let authored = AuthoredFragment { package, identifier: "table".into(),
            source: wosy_syntax::SourceIdentity::new("project".into(), selection.project.package.clone(),
                "tests/smoke.w".into(), "r1".into()),
            birth: crate::graph::RevisionEvent::from_producer_event([1; 32]),
            selector: vec![1], span: wosy_syntax::ByteSpan::new(3, 6),
        };
        let anchor = FragmentAnchor { node: Node::new(NodeKind::ComptimeSource,
            serde_json::to_vec(&authored).unwrap(), vec![]).unwrap(), authored };
        let actual = plan.comptime_command_evidence().unwrap();
        let command = selection.comptime_commands().unwrap();
        let client = wosy_project::comptime_config::ComptimeCommandEvidence::selected(&selection, &command).unwrap();
        assert_eq!(actual.fingerprints(), client.fingerprints());
        let mut recipe = inputs();
        let staged = recipe.install_commands(actual).unwrap();
        let staged = staged.into_iter().map(|node| (node.id().unwrap(), node)).collect();
        assert!(recipe.validate_commands(&staged).is_ok());
        assert_ne!(recipe.wire_inputs().comptime_builder, recipe.comptime_builder.wire());
        let mut changed = recipe.clone();
        changed.command_fingerprints.as_mut().unwrap().runner_and_toolchain = fill;
        assert!(changed.validate_commands(&staged).is_err());
        assert_ne!(changed.key().unwrap(), recipe.key().unwrap());
        let selected = selection.comptime_watches(None, "table").unwrap();
        let declaration = wosy_protocol::ComptimeDeclaration { package, identifier: "table".into(), dependency_binding: None };
        let observed = selected.observe().unwrap();
        let report = WatchReport {
            observed_rules: WatchIdentities::rule_identity(&declaration, package,
                &selected.rules().owner, &selected.rules().consumer).unwrap(),
            declaration: declaration.clone(), owner_files: observed.owner, consumer_files: observed.consumer,
        };
        let evidence = plan.admit_comptime_watch_round([&anchor, &anchor], vec![report.clone()]).unwrap();
        assert_eq!(evidence.len(), 1);
        assert!(evidence[&declaration].files.contains_key("owner/table.bin"));
        assert!(plan.admit_comptime_watch_round([&anchor], vec![]).is_err());
        assert!(plan.admit_comptime_watch_round([&anchor], vec![report.clone(), report.clone()]).is_err());
        let incorrect = WatchReport { observed_rules: fill, ..report.clone() };
        assert!(matches!(plan.admit_comptime_watch_round([&anchor], vec![incorrect]), Err(Error::ObservationChanged)));

    }

    #[cfg(feature = "compiler-kernel")]
    #[tokio::test]
    async fn emitted_ir_wire_bytes_belong_to_the_exact_schema_and_source_binding() {
        use crate::{graph::{GraphStore, RootKind, Snapshot}, session::{SelectedComptime, SelectedEvaluator}};
        use std::sync::Arc;
        let source = wosy_syntax::SourceIdentity::new("repo".into(), "sample".into(), "fixture.w".into(), "r1".into());
        let parsed = wosy_syntax::parse(source.clone(),
            "%%start\nu8() example = fn { 42 };\n%%end".into(), &[]);
        assert!(parsed.errors.is_empty());
        let validation = wosy_compiler::derive_scalar_program(&parsed);
        let partition = wosy_compiler::emit_scalar_llvm(&validation).unwrap();
        let schema = Node::new(NodeKind::ComptimeResultSchema, b"fixture:u8".to_vec(), vec![]).unwrap();
        let code = Arc::new(EvaluatorCode::from_partition(&partition, [6; 32], &schema).unwrap());
        let node_id = code.node().id().unwrap();
        assert_ne!(node_id, EvaluatorCode::from_partition(&partition, [7; 32], &schema).unwrap().node().id().unwrap());
        let mut input = inputs();
        input.fragment_ir = node_id;
        input.result_schema = schema.id().unwrap();
        let dep = Node::new(NodeKind::TargetInput, b"fixture input".to_vec(), vec![]).unwrap();
        let dep_id = dep.id().unwrap();
        input.consumed_values = dep_id;
        input.target_and_profile = dep_id;
        input.runner_and_toolchain = dep_id;
        let parameters = input.install_parameters(&BTreeMap::new(), vec![]).unwrap();
        input.build_permissions = dep_id;
        input.comptime_builder = dep_id;
        input.watch_rules = dep_id;
        input.watch_fingerprints = Some(wosy_protocol::comptime_key::WatchIdentities { rules: dep_id.wire(), files: BTreeMap::new() });
        let fingerprint = wosy_project::comptime_config::ComptimeCommandEvidence::fingerprint(dep.data());
        input.command_fingerprints = Some([fingerprint; 4].into());
        let anchor = |birth: u8| {
            let authored = AuthoredFragment { package: Identity(input.package),
                identifier: input.identifier.clone(), source: source.clone(),
                birth: crate::graph::RevisionEvent::from_producer_event([birth; 32]),
                selector: vec![1], span: wosy_syntax::ByteSpan::new(17, 19),
            };
            let node = Node::new(NodeKind::ComptimeSource, serde_json::to_vec(&authored).unwrap(), vec![]).unwrap();
            FragmentAnchor { node, authored }
        };
        let first = code.request(&anchor(1), &input, &parameters).unwrap();
        let later = code.request(&anchor(9), &input, &parameters).unwrap();
        assert_ne!(first.fragment, later.fragment);
        assert_eq!(first.expected_inputs, later.expected_inputs);
        assert_eq!(first.evaluator_ir, partition.to_text().into_bytes());
        let wrong = ComptimeInputs { result_schema: input.fragment_ir, ..input.clone() };
        assert!(code.request(&anchor(1), &wrong, &parameters).is_err());
        let plan = || SelectedComptime {
            invocations: [1, 9].into_iter().map(|birth| SelectedEvaluator {
                authored: Arc::new(anchor(birth)), code: code.clone(), inputs: input.clone(),
            }).collect(),
            evidence: vec![schema.clone(), dep.clone(), parameters.clone()],
        };
        let (expected, cold, staged) = plan().schedule(None).await.unwrap();
        assert_eq!(cold.len(), 1, "equal cold contexts transmit one evaluator payload");
        assert_eq!(staged.iter().filter(|node| node.kind() == NodeKind::ComptimeEvaluatorIr).count(), 1);
        assert_eq!(staged.iter().filter(|node| node.kind() == NodeKind::ComptimeSource).count(), 2);
        let prep = Identity([5; 32]);
        let submitted: Vec<_> = cold.iter().map(|fragment| ComptimeResult {
            preparation: prep, fragment: fragment.fragment, specialization: fragment.specialization,
            effective_inputs: fragment.expected_inputs, value: vec![42],
        }).collect();
        let binding = [anchor(1), anchor(9)].into_iter().map(|anchor| {
            let id = anchor.node().id().unwrap();
            (id.wire().0, id)
        }).collect();
        let (root, mut nodes) = accept_with_source(prep, expected, submitted, &binding, one_byte).unwrap();
        let mut roots = BTreeMap::from([(RootKind::Comptime, root.id().unwrap())]);
        nodes.push(root);
        nodes.extend(staged);
        for (kind, role) in [(NodeKind::ProjectConfig, RootKind::ProjectConfig),
            (NodeKind::SourceTree, RootKind::ExecutableSource), (NodeKind::AnnotationTree, RootKind::Annotations),
            (NodeKind::Dependency, RootKind::Dependencies)]
        {
            let leaf = Node::new(kind, vec![], vec![]).unwrap();
            roots.insert(role, leaf.id().unwrap());
            nodes.push(leaf);
        }
        struct Temp(std::path::PathBuf);
        impl Drop for Temp { fn drop(&mut self) { let _ = std::fs::remove_dir_all(&self.0); } }
        let temp = Temp(std::env::temp_dir().join(format!("wosy-eval-rank-{}", std::process::id())));
        let graph = GraphStore::open(&temp.0, 1_048_576, 1_048_576).await.unwrap();
        let accepted = graph.publish(&Snapshot {
            roots, event: crate::graph::RevisionEvent::from_producer_event([1; 32]),
        }, nodes).await.unwrap();
        let prior = graph.read(accepted).await.unwrap().unwrap();
        let restored = AcceptedComptime::read(&prior).await.unwrap();
        assert!(restored.get(first.fragment, first.specialization, &input).is_some());
        assert!(restored.get(later.fragment, later.specialization, &input).is_some());
        let (expected, warm, _) = plan().schedule(Some(&prior)).await.unwrap();
        assert!(warm.is_empty(), "an equal verified value does not transmit evaluator IR");
        let [a, b] = expected.as_slice() else { panic!("distinct authored invocations"); };
        assert!(Arc::ptr_eq(a.retained.as_ref().unwrap(), b.retained.as_ref().unwrap()));
        drop(prior);
        graph.close().await.unwrap();

    }

    #[test]
    fn evaluator_value_storage_does_not_expand_the_payload() {
        let input = inputs();
        let output = ComptimeValue { evaluated_key: input.key().unwrap(), value: vec![255; 4096] };
        let node = output.verify(&input).unwrap();
        let legacy = serde_json::to_vec(&(&input, &output)).unwrap();
        assert!(node.data().len() < legacy.len() / 2);
        assert_eq!(ComptimeValue::read_graph_value(&node).unwrap(), (input.clone(), output.clone()));
        let legacy = Node::new(NodeKind::Comptime, legacy, input.edges().unwrap()).unwrap();
        assert_eq!(ComptimeValue::read_graph_value(&legacy).unwrap(), (input, output));
    }

    #[test]
    fn retained_and_fresh_comptime_select_the_same_graph_value() {
        let preparation = Identity([1; 32]);
        let fragment = Identity([2; 32]);
        let inputs = inputs();
        let key = inputs.key().unwrap();
        let submitted = ComptimeResult {
            preparation,
            fragment,
            specialization: Identity(inputs.specialize),
            effective_inputs: Identity(key.0),
            value: vec![42],
        };
        let expectation = |retained| ExpectedInvocation {
            fragment,
            inputs: inputs.clone(),
            retained,
        };
        let (cold, _) = accept_results(preparation, vec![expectation(None)], vec![submitted.clone()], one_byte).unwrap();
        let (warm, _) = accept_results(preparation, vec![expectation(Some(std::sync::Arc::new(ComptimeValue {
            evaluated_key: key, value: vec![42],
        })))], vec![], one_byte).unwrap();
        assert_eq!(cold.id().unwrap(), warm.id().unwrap());
        let wrong_context = ComptimeResult { effective_inputs: Identity([3; 32]), ..submitted };
        assert!(accept_results(preparation, vec![expectation(None)], vec![wrong_context], one_byte).is_err());
        assert!(accept_results(preparation, vec![expectation(None)], vec![], one_byte).is_err());
    }

    #[test]
    fn equivalent_evaluations_retain_distinct_invocation_sites() {
        let preparation = Identity([1; 32]);
        let input = inputs();
        let value = ComptimeValue { evaluated_key: input.key().unwrap(), value: vec![42] };
        let invocation = |site, value: ComptimeValue| ExpectedInvocation {
            fragment: Identity([site; 32]), inputs: input.clone(), retained: Some(std::sync::Arc::new(value)),
        };
        let (one, _) = accept_results(preparation, vec![invocation(8, value.clone())], vec![], one_byte).unwrap();
        let (two, nodes) = accept_results(preparation, vec![
            invocation(7, value.clone()), invocation(8, value.clone()),
        ], vec![], one_byte).unwrap();
        assert_ne!(one.id().unwrap(), two.id().unwrap());
        assert_eq!(nodes.iter().filter(|node| node.kind() == NodeKind::Comptime).count(), 1);
        let binds: Vec<_> = nodes.iter().filter(|node| node.kind() == NodeKind::ComptimeInvocation).collect();
        assert_eq!(binds.len(), 2);
        assert_ne!(binds[0].id().unwrap(), binds[1].id().unwrap());
        assert_eq!(binds[0].edges(), binds[1].edges());

        let mut divergent = value.clone();
        divergent.value = vec![99];
        assert!(accept_results(preparation, vec![
            invocation(7, value), invocation(8, divergent),
        ], vec![], one_byte).is_err());
    }
}
