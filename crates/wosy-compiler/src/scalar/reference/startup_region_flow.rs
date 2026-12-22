//! Startup does not have a callable's reference CFG. Lower its typed,
//! ordered control regions into the same finite region-obligation solver.
use super::{
    BindingInitialization, BindingOutput, BlockItemKind, BlockOrdinal, CfgPointId, ConditionalRegion,
    CoreOperationId, ModuleInitializationCallTarget, OccurrenceEdge, OccurrenceNode, OccurrenceOrdinal,
    OccurrenceParent, ScalarStructFieldId, SourceSpan,
};
use super::super::control::ModuleInitializationTopology;
use super::region_obligations::{analyze_control, Error, Event};
use std::collections::{BTreeMap, HashMap};

#[derive(Debug)]
pub(super) enum OrderedRegionFlow {
    Sequence(Vec<OrderedRegionFlow>),
    Alternatives(Vec<OrderedRegionFlow>),
    Action { site: SourceSpan, event: Event },
    Terminates,
}

/// Exact typed install and use receipts. Aggregate, indexed, and projected
/// operands are discovered by the initializer's existing binding graph.
#[derive(Default)]
pub(super) struct BoundStartupRegionActions {
    pub(super) values: HashMap<OccurrenceOrdinal, Vec<OrderedRegionFlow>>,
    pub(super) bindings: HashMap<(BlockOrdinal, usize), Vec<OrderedRegionFlow>>,
}

pub(super) struct StartupRegionLowering<'a> {
    topology: &'a ModuleInitializationTopology,
    actions: BoundStartupRegionActions,
}

impl<'a> StartupRegionLowering<'a> {
    pub(super) fn new(topology: &'a ModuleInitializationTopology, actions: BoundStartupRegionActions) -> Self {
        Self { topology, actions }
    }

    pub(super) fn lower(mut self) -> OrderedRegionFlow {
        self.block(self.topology.structure.root)
    }

    fn block(&mut self, ordinal: BlockOrdinal) -> OrderedRegionFlow {
        let mut ordered = Vec::new();
        let topology = self.topology;
        let block = &topology.structure.blocks[ordinal.0];
        for item in &block.items {
            match &item.kind {
                BlockItemKind::ClosureConstruction { .. } => {
                    // Constructing a callable never executes its body.
                }
                BlockItemKind::Binding(binding) => {
                    for receiver in binding.receivers() {
                        if let Some(OccurrenceNode::Expression(selected)) = topology.structure.edges.get(&(
                            OccurrenceParent::Block(ordinal),
                            OccurrenceEdge::BindingAllocator { item: item.position, position: receiver.position },
                        )) {
                            ordered.push(self.expression(*selected));
                        }
                    }
                    match &binding.initialization {
                        BindingInitialization::UninitializedRaw => {}
                        BindingInitialization::Allocation { lengths } => {
                            for length in lengths { ordered.push(self.expression(length.expression)); }
                        }
                        BindingInitialization::Outputs(outputs) => {
                            ordered.push(self.expression(outputs.primary));
                            for output in &outputs.secondary {
                                if let BindingOutput::Evaluate { expression, .. } = output {
                                    ordered.push(self.expression(*expression));
                                }
                            }
                        }
                    }
                    if let Some(actions) = self.actions.bindings.remove(&(ordinal, item.position)) {
                        ordered.extend(actions);
                    }
                }
                BlockItemKind::Evaluation { expression } => ordered.push(self.expression(*expression)),
                BlockItemKind::FinalOutput(slot) => ordered.push(self.expression(slot.expression)),
                BlockItemKind::Assignment { group } => {
                    let group = &topology.assignments[&(group.block, group.item)];
                    for input in group.rhs_evaluations() { ordered.push(self.expression(input.expression)); }
                    for destination in group.destinations() { ordered.push(self.place(destination.destination)); }
                }
            }
        }
        OrderedRegionFlow::Sequence(ordered)
    }

    fn expression(&mut self, point: OccurrenceOrdinal) -> OrderedRegionFlow {
        if self.topology.structure.analysis_contracts.contains(&point) {
            return OrderedRegionFlow::Sequence(Vec::new());
        }
        let mut ordered = Vec::new();
        if let Some(region) = self.topology.conditionals.get(&point).cloned() {
            let (condition, then_block, else_block) = match region {
                ConditionalRegion::Value { condition, then_block, else_block, .. } => (condition, then_block, Some(else_block)),
                ConditionalRegion::Unit { condition, then_block, .. } => (condition, then_block, None),
            };
            ordered.push(self.expression(condition));
            ordered.push(OrderedRegionFlow::Alternatives(vec![
                self.block(then_block),
                else_block.map(|block| self.block(block)).unwrap_or_else(|| OrderedRegionFlow::Sequence(Vec::new())),
            ]));
        } else if let Some(region) = self.topology.short_circuits.get(&point) {
            let (left, right) = (region.left, region.right);
            ordered.push(self.expression(left));
            ordered.push(OrderedRegionFlow::Alternatives(vec![self.expression(right), OrderedRegionFlow::Sequence(Vec::new())]));
        } else {
            let children = self.children(OccurrenceParent::Expression(point));
            if let Some((_, OccurrenceNode::Expression(scrutinee))) = children.iter().find(|(edge, _)| *edge == OccurrenceEdge::MatchScrutinee) {
                ordered.push(self.expression(*scrutinee));
                let arms = children.iter().filter_map(|(edge, node)| match (edge, node) {
                    (OccurrenceEdge::MatchArm(_), OccurrenceNode::Block(block)) => Some(self.block(*block)),
                    _ => None,
                }).collect::<Vec<_>>();
                ordered.push(OrderedRegionFlow::Alternatives(arms));
            } else {
                ordered.extend(children.into_iter().map(|(_, node)| self.node(node)));
            }
        }
        if let Some(actions) = self.actions.values.remove(&point) { ordered.extend(actions); }
        if matches!(self.topology.call_targets.get(&point),
            Some(ModuleInitializationCallTarget::Core(CoreOperationId::SystemPanic)))
        {
            ordered.push(OrderedRegionFlow::Terminates);
        }
        OrderedRegionFlow::Sequence(ordered)
    }

    fn place(&mut self, point: OccurrenceOrdinal) -> OrderedRegionFlow {
        let children = self.children(OccurrenceParent::Place(point));
        let mut ordered = children.into_iter().map(|(_, node)| self.node(node)).collect::<Vec<_>>();
        if let Some(actions) = self.actions.values.remove(&point) { ordered.extend(actions); }
        OrderedRegionFlow::Sequence(ordered)
    }

    fn node(&mut self, node: OccurrenceNode) -> OrderedRegionFlow {
        match node {
            OccurrenceNode::Expression(point) => self.expression(point),
            OccurrenceNode::Place(point) => self.place(point),
            OccurrenceNode::Block(block) => self.block(block),
        }
    }

    fn children(&self, parent: OccurrenceParent) -> Vec<(OccurrenceEdge, OccurrenceNode)> {
        let mut children = self.topology.structure.edges.iter().filter_map(|(&(actual, edge), &node)|
            (actual == parent).then_some((edge, node))
        ).collect::<Vec<_>>();
        // The canonical initializer allocator assigned occurrence ordinals
        // in authored evaluation order. Only explicitly modeled multi-arm
        // nodes contain off-path children.
        children.sort_by_key(|(_, node)| match node {
            OccurrenceNode::Expression(point) | OccurrenceNode::Place(point) => (0, point.0),
            OccurrenceNode::Block(block) => (1, block.0),
        });
        children
    }
}

/// Storage registration is based on the checked initializer declaration
/// graph. The same name in a narrower block cannot discharge a module owner.
#[derive(Default)]
pub(super) struct StartupRegionBindings {
    owners: BTreeMap<super::ReferenceBindingId, SourceSpan>,
    members: BTreeMap<super::ReferenceBindingId, super::ReferenceBindingId>,
    projected: BTreeMap<super::ReferenceBindingId, Vec<(Vec<ScalarStructFieldId>, super::ReferenceBindingId)>>,
}

impl StartupRegionBindings {
    pub(super) fn tracks_owners(&self) -> bool { !self.owners.is_empty() }

    pub(super) fn has_owner(&self, owner: &super::ReferenceBindingId) -> bool {
        self.owners.contains_key(owner)
    }

    pub(super) fn owners_for_observation(
        &self, place: &(super::ReferenceBindingId, Vec<ScalarStructFieldId>),
    ) -> std::collections::BTreeSet<super::ReferenceBindingId> {
        let (operand, fields) = place;
        let mut owners = self.members.get(operand).cloned().into_iter().collect::<std::collections::BTreeSet<_>>();
        if let Some(projected) = self.projected.get(operand) {
            owners.extend(projected.iter().filter_map(|(path, owner)|
                (path.starts_with(fields) || fields.starts_with(path)).then(|| owner.clone())));
        }
        owners
    }

    pub(super) fn enter(
        &mut self, owner: super::ReferenceBindingId, site: SourceSpan,
    ) -> OrderedRegionFlow {
        self.owners.insert(owner.clone(), site.clone());
        OrderedRegionFlow::Action { site, event: Event::EnterOwned(owner) }
    }
    pub(super) fn reown(
        &mut self, source: super::ReferenceBindingId, destination: super::ReferenceBindingId, site: SourceSpan,
    ) -> Option<OrderedRegionFlow> {
        if !self.owners.contains_key(&source) { return None; }
        self.owners.insert(destination.clone(), site.clone());
        Some(OrderedRegionFlow::Action { site, event: Event::Reown(source, destination) })
    }

    pub(super) fn materialize(
        &mut self, member: super::ReferenceBindingId, owner: super::ReferenceBindingId, site: SourceSpan,
    ) -> OrderedRegionFlow {
        self.members.insert(member, owner.clone());
        OrderedRegionFlow::Action { site, event: Event::Materialize(owner) }
    }
    pub(super) fn materialize_field(
        &mut self, member: super::ReferenceBindingId, owner: super::ReferenceBindingId,
        projection: Vec<ScalarStructFieldId>, site: SourceSpan,
    ) -> OrderedRegionFlow {
        if projection.is_empty() { return self.materialize(member, owner, site); }
        self.projected.entry(member).or_default().push((projection, owner.clone()));
        OrderedRegionFlow::Action { site, event: Event::Materialize(owner) }
    }
    pub(super) fn use_value(
        &self, operand: &super::ReferenceBindingId, site: SourceSpan,
    ) -> Option<OrderedRegionFlow> {
        self.use_projection(operand, &[], site)
    }
    pub(super) fn use_projection(
        &self, operand: &super::ReferenceBindingId, access: &[ScalarStructFieldId], site: SourceSpan,
    ) -> Option<OrderedRegionFlow> {
        let mut owners = self.members.get(operand).cloned().into_iter().collect::<std::collections::BTreeSet<_>>();
        if let Some(fields) = self.projected.get(operand) {
            owners.extend(fields.iter().filter_map(|(field, owner)| {
                (access.starts_with(field) || field.starts_with(access)).then(|| owner.clone())
            }));
        }
        (!owners.is_empty()).then(|| OrderedRegionFlow::Sequence(owners.into_iter().map(|owner| {
            OrderedRegionFlow::Action { site: site.clone(), event: Event::Use(owner) }
        }).collect()))
    }
    pub(super) fn retire_member(
        &self, member: &super::ReferenceBindingId, site: SourceSpan,
    ) -> Option<OrderedRegionFlow> {
        (self.members.contains_key(member) || self.projected.contains_key(member)).then(|| OrderedRegionFlow::Action {
            site, event: Event::RetireMember,
        })
    }
    pub(super) fn retire(
        &self, owner: &super::ReferenceBindingId, site: SourceSpan,
    ) -> Option<OrderedRegionFlow> {
        self.owners.contains_key(owner).then(|| OrderedRegionFlow::Action {
            site, event: Event::Retire(owner.clone()),
        })
    }
    pub(super) fn transfer(
        &self, owner: &super::ReferenceBindingId, site: SourceSpan,
    ) -> Option<OrderedRegionFlow> {
        self.owners.contains_key(owner).then(|| OrderedRegionFlow::Action {
            site, event: Event::Transfer(owner.clone()),
        })
    }

    pub(super) fn finish(self, body: OrderedRegionFlow) -> OrderedRegionFlow {
        OrderedRegionFlow::Sequence(std::iter::once(body).chain(self.owners.into_iter().map(
            |(owner, site)| OrderedRegionFlow::Action { site, event: Event::OwnerExit(owner) }
        )).collect())
    }
}

#[derive(Default)]
struct Graph {
    edges: Vec<Vec<CfgPointId>>,
    source: BTreeMap<CfgPointId, SourceSpan>,
    events: BTreeMap<CfgPointId, Vec<Event>>,
}

impl Graph {
    fn point(&mut self, successors: Vec<CfgPointId>) -> CfgPointId {
        let point = CfgPointId(self.edges.len());
        self.edges.push(successors);
        point
    }

    /// Reverse emission preserves forward execution of sequences. Each
    /// alternate arm shares its downstream continuation but contributes an
    /// independent state to it; a terminating call cannot reach that join.
    fn flow(&mut self, flow: OrderedRegionFlow, next: CfgPointId) -> CfgPointId {
        match flow {
            OrderedRegionFlow::Sequence(steps) => steps.into_iter().rev().fold(next, |next, step| {
                self.flow(step, next)
            }),
            OrderedRegionFlow::Alternatives(arms) => {
                assert!(!arms.is_empty(), "typed startup branch has a reachable arm");
                let successors = arms.into_iter().map(|arm| self.flow(arm, next)).collect();
                self.point(successors)
            }
            OrderedRegionFlow::Action { site, event } => {
                let point = self.point(vec![next]);
                self.source.insert(point, site);
                self.events.insert(point, vec![event]);
                point
            }
            OrderedRegionFlow::Terminates => self.point(Vec::new()),
        }
    }
}

pub(super) fn analyze(flow: OrderedRegionFlow) -> Vec<(SourceSpan, Error)> {
    let mut graph = Graph::default();
    let end = graph.point(Vec::new());
    let first = graph.flow(flow, end);
    analyze_control(Some(first), &graph.events, |point| &graph.edges[point.0])
        .into_iter()
        .map(|(point, error)| {
            (graph.source.get(&point).expect("region error identifies authored action").clone(), error)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{ReferenceBindingId, ReferenceBindingKind};
    use wosy_syntax::{ByteSpan, SourceIdentity};

    fn owner() -> ReferenceBindingId {
        ReferenceBindingId {
            source: SourceIdentity::new("app".into(), "app".into(), "main.w".into(), "r1".into()),
            function_span: ByteSpan::new(0, 100),
            declaration_span: ByteSpan::new(1, 2),
            block_span: ByteSpan::new(0, 100),
            kind: ReferenceBindingKind::Declared,
        }
    }

    #[test]
    fn a_trapping_arm_cannot_make_its_live_region_reach_module_exit() {
        let owner = owner();
        let action = |event| OrderedRegionFlow::Action {
            site: SourceSpan::new(owner.source.clone(), ByteSpan::new(4, 8)),
            event,
        };
        let valid = OrderedRegionFlow::Sequence(vec![
            action(Event::EnterOwned(owner.clone())),
            OrderedRegionFlow::Alternatives(vec![
                OrderedRegionFlow::Terminates,
                action(Event::Retire(owner.clone())),
            ]),
            action(Event::OwnerExit(owner.clone())),
        ]);
        assert!(analyze(valid).is_empty());
        let invalid = OrderedRegionFlow::Sequence(vec![
            action(Event::EnterOwned(owner.clone())),
            OrderedRegionFlow::Alternatives(vec![
                OrderedRegionFlow::Sequence(Vec::new()),
                action(Event::Retire(owner.clone())),
            ]),
            action(Event::OwnerExit(owner.clone())),
        ]);
        let findings = analyze(invalid);
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].1, Error::MissingRetirement);
    }
}
