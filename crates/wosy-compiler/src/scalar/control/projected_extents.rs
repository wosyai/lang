//! Private source-preparation evidence. This does not authorize an access or release.
use super::*;
use std::{cell::RefCell, rc::Rc};
use crate::scalar::{CfgPointId, CfgPointKind, ReferenceBindingId, ReferencePlaceId,
    ReferencePlaceProjection, ScalarExpression, ScalarReferenceCfg};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::scalar) struct PreparedExtent {
    pub(in crate::scalar) construction: CfgPointId,
    pub(in crate::scalar) extent: GeneratedArrayExtent,
}

#[derive(Debug)]
pub(in crate::scalar) struct ProjectedExtentEdges {
    pub(in crate::scalar) frontier: CfgPointId,
    pub(in crate::scalar) incoming: Rc<[(CfgPointId, PreparedExtent)]>,
}

#[derive(Debug)]
pub(in crate::scalar) struct PreparedProjectedAccess<'a> {
    pub(in crate::scalar) owner: &'a ReferenceBindingId,
    pub(in crate::scalar) field: &'a ScalarStructFieldId,
    pub(in crate::scalar) place: OccurrenceOrdinal,
    pub(in crate::scalar) index: OccurrenceOrdinal,
    pub(in crate::scalar) evaluated_index: CfgPointId,
    pub(in crate::scalar) store_rhs: Option<CfgPointId>,
    pub(in crate::scalar) extents: ProjectedExtentEdges,
}

#[derive(Debug)]
pub(in crate::scalar) struct PreparedProjectedRelease<'a> {
    pub(in crate::scalar) owner: &'a ReferenceBindingId,
    pub(in crate::scalar) field: &'a ScalarStructFieldId,
    pub(in crate::scalar) exit: CfgPointId,
    pub(in crate::scalar) extents: ProjectedExtentEdges,
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
enum Probe<'a> {
    Before(CfgPointId, &'a ReferenceBindingId, &'a [ScalarStructFieldId]),
    After(CfgPointId, &'a ReferenceBindingId, &'a [ScalarStructFieldId]),
    Value(CfgPointId, &'a [ScalarStructFieldId]),
}

#[derive(Clone, Copy)]
enum Dependencies<'a> {
    One(Probe<'a>),
    Incoming(&'a [CfgPointId], &'a ReferenceBindingId, &'a [ScalarStructFieldId]),
}

impl<'a> Dependencies<'a> {
    fn iter(self) -> impl Iterator<Item = Probe<'a>> {
        let (one, incoming) = match self {
            Self::One(probe) => (Some(probe), None),
            Self::Incoming(edges, owner, fields) => (None, Some(
                edges.iter().map(move |&edge| Probe::After(edge, owner, fields)),
            )),
        };
        one.into_iter().chain(incoming.into_iter().flatten())
    }
}

enum Step<'a> {
    Extent(PreparedExtent),
    Depends(Dependencies<'a>),
}

#[derive(Default)]
struct ForwardedExtentCache {
    frontiers: HashMap<CfgPointId, CfgPointId>,
    edges: HashMap<CfgPointId, Option<Rc<[(CfgPointId, PreparedExtent)]>>>,
}

// Construct only at a requested private preparation query. The ordinary builder
// neither computes a second CFG nor traverses every join.
pub(in crate::scalar) struct ProjectedExtents<'a> {
    cfg: &'a ScalarReferenceCfg,
    facts: &'a CallablePointFacts,
    predecessors: Vec<Vec<CfgPointId>>,
    initialized: HashMap<CfgPointId, Option<CfgPointId>>,
    installed: HashMap<CfgPointId, Option<CfgPointId>>,
    authored_accesses: HashMap<OccurrenceOrdinal, Option<CfgPointId>>,
    forwarded: RefCell<BTreeMap<(ReferenceBindingId, ScalarStructFieldId), ForwardedExtentCache>>,
}

impl<'a> ProjectedExtents<'a> {
    pub(in crate::scalar) fn new(cfg: &'a ScalarReferenceCfg, facts: &'a CallablePointFacts) -> Option<Self> {
        facts.scope_exit_bindings.as_ref()?;
        let mut predecessors = vec![Vec::new(); cfg.points.len()];
        for point in &cfg.points {
            for &successor in &point.successors {
                predecessors.get_mut(successor.0)?.push(point.id);
            }
        }
        let mut initialized = HashMap::new();
        for definition in facts.definitions.values() {
            let (bind, value) = match *definition {
                BindingDefinition::Initialized { bind, value } if !facts.generated_array_bindings.contains_key(&bind) =>
                    (bind, Some(value)),
                BindingDefinition::Initialized { bind, .. } => (bind, None),
                BindingDefinition::Allocation { bind } => {
                    let value = facts.generated_array_bindings.get(&bind).copied().filter(|value|
                        facts.generated_array_extents.contains_key(value)
                            && matches!(cfg.points.get(bind.0).map(|point| &point.kind),
                                Some(CfgPointKind::Bind { binding }) if cfg.allocations.contains(binding)));
                    (bind, value)
                }
            };
            initialized.entry(bind).and_modify(|value| *value = None).or_insert(value);
        }
        let mut installed = HashMap::new();
        for &FrozenInstall { rhs, install } in facts.installs.values() {
            installed.entry(install).and_modify(|rhs| *rhs = None).or_insert(Some(rhs));
        }
        let mut authored_accesses = HashMap::new();
        for (&point, access) in &facts.projected_array_accesses {
            authored_accesses.entry(access.place).and_modify(|point| *point = None).or_insert(Some(point));
        }
        Some(Self { cfg, facts, predecessors, initialized, installed, authored_accesses,
            forwarded: RefCell::default() })
    }

    pub(in crate::scalar) fn incoming(
        &self, point: CfgPointId, owner: &ReferenceBindingId, fields: &[ScalarStructFieldId],
    ) -> Option<Vec<(CfgPointId, PreparedExtent)>> {
        let incoming = self.predecessors.get(point.0)?;
        if fields.is_empty() || incoming.is_empty() { return None; }
        let mut previous = None;
        let mut memo = BTreeMap::new();
        incoming.iter().map(|&edge| {
            // The index is built in CFG point order. A duplicate edge cannot
            // stand as a separate incoming ownership witness.
            if edge >= point || previous.is_some_and(|before| before >= edge) { return None; }
            previous = Some(edge);
            Some((edge, self.resolve(Probe::After(edge, owner, fields), &mut memo)?))
        }).collect()
    }

    // The selected access obtains the existing evaluated index and the
    // constructor's exact extent; it does not certify index < extent.
    pub(in crate::scalar) fn access_at_place(&self, place: OccurrenceOrdinal) -> Option<PreparedProjectedAccess<'a>> {
        self.access(self.authored_accesses.get(&place).copied().flatten()?)
    }

    pub(in crate::scalar) fn access(&self, point: CfgPointId) -> Option<PreparedProjectedAccess<'a>> {
        use CfgPointKind as K;
        let authored = self.facts.projected_array_accesses.get(&point)?;
        let event = self.cfg.points.get(point.0)?;
        let target = match (&event.kind, authored.store_rhs) {
            (K::ReadPlace { candidates, pointer_point: None, reads_origin: false, .. }, None) =>
                match candidates.as_slice() { [place] => place, _ => return None },
            (K::Assign { target, rhs_point, .. }, Some(rhs)) if *rhs_point == rhs
                && self.facts.installs.get(&authored.place) == Some(&FrozenInstall { rhs, install: point })
                && self.installed.get(&point).copied().flatten() == Some(rhs)
                && self.install_corridor(rhs, authored.evaluated_index, &[]).is_some() => target,
            _ => return None,
        };
        let [ReferencePlaceProjection::Field(super::super::ScalarFieldReference::Resolved(field)),
            ReferencePlaceProjection::Index(_)] = target.projections.as_slice() else { return None; };
        if &authored.owner != &target.binding || field != &authored.field
            || self.facts.evaluations.get(&authored.index) != Some(&authored.evaluated_index)
        { return None; }
        self.install_corridor(authored.evaluated_index, point, &[])?;
        let extents = self.forwarded_edges(point, &authored.owner, field)?;
        Some(PreparedProjectedAccess { owner: &authored.owner, field, place: authored.place,
            index: authored.index, evaluated_index: authored.evaluated_index, store_rhs: authored.store_rhs, extents })
    }

    // Retirement is only a candidate for the compiler's existing scope-exit
    // action, not authority to emit a second free or change cleanup ordering.
    pub(in crate::scalar) fn scope_release<'site>(
        &self, exit: CfgPointId, owner: &'site ReferenceBindingId, field: &'site ScalarStructFieldId,
    ) -> Option<PreparedProjectedRelease<'site>> {
        if !matches!(self.cfg.points.get(exit.0)?.kind, CfgPointKind::ScopeExit)
            || !self.facts.scope_exit_bindings.as_ref()?.get(&exit)?.contains(owner)
        { return None; }
        Some(PreparedProjectedRelease { owner, field, exit, extents: self.forwarded_edges(exit, owner, field)? })
    }

    // Read/index preparation and plain scalar stores after an earlier join
    // don't erase the relation between its incoming edge and the extent.
    // Stop at the first event that could change the selected owner, at a
    // split, or before an unknown edge: never infer a frontier by ID alone.
    fn forwarded_edges(
        &self, operation: CfgPointId, owner: &ReferenceBindingId, field: &ScalarStructFieldId,
    ) -> Option<ProjectedExtentEdges> {
        use CfgPointKind as K;
        let mut cached = self.forwarded.borrow_mut();
        let path = cached.entry((owner.clone(), field.clone())).or_default();
        let mut traversed = Vec::new();
        let mut frontier = operation;
        loop {
            if let Some(&known) = path.frontiers.get(&frontier) {
                frontier = known;
                break;
            }
            traversed.push(frontier);
            let [prior] = self.predecessors.get(frontier.0)?.as_slice() else { break; };
            let candidate = self.cfg.points.get(prior.0)?;
            if *prior >= frontier || candidate.successors.as_slice() != [frontier] { break; }
            let neutral = match &candidate.kind {
                K::Read { .. } | K::Join
                | K::Evaluate(ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. }) => true,
                K::Bind { binding } => binding != owner,
                K::ScopeExit => !self.facts.scope_exit_bindings.as_ref()?.get(prior)
                    .is_some_and(|leaving| leaving.contains(owner)),
                K::ReadPlace { pointer_point: None, reads_origin: false, .. } =>
                    self.same_projected_access(*prior, owner, field, false),
                K::Assign { .. } => self.same_projected_access(*prior, owner, field, true),
                _ => false,
            };
            if !neutral { break; }
            frontier = *prior;
        }
        path.frontiers.extend(traversed.into_iter().map(|point| (point, frontier)));
        let incoming = path.edges.entry(frontier).or_insert_with(||
            self.incoming(frontier, owner, std::slice::from_ref(field)).map(Rc::from)).clone()?;
        Some(ProjectedExtentEdges { frontier, incoming })
    }

    fn same_projected_access(
        &self, point: CfgPointId, owner: &ReferenceBindingId, field: &ScalarStructFieldId, write: bool,
    ) -> bool {
        self.facts.projected_array_accesses.get(&point).is_some_and(|site| {
            &site.owner == owner && &site.field == field && match site.store_rhs {
                None => !write,
                Some(rhs) => write && self.facts.installs.get(&site.place) == Some(&FrozenInstall { rhs, install: point })
                    && self.installed.get(&point).copied().flatten() == Some(rhs),
            }
        })
    }

    fn resolve<'b>(
        &'b self, probe: Probe<'b>, memo: &mut BTreeMap<Probe<'b>, Option<PreparedExtent>>,
    ) -> Option<PreparedExtent> {
        enum Work<'a> { Expand(Probe<'a>), Finish(Probe<'a>, Dependencies<'a>) }
        let mut pending = vec![Work::Expand(probe)];
        while let Some(work) = pending.pop() {
            match work {
                Work::Expand(state) if !memo.contains_key(&state) => match self.step(state) {
                    Some(Step::Extent(extent)) => { memo.insert(state, Some(extent)); }
                    Some(Step::Depends(deps)) => {
                        pending.push(Work::Finish(state, deps));
                        for next in deps.iter() {
                            if !memo.contains_key(&next) { pending.push(Work::Expand(next)); }
                        }
                    }
                    None => { memo.insert(state, None); }
                },
                Work::Expand(_) => {}
                Work::Finish(state, deps) => {
                    let mut resolved = deps.iter().map(|next| memo.get(&next).copied().flatten());
                    let common = resolved.next().flatten().filter(|first|
                        resolved.all(|extent| extent == Some(*first)));
                    memo.insert(state, common);
                }
            }
        }
        memo.get(&probe).copied().flatten()
    }

    fn step<'b>(&'b self, probe: Probe<'b>) -> Option<Step<'b>> {
        use CfgPointKind as K;
        let one = |next| Some(Step::Depends(Dependencies::One(next)));
        match probe {
            Probe::Before(point, owner, fields) => {
                let incoming = self.predecessors.get(point.0)?;
                match incoming.as_slice() {
                    [] => None,
                    [edge] if *edge < point => one(Probe::After(*edge, owner, fields)),
                    edges if edges.iter().all(|&edge| edge < point)
                        && edges.windows(2).all(|pair| pair[0] < pair[1]) =>
                        Some(Step::Depends(Dependencies::Incoming(edges, owner, fields))),
                    _ => None,
                }
            }
            Probe::After(point, owner, fields) => {
                let kind = &self.cfg.points.get(point.0)?.kind;
                match kind {
                    K::Bind { binding } if binding == owner => {
                        let value = self.initialized.get(&point).copied().flatten()?;
                        self.install_corridor(value, point, &[])?;
                        return one(Probe::Value(value, fields));
                    }
                    K::Assign { target, rhs_point, .. } if &target.binding == owner => {
                        if let Some(rest) = below(target, fields)? {
                            if self.installed.get(&point).copied().flatten() != Some(*rhs_point) {
                                return None;
                            }
                            self.install_corridor(*rhs_point, point, &[])?;
                            return one(Probe::Value(*rhs_point, rest));
                        }
                    }
                    K::Move { place, .. } | K::DeferredMove { place, .. } if &place.binding == owner => {
                        if below(place, fields)?.is_some() { return None; }
                    }
                    K::ScopeExit if self.facts.scope_exit_bindings.as_ref()?.get(&point)
                        .is_some_and(|exit| exit.contains(owner)) => return None,
                    K::AssignThrough { .. } | K::MoveThrough { .. } | K::DeferredMoveThrough { .. }
                    | K::DeferredArrayElement { .. } | K::Invalidate { .. } | K::Release { .. }
                    | K::Call { .. } | K::ReborrowThrough { .. }
                    | K::Evaluate(ScalarExpression::RawAddress { .. } | ScalarExpression::IndexedInvoke { .. }
                        | ScalarExpression::Call { .. } | ScalarExpression::GeneratedArray { .. }) => return None,
                    K::Borrow { place, .. } if &place.binding == owner => return None,
                    _ => {}
                }
                one(Probe::Before(point, owner, fields))
            }
            Probe::Value(value, fields) => {
                let point = self.cfg.points.get(value.0)?;
                if fields.is_empty() {
                    if let Some(&extent) = self.facts.generated_array_extents.get(&value) {
                        if !matches!(point.kind, K::Evaluate(ScalarExpression::GeneratedArray { .. }))
                            || self.facts.evaluations.get(&extent.construction) != Some(&value)
                            || self.facts.evaluations.get(&extent.count) != Some(&extent.evaluated_count)
                            || self.predecessors.get(value.0)?.as_slice() != [extent.evaluated_count]
                        { return None; }
                        return Some(Step::Extent(PreparedExtent { construction: value, extent }));
                    }
                } else if let Some(inputs) = self.facts.projected_array_inputs.get(&value) {
                    if !matches!(point.kind, K::Evaluate(ScalarExpression::StructLiteral { .. })) { return None; }
                    let mut matching = inputs.iter().filter(|input| input.field == fields[0]);
                    let input = matching.next()?;
                    if matching.next().is_some()
                        || self.facts.evaluations.get(&input.expression) != Some(&input.value)
                        || point_of_exact_move(self.cfg, input.value) != input.transfer
                    { return None; }
                    self.install_corridor(input.value, value, inputs)?;
                    return one(Probe::Value(input.value, &fields[1..]));
                }
                match &point.kind {
                    K::Read { binding } if point_of_exact_move(self.cfg, value).is_some() =>
                        one(Probe::Before(value, binding, fields)),
                    K::ReadPlace { candidates, pointer_point: None, .. } => {
                        let [place] = candidates.as_slice() else { return None; };
                        point_of_exact_move(self.cfg, value)?;
                        let [ReferencePlaceProjection::Field(super::super::ScalarFieldReference::Resolved(field))] =
                            place.projections.as_slice() else { return None; };
                        if !fields.is_empty() { return None; }
                        one(Probe::Before(value, &place.binding, std::slice::from_ref(field)))
                    }
                    _ => None,
                }
            }
        }
    }

    // Only the selected value's move or a certified disjoint sibling move
    // may intervene; calls and unclassified points aren't skipped.
    fn install_corridor(
        &self, value: CfgPointId, install: CfgPointId, siblings: &[ProjectedArrayInput],
    ) -> Option<()> {
        use CfgPointKind as K;
        let own_move = point_of_exact_move(self.cfg, value);
        let own_binding = own_move.and_then(|point| match &self.cfg.points.get(point.0)?.kind {
            K::Move { owner, .. } => Some(owner), _ => None,
        });
        // Inputs were recorded in the literal's evaluation order. Consume
        // the later sibling transfers once while traversing the corridor.
        let mut later_siblings = siblings.iter()
            .filter_map(|input| input.transfer.filter(|&point| point > value && Some(point) != own_move)
                .map(|point| (point, input)));
        let mut cursor = value;
        while cursor < install {
            let [next] = self.cfg.points.get(cursor.0)?.successors.as_slice() else { return None; };
            if *next <= cursor || *next > install
                || self.predecessors.get(next.0)?.as_slice() != [cursor] { return None; }
            cursor = *next;
            if cursor == install { return later_siblings.next().is_none().then_some(()); }
            let kind = &self.cfg.points.get(cursor.0)?.kind;
            match kind {
                K::Read { .. } | K::Evaluate(ScalarExpression::Integer { .. } | ScalarExpression::Boolean { .. }) => {}
                K::Move { .. } if Some(cursor) == own_move => {}
                K::Move { owner, .. } if own_binding != Some(owner) => {
                    let (transfer, input) = later_siblings.next()?;
                    if transfer != cursor || self.facts.evaluations.get(&input.expression) != Some(&input.value)
                        || point_of_exact_move(self.cfg, input.value) != Some(cursor)
                    { return None; }
                }
                _ => return None,
            }
        }
        None
    }

}

fn point_of_exact_move(cfg: &ScalarReferenceCfg, value: CfgPointId) -> Option<CfgPointId> {
    let point = cfg.points.get(value.0)?;
    let &[next] = point.successors.as_slice() else { return None; };
    if next <= value { return None; }
    let CfgPointKind::Move { place, owner, .. } = &cfg.points.get(next.0)?.kind else { return None; };
    if owner != &place.binding { return None; }
    match &point.kind {
        CfgPointKind::Read { binding } if *binding == place.binding && place.projections.is_empty() => Some(next),
        CfgPointKind::ReadPlace { candidates, pointer_point: None, .. }
            if matches!(candidates.as_slice(), [candidate] if candidate.binding == place.binding
                && candidate.projections == place.projections) => Some(next),
        _ => None,
    }
}

fn below<'a>(place: &ReferencePlaceId, fields: &'a [ScalarStructFieldId]) -> Option<Option<&'a [ScalarStructFieldId]>> {
    for (index, projection) in place.projections.iter().enumerate() {
        let ReferencePlaceProjection::Field(super::super::ScalarFieldReference::Resolved(projected)) = projection else {
            return None;
        };
        let requested = fields.get(index)?;
        if projected.structure != requested.structure { return None; }
        if projected.index != requested.index { return Some(None); }
    }
    Some(Some(&fields[place.projections.len()..]))
}
