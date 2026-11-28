//! Private source-preparation evidence. This does not authorize an access or release.
use super::*;
use crate::scalar::{CfgPointId, CfgPointKind, ReferenceBindingId, ReferencePlaceId,
    ReferencePlaceProjection, ScalarExpression, ScalarReferenceCfg};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::scalar) struct PreparedExtent {
    pub(in crate::scalar) construction: CfgPointId,
    pub(in crate::scalar) extent: GeneratedArrayExtent,
}

#[derive(Clone, Copy, PartialOrd, Ord, PartialEq, Eq)]
enum Probe<'a> {
    Before(CfgPointId, &'a ReferenceBindingId, &'a [ScalarStructFieldId]),
    After(CfgPointId, &'a ReferenceBindingId, &'a [ScalarStructFieldId]),
    Value(CfgPointId, &'a [ScalarStructFieldId]),
}

// Construct only at a requested private preparation query. The ordinary builder
// neither computes a second CFG nor traverses every join.
pub(in crate::scalar) struct ProjectedExtents<'a> {
    cfg: &'a ScalarReferenceCfg,
    facts: &'a CallablePointFacts,
    predecessors: Vec<Vec<CfgPointId>>,
    initialized: HashMap<CfgPointId, CfgPointId>,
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
            if let BindingDefinition::Initialized { bind, value } = *definition {
                if initialized.insert(bind, value).is_some() { return None; }
            }
        }
        Some(Self { cfg, facts, predecessors, initialized })
    }

    pub(in crate::scalar) fn incoming(
        &self, point: CfgPointId, owner: &ReferenceBindingId, fields: &[ScalarStructFieldId],
    ) -> Option<Vec<(CfgPointId, PreparedExtent)>> {
        let incoming = self.predecessors.get(point.0)?;
        if fields.is_empty() || incoming.is_empty() { return None; }
        let mut previous = None;
        incoming.iter().map(|&edge| {
            // The index is built in CFG point order. A duplicate edge cannot
            // stand as a separate incoming ownership witness.
            if edge >= point || previous.is_some_and(|before| before >= edge) { return None; }
            previous = Some(edge);
            Some((edge, self.resolve(Probe::After(edge, owner, fields))?))
        }).collect()
    }

    fn resolve(&self, probe: Probe<'_>) -> Option<PreparedExtent> {
        use CfgPointKind as K;
        let mut result = None;
        let mut pending = vec![probe];
        let mut seen = std::collections::BTreeSet::new();
        while let Some(probe) = pending.pop() {
            if !seen.insert(probe) { continue; }
            match probe {
                Probe::Before(point, owner, fields) => {
                    let incoming = self.predecessors.get(point.0)?;
                    if incoming.is_empty() || incoming.iter().any(|&edge| edge >= point) { return None; }
                    pending.extend(incoming.iter().map(|&edge| Probe::After(edge, owner, fields)));
                }
                Probe::After(point, owner, fields) => {
                    let kind = &self.cfg.points.get(point.0)?.kind;
                    match kind {
                        K::Bind { binding } if binding == owner => {
                            let &value = self.initialized.get(&point)?;
                            if value >= point { return None; }
                            pending.push(Probe::Value(value, fields));
                            continue;
                        }
                        K::Assign { target, rhs_point, .. } if &target.binding == owner => {
                            if let Some(rest) = below(target, fields)? {
                                if *rhs_point >= point { return None; }
                                pending.push(Probe::Value(*rhs_point, rest));
                                continue;
                            }
                        }
                        K::Move { place, .. } | K::DeferredMove { place, .. } if &place.binding == owner => {
                            if below(place, fields)?.is_some() { return None; }
                        }
                        K::ScopeExit if self.facts.scope_exit_bindings.as_ref()?.get(&point)
                            .is_some_and(|exit| exit.contains(owner)) => return None,
                        K::AssignThrough { .. } | K::MoveThrough { .. } | K::DeferredMoveThrough { .. }
                        | K::DeferredArrayElement { .. } | K::Invalidate { .. } | K::Release { .. }
                        | K::Call { .. } | K::Evaluate(ScalarExpression::RawAddress { .. }) => return None,
                        K::Borrow { place, .. } if &place.binding == owner => return None,
                        _ => {}
                    }
                    pending.push(Probe::Before(point, owner, fields));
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
                            let actual = PreparedExtent { construction: value, extent };
                            if result.is_some_and(|expected| expected != actual) { return None; }
                            result = Some(actual);
                            continue;
                        }
                    } else if let Some(inputs) = self.facts.projected_array_inputs.get(&value) {
                        if !matches!(point.kind, K::Evaluate(ScalarExpression::StructLiteral { .. })) { return None; }
                        let mut matching = inputs.iter().filter(|input| input.field == fields[0]);
                        let input = matching.next()?;
                        if matching.next().is_some() || input.value >= value
                            || self.facts.evaluations.get(&input.expression) != Some(&input.value)
                        { return None; }
                        if let Some(transfer) = input.transfer {
                            if transfer >= value || point_of_exact_move(self.cfg, input.value) != Some(transfer) {
                                return None;
                            }
                        }
                        pending.push(Probe::Value(input.value, &fields[1..]));
                        continue;
                    }
                    match &point.kind {
                        K::Read { binding } if point_of_exact_move(self.cfg, value).is_some() => {
                            pending.push(Probe::Before(value, binding, fields));
                        }
                        K::ReadPlace { candidates, pointer_point: None, .. } => {
                            let [place] = candidates.as_slice() else { return None; };
                            // A field source must be the exact move of that same nominal place.
                            let moved = point_of_exact_move(self.cfg, value)?;
                            let K::Move { place: moved_place, .. } = &self.cfg.points.get(moved.0)?.kind else { return None; };
                            if moved_place.binding != place.binding
                                || moved_place.projections != place.projections { return None; }
                            // Single-field queries only need a field source for the array leaf.
                            let [ReferencePlaceProjection::Field(super::super::ScalarFieldReference::Resolved(field))] =
                                place.projections.as_slice() else { return None; };
                            if !fields.is_empty() { return None; }
                            pending.push(Probe::Before(value, &place.binding, std::slice::from_ref(field)));
                        }
                        _ => return None,
                    }
                }
            }
        }
        result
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
