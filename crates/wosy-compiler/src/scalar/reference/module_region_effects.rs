//! Finite effect summaries for module-owned allocator instances. Calls replay
//! the path-correlated effects of their exact typed body; unlike a may-retire
//! set, this cannot discharge the caller's obligation on an unreleased arm.
use super::startup_region_flow::{OrderedRegionFlow, StartupRegionBindings};
use super::{CfgPointKind, CoreOperationId, ReferenceBindingId, ReferenceBindingKind, ReferencePlaceId, ReferencePlaceProjection, RegionCallableKey,
    ResolvedCallTarget, ScalarFieldReference, ScalarReferenceCfg, SourceSpan};
use super::region_obligations::Event;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

#[derive(Clone, Copy, Debug, Eq, PartialEq, PartialOrd, Ord)]
enum Transition { Observe, Retire, Invalid }

type Effects = BTreeMap<ReferenceBindingId, Transition>;

#[derive(Default, Eq, PartialEq)]
struct Summary {
    returned: BTreeSet<Effects>,
    executed: BTreeSet<Effects>,
}

fn sequence(effects: &Effects, next: &Effects) -> Effects {
    let mut result = effects.clone();
    for (owner, new) in next {
        result.entry(owner.clone()).and_modify(|old| match (*old, *new) {
            (Transition::Observe, other) => *old = other,
            (Transition::Retire | Transition::Invalid, _) => *old = Transition::Invalid,
        }).or_insert(*new);
    }
    result
}

#[derive(Default)]
pub(super) struct Inventory<'a> {
    pub(super) bodies: HashMap<RegionCallableKey, &'a ScalarReferenceCfg>,
}

impl Inventory<'_> {
    fn key(target: &ResolvedCallTarget) -> Option<RegionCallableKey> {
        let ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } = target
            else { return None; };
        Some(super::ModuleRetirementEffects::key(source, *declaration_span, concrete))
    }

    fn summarize_body(
        &self, body: &ScalarReferenceCfg, previous: &HashMap<RegionCallableKey, Summary>,
        bindings: &StartupRegionBindings,
    ) -> Summary {
        let Some(entry) = body.points.first() else { return Summary::default(); };
        let mut work = VecDeque::from([(entry.id, Effects::new())]);
        let mut visited = BTreeSet::new();
        let mut result = Summary::default();
        while let Some((id, incoming)) = work.pop_front() {
            if !visited.insert((id, incoming.clone())) { continue; }
            let point = &body.points[id.0];
            let mut local = Effects::new();
            if let Some(plan) = &body.kinded_region_plan {
                if let Some(place) = plan.module_observations.get(&id) {
                    for owner in bindings.owners_for_observation(place) {
                        local.insert(owner, Transition::Observe);
                    }
                }
                if let Some(owner) = plan.module_retirements.get(&id).filter(|owner| bindings.has_owner(owner)) {
                    local.insert(owner.clone(), Transition::Retire);
                }
            }
            let mut observe = |place: &ReferencePlaceId| {
                if place.binding.kind != ReferenceBindingKind::ModuleStorage { return; }
                let fields = place.projections.iter().filter_map(|step| match step {
                    ReferencePlaceProjection::Field(ScalarFieldReference::Resolved(field)) => Some(field.clone()),
                    _ => None,
                }).collect();
                for owner in bindings.owners_for_observation(&(place.binding.clone(), fields)) {
                    local.entry(owner).or_insert(Transition::Observe);
                }
            };
            match &point.kind {
                CfgPointKind::Assign { target: place, .. } | CfgPointKind::Borrow { place, .. }
                    | CfgPointKind::Move { place, .. } | CfgPointKind::DeferredMove { place, .. } => observe(place),
                CfgPointKind::ReadPlace { candidates, .. } => candidates.iter().for_each(&mut observe),
                CfgPointKind::AssignThrough { candidates, .. } | CfgPointKind::MoveThrough { candidates, .. }
                    | CfgPointKind::DeferredMoveThrough { candidates, .. } =>
                    candidates.iter().for_each(|candidate| observe(&candidate.place)),
                _ => {}
            }
            let after = sequence(&incoming, &local);
            result.executed.insert(after.clone());
            match &point.kind {
                CfgPointKind::Call { output: 0, target: ResolvedCallTarget::Core(CoreOperationId::SystemPanic), .. } => {}
                CfgPointKind::Call { output: 0, target, .. } => {
                    if let Some(callee) = Self::key(target).and_then(|key| previous.get(&key)) {
                        result.executed.extend(callee.executed.iter().map(|row| sequence(&after, row)));
                        for row in &callee.returned {
                            let resumed = sequence(&after, row);
                            work.extend(point.successors.iter().copied().map(|next| (next, resumed.clone())));
                        }
                    } else {
                        work.extend(point.successors.iter().copied().map(|next| (next, after.clone())));
                    }
                }
                CfgPointKind::Return => { result.returned.insert(after); }
                // Statement-bodied Unit callables end at the root ScopeExit
                // rather than at an explicit output/Return point.
                CfgPointKind::ScopeExit if point.scope.0 == 0 && point.successors.is_empty() => {
                    result.returned.insert(after);
                }
                _ => work.extend(point.successors.iter().copied().map(|next| (next, after.clone()))),
            }
        }
        result
    }

    pub(super) fn compile(
        &self, roots: impl IntoIterator<Item = RegionCallableKey>, bindings: &StartupRegionBindings,
    ) -> CompiledCalls {
        if !bindings.tracks_owners() { return CompiledCalls::default(); }
        let mut needed = HashSet::new();
        let mut work = roots.into_iter().collect::<Vec<_>>();
        while let Some(key) = work.pop() {
            let Some(body) = self.bodies.get(&key) else { continue; };
            if !needed.insert(key) { continue; }
            work.extend(body.points.iter().filter_map(|point| match &point.kind {
                CfgPointKind::Call { target, output: 0, .. } => Self::key(target),
                _ => None,
            }));
        }
        let mut entries = needed.into_iter().map(|key| (key, Summary::default())).collect::<HashMap<_, _>>();
        loop {
            let next = entries.keys().map(|key| {
                let body = self.bodies[key];
                (key.clone(), self.summarize_body(body, &entries, bindings))
            }).collect::<HashMap<_, _>>();
            if entries == next { return CompiledCalls(entries); }
            entries = next;
        }
    }
}

#[derive(Default)]
pub(super) struct CompiledCalls(HashMap<RegionCallableKey, Summary>);

impl CompiledCalls {
    pub(super) fn flow(&self, callee: &RegionCallableKey, site: SourceSpan) -> Option<OrderedRegionFlow> {
        let summary = self.0.get(callee)?;
        fn events(row: &Effects, site: &SourceSpan) -> Vec<OrderedRegionFlow> {
            let mut events = Vec::new();
            for (owner, transition) in row {
                let action = |event| OrderedRegionFlow::Action { site: site.clone(), event };
                match transition {
                    Transition::Observe => events.push(action(Event::Use(owner.clone()))),
                    Transition::Retire => events.push(action(Event::Retire(owner.clone()))),
                    Transition::Invalid => {
                        events.push(action(Event::Retire(owner.clone())));
                        events.push(action(Event::Use(owner.clone())));
                    }
                }
            }
            events
        }
        let mut alternatives = summary.returned.iter().map(|row|
            OrderedRegionFlow::Sequence(events(row, &site))).collect::<Vec<_>>();
        // Executed prefixes prove that an erroneous effect remains an error
        // even on a path that never returns (panic or recursive execution).
        alternatives.extend(summary.executed.iter().filter(|row| !row.is_empty()).map(|row| {
            let mut actions = events(row, &site);
            actions.push(OrderedRegionFlow::Terminates);
            OrderedRegionFlow::Sequence(actions)
        }));
        if alternatives.is_empty() { return Some(OrderedRegionFlow::Terminates); }
        Some(OrderedRegionFlow::Alternatives(alternatives))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use wosy_syntax::{ByteSpan, SourceIdentity};

    fn owner(index: u32) -> ReferenceBindingId {
        super::super::module_binding(&SourceSpan::new(
            SourceIdentity::new("workspace".into(), "package".into(), "app.w".into(), "revision".into()),
            ByteSpan::new(index, index + 1),
        ))
    }

    #[test]
    fn exact_effect_composition_preserves_single_retirement_and_independent_observation() {
        let first = owner(1);
        let second = owner(2);
        let before = Effects::from([(first.clone(), Transition::Observe)]);
        let after = Effects::from([(first.clone(), Transition::Retire), (second.clone(), Transition::Observe)]);
        let combined = sequence(&before, &after);
        assert_eq!(combined.get(&first), Some(&Transition::Retire));
        assert_eq!(combined.get(&second), Some(&Transition::Observe));
        assert_eq!(sequence(&after, &before).get(&first), Some(&Transition::Invalid));
    }

    #[test]
    fn a_branch_without_retirement_stays_distinct_from_a_branch_that_retires() {
        let owner = owner(1);
        let retain = Effects::from([(owner.clone(), Transition::Observe)]);
        let retire = Effects::from([(owner.clone(), Transition::Retire)]);
        assert_ne!(retain, retire);
        let alternatives = BTreeSet::from([retain, retire]);
        assert_eq!(alternatives.len(), 2);
        let following = Effects::from([(owner.clone(), Transition::Retire)]);
        let outcomes = alternatives.iter().map(|row| sequence(row, &following)[&owner]).collect::<BTreeSet<_>>();
        assert_eq!(outcomes, BTreeSet::from([Transition::Retire, Transition::Invalid]));
    }
}
