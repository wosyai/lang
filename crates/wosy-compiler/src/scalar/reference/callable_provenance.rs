//! Tracking the descriptor selected for a call is distinct from tracking the
//! callable type. Exact target sets remain valid only on fully known paths.

use super::*;
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum CallableProvider {
    Declared {
        declaration: SourceSpan,
        selection: ConcreteCallSelection,
    },
    Lexical(SourceSpan),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ProviderSet {
    Known(Vec<CallableProvider>),
    Unknown,
}

impl ProviderSet {
    pub(super) fn single(provider: CallableProvider) -> Self {
        Self::Known(vec![provider])
    }

    pub(super) fn known(&self) -> Option<&[CallableProvider]> {
        match self {
            Self::Known(targets) => Some(targets),
            Self::Unknown => None,
        }
    }

    fn join(&mut self, other: &Self) -> bool {
        match (&mut *self, other) {
            (Self::Unknown, _) => false,
            (Self::Known(_), Self::Unknown) => {
                *self = Self::Unknown;
                true
            }
            (Self::Known(existing), Self::Known(next)) => {
                let count = existing.len();
                for target in next {
                    if !existing.contains(target) {
                        existing.push(target.clone());
                    }
                }
                existing.len() != count
            }
        }
    }
}

// Keys come from exact place resolution, not source spelling, LLVM
// addresses, or the callable signature. Non-field projections need their
// own alias facts before they can be tracked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct CallableSlot {
    pub(super) root: ReferenceBindingId,
    pub(super) fields: Vec<ScalarStructFieldId>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct ProviderState {
    known: Vec<(CallableSlot, ProviderSet)>,
}

impl ProviderState {
    pub(super) fn lookup(&self, slot: &CallableSlot) -> ProviderSet {
        self.known.iter().find(|(observed, _)| observed == slot)
            .map(|(_, set)| set.clone())
            .unwrap_or(ProviderSet::Unknown)
    }

    pub(super) fn replace(&mut self, slot: CallableSlot, value: ProviderSet) {
        // An enclosing store overwrites fields; a field store invalidates
        // facts about enclosing values. Siblings with distinct authored
        // declarations remain independent.
        self.known.retain(|(present, _)| {
            present.root != slot.root
                || !(present.fields.starts_with(&slot.fields)
                    || slot.fields.starts_with(&present.fields))
        });
        if value.known().is_some() {
            self.known.push((slot, value));
        }
    }

    // Each operand represents a reachable path. No predecessor state is
    // modeled by the caller, not confused with reachable Unknown here.
    pub(super) fn merge_reachable(&mut self, other: &Self) -> bool {
        let before = self.known.len();
        let mut widened = false;
        self.known.retain_mut(|(slot, providers)| {
            widened |= providers.join(&other.lookup(slot));
            providers.known().is_some()
        });
        widened || self.known.len() != before
    }
}

impl CallableSlot {
    fn root(binding: &ReferenceBindingId) -> Self {
        Self { root: binding.clone(), fields: vec![] }
    }
}

// This pass supplies all providers only for an eligible local descriptor
// whose storage cannot be reached by a call in this body. Unknown providers,
// indirectly writable places, and incomplete CFG shapes yield no promise.
pub(super) fn selected_local_providers(
    source: &SourceIdentity,
    function: ByteSpan,
    cfg: &ScalarReferenceCfg,
    facts: &CallablePointFacts,
    captured: &HashSet<ReferenceBindingId>,
) -> HashMap<CfgPointId, ProviderSet> {
    let receipts = &facts.indirect_selections;
    if receipts.primary_calls.is_empty() { return HashMap::new(); }
    let points = &cfg.initial_points;
    let can_address = points.iter().any(|point| matches!(
        point.kind, CfgPointKind::Evaluate(ScalarExpression::RawAddress { .. })
    ));
    if can_address {
        // Raw-address instructions need authenticated place facts before we
        // can prove precisely which of these storage slots remain private.
        return HashMap::new();
    }
    let mut aliased = captured.clone();
    for point in points {
        if let CfgPointKind::Borrow { place, .. } = &point.kind {
            aliased.insert(place.binding.clone());
        }
        if let CfgPointKind::Move { place, .. } | CfgPointKind::DeferredMove { place, .. } = &point.kind {
            aliased.insert(place.binding.clone());
        }
    }
    let is_private = |id: &ReferenceBindingId| {
        &id.source == source && id.function_span == function && !aliased.contains(id)
    };
    let initializers = &receipts.slot_initializers;
    let mut incoming = vec![None; points.len()];
    let mut values: Vec<Option<ProviderSet>> = vec![None; points.len()];
    let mut observed = HashMap::<CfgPointId, Vec<(CfgPointId, &ReferenceBindingId)>>::new();
    for (&call, receipt) in &receipts.primary_calls {
        if let ResolvedCallTarget::LocalCallable(binding) = &receipt.target {
            if is_private(binding) {
                observed.entry(receipt.before_arguments).or_default().push((call, binding));
            }
        }
    }
    let mut reachable = vec![false; points.len()];
    let mut result = HashMap::new();
    let Some(entry) = points.first() else { return result };
    if !matches!(entry.kind, CfgPointKind::Entry) || entry.id.0 != 0 {
        return result;
    }
    incoming[0] = Some(Arc::new(ProviderState::default()));
    let evaluation = |values: &[Option<ProviderSet>], point: CfgPointId| {
        values.get(point.0).and_then(Option::as_ref).cloned().unwrap_or(ProviderSet::Unknown)
    };
    for point in points {
        let Some(Some(mut state)) = incoming.get_mut(point.id.0).map(Option::take) else { continue };
        reachable[point.id.0] = true;
        use CfgPointKind as Kind;
        let mut from = receipts.materialized_providers.get(&point.id).cloned().map(ProviderSet::single);
        match &point.kind {
            Kind::Bind { binding } if is_private(binding) => {
                let value = from.take().or_else(|| initializers.get(&point.id)
                    .map(|&id| evaluation(&values, id)))
                    .unwrap_or(ProviderSet::Unknown);
                Arc::make_mut(&mut state).replace(CallableSlot::root(binding), value);
            }
            Kind::Assign { target, rhs_point, .. } if target.projections.is_empty() && is_private(&target.binding) => {
                Arc::make_mut(&mut state).replace(CallableSlot::root(&target.binding), evaluation(&values, *rhs_point));
            }
            Kind::Read { binding } if is_private(binding) => {
                from = Some(state.lookup(&CallableSlot::root(binding)));
            }
            Kind::ProjectedOutputForward { captured } => {
                from = Some(evaluation(&values, *captured));
            }
            Kind::ConditionalOutput { then_point, else_point } => {
                let mut arms = [*then_point, *else_point].into_iter()
                    .filter(|id| reachable.get(id.0).copied() == Some(true));
                if let Some(first) = arms.next() {
                    let mut providers = evaluation(&values, first);
                    for arm in arms { providers.join(&evaluation(&values, arm)); }
                    from = Some(providers);
                }
            }
            _ => {}
        }
        if let Some(sources) = receipts.value_sources.get(&point.id) {
            let mut sources = sources.iter().copied().filter(|id| reachable.get(id.0).copied() == Some(true));
            if let Some(first) = sources.next() {
                let mut supplied = evaluation(&values, first);
                for producer in sources { supplied.join(&evaluation(&values, producer)); }
                from = Some(supplied);
            }
        }
        values[point.id.0] = from;
        if let Some(selections) = observed.get(&point.id) {
            for &(call, binding) in selections {
                let selected = state.lookup(&CallableSlot::root(binding));
                if selected.known().is_some() {
                    result.insert(call, selected);
                }
            }
        }
        for successor in &point.successors {
            // A callable's source CFG has forward edges; recursion is an
            // ordinary invocation, not a same-body backedge. If this shape
            // changes, this pass cannot certify exact target sets.
            if successor.0 <= point.id.0 || successor.0 >= points.len() {
                return HashMap::new();
            }
            match &mut incoming[successor.0] {
                Some(existing) if !Arc::ptr_eq(existing, &state) => {
                    Arc::make_mut(existing).merge_reachable(&state);
                }
                None => incoming[successor.0] = Some(Arc::clone(&state)),
                Some(_) => {}
            }
        }
    }
    result.retain(|call, _| reachable.get(call.0).copied() == Some(true));
    for (&projection, primary) in &receipts.projected_calls {
        if reachable.get(projection.0).copied() == Some(true) {
            if let Some(providers) = result.get(primary).cloned() {
                result.insert(projection, providers);
            }
        }
    }
    result
}

/// A complete local-use receipt for scalar callable copies and calls.
/// Descriptor copies can be tracked even where the provider identity of
/// another branch is opaque. Field/reference storage and escaping consumer
/// edges need their own read/write summary before certifying confinement.
pub(super) fn local_lexical_view(
    source: &SourceIdentity,
    function: ByteSpan,
    cfg: &ScalarReferenceCfg,
    facts: &CallablePointFacts,
    child: &SourceSpan,
    cells: &[PreparedCaptureCell],
    captured: &HashSet<ReferenceBindingId>,
) -> bool {
    use super::closure_placement::{confines_view, DescriptorDemand, DescriptorDemands};
    use CfgPointKind as Kind;
    let receipts = &facts.indirect_selections;
    let points = &cfg.initial_points;
    let roots: Vec<_> = receipts.materialized_providers.iter()
        .filter_map(|(&id, provider)| matches!(provider, CallableProvider::Lexical(span) if span == child)
            .then_some(id))
        .collect();
    let &[root] = roots.as_slice() else { return false };
    let Some(seed) = points.get(root.0) else { return false };
    let ends: BTreeSet<_> = points.iter().filter(|point| matches!(point.kind, Kind::ScopeExit) &&
        (point.scope == seed.scope || cells.iter().any(|cell|
            cell.identity.function_span == function
                && cell.identity.block_span == point.source_span.range)))
        .map(|point| point.id.0).collect();
    let mut selected = HashMap::<CfgPointId, Vec<&ReferenceBindingId>>::new();
    for receipt in receipts.primary_calls.values() {
        if let ResolvedCallTarget::LocalCallable(binding) = &receipt.target {
            selected.entry(receipt.before_arguments).or_default().push(binding);
        }
    }

    let mut incoming = vec![BTreeSet::<ReferenceBindingId>::new(); points.len()];
    let mut initial = BTreeSet::new();
    let mut values = vec![false; points.len()];
    let mut described = BTreeSet::new();
    let mut observations = BTreeSet::new();
    let mut reached = vec![false; points.len()];
    reached[root.0] = true;
    let mut exposed = captured.clone();
    for point in points {
        match &point.kind {
            Kind::Borrow { place, .. } => { exposed.insert(place.binding.clone()); }
            Kind::Evaluate(ScalarExpression::RawAddress { .. }) => {
                // A raw address without an exact root can have been saved
                // before any descriptor reached the corresponding slot.
                return false;
            }
            _ => {}
        }
    }
    let owns_slot = |binding: &ReferenceBindingId| {
        binding.source == *source && binding.function_span == function
            && !exposed.contains(binding)
    };
    for point in points {
        let id = point.id;
        if !reached[id.0] { continue }
        let mut slots = std::mem::take(&mut incoming[id.0]);
        let mut known = id == root;
        if let Kind::Call { argument_points, .. } = &point.kind {
            if argument_points.iter().any(|p| values[p.0]) {
                return false;
            }
        }
        match &point.kind {
            Kind::Bind { binding } => {
                if let Some(&value) = receipts.slot_initializers.get(&id) {
                    if values[value.0] {
                        described.insert(value);
                        known = true;
                    }
                }
                if known {
                    if !owns_slot(binding) { return false }
                    observations.insert(id);
                    slots.insert(binding.clone());
                } else {
                    slots.remove(binding);
                }
                known = false;
            }
            Kind::Assign { target, rhs_point, .. } => {
                if values[rhs_point.0] {
                    if !target.projections.is_empty() || !owns_slot(&target.binding) {
                        return false;
                    }
                    described.insert(*rhs_point);
                    observations.insert(id);
                    slots.insert(target.binding.clone());
                } else if target.projections.is_empty() {
                    slots.remove(&target.binding);
                }
            }
            Kind::AssignThrough { rhs_point, .. } if values[rhs_point.0] => return false,
            Kind::Read { binding } if slots.contains(binding) => {
                known = true;
                observations.insert(id);
            }
            Kind::Borrow { place, .. } | Kind::Move { place, .. } | Kind::DeferredMove { place, .. }
                if slots.contains(&place.binding) => return false,
            Kind::Evaluate(ScalarExpression::RawAddress { .. }) if !slots.is_empty() => return false,
            Kind::ReturnOutput { value_point, .. } if values[value_point.0] => return false,
            _ => {}
        }
        let forwarded: &[CfgPointId] = match &point.kind {
            Kind::ProjectedOutputForward { captured } => std::slice::from_ref(captured),
            Kind::MatchOutput(sources) => sources,
            _ => receipts.value_sources.get(&id).map(Vec::as_slice).unwrap_or_default(),
        };
        // This also records conditional output edges, in canonical order.
        let alternate;
        let forwarded = if let Kind::ConditionalOutput { then_point, else_point } = &point.kind {
            alternate = [*then_point, *else_point];
            &alternate
        } else { forwarded };
        for &producer in forwarded {
            if values[producer.0] {
                described.insert(producer);
                known = true;
            }
        }
        values[id.0] = known;
        if known {
            initial.insert(id);
        }
        if matches!(point.kind, Kind::ScopeExit) {
            slots.retain(|binding| binding.block_span != point.source_span.range);
        }
        if let Some(read) = selected.get(&id) {
            if read.iter().any(|binding| slots.contains(*binding)) {
                observations.insert(id);
            }
        }
        for &successor in &point.successors {
            if successor.0 <= id.0 || successor.0 >= points.len() {
                return false;
            }
            reached[successor.0] = true;
            incoming[successor.0].extend(slots.iter().cloned());
        }
    }
    // No optimistic disappearance through an unmodeled value consumer:
    // each materialized/read version must be forwarded or consumed.
    if !initial.is_subset(&described) {
        return false;
    }
    let demands = DescriptorDemands::from([
        (root.0, observations.into_iter().map(DescriptorDemand::Observe).collect()),
    ]);
    confines_view(points, root, &ends, root.0, &demands)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn slot() -> CallableSlot {
        CallableSlot {
            root: ReferenceBindingId {
                source: source("local.w"),
                function_span: ByteSpan::new(1, 40),
                block_span: ByteSpan::new(2, 30),
                declaration_span: ByteSpan::new(3, 5),
                kind: ReferenceBindingKind::Declared,
            },
            fields: vec![],
        }
    }

    fn source(path: &str) -> SourceIdentity {
        SourceIdentity::new("project".into(), "package".into(), path.into(), "rev".into())
    }

    fn provider(path: &str) -> CallableProvider {
        CallableProvider::Declared {
            declaration: SourceSpan::new(source(path), ByteSpan::new(1, 4)),
            selection: ConcreteCallSelection::Declaration,
        }
    }

    #[test]
    fn captures_the_old_descriptor_before_the_slot_changes_and_preserves_providers_at_join() {
        let slot = slot();
        let mut state = ProviderState::default();
        let first = provider("a.w");
        let second = provider("b.w");
        state.replace(slot.clone(), ProviderSet::single(first.clone()));
        let selection = state.lookup(&slot);
        let mut changed = state.clone();
        changed.replace(slot.clone(), ProviderSet::single(second.clone()));
        assert_eq!(selection.known().unwrap(), &[first.clone()]);
        assert_eq!(changed.lookup(&slot).known().unwrap(), &[second.clone()]);
        assert!(state.merge_reachable(&changed));
        assert_eq!(state.lookup(&slot).known().unwrap(), &[first, second]);
        assert!(!state.merge_reachable(&changed));
        assert!(state.merge_reachable(&ProviderState::default()));
        assert!(state.lookup(&slot).known().is_none());
        assert!(!state.merge_reachable(&changed));
    }
}
