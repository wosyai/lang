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
