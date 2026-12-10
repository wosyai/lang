//! Summarize demanded referent operations independently from returned
//! reference provenance. A pass that returns a pointer need not read
//! the backing, and an opaque target is never treated as transparent.

use super::ownership_closures::DescriptorDemand;
use super::ownership_flow::{BodyObservations, IncomingSource, LocalOriginFacts, ReferentIntent};
use super::ownership_origins::Loan;
use super::ownership_specialization::Context;
use super::ownership_subplaces::Segment;
use super::ownership_summaries::invocation_targets;
use super::SemanticInvocationTarget;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum EffectSource {
    Formal { position: usize, suffix: Vec<Segment> },
    Captured(Loan),
    Module(Loan),
    Open,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct Effect {
    pub(super) referent: EffectSource,
    pub(super) mode: ReferentIntent,
}

pub(super) struct EffectSummaries {
    pub(super) bodies: BTreeMap<Context, BTreeSet<Effect>>,
    pub(super) opaque_calls: BTreeSet<(Context, usize)>,
}

fn source(facts: &LocalOriginFacts, loan: Loan) -> Option<EffectSource> {
    if let Some(port) = facts.incoming_loans.iter().find(|row| row.loan == loan) {
        return Some(match &port.source {
            IncomingSource::Parameter { position, .. } =>
                EffectSource::Formal { position: *position, suffix: Vec::new() },
            IncomingSource::ProjectedParameter(input) =>
                EffectSource::Formal { position: input.position, suffix: input.suffix.clone() },
            IncomingSource::Capture(_) => EffectSource::Captured(port.loan),
            IncomingSource::Module { .. } => EffectSource::Module(port.loan),
        });
    }
    if facts.sites.get(loan.0).is_some_and(|site|
        matches!(site.place.root, super::ownership_prepare::PlaceRoot::Storage(_)))
    {
        return None;
    }
    Some(EffectSource::Open)
}

type Bodies<'a> = BTreeMap<Context, (&'a LocalOriginFacts, &'a BodyObservations)>;

pub(super) fn summarize(bodies: &Bodies<'_>) -> EffectSummaries {
    let mut summaries = EffectSummaries { bodies: BTreeMap::new(), opaque_calls: BTreeSet::new() };
    let mut pending = VecDeque::new();
    let mut reverse = BTreeMap::<Context, BTreeSet<(Context, usize)>>::new();
    for (body, (facts, observed)) in bodies {
        let effects = summaries.bodies.entry(body.clone()).or_default();
        for demand in &observed.referent_uses {
            let direct = demand.grants.iter().filter_map(|&loan| source(facts, loan))
                .chain(demand.grants.is_empty().then_some(EffectSource::Open));
            for referent in direct {
                let row = Effect { referent, mode: demand.mode };
                if effects.insert(row.clone()) { pending.push_back((body.clone(), row)); }
            }
        }
        for (index, invocation) in facts.calls.iter().enumerate() {
            if matches!(invocation.invocation.call.target, SemanticInvocationTarget::Core(_)) {
                // Core effects have their own typed resource/region
                // contracts; they are not ordinary referent reads.
                continue;
            }
            let descriptor = observed.descriptors.iter().find(|row| matches!(row.demand,
                DescriptorDemand::Invocation { index: selected } if selected == index));
            let (targets, open) = invocation_targets(facts, body, index, descriptor);
            if open || targets.iter().any(|target| !bodies.contains_key(target)) {
                summaries.opaque_calls.insert((body.clone(), index));
            }
            for target in targets.into_iter().filter(|target| bodies.contains_key(target)) {
                reverse.entry(target).or_default().insert((body.clone(), index));
            }
        }
    }
    while let Some((callee, effect)) = pending.pop_front() {
        for (caller, invocation) in reverse.get(&callee).into_iter().flatten() {
            let (facts, observed) = bodies[caller];
            let mut actuals = match &effect.referent {
                EffectSource::Formal { position, suffix } if suffix.is_empty() => Some(
                    observed.grant_ports.arguments[*invocation].get(position)
                        .into_iter().flatten().copied().collect::<Vec<_>>(),
                ),
                EffectSource::Formal { position, suffix } => Some(
                    observed.grant_ports.projected_arguments.iter().filter(|(input, _)|
                        input.invocation == *invocation && input.position == *position && input.suffix == *suffix)
                        .flat_map(|(_, loans)| loans.iter().copied()).collect(),
                ),
                EffectSource::Captured(loan) => {
                    let (selected, _) = bodies[&callee];
                    let cell = selected.incoming_loans.iter().find_map(|port| match &port.source {
                        IncomingSource::Capture(cell) if port.loan == *loan => Some(cell),
                        _ => None,
                    });
                    Some(observed.captured_call_values.iter().filter(|row| row.invocation == *invocation
                        && cell == Some(&row.source)
                        && facts.closures[row.construction].construction.invocation_root == callee.scope)
                        .flat_map(|row| row.possible_grants.iter().copied()).collect())
                }
                EffectSource::Module(_) | EffectSource::Open => None,
            };
            if actuals.as_ref().is_some_and(Vec::is_empty) {
                actuals = None;
            }
            let effects = actuals.iter().flatten().filter_map(|&loan| source(facts, loan))
                .chain(actuals.is_none().then_some(EffectSource::Open));
            for referent in effects {
                let row = Effect { referent, mode: effect.mode };
                if summaries.bodies.entry(caller.clone()).or_default().insert(row.clone()) {
                    pending.push_back((caller.clone(), row));
                }
            }
        }
    }
    summaries
}
