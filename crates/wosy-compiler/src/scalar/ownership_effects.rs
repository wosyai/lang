//! Summarize demanded referent operations independently from returned
//! reference provenance. A pass that returns a pointer need not read
//! the backing, and an opaque target is never treated as transparent.
//!
//! The summary answers two separate questions at a call: which operation
//! was observed, and which referent could it have used? Forwarding a
//! reference unchanged does not itself record a read. Dereferencing it
//! records a read even if the function returns a scalar rather than a
//! reference.
//!
//! An applied read with `grant: None` therefore means "read, referent
//! undetermined", not "no read". It may coexist with a read of a known
//! grant: if a closure reads a shared cell after a conditional reassignment,
//! the old value can still account for the branch without reassignment.
//! The body summary represents the undetermined alternative as
//! `EffectSource::Open`. Neither representation says that the callee
//! itself is unknown; `opaque_calls` tracks call-target uncertainty
//! separately. Conversely, finding no applied rows for an opaque call
//! does not establish that the call has no effects.

use super::ownership_descriptor_summary::{DescriptorPort, Provider};
use super::ownership_flow::{BodyObservations, IncomingLoan, IncomingSource, LocalOriginFacts, ReferentIntent};
use super::ownership_origins::Loan;
use super::ownership_specialization::Context;
use super::ownership_subplaces::Segment;
use super::ownership_summaries::{SummaryReturns, SummarySource};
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
    /// Caller-local grants, applied after the authored argument evaluation.
    /// This retains local objects as well as the exported effect summary.
    pub(super) applied: BTreeMap<(Context, usize), BTreeSet<AppliedEffect>>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct AppliedEffect {
    pub(super) mode: ReferentIntent,
    /// One possible caller-local grant for this operation, or an
    /// undetermined referent. Inspect all rows for the invocation.
    pub(super) grant: Option<Loan>,
}

/// Collapse demands to the entire underlying referent, not merely a
/// projection of it. This conservative summary cannot prove that a
/// particular subplace remains untouched; that needs an exact path.
fn sources(
    facts: &LocalOriginFacts,
    observed: &BodyObservations,
    invoked: &SummaryReturns,
    first: Loan,
) -> BTreeSet<EffectSource> {
    let mut available = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut pending = VecDeque::from([first]);
    let mut reached_terminal = false;
    while let Some(loan) = pending.pop_front() {
        if !seen.insert(loan) { continue; }
        if let Some(parents) = observed.reborrow_grants.get(&loan).filter(|parents| !parents.is_empty()) {
            pending.extend(parents.iter().copied());
            continue;
        }
        reached_terminal = true;
        if let Some(port) = facts.incoming_loans.binary_search_by_key(&loan, |port| port.loan).ok()
            .and_then(|i| facts.incoming_loans.get(i))
        {
            available.insert(incoming(port));
            continue;
        }
        if let Some(rows) = invoked.invoked.get(&(facts.context.clone(), loan)).filter(|rows| !rows.is_empty()) {
            for row in rows {
                match *row {
                    SummarySource::Formal(position) => {
                        available.insert(EffectSource::Formal { position, suffix: Vec::new() });
                    }
                    SummarySource::ProjectedFormal(port) | SummarySource::Context(port) => {
                        let source = facts.incoming_loans.binary_search_by_key(&port, |port| port.loan).ok()
                            .and_then(|i| facts.incoming_loans.get(i)).map_or(EffectSource::Open, incoming);
                        available.insert(source);
                    }
                    SummarySource::LocalBorrow(site) => pending.push_back(site),
                    SummarySource::FromInvocation(_) | SummarySource::PendingInvocation(_) |
                        SummarySource::UnresolvedSubplace(_) => { available.insert(EffectSource::Open); }
                }
            }
            continue;
        }
        if !facts.sites.get(loan.0).is_some_and(|site| matches!(&site.place.root,
            super::ownership_prepare::PlaceRoot::Storage(super::SemanticStorageFact::Local(_))))
        {
            available.insert(EffectSource::Open);
        }
    }
    if !reached_terminal { available.insert(EffectSource::Open); }
    available
}

fn incoming(port: &IncomingLoan) -> EffectSource {
    match &port.source {
        IncomingSource::Parameter { position, .. } =>
            EffectSource::Formal { position: *position, suffix: Vec::new() },
        IncomingSource::ProjectedParameter(input) =>
            EffectSource::Formal { position: input.position, suffix: input.suffix.clone() },
        IncomingSource::Capture(_) => EffectSource::Captured(port.loan),
        IncomingSource::Module { .. } => EffectSource::Module(port.loan),
    }
}

type Bodies<'a> = BTreeMap<Context, (&'a LocalOriginFacts, &'a BodyObservations)>;

pub(super) fn summarize(
    bodies: &Bodies<'_>,
    invoked: &SummaryReturns,
    topology: &super::ownership_summaries::SummaryTopology,
    providers: &BTreeMap<DescriptorPort, BTreeSet<Provider>>,
) -> EffectSummaries {
    let mut summaries = EffectSummaries { bodies: BTreeMap::new(), opaque_calls: BTreeSet::new(), applied: BTreeMap::new() };
    let mut pending = VecDeque::new();
    let mut source_cache = BTreeMap::new();
    let mut reverse = BTreeMap::<Context, BTreeSet<(Context, usize)>>::new();
    let mut foreign_environments = BTreeSet::new();
    for (body, (facts, observed)) in bodies {
        let effects = summaries.bodies.entry(body.clone()).or_default();
        for demand in &observed.referent_uses {
            let direct = demand.grants.iter().flat_map(|&loan| source_cache.entry((body.clone(), loan))
                .or_insert_with(|| sources(facts, observed, invoked, loan)).clone())
                .chain(demand.grants.is_empty().then_some(EffectSource::Open));
            for referent in direct {
                let row = Effect { referent, mode: demand.mode };
                if effects.insert(row.clone()) { pending.push_back((body.clone(), row)); }
            }
        }
        for &index in &observed.reachable_calls {
            let invocation = &facts.calls[index];
            if matches!(invocation.invocation.call.target, SemanticInvocationTarget::Core(_)) {
                // Core effects have their own typed resource/region
                // contracts; they are not ordinary referent reads.
                continue;
            }
            let (targets, open) = topology.targets_at(body, index).unwrap_or((&[], true));
            let mut targets = targets.to_vec();
            for provider in providers.get(&DescriptorPort::Invocation { caller: body.clone(), index })
                .into_iter().flatten()
            {
                let Some(selected) = provider.selected_body(bodies) else { continue; };
                if matches!(provider, Provider::Lexical { body: creator, .. } if creator != body) {
                    foreign_environments.insert((body.clone(), index, selected.clone()));
                }
                if !targets.contains(&selected) {
                    targets.push(selected);
                }
            }
            // Code identity can refine possible effects without proving
            // that no opaque dispatch or unknown captured value remains.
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
            let mut capture_open = false;
            let mut actuals = match &effect.referent {
                EffectSource::Formal { position, suffix } if suffix.is_empty() => Some(
                    observed.grant_ports.arguments[*invocation].get(position)
                        .into_iter().flatten().copied().collect::<Vec<_>>(),
                ),
                EffectSource::Formal { position, suffix } => Some(
                    observed.grant_ports.projected_arguments(facts).filter(|(input, _)|
                        input.invocation == *invocation && input.position == *position && input.suffix == *suffix)
                        .flat_map(|(_, loans)| loans.iter().copied()).collect(),
                ),
                EffectSource::Captured(loan) => {
                    capture_open = foreign_environments.contains(&(caller.clone(), *invocation, callee.clone()));
                    let (selected, _) = bodies[&callee];
                    let cell = selected.incoming_loans.iter().find_map(|port| match &port.source {
                        IncomingSource::Capture(cell) if port.loan == *loan => Some(cell),
                        _ => None,
                    });
                    Some(observed.captured_call_values.iter().filter(|row| row.invocation == *invocation
                        && cell == Some(&row.source)
                        && facts.closures[row.construction].construction.invocation_root == callee.scope)
                        .flat_map(|row| {
                            // A possible local grant remains useful, but is
                            // not exhaustive after a prior shared-cell call.
                            capture_open |= row.possible_grants.is_empty() || topology.preceding_capture_may_write(caller, row);
                            row.possible_grants.iter().copied()
                        }).collect())
                }
                EffectSource::Module(_) | EffectSource::Open => None,
            };
            if actuals.as_ref().is_some_and(Vec::is_empty) {
                actuals = None;
            }
            let applied = summaries.applied.entry((caller.clone(), *invocation)).or_default();
            match &actuals {
                Some(loans) => applied.extend(loans.iter().map(|&grant| AppliedEffect { mode: effect.mode, grant: Some(grant) })),
                None => { applied.insert(AppliedEffect { mode: effect.mode, grant: None }); }
            }
            if capture_open {
                applied.insert(AppliedEffect { mode: effect.mode, grant: None });
            }
            let effects = actuals.iter().flatten().flat_map(|&loan| source_cache.entry((caller.clone(), loan))
                .or_insert_with(|| sources(facts, observed, invoked, loan)).clone())
                .chain((actuals.is_none() || capture_open).then_some(EffectSource::Open));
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::{derive_scalar_declarations_from_cst, prepare_scalar_project,
        ScalarPreparationInputs, ScalarTargetLayout, SemanticBodyId, SemanticExecutionAddress, SemanticLookup};
    use wosy_syntax::SourceIdentity;

    #[test]
    fn forwarding_is_not_an_access_but_reading_the_forwarded_reference_is() {
        let source = SourceIdentity::new("project".into(), "pkg".into(), "main.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), r#"%%start
*u8(*u8) carry = fn(value) { value };
u8(*u8) read = fn(value) { *value };
u8(*u8) relay = fn(value) { read(carry(value)) };
%%end"#.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source.clone()], ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let select = |name: &str| {
            let id = SemanticBodyId { module: (&source).into(), name: name.into() };
            let SemanticLookup::Found(templates) = prepared.semantic_templates(&id).result else { panic!("missing template") };
            let [template] = templates.as_slice() else { panic!("ambiguous template") };
            Context::validated(&SemanticExecutionAddress::Callable(template.id.clone()), None).unwrap()
        };
        let (carry, read, relay) = (select("carry"), select("read"), select("relay"));
        let result = crate::scalar::ownership_analysis::derive(
            &prepared, [carry.clone(), read.clone(), relay.clone()],
            |_, _| crate::scalar::ownership_prepare::IndexRelation::Unknown,
        );
        let anchored = result.invocation_effects(&relay);
        assert_eq!(anchored.len(), 2);
        assert!(anchored.iter().all(|row| !row.opaque_target && row.selected != row.executed));
        assert_eq!(anchored.iter().filter(|row| row.referents.is_empty()).count(), 1);
        assert!(anchored.iter().any(|row| matches!(row.referents.as_slice(),
            [(ReferentIntent::Read, Some(crate::scalar::ownership_analysis::OriginPort::InvocationOutput { .. }))])));
        let effects = result.referent_effects;
        assert!(effects.bodies[&carry].is_empty());
        let exact = BTreeSet::from([Effect {
            referent: EffectSource::Formal { position: 0, suffix: Vec::new() },
            mode: ReferentIntent::Read,
        }]);
        assert_eq!(effects.bodies[&read], exact);
        assert_eq!(effects.bodies[&relay], exact);
        assert!(effects.applied.keys().any(|(context, _)| context == &relay));
    }
}
