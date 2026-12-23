//! Coarse transfer summaries for direct callable ports. These summaries are
//! only first-stage filters. Context, precise loan authority, allocation
//! obligations, and dynamic dispatch cannot be inferred from them.

use super::ownership_closures::DescriptorDemand;
use super::ownership_flow::{BodyObservations, IncomingSource, LocalOriginFacts};
use super::ownership_origins::Loan;
use super::ownership_subplaces::Segment;
use super::ownership_specialization::Context;
use super::{SemanticExecutionAddress, SemanticInvocationTarget};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

/// Relative to the summary's actual callable, never an allocator identity.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum SummarySource {
    Formal(usize),
    ProjectedFormal(Loan),
    LocalBorrow(Loan),
    Context(Loan),
    FromInvocation(Loan),
    PendingInvocation(Loan),
    UnresolvedSubplace(Loan),
}

type Port = usize;
type Output = (Context, usize, Vec<Segment>);

pub(super) struct SummaryReturns {
    pub(super) scalar: BTreeMap<(Context, usize), BTreeSet<SummarySource>>,
    pub(super) projected: BTreeMap<Output, BTreeSet<SummarySource>>,
    pub(super) invoked: BTreeMap<(Context, Loan), BTreeSet<SummarySource>>,
}

struct CallRule {
    destination: Port,
    label: Loan,
    substitutions: Arc<CallSubstitutions>,
}

struct CallSubstitutions {
    arguments: Arc<BTreeMap<usize, Vec<Port>>>,
    captured: BTreeMap<Loan, Vec<Port>>,
    partial_captures: BTreeSet<Loan>,
    projected: BTreeMap<Loan, Vec<Port>>,
}

struct SummaryWorklist {
    facts: Vec<BTreeSet<SummarySource>>,
    direct_edges: Vec<BTreeSet<Port>>,
    calls: Vec<Vec<usize>>,
    rules: Vec<CallRule>,
    queue: VecDeque<(Port, SummarySource)>,
}

impl SummaryWorklist {
    fn new(ports: usize) -> Self {
        Self {
            facts: vec![BTreeSet::new(); ports],
            direct_edges: vec![BTreeSet::new(); ports],
            calls: vec![Vec::new(); ports],
            rules: Vec::new(),
            queue: VecDeque::new(),
        }
    }

    fn add(&mut self, port: Port, source: SummarySource) {
        if self.facts[port].insert(source) {
            self.queue.push_back((port, source));
        }
    }

    fn forward(&mut self, from: Port, to: Port) {
        if self.direct_edges[from].insert(to) {
            let existing = self.facts[from].iter().copied().collect::<Vec<_>>();
            for source in existing {
                self.add(to, source);
            }
        }
    }

    fn finish(mut self) -> Vec<BTreeSet<SummarySource>> {
        while let Some((port, fact)) = self.queue.pop_front() {
            let destinations = self.direct_edges[port].iter().copied().collect::<Vec<_>>();
            for destination in destinations {
                self.add(destination, fact);
            }
            for listener in 0..self.calls[port].len() {
                let rule = &self.rules[self.calls[port][listener]];
                let destination = rule.destination;
                let label = rule.label;
                match fact {
                    SummarySource::Formal(position) => {
                        // Activate the caller-local substitution edge only
                        // when this callee output actually depends on that
                        // formal. Keep it for later facts in recursive SCCs.
                        let substitutions = Arc::clone(&rule.substitutions);
                        let Some(arguments) = substitutions.arguments.get(&position) else {
                            self.add(destination, SummarySource::PendingInvocation(label));
                            continue;
                        };
                        for &from in arguments {
                            self.forward(from, destination);
                        }
                    }
                    SummarySource::LocalBorrow(_) | SummarySource::FromInvocation(_) =>
                        self.add(destination, SummarySource::FromInvocation(rule.label)),
                    SummarySource::Context(port) | SummarySource::ProjectedFormal(port) => {
                        let substitutions = Arc::clone(&rule.substitutions);
                        if matches!(fact, SummarySource::Context(_)) && substitutions.partial_captures.contains(&port) {
                            self.add(destination, SummarySource::PendingInvocation(label));
                        }
                        let available = if matches!(fact, SummarySource::ProjectedFormal(_)) {
                            &substitutions.projected
                        } else {
                            &substitutions.captured
                        };
                        let Some(actual) = available.get(&port) else {
                            self.add(destination, SummarySource::PendingInvocation(label));
                            continue;
                        };
                        for &from in actual {
                            self.forward(from, destination);
                        }
                    }
                    SummarySource::PendingInvocation(_) | SummarySource::UnresolvedSubplace(_) =>
                        self.add(destination, SummarySource::PendingInvocation(rule.label)),
                }
            }
        }
        self.facts
    }
}

/// Context comes from the selected typed call or from the selected
/// lexical descriptor, not from matching names or function shapes.
pub(super) fn invocation_targets(
    facts: &LocalOriginFacts,
    body: &Context,
    invocation: usize,
    descriptor: Option<&super::ownership_closures::DescriptorObservation>,
) -> (Vec<Context>, bool) {
    let mut unresolved = false;
    let targets = match &facts.calls[invocation].invocation.call.target {
        SemanticInvocationTarget::Instance(instance) => {
            let target = SemanticExecutionAddress::Callable(instance.template.clone());
            Context::validated(&target, (instance.template.generic_arity != 0).then_some(instance))
                .into_iter().collect::<Vec<_>>()
        }
        _ => match descriptor {
            Some(descriptor) => {
                unresolved = descriptor.includes_unresolved;
                descriptor.constructions.iter().filter_map(|&id| {
                    let scope = &facts.closures[id].construction.invocation_root;
                    match Context::validated(scope, body.instance.as_ref()) {
                        Ok(selected) => Some(selected),
                        Err(_) => { unresolved = true; None }
                    }
                }).collect()
            }
            None => Vec::new(),
        },
    };
    unresolved |= targets.is_empty();
    (targets, unresolved)
}

/// Build a monotone summary fixed point using just the observed local origin
/// graph and actual direct or lexically resolved targets. Every unknown target
/// or nonlocal caller context is explicit. An empty may-source result is
/// not evidence of non-nullness, release, or termination.
#[derive(Clone, Copy)]
pub(super) enum PortLens {
    Lifetime,
    Grant,
}

impl PortLens {
    fn ports(self, body: &BodyObservations) -> &super::ownership_flow::CallPorts {
        match self {
            Self::Lifetime => &body.call_ports,
            Self::Grant => &body.grant_ports,
        }
    }

    fn captures(self, captured: &super::ownership_flow::CapturedCallValue) -> &[Loan] {
        match self {
            Self::Lifetime => &captured.possible_loans,
            Self::Grant => &captured.possible_grants,
        }
    }
}

/// Common structural topology, independent of which notion of loan
/// provenance is propagated. Never rebuild target identity per output
/// or once for each distinct analysis lens.
pub(super) struct SummaryTopology {
    size: usize,
    base: BTreeMap<Context, usize>,
    targets: BTreeMap<Context, BTreeMap<usize, (Vec<Context>, bool)>>,
    read_only_leaves: BTreeSet<Context>,
}

impl SummaryTopology {
    pub(super) fn targets_at(&self, body: &Context, invocation: usize) -> Option<(&[Context], bool)> {
        let (targets, open) = self.targets.get(body)?.get(&invocation)?;
        Some((targets.as_slice(), *open))
    }

    pub(super) fn preceding_capture_may_write(&self, caller: &Context, row: &super::ownership_flow::CapturedCallValue) -> bool {
        row.preceding_shared_calls.iter().any(|&prior| self.targets_at(caller, prior).is_none_or(|(targets, open)|
            open || targets.is_empty() || targets.iter().any(|target| !self.read_only_leaves.contains(target))))
    }
}

pub(super) fn summary_topology(
    bodies: &BTreeMap<Context, (&LocalOriginFacts, &BodyObservations)>,
) -> SummaryTopology {
    let mut size = 0;
    let mut base = BTreeMap::new();
    let mut targets = BTreeMap::new();
    for (body, (facts, observed)) in bodies {
        base.insert(body.clone(), size);
        size += facts.sites.len() + facts.incoming_loans.len() + facts.call_loans.len() + facts.index_ports.len();
        let descriptors = observed.descriptors.iter().filter_map(|row| match row.demand {
            DescriptorDemand::Invocation { index } => Some((index, row)),
            _ => None,
        }).collect::<BTreeMap<_, _>>();
        let mut selected = BTreeMap::new();
        let reached = observed.reachable_calls.iter().copied().filter(|&index|
            !matches!(facts.calls[index].invocation.call.target, SemanticInvocationTarget::Core(_)));
        for index in reached.chain(facts.call_loans.iter().map(|loan| loan.invocation)) {
            selected.entry(index).or_insert_with(|| {
                invocation_targets(facts, body, index, descriptors.get(&index).copied())
            });
        }
        if !selected.is_empty() { targets.insert(body.clone(), selected); }
    }
    // No nested execution or potential write/address exposure. An unavailable
    // body cannot qualify. This does not certify a returned value or grant.
    use super::ownership_prepare::AccessIntent;
    let read_only_leaves = bodies.iter().filter(|(_, (facts, observed))|
        facts.calls.is_empty() && facts.closures.is_empty()
        && facts.resource_observations.is_empty() && facts.region_releases.is_empty()
        && observed.moved_storage.is_empty() && observed.unresolved_transfers.is_empty()
        && facts.places.iter().all(|row|
            matches!(row.intent, AccessIntent::Observe | AccessIntent::Snapshot)))
        .map(|(body, _)| body.clone()).collect();
    SummaryTopology { size, base, targets, read_only_leaves }
}

pub(super) fn summarize_calls(
    bodies: &BTreeMap<Context, (&LocalOriginFacts, &BodyObservations)>,
    topology: &SummaryTopology,
    lens: PortLens,
) -> SummaryReturns {
    let SummaryTopology { size, base, targets, .. } = topology;
    let mut state = SummaryWorklist::new(*size);
    let mut outputs = BTreeMap::<Output, Vec<Port>>::new();
    for (body, (facts, observed)) in bodies {
        let summary = lens.ports(observed);
        let start = base[body];
        for site in &facts.sites {
            state.add(start + site.loan.0, SummarySource::LocalBorrow(site.loan));
        }
        for &(_, loan) in &facts.index_ports {
            state.add(start + loan.0, SummarySource::UnresolvedSubplace(loan));
        }
        for port in &facts.incoming_loans {
            let source = match port.source {
                IncomingSource::Parameter { position, .. } => SummarySource::Formal(position),
                IncomingSource::Capture(_) | IncomingSource::Module { .. } =>
                    SummarySource::Context(port.loan),
                IncomingSource::ProjectedParameter(_) =>
                    SummarySource::ProjectedFormal(port.loan),
            };
            state.add(start + port.loan.0, source);
        }
        for (&position, loans) in &summary.outputs {
            let ports = loans.iter().map(|loan| start + loan.0).collect();
            outputs.insert((body.clone(), position, Vec::new()), ports);
        }
        for (output, loans) in summary.projected_outputs(facts) {
            let ports = loans.iter().map(|loan| start + loan.0).collect();
            outputs.insert((body.clone(), output.output, output.suffix.clone()), ports);
        }
    }
    for (body, (facts, observed)) in bodies {
        let start = base[body];
        let Some(call_targets) = targets.get(body) else { continue; };
        let projected_arguments = lens.ports(observed).projected_arguments(facts).map(|(input, loans)| {
            let ports = loans.iter().map(|loan| start + loan.0).collect::<Vec<_>>();
            ((input.invocation, input.position, &input.suffix), ports)
        }).collect::<BTreeMap<_, _>>();
        let mut actual_arguments = BTreeMap::new();
        let mut call_substitutions = BTreeMap::new();
        for loan in &facts.call_loans {
            let destination = start + loan.loan.0;
            let (targets, open) = &call_targets[&loan.invocation];
            let mut unresolved = *open;
            for target in targets.iter() {
                let Some(root) = outputs.get(&(target.clone(), loan.output, loan.projection.clone().unwrap_or_default())) else {
                    unresolved = true;
                    continue;
                };
                let Some((callee, _)) = bodies.get(target) else {
                    unresolved = true;
                    continue;
                };
                let substitutions = call_substitutions.entry((loan.invocation, target.clone())).or_insert_with(|| {
                    let captures = observed.captured_call_values.iter().filter(|row|
                        row.invocation == loan.invocation && row.origin.is_some()
                            && (row.authored_null || !lens.captures(row).is_empty())
                            && facts.closures[row.construction].construction.invocation_root == target.scope
                    );
                    let mut captured = BTreeMap::<Loan, Vec<Port>>::new();
                    let mut partial_captures = BTreeSet::new();
                    for row in captures {
                        for port in &callee.incoming_loans {
                            if matches!(&port.source, IncomingSource::Capture(cell) if *cell == row.source) {
                                captured.entry(port.loan).or_default().extend(lens.captures(row).iter().map(|loan| start + loan.0));
                                if topology.preceding_capture_may_write(body, row) {
                                    partial_captures.insert(port.loan);
                                }
                            }
                        }
                    }
                    let projected = callee.incoming_loans.iter().filter_map(|port| {
                        let IncomingSource::ProjectedParameter(input) = &port.source else { return None; };
                        let actual = projected_arguments.get(&(loan.invocation, input.position, &input.suffix))?;
                        Some((port.loan, actual.clone()))
                    }).collect();
                    let arguments = actual_arguments.entry(loan.invocation).or_insert_with(|| {
                        let ordered = &lens.ports(observed).arguments[loan.invocation];
                        Arc::new(ordered.iter().map(|(&position, loans)|
                            (position, loans.iter().map(|loan| start + loan.0).collect()))
                            .collect::<BTreeMap<_, Vec<_>>>())
                    });
                    Arc::new(CallSubstitutions { arguments: Arc::clone(arguments), captured, partial_captures, projected })
                });
                let index = state.rules.len();
                state.rules.push(CallRule {
                    destination, label: loan.loan, substitutions: Arc::clone(substitutions),
                });
                for &port in root {
                    state.calls[port].push(index);
                }
            }
            if unresolved {
                state.add(destination, SummarySource::PendingInvocation(loan.loan));
            }
        }
    }
    let relation = state.finish();
    let mut result = SummaryReturns { scalar: BTreeMap::new(), projected: BTreeMap::new(), invoked: BTreeMap::new() };
    // These are demanded call outputs already evaluated by the same
    // transfer worklist. No second interprocedural provenance pass.
    if matches!(lens, PortLens::Grant) {
        for (body, (facts, _)) in bodies {
            for row in &facts.call_loans {
                result.invoked.insert((body.clone(), row.loan), relation[base[body] + row.loan.0].clone());
            }
        }
    }
    for ((body, position, suffix), ports) in outputs {
        let sources = ports.into_iter().flat_map(|port| relation[port].iter().copied()).collect();
        if suffix.is_empty() {
            result.scalar.insert((body, position), sources);
        } else {
            result.projected.insert((body, position, suffix), sources);
        }
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::{
        derive_scalar_declarations_from_cst, ownership_flow::{lower_local_origins, lower_origins_in_context},
        ownership_prepare::IndexRelation, prepare_scalar_project,
        ScalarPreparationInputs, ScalarTargetLayout, SemanticBodyId, SemanticLookup,
    };
    use wosy_syntax::SourceIdentity;

    #[test]
    fn returning_one_aggregate_field_substitutes_only_that_formal_leaf() {
        let source = SourceIdentity::new("project".into(), "pkg".into(), "main.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), r#"%%start
struct Pair {
    *u8 left;
    *u8 right;
}
Pair(Pair) carry = fn(input) { input };
*u8(Pair) inspect = fn(input) {
    Pair retained = carry(input);
    retained.right
};
%%end"#.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let selected = |name: &str| {
            let id = SemanticBodyId { module: (&source).into(), name: name.into() };
            let SemanticLookup::Found(templates) = prepared.semantic_templates(&id).result else {
                panic!("missing template for {name}");
            };
            let [template] = templates.as_slice() else { panic!("expected one template"); };
            Context::validated(&SemanticExecutionAddress::Callable(template.id.clone()), None).unwrap()
        };
        let caller = selected("inspect");
        let callee = selected("carry");
        let analysis = crate::scalar::ownership_analysis::derive(&prepared, [caller.clone(), callee.clone()],
            |_, _| IndexRelation::Unknown);
        let crate::scalar::ownership_analysis::BodyDerivation::Observed { local, .. } = &analysis.bodies[&caller]
            else { panic!("expected caller observations"); };
        let input = local.incoming_loans.iter().find(|port| matches!(&port.source,
            IncomingSource::ProjectedParameter(input) if input.position == 0
                && matches!(input.suffix.as_slice(), [Segment::Field { name, .. }] if name == "right")
        )).expect("only the selected formal field");
        assert_eq!(local.projected_formal_inputs.len(), 1);
        assert!(matches!(&local.origin_ports()[&input.loan],
            crate::scalar::ownership_analysis::OriginPort::Formal { position: 0, path }
            if matches!(path.as_slice(), [Segment::Field { name, .. }] if name == "right")));
        assert_eq!(analysis.projected_returns.len(), 1);
        assert_eq!(analysis.returns[&(caller, 0)], BTreeSet::from([SummarySource::ProjectedFormal(input.loan)]));
    }

    #[test]
    fn recursive_return_and_direct_caller_preserve_the_actual_parameter_port() {
        let source = SourceIdentity::new("project".into(), "pkg".into(), "main.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), r#"%%start
*u8(*u8, bool) bounce = fn(value, stop) {
    if (stop) { value } else { bounce(value, true) }
};
*u8(*u8) inspect = fn(other) { bounce(other, false) };
*u8(*u8) invoke_local = fn(parameter) {
    *u8(*u8) identity = fn(value) { value };
    identity(parameter)
};
*u8(*u8, *u8) capture_value = fn(left, right) {
    *u8 choice = left;
    *u8() view = fn { choice };
    choice = right;
    view()
};
generic T;
T(T) echo = fn(value) { value };
*u8(*u8) invoke_generic = fn(value) { echo<*u8>(value) };
%%end"#.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut query = prepared.semantic_queries();
        let mut bodies = BTreeMap::new();
        for name in ["bounce", "inspect", "invoke_local", "capture_value", "invoke_generic"] {
            let id = SemanticBodyId { module: (&source).into(), name: name.into() };
            let SemanticLookup::Found(templates) = prepared.semantic_templates(&id).result else {
                panic!("missing template for {name}");
            };
            let [template] = templates.as_slice() else { panic!("expected one template"); };
            let root = SemanticExecutionAddress::Callable(template.id.clone());
            let facts = lower_local_origins(&mut query, &root).expect("prepared view");
            bodies.insert(facts.context.clone(), facts);
        }
        let lexical = bodies.values().flat_map(|facts| facts.closures.iter()
            .map(|row| row.construction.invocation_root.clone())).collect::<Vec<_>>();
        for root in lexical {
            let facts = lower_local_origins(&mut query, &root).expect("prepared lexical view");
            bodies.insert(facts.context.clone(), facts);
        }
        let specialized = bodies.values().flat_map(|facts| facts.calls.iter()).filter_map(|site|
            match &site.invocation.call.target {
                SemanticInvocationTarget::Instance(instance) if instance.template.generic_arity > 0 => Some(instance.clone()),
                _ => None,
            }).collect::<BTreeSet<_>>();
        for instance in specialized {
            let root = SemanticExecutionAddress::Callable(instance.template.clone());
            let facts = lower_origins_in_context(&mut query, &root, Some(&instance)).expect("prepared specialized view");
            bodies.insert(facts.context.clone(), facts);
        }
        let analysis = crate::scalar::ownership_analysis::derive(&prepared, bodies.into_keys(),
            |_, _| IndexRelation::Unknown);
        for (context, result) in &analysis.bodies {
            use crate::scalar::ownership_analysis::BodyDerivation;
            let BodyDerivation::Observed { reads, .. } = result else {
                panic!("expected the exact observed context {context:?}");
            };
            assert!(reads.reads().any(|(query, _)| matches!(query,
                crate::scalar::SemanticQuery::Flow(address) if address == &context.scope)));
        }
        let result = analysis.returns;
        assert_eq!(result.len(), 8);
        let mut direct = 0;
        for ((root, _), sources) in result {
            match root.scope {
                SemanticExecutionAddress::Callable(id) => {
                    direct += 1;
                    let position = usize::from(id.function.name == "capture_value");
                    assert_eq!(sources, BTreeSet::from([SummarySource::Formal(position)]));
                }
                SemanticExecutionAddress::Closure { .. } => {
                    assert_eq!(sources.len(), 1);
                    assert!(sources.iter().all(|source|
                        matches!(source, SummarySource::Formal(0) | SummarySource::Context(_))));
                }
                _ => panic!("unexpected initialization port"),
            }
        }
        assert_eq!(direct, 6);
    }
}
