//! Coarse transfer summaries for direct callable ports. These summaries are
//! only first-stage filters. Context, precise loan authority, allocation
//! obligations, and dynamic dispatch cannot be inferred from them.

use super::ownership_flow::{IncomingSource, LocalOriginFacts};
use super::ownership_origins::{Loan, Origin, Origins, Point};
use super::{SemanticExecutionAddress, SemanticInvocationTarget};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// Relative to the summary's actual callable, never an allocator identity.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum SummarySource {
    Formal(usize),
    LocalBorrow(Loan),
    Context(Loan),
    FromInvocation(Loan),
    PendingInvocation(Loan),
}

type Port = usize;
type Output = (SemanticExecutionAddress, usize);

struct CallRule {
    destination: Port,
    label: Loan,
    arguments: BTreeMap<usize, Vec<Port>>,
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
                match fact {
                    SummarySource::Formal(position) => {
                        // Activate the caller-local substitution edge only
                        // when this callee output actually depends on that
                        // formal. Keep it for later facts in recursive SCCs.
                        let Some(arguments) = rule.arguments.get(&position).cloned() else {
                            self.add(destination, SummarySource::PendingInvocation(rule.label));
                            continue;
                        };
                        for from in arguments {
                            self.forward(from, destination);
                        }
                    }
                    SummarySource::LocalBorrow(_) | SummarySource::FromInvocation(_) =>
                        self.add(destination, SummarySource::FromInvocation(rule.label)),
                    SummarySource::Context(_) | SummarySource::PendingInvocation(_) =>
                        self.add(destination, SummarySource::PendingInvocation(rule.label)),
                }
            }
        }
        self.facts
    }
}

fn at_point(solver: &Origins<'_>, point: Point) -> BTreeMap<Origin, Vec<Loan>> {
    let mut origins = BTreeMap::<_, Vec<_>>::new();
    for (loan, origin) in solver.candidates_at(point) {
        origins.entry(origin).or_default().push(loan);
    }
    origins
}

/// Build a monotone summary fixed point using just the observed local origin
/// graph and the actual direct monomorphic targets. Every unknown target
/// or nonlocal caller context is explicit. An empty may-source result is
/// not evidence of non-nullness, release, or termination.
pub(super) fn summarize_direct(
    bodies: &BTreeMap<SemanticExecutionAddress, LocalOriginFacts>,
) -> BTreeMap<Output, BTreeSet<SummarySource>> {
    let mut size = 0;
    let mut base = BTreeMap::new();
    for (body, facts) in bodies {
        base.insert(body.clone(), size);
        size += facts.sites.len() + facts.incoming_loans.len() + facts.call_loans.len();
    }
    let mut state = SummaryWorklist::new(size);
    let mut outputs = BTreeMap::<Output, Vec<Port>>::new();
    let mut actual_arguments = BTreeMap::new();
    for (body, facts) in bodies {
        let start = base[body];
        for site in &facts.sites {
            state.add(start + site.loan.0, SummarySource::LocalBorrow(site.loan));
        }
        for port in &facts.incoming_loans {
            let source = match port.source {
                IncomingSource::Parameter { position, .. } => SummarySource::Formal(position),
                IncomingSource::Capture(_) | IncomingSource::Module { .. } =>
                    SummarySource::Context(port.loan),
            };
            state.add(start + port.loan.0, source);
        }
        let solver = Origins::new(&facts.graph);
        for &(position, point, origin) in &facts.checked_returns {
            let roots = at_point(&solver, point);
            let ports = roots.get(&origin).into_iter().flatten().map(|loan| start + loan.0).collect();
            outputs.insert((body.clone(), position), ports);
        }
        for (index, call) in facts.calls.iter().enumerate() {
            let roots = at_point(&solver, call.point);
            let arguments = call.arguments.iter().map(|(&position, origin)| {
                let ports = roots.get(origin).into_iter().flatten().map(|loan| start + loan.0).collect();
                (position, ports)
            }).collect::<BTreeMap<_, Vec<_>>>();
            actual_arguments.insert((body.clone(), index), arguments);
        }
    }
    for (body, facts) in bodies {
        let start = base[body];
        for loan in &facts.call_loans {
            let call = &facts.calls[loan.invocation];
            let destination = start + loan.loan.0;
            let target = match &call.invocation.call.target {
                SemanticInvocationTarget::Instance(instance) if instance.template.generic_arity == 0 =>
                    Some(SemanticExecutionAddress::Callable(instance.template.clone())),
                _ => None,
            };
            let Some(root) = target.and_then(|target| outputs.get(&(target, loan.output))) else {
                state.add(destination, SummarySource::PendingInvocation(loan.loan));
                continue;
            };
            let index = state.rules.len();
            state.rules.push(CallRule {
                destination, label: loan.loan, arguments: actual_arguments[&(body.clone(), loan.invocation)].clone(),
            });
            for &port in root {
                state.calls[port].push(index);
            }
        }
    }
    let relation = state.finish();
    outputs.into_iter().map(|(output, ports)| {
        let sources = ports.into_iter().flat_map(|port| relation[port].iter().copied()).collect();
        (output, sources)
    }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::{
        derive_scalar_declarations_from_cst, ownership_flow::lower_local_origins, prepare_scalar_project,
        ScalarPreparationInputs, ScalarTargetLayout, SemanticBodyId, SemanticLookup,
    };
    use wosy_syntax::SourceIdentity;

    #[test]
    fn recursive_return_and_direct_caller_preserve_the_actual_parameter_port() {
        let source = SourceIdentity::new("project".into(), "pkg".into(), "main.w".into(), "r1".into());
        let parsed = crate::parse_source(source.clone(), r#"%%start
*u8(*u8, bool) bounce = fn(value, stop) {
    if (stop) { value } else { bounce(value, true) }
};
*u8(*u8) inspect = fn(other) { bounce(other, false) };
%%end"#.to_owned(), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let prepared = prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 },
        ).unwrap_or_else(|error| panic!("{:?}", error.diagnostics));
        let mut query = prepared.semantic_queries();
        let mut bodies = BTreeMap::new();
        for name in ["bounce", "inspect"] {
            let id = SemanticBodyId { module: (&source).into(), name: name.into() };
            let SemanticLookup::Found(templates) = prepared.semantic_templates(&id).result else {
                panic!("missing template for {name}");
            };
            let [template] = templates.as_slice() else { panic!("expected one template"); };
            let root = SemanticExecutionAddress::Callable(template.id.clone());
            bodies.insert(root.clone(), lower_local_origins(&mut query, &root).expect("prepared view"));
        }
        let result = summarize_direct(&bodies);
        assert_eq!(result.len(), 2);
        for sources in result.values() {
            assert_eq!(sources, &BTreeSet::from([SummarySource::Formal(0)]));
        }
    }
}
