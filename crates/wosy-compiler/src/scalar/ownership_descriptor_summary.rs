//! Actual provider contexts for returned/selected callable descriptors.
//! A candidate here names executable code, not the allocation or lifetime
//! of the environment carried by one runtime instance of that descriptor.

use super::ownership_closures::DescriptorDemand;
use super::ownership_flow::{BodyObservations, LocalOriginFacts, TransferTarget};
use super::ownership_specialization::Context;
use super::{SemanticExecutionAddress, SemanticInvocationTarget};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum DescriptorPort {
    Invocation { caller: Context, index: usize },
    Publication { callee: Context, position: usize },
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Provider {
    Declaration(Context),
    Lexical { body: Context, construction: usize },
}

impl Provider {
    fn selected_body(&self, bodies: &Bodies<'_>) -> Option<Context> {
        match self {
            Self::Declaration(body) => Some(body.clone()),
            Self::Lexical { body, construction } => {
                let scope = &bodies.get(body)?.0.closures.get(*construction)?.construction.invocation_root;
                Context::validated(scope, body.instance.as_ref()).ok()
            }
        }
    }
}

type Bodies<'a> = BTreeMap<Context, (&'a LocalOriginFacts, &'a BodyObservations)>;

#[derive(Default)]
struct ProviderGraph {
    facts: BTreeMap<DescriptorPort, BTreeSet<Provider>>,
    listeners: BTreeMap<DescriptorPort, BTreeSet<(DescriptorPort, usize)>>,
    copies: BTreeMap<DescriptorPort, BTreeSet<DescriptorPort>>,
    work: VecDeque<(DescriptorPort, Provider)>,
}

impl ProviderGraph {
    fn record(&mut self, port: DescriptorPort, provider: Provider) {
        if self.facts.entry(port.clone()).or_default().insert(provider.clone()) {
            self.work.push_back((port, provider));
        }
    }

    fn copy(&mut self, origin: DescriptorPort, target: DescriptorPort) {
        if self.copies.entry(origin.clone()).or_default().insert(target.clone()) {
            let reached = self.facts.get(&origin).cloned().unwrap_or_default();
            for provider in reached { self.record(target.clone(), provider); }
        }
    }
}

pub(super) fn reached_providers(bodies: &Bodies<'_>) -> BTreeMap<DescriptorPort, BTreeSet<Provider>> {
    let mut graph = ProviderGraph::default();
    for (body, (facts, observed)) in bodies {
        for (index, call) in facts.calls.iter().enumerate() {
            let SemanticInvocationTarget::Instance(id) = &call.invocation.call.target else { continue; };
            let scope = SemanticExecutionAddress::Callable(id.template.clone());
            if let Ok(context) = Context::validated(&scope, (id.template.generic_arity != 0).then_some(id)) {
                let port = DescriptorPort::Invocation { caller: body.clone(), index };
                graph.record(port, Provider::Declaration(context));
            }
        }
        for observation in &observed.descriptors {
            let destination = match observation.demand {
                DescriptorDemand::Invocation { index } => DescriptorPort::Invocation { caller: body.clone(), index },
                DescriptorDemand::Publication { transport } => {
                    let TransferTarget::Published { output, .. } = &facts.transfers[transport].target else { continue; };
                    DescriptorPort::Publication { callee: body.clone(), position: *output }
                }
                _ => continue,
            };
            for &construction in &observation.constructions {
                graph.record(destination.clone(), Provider::Lexical { body: body.clone(), construction });
            }
            for produced_at in &observation.invocation_outputs {
                let key = DescriptorPort::Invocation { caller: body.clone(), index: produced_at.invocation };
                graph.listeners.entry(key).or_default().insert((destination.clone(), produced_at.output));
            }
        }
    }
    // Each typed provider/port pair advances once. Recursive descriptor
    // factories with no concrete source do not manufacture a provider.
    while let Some((port, provider)) = graph.work.pop_front() {
        for target in graph.copies.get(&port).cloned().unwrap_or_default() {
            graph.record(target, provider.clone());
        }
        if let Some(callee) = provider.selected_body(bodies) {
            for (target, position) in graph.listeners.get(&port).cloned().unwrap_or_default() {
                graph.copy(DescriptorPort::Publication { callee: callee.clone(), position }, target);
            }
        }
    }
    graph.facts
}
