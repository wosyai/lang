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
    Input { caller: Context, index: usize, position: usize },
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) enum Provider {
    Declaration(Context),
    Lexical { body: Context, construction: usize },
    Formal { body: Context, position: usize },
}

impl Provider {
    pub(super) fn selected_body(&self, bodies: &Bodies<'_>) -> Option<Context> {
        match self {
            Self::Declaration(body) => Some(body.clone()),
            Self::Formal { .. } => None,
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
    bindings: BTreeMap<DescriptorPort, BTreeSet<ReturnBinding>>,
    work: VecDeque<(DescriptorPort, Provider)>,
}

/// Substitute at the actual call that produced the callable value.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct ReturnBinding {
    caller: Context,
    invocation: usize,
    destination: DescriptorPort,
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

    fn bind_output(&mut self, output: DescriptorPort, bound: ReturnBinding) {
        if self.bindings.entry(output.clone()).or_default().insert(bound.clone()) {
            for provider in self.facts.get(&output).cloned().unwrap_or_default() {
                self.substitute(&output, provider, &bound);
            }
        }
    }

    fn substitute(&mut self, source: &DescriptorPort, provider: Provider, bound: &ReturnBinding) {
        if let Provider::Formal { ref body, position } = provider {
            if matches!(source, DescriptorPort::Publication { callee, .. } if callee == body) {
                self.copy(DescriptorPort::Input { caller: bound.caller.clone(),
                    index: bound.invocation, position }, bound.destination.clone());
            }
            // A formal belonging to a different environment is not a
            // callable with the current invocation's formal slot.
            return;
        }
        self.record(bound.destination.clone(), provider);
    }

}

pub(super) fn reached_providers(bodies: &Bodies<'_>) -> BTreeMap<DescriptorPort, BTreeSet<Provider>> {
    let mut graph = ProviderGraph::default();
    for (body, (facts, observed)) in bodies {
        let invoke_at = facts.calls.iter().enumerate().map(|(index, call)| (call.point, index))
            .collect::<BTreeMap<_, _>>();
        for observation in &observed.descriptors {
            let destination = match observation.demand {
                DescriptorDemand::Invocation { index } => DescriptorPort::Invocation { caller: body.clone(), index },
                DescriptorDemand::Publication { transport } => {
                    let TransferTarget::Published { output, .. } = &facts.transfers[transport].target else { continue; };
                    DescriptorPort::Publication { callee: body.clone(), position: *output }
                }
                DescriptorDemand::Pass { transport } => {
                    let passed = &facts.transfers[transport];
                    let TransferTarget::Argument { position, .. } = &passed.target else { continue; };
                    let Some(&index) = invoke_at.get(&passed.commit) else { continue; };
                    DescriptorPort::Input { caller: body.clone(), index, position: *position }
                }
                _ => continue,
            };
            for &construction in &observation.constructions {
                graph.record(destination.clone(), Provider::Lexical { body: body.clone(), construction });
            }
            for &position in &observation.formal_providers {
                graph.record(destination.clone(), Provider::Formal { body: body.clone(), position });
            }
            for produced_at in &observation.invocation_outputs {
                let key = DescriptorPort::Invocation { caller: body.clone(), index: produced_at.invocation };
                graph.listeners.entry(key).or_default().insert((destination.clone(), produced_at.output));
            }
        }
    }
    // Direct callees are already present in Prepare. Add only those
    // whose outputs actually participate in a callable demand instead
    // of cloning a second table of every direct call.
    let waiting = graph.listeners.keys().cloned().collect::<Vec<_>>();
    for port in waiting {
        let DescriptorPort::Invocation { caller, index } = &port else { continue; };
        let Some((facts, _)) = bodies.get(caller) else { continue; };
        let SemanticInvocationTarget::Instance(id) = &facts.calls[*index].invocation.call.target else { continue; };
        let scope = SemanticExecutionAddress::Callable(id.template.clone());
        if let Ok(context) = Context::validated(&scope, (id.template.generic_arity != 0).then_some(id)) {
            graph.record(port, Provider::Declaration(context));
        }
    }
    // Each typed provider/port pair advances once. Recursive descriptor
    // factories with no concrete source do not manufacture a provider.
    while let Some((port, provider)) = graph.work.pop_front() {
        for target in graph.copies.get(&port).cloned().unwrap_or_default() {
            graph.record(target, provider.clone());
        }
        for bound in graph.bindings.get(&port).cloned().unwrap_or_default() {
            graph.substitute(&port, provider.clone(), &bound);
        }
        let DescriptorPort::Invocation { caller, index } = &port else { continue; };
        if let Some(callee) = provider.selected_body(bodies) {
            for (target, position) in graph.listeners.get(&port).cloned().unwrap_or_default() {
                graph.bind_output(DescriptorPort::Publication { callee: callee.clone(), position },
                    ReturnBinding { caller: caller.clone(), invocation: *index, destination: target });
            }
        }
    }
    graph.facts
}
