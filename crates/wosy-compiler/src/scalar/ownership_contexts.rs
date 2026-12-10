//! Structural closure of exact callable contexts from Prepare. A
//! context may only be expanded after proving that recursive substitutions
//! cannot construct an unbounded succession of concrete type arguments.

use super::ownership_prepare::{self, MissingPlaceFact};
use super::ownership_specialization::Context;
use super::{PreparedScalarProject, SemanticExecutionAddress as Scope, SemanticFact, SemanticFlowPoint,
    SemanticInvocationTarget as Call, SemanticLexicalRoot, SemanticNode, SemanticOperation,
    SemanticQuery, SemanticReads, SemanticTemplateId, SemanticType};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SelectionError {
    MissingPrepare(MissingPlaceFact),
    InvalidReceipt,
    ExpandingSpecializationCycle,
}

impl From<MissingPlaceFact> for SelectionError {
    fn from(value: MissingPlaceFact) -> Self { Self::MissingPrepare(value) }
}

pub(super) struct SelectedContexts {
    pub(super) selected: BTreeSet<Context>,
    pub(super) opaque_calls: BTreeMap<Scope, BTreeSet<usize>>,
    pub(super) reads: SemanticReads,
}

#[derive(Default)]
struct PreparedScope {
    calls: Vec<Call>,
    lexical: Vec<Scope>,
}

type Formal = (SemanticTemplateId, usize);

#[derive(Default)]
struct Dependencies {
    edges: BTreeMap<Formal, BTreeSet<Formal>>,
    wraps: BTreeSet<(Formal, Formal)>,
}

fn template(scope: &Scope) -> Option<&SemanticTemplateId> {
    match scope {
        Scope::Callable(id) | Scope::Closure { root: SemanticLexicalRoot::Callable(id), .. } => Some(id),
        _ => None,
    }
}

impl Dependencies {
    fn record(
        &mut self,
        source: &SemanticTemplateId,
        target: &SemanticTemplateId,
        arguments: &[SemanticType],
    ) -> Result<(), SelectionError> {
        if arguments.len() != target.generic_arity {
            return Err(SelectionError::InvalidReceipt);
        }
        for (slot, arg) in arguments.iter().enumerate() {
            let to = (target.clone(), slot);
            let mut work = vec![(arg, false)];
            while let Some((ty, wrapped)) = work.pop() {
                match ty {
                    SemanticType::TypeParameter(index) => {
                        if *index >= source.generic_arity {
                            return Err(SelectionError::InvalidReceipt);
                        }
                        let from = (source.clone(), *index);
                        self.edges.entry(from.clone()).or_default().insert(to.clone());
                        if wrapped { self.wraps.insert((from, to.clone())); }
                    }
                    SemanticType::RawPointer(inner) | SemanticType::CheckedReference { inner, .. }
                    | SemanticType::Array { element: inner, .. } | SemanticType::RuntimeArray { element: inner } =>
                        work.push((inner, true)),
                    SemanticType::Callable { outputs, parameters } =>
                        work.extend(outputs.iter().chain(parameters).map(|part| (part, true))),
                    _ => (),
                }
            }
        }
        Ok(())
    }

    fn finite(&self) -> bool {
        self.wraps.iter().all(|(origin, destination)| {
            let mut seen = BTreeSet::new();
            let mut work = vec![destination];
            while let Some(current) = work.pop() {
                if current == origin { return false; }
                if seen.insert(current) {
                    work.extend(self.edges.get(current).into_iter().flatten());
                }
            }
            true
        })
    }
}

pub(super) fn selected_contexts(
    prepared: &PreparedScalarProject,
    roots: impl IntoIterator<Item = Context>,
) -> Result<SelectedContexts, SelectionError> {
    let roots = roots.into_iter().collect::<BTreeSet<_>>();
    let mut session = prepared.semantic_queries();
    let mut patterns = BTreeMap::<Scope, PreparedScope>::new();
    let mut opaque_calls = BTreeMap::<Scope, BTreeSet<usize>>::new();
    let mut scan = roots.iter().map(|root| root.scope.clone()).collect::<BTreeSet<_>>();
    let mut dependencies = Dependencies::default();
    while let Some(scope) = scan.pop_first() {
        if patterns.contains_key(&scope) { continue; }
        let SemanticFact::Flow(flow) = ownership_prepare::read(&mut session, SemanticQuery::Flow(scope.clone()))?
            else { return Err(SelectionError::InvalidReceipt); };
        let points = flow.edges.iter().flat_map(|edge| [edge.from, edge.to]).filter_map(|point| match point {
            SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal)) => Some(ordinal),
            _ => None,
        }).collect::<BTreeSet<_>>();
        let lexical = ownership_prepare::closure_constructions(&mut session, &scope)?.into_iter()
            .map(|row| row.invocation_root).collect::<Vec<_>>();
        scan.extend(lexical.iter().cloned());
        let mut calls = Vec::new();
        for ordinal in points {
            let (operation, _, _) = ownership_prepare::operation(&mut session, &scope, ordinal)?;
            if !matches!(operation, SemanticOperation::InvokeName | SemanticOperation::InvokePlace) { continue; }
            let SemanticFact::Invocation(call) = ownership_prepare::read(&mut session,
                SemanticQuery::Invocation { root: scope.clone(), ordinal })?
                else { return Err(SelectionError::InvalidReceipt); };
            match &call.target {
                Call::Instance(id) => { scan.insert(Scope::Callable(id.template.clone())); }
                Call::Template { target, arguments } => {
                    if let Some(source) = template(&scope) {
                        dependencies.record(source, target, arguments)?;
                    } else if target.instance(arguments.clone()).is_none() {
                        return Err(SelectionError::InvalidReceipt);
                    }
                    scan.insert(Scope::Callable(target.clone()));
                }
                Call::Core(_) | Call::External { .. } => (),
                _ => { opaque_calls.entry(scope.clone()).or_default().insert(ordinal); }
            }
            calls.push(call.target);
        }
        patterns.insert(scope, PreparedScope { calls, lexical });
    }
    if !dependencies.finite() { return Err(SelectionError::ExpandingSpecializationCycle); }
    let mut pending = roots;
    let mut selected = BTreeSet::new();
    while let Some(body) = pending.pop_first() {
        if !selected.insert(body.clone()) { continue; }
        let pattern = patterns.get(&body.scope).ok_or(SelectionError::InvalidReceipt)?;
        for lexical in &pattern.lexical {
            pending.insert(Context::validated(lexical, body.instance.as_ref())
                .map_err(|_| SelectionError::InvalidReceipt)?);
        }
        for call in &pattern.calls {
            let id = match call {
                Call::Instance(id) => id.clone(),
                Call::Template { target, arguments } => {
                    let mut args = arguments.clone();
                    for ty in &mut args {
                        body.instantiate(ty).map_err(|_| SelectionError::InvalidReceipt)?;
                    }
                    target.instance(args).ok_or(SelectionError::InvalidReceipt)?
                }
                _ => continue,
            };
            pending.insert(Context::validated(&Scope::Callable(id.template.clone()),
                (id.template.generic_arity != 0).then_some(&id))
                .map_err(|_| SelectionError::InvalidReceipt)?);
        }
    }
    Ok(SelectedContexts { selected, opaque_calls, reads: session.finish() })
}
