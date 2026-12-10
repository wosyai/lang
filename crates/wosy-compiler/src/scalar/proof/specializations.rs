//! Canonical ordinary call selections induce proof instances. The graph is
//! positional, including independent overload arm binders, and never confers
//! proof reachability. The symbolic checker still owns actual activations.
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::Arc;
use super::super::{
    ConcreteCallSelection, ResolvedCallTarget, ScalarFunction, ScalarItem, ScalarProject, ScalarType,
    SemanticBodyId, SemanticInstanceId, SemanticTemplateId, SemanticType, substitute_type,
    reference::ProjectCallSiteResults, semantic::SemanticModuleIndex,
};
use wosy_syntax::{ByteSpan, SourceIdentity};

type Position = (usize, usize, Option<usize>);
type Origin = (SourceIdentity, ByteSpan);
type Slot = (Position, usize);

struct Edge {
    target: Position,
    arguments: Vec<ScalarType>,
    expanding: bool,
}
pub(super) type ProofTypeArguments = Arc<BTreeMap<String, ScalarType>>;
#[derive(Clone)]
pub(super) struct PreparedSignature {
    pub(super) signature: Arc<ScalarType>,
    pub(super) arguments: Option<ProofTypeArguments>,
}
pub(super) struct Catalog {
    by_origin: HashMap<Origin, BTreeMap<SemanticInstanceId, PreparedSignature>>,
}
impl Catalog {
    pub(super) fn family(
        &self, project: &ScalarProject, symbols: &SemanticModuleIndex, id: &SemanticBodyId,
        module: &SourceIdentity, family: &ScalarFunction,
    ) -> BTreeMap<SemanticInstanceId, PreparedSignature> {
        let mut plans = self.by_origin.get(&(module.clone(), family.name_span)).cloned().unwrap_or_default();
        for arm in &family.overload_arms {
            if arm.generic_parameters.is_empty() {
                if let Some(instance) = symbols.template_id(project, id, arm).and_then(|id| id.instance(vec![])) {
                    plans.entry(instance).or_insert_with(|| PreparedSignature {
                        signature: Arc::new(arm.signature.clone()), arguments: None,
                    });
                }
            }
        }
        plans
    }
}

fn function(project: &ScalarProject, (module, item, arm): Position) -> Option<&ScalarFunction> {
    let ScalarItem::Function(function) = project.modules.get(module)?.items.get(item)? else { return None; };
    match arm { Some(arm) => function.overload_arms.get(arm), None => Some(function) }
}

fn variables(term: &SemanticType, nested: bool, emit: &mut impl FnMut(usize, bool)) {
    match term {
        SemanticType::TypeParameter(slot) => emit(*slot, nested),
        SemanticType::RawPointer(term) | SemanticType::CheckedReference { inner: term, .. }
            | SemanticType::Array { element: term, .. } | SemanticType::RuntimeArray { element: term } =>
            variables(term, true, emit),
        SemanticType::Callable { outputs, parameters } => {
            for term in outputs.iter().chain(parameters) { variables(term, true, emit); }
        }
        _ => {}
    }
}

fn reaches(graph: &BTreeMap<Slot, BTreeSet<Slot>>, from: Slot, to: Slot) -> bool {
    let mut pending = vec![from];
    let mut visited = BTreeSet::new();
    while let Some(slot) = pending.pop() {
        if slot == to { return true; }
        if visited.insert(slot) {
            pending.extend(graph.get(&slot).into_iter().flatten().copied());
        }
    }
    false
}

pub(super) fn collect(
    project: &ScalarProject, calls: &ProjectCallSiteResults, symbols: &SemanticModuleIndex,
) -> Catalog {
    let functions: HashMap<_, _> = project.modules.iter().enumerate().flat_map(|(module, owner)| {
        owner.items.iter().enumerate().filter_map(move |(item, declaration)| match declaration {
            ScalarItem::Function(function) => Some(((owner.source.clone(), function.name_span), (module, item))),
            _ => None,
        })
    }).collect();
    let mut queue = VecDeque::new();
    let mut edges: BTreeMap<Position, Vec<Edge>> = BTreeMap::new();
    let mut dependencies: BTreeMap<Slot, BTreeSet<Slot>> = BTreeMap::new();
    let mut growth = Vec::new();
    calls.visit_proof_call_selections(|owner, target, explicit| {
        let ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete } = target else { return; };
        let Some(&(module, item)) = functions.get(&(source.clone(), *declaration_span)) else { return; };
        let position = (module, item, match concrete {
            ConcreteCallSelection::Overload(selection) => Some(selection.arm_index),
            ConcreteCallSelection::Declaration => None,
        });
        let Some(target) = function(project, position) else { return; };
        if target.generic_parameters.is_empty() { return; }
        let arguments = match concrete {
            ConcreteCallSelection::Declaration => explicit.to_vec(),
            ConcreteCallSelection::Overload(selection) => {
                let Some(args) = target.generic_parameters.iter().map(|binder|
                    selection.substitutions.get(&binder.name).cloned()
                ).collect::<Option<Vec<_>>>() else { return; };
                args
            }
        };
        if arguments.len() != target.generic_parameters.len() { return; }
        let parameters = owner.and_then(|owner| function(project, owner))
            .map_or(&[][..], |function| &function.generic_parameters[..]);
        let Some(normalized) = arguments.iter().map(|arg| symbols.resolve_bound_type(project, arg, parameters))
            .collect::<Option<Vec<_>>>() else { return; };
        let mut bindings = Vec::new();
        for (destination, argument) in normalized.iter().enumerate() {
            variables(argument, false, &mut |source, nested| bindings.push((source, destination, nested)));
        }
        if bindings.is_empty() {
            queue.push_back((position, arguments));
            return;
        }
        let Some(owner) = owner else { return; };
        let outgoing = edges.entry(owner).or_default();
        let edge = outgoing.len();
        for (source, destination, nested) in bindings {
            let from = (owner, source);
            let to = (position, destination);
            dependencies.entry(from).or_default().insert(to);
            if nested { growth.push((owner, edge, from, to)); }
        }
        outgoing.push(Edge { target: position, arguments, expanding: false });
    });
    // Type construction can expand without bound only when a constructor lies
    // on a binder dependency cycle. Suppress that eager edge, never a fixed
    // recursion depth. The absent plan stays unresolved in Check.
    for (owner, edge, from, to) in growth {
        if reaches(&dependencies, to, from) {
            edges.get_mut(&owner).expect("collected owner")[edge].expanding = true;
        }
    }

    let mut templates: BTreeMap<Position, SemanticTemplateId> = BTreeMap::new();
    let mut visited = BTreeSet::new();
    let mut by_origin: HashMap<_, BTreeMap<_, _>> = HashMap::new();
    while let Some((position @ (module, item, _), arguments)) = queue.pop_front() {
        let Some(arm) = function(project, position) else { continue; };
        let source = &project.modules[module].source;
        let Some(header) = function(project, (module, item, None)) else { continue; };
        let template = if let Some(template) = templates.get(&position) { template } else {
            let id = SemanticBodyId { module: source.into(), name: header.name.clone() };
            let Some(template) = symbols.template_id(project, &id, arm) else { continue; };
            templates.entry(position).or_insert(template)
        };
        let Some(arguments_identity) = arguments.iter().map(|arg| symbols.resolve_bound_type(project, arg, &[]))
            .collect::<Option<Vec<_>>>() else { continue; };
        let Some(instance) = template.instance(arguments_identity) else { continue; };
        if !visited.insert(instance.clone()) { continue; }
        let substitution = arm.generic_parameters.iter().zip(arguments)
            .map(|(parameter, arg)| (parameter.name.clone(), arg)).collect();
        let signature = substitute_type(&arm.signature, &substitution);
        for edge in edges.get(&position).into_iter().flatten().filter(|edge| !edge.expanding) {
            queue.push_back((edge.target, edge.arguments.iter().map(|arg| substitute_type(arg, &substitution)).collect()));
        }
        let arguments = (!substitution.is_empty()).then(|| Arc::new(substitution));
        by_origin.entry((source.clone(), header.name_span)).or_default().insert(instance, PreparedSignature {
            signature: Arc::new(signature), arguments,
        });
    }
    Catalog { by_origin }
}
