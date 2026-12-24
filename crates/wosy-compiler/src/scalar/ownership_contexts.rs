//! Structural closure of exact callable contexts from Prepare. A
//! context may only be expanded after proving that recursive substitutions
//! cannot construct an unbounded succession of concrete type arguments.

use super::ownership_prepare::{self, MissingPlaceFact};
use super::ownership_specialization::Context;
use super::{PreparedScalarProject, SemanticExecutionAddress as Scope, SemanticFact, SemanticFlowPoint,
    SemanticInitializationStep, SemanticInstanceId, SemanticInvocationTarget as Call, SemanticLexicalRoot, SemanticNode, SemanticOperation,
    SemanticQuery, SemanticReads, SemanticTemplateId, SemanticType};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum SelectionError {
    MissingPrepare(MissingPlaceFact),
    InvalidReceipt,
    ExpandingSpecializationCycle,
    UnresolvedStartupTarget { module: super::SemanticModuleId, item: usize, binding: String },
}

impl From<MissingPlaceFact> for SelectionError {
    fn from(value: MissingPlaceFact) -> Self { Self::MissingPrepare(value) }
}

impl std::fmt::Display for SelectionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnresolvedStartupTarget { module, item, binding } => write!(f,
                "unresolved namespace {binding:?} in project {:?}, package {:?}, file {:?} at item {item}",
                module.project, module.package, module.path),
            other => write!(f, "{other:?}"),
        }
    }
}

pub(super) struct SelectedContexts {
    pub(super) selected: BTreeSet<Context>,
    pub(super) opaque_calls: BTreeMap<Scope, BTreeSet<usize>>,
    pub(super) reads: SemanticReads,
    pub(super) startup: Vec<StartupDispatch>,
}

/// Body inventory selected by ordinary Build emission, not a Check
/// default that manufactures symbolic roots for generic declarations.
/// Explicitly selected concrete exports are supplied by the emitter.
pub(super) struct BuildRoots {
    pub(super) contexts: BTreeSet<Context>,
    pub(super) inventory: SemanticReads,
}

pub(super) fn build_roots(
    prepared: &PreparedScalarProject,
    exports: impl IntoIterator<Item = Context>,
) -> Result<BuildRoots, SelectionError> {
    let mut contexts = exports.into_iter().collect::<BTreeSet<_>>();
    let mut session = prepared.semantic_queries();
    let SemanticFact::BuildInventory(build) = ownership_prepare::read(&mut session, SemanticQuery::BuildInventory)?
    else { return Err(SelectionError::InvalidReceipt); };
    for id in build.initialization_order {
        let root = Scope::ModuleInitialization(id.clone());
        let SemanticFact::InitializationSteps(_) =
            ownership_prepare::read(&mut session, SemanticQuery::InitializationSteps(id))?
        else {
            return Err(SelectionError::InvalidReceipt);
        };
        contexts.insert(Context::validated(&root, None).map_err(|_| SelectionError::InvalidReceipt)?);
    }
    for id in build.callables {
        let SemanticFact::CallableTemplates(templates) =
            ownership_prepare::read(&mut session, SemanticQuery::CallableTemplates(id))?
        else {
            return Err(SelectionError::InvalidReceipt);
        };
        for template in templates.into_iter().filter(|template| template.generic_arity == 0) {
            contexts.insert(Context::validated(&Scope::Callable(template), None)
                .map_err(|_| SelectionError::InvalidReceipt)?);
        }
    }
    Ok(BuildRoots { contexts, inventory: session.finish() })
}

#[derive(Default)]
struct PreparedScope {
    // Only these calls expand to another body. All invocation reads, including
    // core and opaque calls, are retained independently in the query session.
    calls: Vec<PreparedCallee>,
    lexical: Vec<Scope>,
    // Dispatch rows are owned once, in the same order as the Prepare steps.
    startup: std::ops::Range<usize>,
}

enum PreparedCallee {
    Instance(SemanticInstanceId),
    Template { target: SemanticTemplateId, arguments: Vec<SemanticType> },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct StartupDispatch {
    pub(super) caller: Scope,
    pub(super) point: SemanticFlowPoint,
    pub(super) callee: Scope,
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
        !super::specialization_graph::has_expanding_cycle(&self.edges, &self.wraps)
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
    let mut startup = Vec::new();
    while let Some(scope) = scan.pop_first() {
        if patterns.contains_key(&scope) { continue; }
        let SemanticFact::Flow(flow) = ownership_prepare::read(&mut session, SemanticQuery::Flow(scope.clone()))?
            else { return Err(SelectionError::InvalidReceipt); };
        let first_dispatch = startup.len();
        if let Scope::ModuleInitialization(module) = &scope {
            let SemanticFact::InitializationSteps(steps) = ownership_prepare::read(&mut session,
                SemanticQuery::InitializationSteps(module.clone()))?
                else { return Err(SelectionError::InvalidReceipt); };
            for row in steps {
                let SemanticInitializationStep::Dispatch { item, target, binding } = row else { continue; };
                let point = SemanticFlowPoint::Dispatch { item };
                if !flow.edges.iter().any(|edge| edge.from == point || edge.to == point) {
                    return Err(SelectionError::InvalidReceipt);
                }
                let target = target.ok_or_else(|| SelectionError::UnresolvedStartupTarget {
                    module: module.clone(), item, binding,
                })?;
                let callee = Scope::ModuleInitialization(target);
                scan.insert(callee.clone());
                startup.push(StartupDispatch { caller: scope.clone(), point, callee });
            }
        }
        let dispatch = first_dispatch..startup.len();
        // A detached compile-time recipe may share this body's ordinals.
        // It does not instantiate runtime callees, including its closures.
        // This is the same structural reachability used by the body pass,
        // before any symbolic guard is allowed to rule out an alternative.
        let (_, runtime) = ownership_prepare::restrict_to_runtime_entry(flow);
        let points = runtime.iter().filter_map(|point| match point {
            SemanticFlowPoint::Execute(SemanticNode::Expression(ordinal)) => Some(*ordinal),
            _ => None,
        }).collect::<BTreeSet<_>>();
        let lexical = ownership_prepare::closure_constructions_where(&mut session, &scope,
            |point| runtime.contains(&point))?.into_iter().map(|row| row.invocation_root).collect::<Vec<_>>();
        scan.extend(lexical.iter().cloned());
        let mut calls = Vec::new();
        for ordinal in points {
            let (operation, _, _) = ownership_prepare::operation(&mut session, &scope, ordinal)?;
            if !matches!(operation, SemanticOperation::InvokeName | SemanticOperation::InvokePlace) { continue; }
            let SemanticFact::Invocation(call) = ownership_prepare::read(&mut session,
                SemanticQuery::Invocation { root: scope.clone(), ordinal })?
                else { return Err(SelectionError::InvalidReceipt); };
            match call.target {
                Call::Instance(id) => {
                    scan.insert(Scope::Callable(id.template.clone()));
                    calls.push(PreparedCallee::Instance(id));
                }
                Call::Template { target, arguments } => {
                    if let Some(source) = template(&scope) {
                        dependencies.record(source, &target, &arguments)?;
                    } else if target.instance(arguments.clone()).is_none() {
                        return Err(SelectionError::InvalidReceipt);
                    }
                    scan.insert(Scope::Callable(target.clone()));
                    calls.push(PreparedCallee::Template { target, arguments });
                }
                Call::Core(_) | Call::External { .. } => (),
                _ => { opaque_calls.entry(scope.clone()).or_default().insert(ordinal); }
            }
        }
        patterns.insert(scope, PreparedScope { calls, lexical, startup: dispatch });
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
        for dispatch in &startup[pattern.startup.clone()] {
            pending.insert(Context::validated(&dispatch.callee, None)
                .map_err(|_| SelectionError::InvalidReceipt)?);
        }
        for call in &pattern.calls {
            let specialized;
            let id = match call {
                PreparedCallee::Instance(id) => id,
                PreparedCallee::Template { target, arguments } => {
                    let mut args = arguments.clone();
                    for ty in &mut args {
                        body.instantiate(ty).map_err(|_| SelectionError::InvalidReceipt)?;
                    }
                    specialized = target.instance(args).ok_or(SelectionError::InvalidReceipt)?;
                    &specialized
                }
            };
            pending.insert(Context::validated(&Scope::Callable(id.template.clone()),
                (id.template.generic_arity != 0).then_some(id))
                .map_err(|_| SelectionError::InvalidReceipt)?);
        }
    }
    Ok(SelectedContexts { selected, opaque_calls, reads: session.finish(), startup })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scalar::{derive_scalar_declarations_from_cst, prepare_scalar_project, ScalarItem,
        ScalarNamespaceBinding, ScalarPreparationInputs, ScalarSourceDeclarations, ScalarTargetLayout};
    use wosy_syntax::SourceIdentity;

    fn source(package: &str) -> SourceIdentity {
        SourceIdentity::new("project".into(), package.into(), "main.w".into(), "r1".into())
    }

    fn declarations(from: &SourceIdentity, text: &str) -> ScalarSourceDeclarations {
        let parsed = crate::parse_source(from.clone(), format!("%%start\n{text}\n%%end"), &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        derive_scalar_declarations_from_cst(parsed.result.canonical_cst())
    }

    fn edge(item: &ScalarItem, name: &str, target: &SourceIdentity) -> ScalarNamespaceBinding {
        let ScalarItem::Namespace(ns) = item else { panic!("expected namespace"); };
        ScalarNamespaceBinding { binding: name.into(), target: target.clone(), span: ns.span }
    }

    fn shared_namespace_project(layout: ScalarTargetLayout)
        -> (PreparedScalarProject, [SourceIdentity; 3]) {
        let root = source("root");
        let mid = source("mid");
        let leaf = source("leaf");
        let a = declarations(&root, r#"m = namespace mid "main.w"; u8 x = 1; l = namespace leaf "main.w";"#);
        let b = declarations(&mid, r#"l = namespace leaf "main.w";"#);
        let c = declarations(&leaf, "u8 y = 2;");
        let a_edges = vec![edge(&a.items[0], "m", &mid), edge(&a.items[2], "l", &leaf)];
        let b_edges = vec![edge(&b.items[0], "l", &leaf)];
        let project = prepare_scalar_project(vec![(a, a_edges), (b, b_edges), (c, vec![])],
            vec![leaf.clone(), mid.clone(), root.clone()],
            ScalarPreparationInputs { target_layout: layout })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        (project, [root, mid, leaf])
    }

    #[test]
    fn startup_selection_preserves_each_authored_dispatch_to_a_shared_module() {
        let (project, [root, mid, leaf]) = shared_namespace_project(ScalarTargetLayout::NATIVE64);
        let initializer = |id: &SourceIdentity| Scope::ModuleInitialization(id.into());
        let root = initializer(&root);
        let mid = initializer(&mid);
        let leaf = initializer(&leaf);
        let selected = selected_contexts(&project, [Context::validated(&root, None).unwrap()]).unwrap();
        let expected = [&root, &mid, &leaf].map(|scope| Context::validated(scope, None).unwrap());
        assert_eq!(selected.selected, expected.into_iter().collect());
        let calls = |caller: &Scope| selected.startup.iter().filter(|row| row.caller == *caller)
            .map(|row| (row.point, row.callee.clone())).collect::<Vec<_>>();
        assert_eq!(calls(&root), [(SemanticFlowPoint::Dispatch { item: 0 }, mid.clone()),
                                 (SemanticFlowPoint::Dispatch { item: 2 }, leaf.clone())]);
        assert_eq!(calls(&mid), [(SemanticFlowPoint::Dispatch { item: 0 }, leaf.clone())]);
        assert!(calls(&leaf).is_empty());
    }

    #[test]
    fn ordinary_build_keeps_the_three_namespace_inputs_on_native_and_wasi() {
        use crate::scalar::{PreparedOwnerBuild, SemanticModuleId};
        for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let (project, sources) = shared_namespace_project(layout);
            let build = PreparedOwnerBuild::derive(&project)
                .unwrap_or_else(|failure| panic!("{layout:?}: {failure:?}"));
            let observed = build.ownership_read_sets().flat_map(|reads| reads.reads())
                .filter_map(|(key, _)| match key {
                    SemanticQuery::InitializationSteps(module) => Some(module.clone()),
                    _ => None,
                }).collect::<BTreeSet<_>>();
            assert_eq!(observed, sources.iter().map(SemanticModuleId::from).collect(), "{layout:?}");
            let (_, _, producers) = build.inputs().expect("the admitted plan can be read by the emitter");
            assert!(producers.is_empty(), "ordinary scalar initializers have no result backing");
        }
    }

    #[test]
    fn unresolved_startup_names_the_module_containing_the_unbound_item() {
        let root = source("root");
        let mid = source("mid");
        let a = declarations(&root, r#"m = namespace mid "main.w";"#);
        let b = declarations(&mid, r#"l = namespace leaf "main.w";"#);
        let a_edges = vec![edge(&a.items[0], "m", &mid)];
        let project = prepare_scalar_project(vec![(a, a_edges), (b, vec![])],
            vec![mid.clone(), root.clone()],
            ScalarPreparationInputs { target_layout: ScalarTargetLayout::NATIVE64 })
            .unwrap_or_else(|e| panic!("{:?}", e.diagnostics));
        let caller = Context::validated(&Scope::ModuleInitialization((&root).into()), None).unwrap();
        assert_eq!(selected_contexts(&project, [caller]).err(),
            Some(SelectionError::UnresolvedStartupTarget { module: (&mid).into(), item: 0, binding: "l".into() }));
        let error = super::super::ownership_emission::PreparedProjectedTransport::derive_for_validation(&project)
            .err().expect("the host must report the unresolved authored namespace");
        assert_eq!(error, r#"ownership selection: unresolved namespace "l" in project "project", package "mid", file "main.w" at item 0"#);
    }
}
