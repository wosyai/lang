use super::*;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticInvocationSignature {
    pub inputs: Vec<SemanticType>,
    pub outputs: Vec<SemanticType>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticInvocationTarget {
    Core(CoreOperationId),
    Symbol(SemanticSymbolId),
    Instance(SemanticInstanceId),
    /// Generic call made from a template. Its arguments may contain scoped
    /// type parameters; no concrete instance is claimed.
    Template { target: SemanticTemplateId, arguments: Vec<SemanticType> },
    Local(SemanticLocalSlot),
    Capture { slot: usize },
    /// The callable is loaded via an authored place or field. Its dynamic
    /// target is not a lexical binding known to Prepare.
    Indirect,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticInvocation {
    pub target: SemanticInvocationTarget,
    pub signature: SemanticInvocationSignature,
}

fn signature(
    index: &SemanticModuleIndex, project: &ScalarProject, row: &control::CheckedCallSignature,
    binders: &[ScalarGenericParameter],
) -> Option<SemanticInvocationSignature> {
    let normalize = |ty| index.resolve_bound_type(project, ty, binders);
    Some(SemanticInvocationSignature {
        inputs: row.parameters.iter().map(normalize).collect::<Option<_>>()?,
        outputs: row.outputs.outputs.iter().map(|out| normalize(&out.ty)).collect::<Option<_>>()?,
    })
}

fn selected(
    index: &SemanticModuleIndex, project: &ScalarProject, symbol: &SemanticSymbolId,
    selection: Option<&ConcreteCallSelection>, caller_parameters: &[ScalarGenericParameter],
    explicit_arguments: &[ScalarType],
) -> Option<SemanticInvocationTarget> {
    if symbol.kind != SemanticSymbolKind::Function {
        return Some(SemanticInvocationTarget::Symbol(symbol.clone()));
    }
    let id = SemanticBodyId { module: symbol.module.clone(), name: symbol.name.clone() };
    let root = index.indexed_function(project, &id)?;
    let declaration = match selection {
        Some(ConcreteCallSelection::Overload(arm)) => root.overload_arms.get(arm.arm_index)?,
        _ => root,
    };
    let template = index.template_id(project, &id, declaration)?;
    let mut arguments = Vec::new();
    if let Some(ConcreteCallSelection::Overload(arm)) = selection {
        for parameter in &declaration.generic_parameters {
            arguments.push(index.resolve_bound_type(project, arm.substitutions.get(&parameter.name)?, caller_parameters)?);
        }
    } else {
        for ty in explicit_arguments {
            arguments.push(index.resolve_bound_type(project, ty, caller_parameters)?);
        }
    }
    if arguments.len() != template.generic_arity {
        return None;
    }
    match template.instance(arguments.clone()) {
        Some(instance) => Some(SemanticInvocationTarget::Instance(instance)),
        None => Some(SemanticInvocationTarget::Template { target: template, arguments }),
    }
}

pub(super) fn callable(
    body: &reference::FunctionCallSites, index: &SemanticModuleIndex,
    project: &ScalarProject, ordinal: usize,
) -> SemanticLookup<SemanticInvocation> {
    let key = reference::OccurrenceOrdinal(ordinal);
    let (result, is_call) = describe_callable(body, index, project, key);
    match result {
        Some(row) => SemanticLookup::Found(row),
        None if is_call => SemanticLookup::Unavailable,
        None => SemanticLookup::Absent,
    }
}

fn describe_callable(
    body: &reference::FunctionCallSites, index: &SemanticModuleIndex,
    project: &ScalarProject, key: reference::OccurrenceOrdinal,
) -> (Option<SemanticInvocation>, bool) {
    let Some(row) = body.occurrences.get(key.0) else { return (None, false); };
    if !matches!(row.operation, SemanticOperation::InvokeName | SemanticOperation::InvokePlace) {
        return (None, false);
    }
    let binders = &body.boundary.generics;
    let read = || {
        let signature = signature(index, project, body.checked_call_signatures.get(&key)?, binders)?;
        let target = body.call_occurrences.binary_search_by_key(&key.0, |call| call.ordinal.0).ok()
            .map(|position| &body.sites[body.call_occurrences[position].site].target)
            .or_else(|| body.allocation_length_call_targets.get(&key));
        let target = match target {
            Some(ResolvedCallTarget::Core(core)) => SemanticInvocationTarget::Core(*core),
            Some(ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete }) => {
                let symbol = index.symbol(source, *declaration_span)?;
                let args = body.structure.call_type_arguments.get(&key).map_or(&[][..], Vec::as_slice);
                selected(index, project, symbol, Some(concrete), binders, args)?
            }
            Some(ResolvedCallTarget::ExternCallable { source, declaration_span }) =>
                SemanticInvocationTarget::Symbol(index.symbol(source, *declaration_span)?.clone()),
            Some(ResolvedCallTarget::LocalCallable(binding)) =>
                match storage::local_or_capture(body, binding, index)? {
                    SemanticStorage::Local(slot) => SemanticInvocationTarget::Local(slot),
                    SemanticStorage::Capture { slot } => SemanticInvocationTarget::Capture { slot },
                    SemanticStorage::Module(symbol) => SemanticInvocationTarget::Symbol(symbol.clone()),
                    SemanticStorage::Null => return None,
                },
            Some(ResolvedCallTarget::CallableField { .. }) => SemanticInvocationTarget::Indirect,
            None if row.operation == SemanticOperation::InvokePlace => SemanticInvocationTarget::Indirect,
            None => return None,
        };
        Some(SemanticInvocation { target, signature })
    };
    (read(), true)
}

pub(super) fn initialization(
    init: &SemanticInitialization<'_>, ordinal: usize,
) -> SemanticLookup<SemanticInvocation> {
    use control::ModuleInitializationCallTarget as Target;
    let key = reference::OccurrenceOrdinal(ordinal);
    let Some(row) = init.topology.occurrences.get(ordinal) else { return SemanticLookup::Absent; };
    if !matches!(row.operation, SemanticOperation::InvokeName | SemanticOperation::InvokePlace) {
        return SemanticLookup::Absent;
    }
    let read = || {
        let index = init.symbols;
        let project = init.project;
        let checked = init.topology.checked_call_signatures.get(&key)?;
        let signature = signature(index, project, checked, &[])?;
        let choose = |origin: &SourceSpan, concrete, explicit| {
            selected(index, project, index.symbol(&origin.source, origin.range)?, concrete, &[], explicit)
        };
        let target = match init.topology.call_targets.get(&key) {
            Some(Target::Core(core)) => SemanticInvocationTarget::Core(*core),
            Some(Target::Direct { declaration, concrete }) => choose(declaration, Some(concrete), &[])?,
            Some(Target::Generic { declaration, type_arguments }) => choose(declaration, None, type_arguments)?,
            Some(Target::Extern(origin) | Target::CallableBinding(origin)) =>
                SemanticInvocationTarget::Symbol(index.symbol(&origin.source, origin.range)?.clone()),
            Some(Target::CallableField { .. }) => SemanticInvocationTarget::Indirect,
            None if row.operation == SemanticOperation::InvokePlace => SemanticInvocationTarget::Indirect,
            None => return None,
        };
        Some(SemanticInvocation { target, signature })
    };
    read().map_or(SemanticLookup::Unavailable, SemanticLookup::Found)
}
