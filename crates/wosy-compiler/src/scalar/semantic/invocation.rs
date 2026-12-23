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
    External { symbol: SemanticSymbolId, link: SemanticExternLink },
    Instance(SemanticInstanceId),
    /// Generic call made from a template. Its arguments may contain scoped
    /// type parameters; no concrete instance is claimed.
    Template { target: SemanticTemplateId, arguments: Vec<SemanticType> },
    Local(SemanticLocalSlot),
    Capture { slot: usize },
    Field { receiver: SemanticStorageFact, field: SemanticProjection },
    /// The callable is loaded via an explicit authored place operand. Its
    /// dynamic target is not a declaration known to Prepare.
    Indirect,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticExternLink {
    pub kind: String,
    pub module: String,
    pub requires_unsafe: bool,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticInvocation {
    pub target: SemanticInvocationTarget,
    pub signature: SemanticInvocationSignature,
    pub type_arguments: Vec<SemanticType>,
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

fn external(
    index: &SemanticModuleIndex, project: &ScalarProject, source: &SourceIdentity, span: ByteSpan,
) -> Option<SemanticInvocationTarget> {
    let symbol = index.symbol(project, source, span)?;
    let SemanticSymbolKind::External { binding } = &symbol.kind else { return None; };
    let module = index.exact_source(project, source)?;
    let mut matches = module.items.iter().filter_map(|item| {
        let ScalarItem::Extern(declaration) = item else { return None; };
        if declaration.binding != *binding {
            return None;
        }
        let function = declaration.functions.iter().find(|function| function.name_span == span)?;
        Some((declaration, function))
    });
    let (declaration, function) = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    let ScalarExternModule::Valid(module) = &declaration.actual_module else { return None; };
    Some(SemanticInvocationTarget::External {
        symbol: symbol.clone(),
        link: SemanticExternLink {
            kind: declaration.kind.clone(), module: module.clone(), requires_unsafe: function.unsafe_marker,
        },
    })
}

fn type_arguments(
    index: &SemanticModuleIndex, project: &ScalarProject, structure: &reference::OccurrenceStructure,
    ordinal: reference::OccurrenceOrdinal, binders: &[ScalarGenericParameter],
) -> Option<Vec<SemanticType>> {
    structure.call_type_arguments.get(&ordinal).into_iter().flatten()
        .map(|argument| index.resolve_bound_type(project, argument, binders)).collect()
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
        let target = body.call_target_at(key);
        let target = match target {
            Some(ResolvedCallTarget::Core(core)) => SemanticInvocationTarget::Core(*core),
            Some(ResolvedCallTarget::ModuleCallable { source, declaration_span, concrete }) => {
                let symbol = index.symbol(project, source, *declaration_span)?;
                let args = body.structure.call_type_arguments.get(&key).map_or(&[][..], Vec::as_slice);
                selected(index, project, symbol, Some(concrete), binders, args)?
            }
            Some(ResolvedCallTarget::ExternCallable { source, declaration_span }) =>
                external(index, project, source, *declaration_span)?,
            Some(ResolvedCallTarget::LocalCallable(binding)) =>
                match storage::local_or_capture(body, binding, index, project)? {
                    SemanticStorage::Local(slot) => SemanticInvocationTarget::Local(slot),
                    SemanticStorage::Capture { slot } => SemanticInvocationTarget::Capture { slot },
                    SemanticStorage::Module(symbol) => SemanticInvocationTarget::Symbol(symbol.clone()),
                    SemanticStorage::Null => return None,
                },
            Some(ResolvedCallTarget::CallableField { receiver_place, field }) => {
                if !receiver_place.projections.is_empty() {
                    return None;
                }
                let receiver = storage::local_or_capture(body, &receiver_place.binding, index, project)?;
                let field = projection::field(index, project, field)?;
                SemanticInvocationTarget::Field { receiver: receiver.into(), field }
            }
            None if row.operation == SemanticOperation::InvokePlace => SemanticInvocationTarget::Indirect,
            None => return None,
        };
        let type_arguments = type_arguments(index, project, &body.structure, key, binders)?;
        Some(SemanticInvocation { target, signature, type_arguments })
    };
    (read(), true)
}

fn initialization_storage<'a>(
    init: &SemanticInitialization<'a>, origin: &SourceSpan,
) -> Option<SemanticStorage<'a>> {
    if let Some(symbol) = init.symbols.symbol(init.project, &origin.source, origin.range) {
        return Some(SemanticStorage::Module(symbol));
    }
    if origin.source != init.region.source {
        return None;
    }
    let mut matching = init.topology.structure.binding_slots.iter()
        .filter_map(|((declaration, _), slot)| (*declaration == origin.range).then_some(slot));
    let first = (*matching.next()?)?;
    matching.next().is_none().then_some(SemanticStorage::Local(first))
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
            selected(index, project, index.symbol(project, &origin.source, origin.range)?, concrete, &[], explicit)
        };
        let target = match init.topology.call_targets.get(&key) {
            Some(Target::Core(core)) => SemanticInvocationTarget::Core(*core),
            Some(Target::Direct { declaration, concrete }) => choose(declaration, Some(concrete), &[])?,
            Some(Target::Generic { declaration, type_arguments }) => choose(declaration, None, type_arguments)?,
            Some(Target::Extern(origin)) => external(index, project, &origin.source, origin.range)?,
            Some(Target::CallableBinding(origin)) => match initialization_storage(init, origin)? {
                SemanticStorage::Module(symbol) => SemanticInvocationTarget::Symbol(symbol.clone()),
                SemanticStorage::Local(slot) => SemanticInvocationTarget::Local(slot),
                _ => return None,
            },
            Some(Target::CallableField { receiver, field }) => SemanticInvocationTarget::Field {
                receiver: initialization_storage(init, receiver)?.into(),
                field: projection::field(index, project, field)?,
            },
            None if row.operation == SemanticOperation::InvokePlace => SemanticInvocationTarget::Indirect,
            None => return None,
        };
        let type_arguments = type_arguments(index, project, &init.topology.structure, key, &[])?;
        Some(SemanticInvocation { target, signature, type_arguments })
    };
    read().map_or(SemanticLookup::Unavailable, SemanticLookup::Found)
}
