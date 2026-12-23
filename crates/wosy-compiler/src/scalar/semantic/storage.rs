use super::*;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticLocalSlot {
    Parameter { position: usize },
    Item { block: usize, item: usize, slot: usize },
    Pattern { block: usize, position: usize },
    Destination { occurrence: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SemanticStorage<'a> {
    Module(&'a SemanticSymbolId),
    Local(SemanticLocalSlot),
    Capture { slot: usize },
    Null,
}

pub(super) fn lexical_slot(
    body: &reference::FunctionCallSites, binding: &ReferenceBindingId,
) -> Option<SemanticLocalSlot> {
    body.structure.binding_slots
        .get(&(binding.declaration_span, binding.block_span)).copied().flatten()
}

pub(super) fn local_or_capture<'a>(
    body: &reference::FunctionCallSites, binding: &ReferenceBindingId,
    symbols: &'a SemanticModuleIndex, project: &ScalarProject,
) -> Option<SemanticStorage<'a>> {
    if matches!(binding.kind, ReferenceBindingKind::ModuleStorage) {
        return symbols.symbol(project, &binding.source, binding.declaration_span).map(SemanticStorage::Module);
    }
    if let Some(index) = body.semantic_captures().iter().position(|capture| capture.identity == *binding) {
        return Some(SemanticStorage::Capture { slot: index });
    }
    lexical_slot(body, binding).map(SemanticStorage::Local)
}

pub(super) fn callable<'a>(
    body: &reference::FunctionCallSites, symbols: &'a SemanticModuleIndex, project: &ScalarProject,
    ordinal: reference::OccurrenceOrdinal,
) -> Option<SemanticStorage<'a>> {
    use reference::{DirectDestinationIdentity as D, NamedPlaceRootIdentity as P, PlainNameIdentity as N};
    let module = |origin: &SourceSpan| symbols.symbol(project, &origin.source, origin.range).map(SemanticStorage::Module);
    if let Some(origin) = body.prepared_qualified_value(ordinal)
        .or_else(|| body.structure.qualified_places.get(&ordinal))
    {
        return module(origin);
    }
    if let Some(name) = body.prepared_plain_name(ordinal) {
        return match name {
            N::Null => Some(SemanticStorage::Null),
            N::ModuleValue(origin) => module(origin),
            N::Lexical(binding) => local_or_capture(body, binding, symbols, project),
        };
    }
    if let Some(place) = body.prepared_named_place_root(ordinal) {
        return match place {
            P::ModuleValue(origin) => module(origin),
            P::Lexical(binding) => local_or_capture(body, binding, symbols, project),
        };
    }
    if let Some(destination) = body.prepared_direct_destination(ordinal) {
        return match destination {
            D::Module(origin) => module(origin),
            D::Existing(binding) | D::Introduce { binding, .. } => local_or_capture(body, binding, symbols, project),
        };
    }
    use reference::PreparedMemberIdentity as Member;
    match body.semantic_member(ordinal)? {
        Member::Lexical { binding, .. } | Member::RawLexical { binding, .. } =>
            local_or_capture(body, binding, symbols, project),
        Member::ModuleField { receiver, .. } => module(receiver),
        _ => None,
    }
}

pub(super) fn initialization<'a>(
    init: &SemanticInitialization<'a>, ordinal: reference::OccurrenceOrdinal,
) -> Option<SemanticStorage<'a>> {
    use control::{InitializationDestination as D, InitializationName as N, InitializationStorage as S};
    let identities = &init.topology.identities;
    let select = |storage: S| match storage {
        S::Lexical(local) => init.topology.structure.binding_slots
            .get(&(local.declaration_span, local.block_span)).copied().flatten().map(SemanticStorage::Local),
        S::Module(span) => init.symbols.symbol(init.project, &init.region.source, span).map(SemanticStorage::Module),
    };
    if let Some(origin) = init.topology.structure.qualified_places.get(&ordinal) {
        return init.symbols.symbol(init.project, &origin.source, origin.range).map(SemanticStorage::Module);
    }
    if let Some(name) = identities.names.get(&ordinal) {
        return match name {
            N::Null => Some(SemanticStorage::Null),
            N::Storage(storage) => select(*storage),
        };
    }
    if let Some(root) = identities.roots.get(&ordinal) {
        return select(*root);
    }
    if let Some(destination) = identities.destinations.get(&ordinal) {
        return select(match destination {
            D::Existing(storage) => *storage,
            D::Introduce(local) => S::Lexical(*local),
            D::IntroduceModule(span) => S::Module(*span),
        });
    }
    match identities.members.get(&ordinal)? {
        control::InitializationMember::Field { receiver, .. } => select(*receiver),
        control::InitializationMember::Module { declaration, .. } => init.symbols
            .symbol(init.project, &declaration.source, declaration.range).map(SemanticStorage::Module),
        control::InitializationMember::Enum { .. } => None,
    }
}
