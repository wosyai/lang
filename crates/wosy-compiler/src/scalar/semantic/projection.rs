use super::*;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticProjection {
    Field { owner: SemanticNominalId, name: String, bits: Option<ScalarPackedBits>, raw_receiver: bool },
    Variant { owner: SemanticNominalId, name: String, tag: u32 },
}

pub(super) fn field(
    index: &SemanticModuleIndex, project: &ScalarProject, id: &ScalarStructFieldId,
) -> Option<SemanticProjection> {
    let module = index.exact_source(project, &id.structure.source)?;
    let structure = module.structs.iter().find(|row| row.id == id.structure)?;
    let field = structure.fields.iter().find(|row| row.id == *id)?;
    Some(SemanticProjection::Field {
        owner: SemanticNominalId {
            module: (&module.source).into(),
            name: structure.name.clone(),
            kind: SemanticNominalKind::Struct,
        },
        name: field.name.clone(), bits: field.packed_bits, raw_receiver: false,
    })
}

fn variant(
    index: &SemanticModuleIndex, project: &ScalarProject, id: &ScalarEnumId, tag: u32,
) -> Option<SemanticProjection> {
    let module = index.exact_source(project, &id.source)?;
    let enumeration = module.enums.iter().find(|row| row.id == *id)?;
    let variant = enumeration.variants.iter().find(|row| row.tag == tag)?;
    Some(SemanticProjection::Variant {
        owner: SemanticNominalId {
            module: (&module.source).into(),
            name: enumeration.name.clone(),
            kind: SemanticNominalKind::Enum,
        },
        name: variant.name.clone(), tag,
    })
}

pub(super) fn from_structure(
    structure: &reference::OccurrenceStructure, index: &SemanticModuleIndex,
    project: &ScalarProject, ordinal: reference::OccurrenceOrdinal,
) -> Option<SemanticProjection> {
    structural_projection(structure, index, project, ordinal, true)
}

fn structural_projection(
    structure: &reference::OccurrenceStructure, index: &SemanticModuleIndex,
    project: &ScalarProject, ordinal: reference::OccurrenceOrdinal, include_literal: bool,
) -> Option<SemanticProjection> {
    if let Some(id) = structure.value_fields.get(&ordinal)
        .or_else(|| include_literal.then(|| structure.literal_fields.get(&ordinal)).flatten())
        .or_else(|| structure.place_fields.get(&ordinal))
    {
        return field(index, project, id);
    }
    let (id, tag) = structure.enum_constructors.get(&ordinal)?;
    variant(index, project, id, *tag)
}

fn member_field(
    index: &SemanticModuleIndex, project: &ScalarProject, id: &ScalarStructFieldId, raw: bool,
) -> Option<SemanticProjection> {
    let mut resolved = field(index, project, id)?;
    if let SemanticProjection::Field { raw_receiver, .. } = &mut resolved {
        *raw_receiver = raw;
    }
    Some(resolved)
}

pub(super) fn callable(
    body: &reference::FunctionCallSites, index: &SemanticModuleIndex,
    project: &ScalarProject, ordinal: usize,
) -> Option<SemanticProjection> {
    callable_projection(body, index, project, ordinal, true)
}

pub(super) fn callable_value(
    body: &reference::FunctionCallSites, index: &SemanticModuleIndex,
    project: &ScalarProject, ordinal: usize,
) -> Option<SemanticProjection> {
    callable_projection(body, index, project, ordinal, false)
}

fn callable_projection(
    body: &reference::FunctionCallSites, index: &SemanticModuleIndex,
    project: &ScalarProject, ordinal: usize, include_literal: bool,
) -> Option<SemanticProjection> {
    use reference::PreparedMemberIdentity as Member;
    let key = reference::OccurrenceOrdinal(ordinal);
    structural_projection(&body.structure, index, project, key, include_literal).or_else(|| {
        match body.semantic_member(key)? {
            Member::Lexical { field, .. } => member_field(index, project, field, false),
            Member::RawLexical { field, .. } => member_field(index, project, field, true),
            Member::ModuleField { field, raw, .. } => member_field(index, project, field, *raw),
            Member::Enumeration { id, tag } => variant(index, project, id, *tag),
            _ => None,
        }
    })
}

pub(super) fn initialization(init: &SemanticInitialization<'_>, ordinal: usize) -> Option<SemanticProjection> {
    initializer_projection(init, ordinal, true)
}

pub(super) fn initialization_value(init: &SemanticInitialization<'_>, ordinal: usize) -> Option<SemanticProjection> {
    initializer_projection(init, ordinal, false)
}

fn initializer_projection(
    init: &SemanticInitialization<'_>, ordinal: usize, include_literal: bool,
) -> Option<SemanticProjection> {
    let key = reference::OccurrenceOrdinal(ordinal);
    structural_projection(&init.topology.structure, init.symbols, init.project, key, include_literal).or_else(|| {
        match init.topology.identities.members.get(&key)? {
            control::InitializationMember::Field { field: id, through_raw_pointer, .. } =>
                member_field(init.symbols, init.project, id, *through_raw_pointer),
            control::InitializationMember::Enum { enumeration, tag } =>
                variant(init.symbols, init.project, enumeration, *tag),
            _ => None,
        }
    })
}
