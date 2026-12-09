use super::*;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticProjection {
    Field { owner: SemanticNominalId, name: String, bits: Option<ScalarPackedBits> },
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
        name: field.name.clone(), bits: field.packed_bits,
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
    if let Some(id) = structure.value_fields.get(&ordinal)
        .or_else(|| structure.literal_fields.get(&ordinal))
        .or_else(|| structure.place_fields.get(&ordinal))
    {
        return field(index, project, id);
    }
    let (id, tag) = structure.enum_constructors.get(&ordinal)?;
    variant(index, project, id, *tag)
}

pub(super) fn callable(
    body: &reference::FunctionCallSites, index: &SemanticModuleIndex,
    project: &ScalarProject, ordinal: usize,
) -> Option<SemanticProjection> {
    let key = reference::OccurrenceOrdinal(ordinal);
    from_structure(&body.structure, index, project, key)
        .or_else(|| field(index, project, body.prepared_lexical_member(key)?.1))
}

pub(super) fn initialization(init: &SemanticInitialization<'_>, ordinal: usize) -> Option<SemanticProjection> {
    let key = reference::OccurrenceOrdinal(ordinal);
    from_structure(&init.topology.structure, init.symbols, init.project, key).or_else(|| {
        match init.topology.identities.members.get(&key)? {
            control::InitializationMember::Field { field: id, .. } =>
                field(init.symbols, init.project, id),
            control::InitializationMember::Enum { enumeration, tag } =>
                variant(init.symbols, init.project, enumeration, *tag),
            _ => None,
        }
    })
}
