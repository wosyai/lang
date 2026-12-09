use super::*;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticNominalKind { Struct, Enum }

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SemanticNominalId {
    pub module: SemanticModuleId,
    pub name: String,
    pub kind: SemanticNominalKind,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticField {
    pub name: String,
    pub ty: SemanticType,
    pub bits: Option<ScalarPackedBits>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticVariant {
    pub name: String,
    pub tag: u32,
    pub payload: Vec<SemanticType>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticDefinition {
    Struct { fields: Vec<SemanticField>, bit_backing: Option<SemanticType>, policy: CopyPolicy },
    Enum { variants: Vec<SemanticVariant>, policy: CopyPolicy },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticLayout {
    Struct { target: ScalarTargetLayout, layout: Option<ScalarLayout>, fields: Vec<(Option<u64>, Option<ScalarLayout>)> },
    Enum { target: ScalarTargetLayout, layout: ScalarLayout, payload_offset: u64, fields: Vec<Vec<u64>> },
}

/// Exact checked allocator fields. A type can support both release forms;
/// choosing one of them at a particular ownership endpoint is a later plan.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticAllocatorProtocol {
    pub allocate: SemanticProjection,
    pub free: Option<SemanticProjection>,
    pub free_all: Option<SemanticProjection>,
}

struct Nominal<'a> {
    module: &'a ScalarModule,
    declaration: Declaration<'a>,
}

enum Declaration<'a> {
    Struct(&'a ScalarStruct),
    Enum(&'a ScalarEnum),
}

fn find<'a>(
    index: &SemanticModuleIndex, project: &'a ScalarProject, id: &SemanticNominalId,
) -> SemanticLookup<Nominal<'a>> {
    let module = match index.module(project, &id.module) {
        SemanticLookup::Found(module) => module,
        SemanticLookup::Absent => return SemanticLookup::Absent,
        SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
        SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
    };
    fn one<'a, T>(
        module: &'a ScalarModule,
        mut candidates: impl Iterator<Item = T>,
        declaration: impl FnOnce(T) -> Declaration<'a>,
    ) -> SemanticLookup<Nominal<'a>> {
        let Some(candidate) = candidates.next() else { return SemanticLookup::Absent; };
        if candidates.next().is_some() {
            return SemanticLookup::Unavailable;
        }
        SemanticLookup::Found(Nominal { module, declaration: declaration(candidate) })
    }
    match id.kind {
        SemanticNominalKind::Struct => one(module, module.structs.iter().filter(|s| s.name == id.name), Declaration::Struct),
        SemanticNominalKind::Enum => one(module, module.enums.iter().filter(|e| e.name == id.name), Declaration::Enum),
    }
}

pub(in crate::scalar) fn definition(
    index: &SemanticModuleIndex, project: &ScalarProject, id: &SemanticNominalId,
) -> SemanticLookup<SemanticDefinition> {
    find(index, project, id).and_then(|found| {
        let normalize = |ty| index.resolved_type(project, ty);
        match found.declaration {
            Declaration::Struct(row) => {
                let fields = row.fields.iter().map(|field| Some(SemanticField {
                    name: field.name.clone(), ty: normalize(&field.ty)?, bits: field.packed_bits,
                })).collect::<Option<_>>()?;
                let bit_backing = match &row.bit_backing {
                    Some(ty) => Some(normalize(ty)?),
                    None => None,
                };
                Some(SemanticDefinition::Struct { fields, bit_backing, policy: row.copy_policy })
            }
            Declaration::Enum(row) => {
                let variants = row.variants.iter().map(|variant| Some(SemanticVariant {
                    name: variant.name.clone(), tag: variant.tag,
                    payload: variant.payload.iter().map(normalize).collect::<Option<_>>()?,
                })).collect::<Option<_>>()?;
                Some(SemanticDefinition::Enum { variants, policy: row.copy_policy })
            }
        }
    })
}

pub(in crate::scalar) fn layout(
    index: &SemanticModuleIndex, project: &ScalarProject, id: &SemanticNominalId,
) -> SemanticLookup<SemanticLayout> {
    find(index, project, id).and_then(|found| match found.declaration {
        Declaration::Struct(row) => {
            let current = found.module.layouts.aggregate(&row.id)?;
            Some(SemanticLayout::Struct {
                target: current.target, layout: current.layout.clone(),
                fields: current.fields.iter().map(|field| (field.offset, field.layout.clone())).collect(),
            })
        }
        Declaration::Enum(row) => {
            let layouts = super::super::layout::ScalarLayoutIndex::program(&found.module.layouts);
            let current = layouts.enumeration(&row.id)?;
            Some(SemanticLayout::Enum {
                target: found.module.layouts.target, layout: current.layout.clone(),
                payload_offset: current.payload_offset, fields: current.variant_fields.clone(),
            })
        }
    })
}

pub(in crate::scalar) fn allocator(
    index: &SemanticModuleIndex, project: &ScalarProject, id: &SemanticNominalId,
) -> SemanticLookup<SemanticAllocatorProtocol> {
    let entry = match find(index, project, id) {
        SemanticLookup::Found(entry) => entry,
        SemanticLookup::Absent => return SemanticLookup::Absent,
        SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
    };
    let Declaration::Struct(row) = entry.declaration else { return SemanticLookup::Absent; };
    let field = |name| allocator_protocol_field(row, name).map(|field| SemanticProjection::Field {
        owner: id.clone(), name: field.name.clone(), bits: field.packed_bits, raw_receiver: false,
    });
    let Some(allocate) = field("alloc") else { return SemanticLookup::Absent; };
    let free = field("free");
    let free_all = field("free_all");
    if free.is_none() && free_all.is_none() {
        return SemanticLookup::Absent;
    }
    SemanticLookup::Found(SemanticAllocatorProtocol { allocate, free, free_all })
}
