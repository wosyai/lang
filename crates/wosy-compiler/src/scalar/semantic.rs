//! Build-independent queries over resolved Prepare data.
//!
//! Addresses and result values omit byte positions and file revisions. The
//! current snapshot's diagnostics may use provenance independently.

use super::*;
use serde::{Deserialize, Serialize};

/// A module instance within a resolved package graph, independent of its file
/// content revision. Package identity is retained even for equal source bytes.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SemanticModuleId {
    pub project: String,
    pub package: String,
    pub path: String,
}

impl From<&SourceIdentity> for SemanticModuleId {
    fn from(source: &SourceIdentity) -> Self {
        Self {
            project: source.project.clone(),
            package: source.package.clone(),
            path: source.path.clone(),
        }
    }
}

/// A named lookup, also an address for an absent result. A lookup records the
/// actual scope read, rather than only naming a declaration when it succeeds.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticQuery {
    ModuleMember { module: SemanticModuleId, name: String },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticLookup<T> {
    Found(T),
    Absent,
    /// More than one instance matches this address. Never guess a revision.
    AmbiguousModule,
    /// The accepted legacy preparation contains data not expressible as the
    /// queried fact. Distinct from a negative lookup.
    Unavailable,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticRead<T> {
    pub query: SemanticQuery,
    pub result: SemanticLookup<T>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticPrimitive {
    Unit, Bool, I8, I16, I32, I64, I128, U8, U16, U32, U64, U128,
    F32, F64, Char, ArtifactId, StorageRegion,
}

/// Resolved type data separate from the source syntax that spelled it.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticType {
    Primitive(SemanticPrimitive),
    RawPointer(Box<Self>),
    CheckedReference { mutability: ScalarReferenceMutability, inner: Box<Self> },
    Callable { outputs: Vec<Self>, parameters: Vec<Self> },
    Struct { module: SemanticModuleId, name: String },
    Enum { module: SemanticModuleId, name: String },
    Array { element: Box<Self>, length: u64 },
    RuntimeArray { element: Box<Self> },
}

#[derive(Default)]
pub(super) struct SemanticModuleIndex {
    rows: BTreeMap<SemanticModuleId, Option<usize>>,
}

impl SemanticModuleIndex {
    pub(super) fn new(project: &ScalarProject) -> Self {
        let mut rows = BTreeMap::new();
        for (ordinal, module) in project.modules.iter().enumerate() {
            rows.entry(SemanticModuleId::from(&module.source))
                .and_modify(|row| *row = None)
                .or_insert(Some(ordinal));
        }
        Self { rows }
    }

    pub(super) fn member(
        &self, project: &ScalarProject, module: &SemanticModuleId, name: &str,
    ) -> SemanticRead<SemanticType> {
        let result = match self.rows.get(module) {
            None => SemanticLookup::Absent,
            Some(None) => SemanticLookup::AmbiguousModule,
            Some(Some(index)) => match project.modules[*index].members.get(name) {
                None => SemanticLookup::Absent,
                Some(ty) => match self.resolved_type(project, ty) {
                    Some(ty) => SemanticLookup::Found(ty),
                    None => SemanticLookup::Unavailable,
                },
            },
        };
        SemanticRead {
            query: SemanticQuery::ModuleMember { module: module.clone(), name: name.to_owned() },
            result,
        }
    }

    fn exact_source<'a>(
        &self, project: &'a ScalarProject, source: &SourceIdentity,
    ) -> Option<&'a ScalarModule> {
        let ordinal = self.rows.get(&SemanticModuleId::from(source)).copied().flatten()?;
        let actual = &project.modules[ordinal];
        (actual.source == *source).then_some(actual)
    }

    fn resolved_type(&self, project: &ScalarProject, ty: &ScalarType) -> Option<SemanticType> {
        use ScalarType as T;
        use SemanticPrimitive as P;
        use SemanticType as S;
        let primitive = match ty {
            T::Unit => P::Unit,
            T::Bool => P::Bool,
            T::I8 => P::I8,
            T::I16 => P::I16,
            T::I32 => P::I32,
            T::I64 => P::I64,
            T::I128 => P::I128,
            T::U8 => P::U8,
            T::U16 => P::U16,
            T::U32 => P::U32,
            T::U64 => P::U64,
            T::U128 => P::U128,
            T::F32 => P::F32,
            T::F64 => P::F64,
            T::Char => P::Char,
            T::ArtifactId => P::ArtifactId,
            T::StorageRegion => P::StorageRegion,
            T::RawPointer(inner) => return Some(S::RawPointer(Box::new(self.resolved_type(project, inner)?))),
            T::CheckedReference { mutability, inner } => return Some(S::CheckedReference {
                mutability: *mutability,
                inner: Box::new(self.resolved_type(project, inner)?),
            }),
            T::Callable { outputs, parameters } => return Some(S::Callable {
                outputs: outputs.outputs.iter().map(|o| self.resolved_type(project, &o.ty)).collect::<Option<_>>()?,
                parameters: parameters.iter().map(|p| self.resolved_type(project, p)).collect::<Option<_>>()?,
            }),
            T::Struct(id) => {
                let source = self.exact_source(project, &id.source)?;
                let declaration = source.structs.iter().find(|decl| decl.id == *id)?;
                return Some(S::Struct { module: (&id.source).into(), name: declaration.name.clone() });
            }
            T::Enum(id) => {
                let source = self.exact_source(project, &id.source)?;
                let declaration = source.enums.iter().find(|decl| decl.id == *id)?;
                return Some(S::Enum { module: (&id.source).into(), name: declaration.name.clone() });
            }
            T::Array { element, length, .. } => return Some(S::Array {
                element: Box::new(self.resolved_type(project, element)?),
                length: *length,
            }),
            T::RuntimeArray { element, .. } => return Some(S::RuntimeArray {
                element: Box::new(self.resolved_type(project, element)?),
            }),
            T::Named { .. } | T::Qualified { .. } | T::Error => return None,
        };
        Some(S::Primitive(primitive))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prepare(source: SourceIdentity, declarations: &str, layout: ScalarTargetLayout) -> PreparedScalarProject {
        let text = format!("%%start\n{declarations}\n%%end");
        let parsed = crate::parse_source(source.clone(), text, &[]);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        prepare_scalar_project(
            vec![(derive_scalar_declarations_from_cst(parsed.result.canonical_cst()), Vec::new())],
            vec![source],
            ScalarPreparationInputs { target_layout: layout },
        )
        .unwrap_or_else(|error| panic!("Prepare failed: {:?}", error.diagnostics))
    }

    fn source(package: &str, revision: &str) -> SourceIdentity {
        SourceIdentity::new("project".into(), package.into(), "main.w".into(), revision.into())
    }

    #[test]
    fn observes_named_scope_including_absence_without_build() {
        for layout in [ScalarTargetLayout::NATIVE64, ScalarTargetLayout::WASM32] {
            let original = source("package", "r1");
            let module = SemanticModuleId::from(&original);
            let before = prepare(original, "u8 first = 3;", layout);
            let after = prepare(source("package", "r2"), "\n\nu8 first = 4;\nu16 second = 5;", layout);
            let first = before.semantic_module_member(&module, "first");
            assert_eq!(first.result, SemanticLookup::Found(SemanticType::Primitive(SemanticPrimitive::U8)));
            assert_eq!(first, after.semantic_module_member(&module, "first"));
            let missing = before.semantic_module_member(&module, "second");
            let present = after.semantic_module_member(&module, "second");
            assert_eq!(missing.query, present.query);
            assert_eq!(missing.result, SemanticLookup::Absent);
            assert_eq!(present.result, SemanticLookup::Found(SemanticType::Primitive(SemanticPrimitive::U16)));
            let other_package = SemanticModuleId::from(&source("other", "r1"));
            assert_ne!(other_package, module);
            assert_eq!(before.semantic_module_member(&other_package, "first").result, SemanticLookup::Absent);
        }
    }
}
