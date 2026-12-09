use super::*;

/// A named lookup, also an address for an absent result. A lookup records the
/// actual scope read, rather than only naming a declaration when it succeeds.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticQuery {
    ModuleMember { module: SemanticModuleId, name: String },
    OrdinaryBody(SemanticBodyId),
    ModuleInitialization(SemanticModuleId),
    CallableTemplates(SemanticBodyId),
    InitializationSteps(SemanticModuleId),
    NamespaceTarget { module: SemanticModuleId, binding: String },
    TargetLayout(SemanticModuleId),
    NominalDefinition(SemanticNominalId),
    NominalLayout(SemanticNominalId),
    /// An operation at a snapshot-relative position, not a claim that the
    /// occurrence itself survives a structural edit.
    Operation { template: SemanticTemplateId, ordinal: usize },
    Invocation { template: SemanticTemplateId, ordinal: usize },
    Projection { template: SemanticTemplateId, ordinal: usize },
    Storage { template: SemanticTemplateId, ordinal: usize },
    Operands { template: SemanticTemplateId, parent: SemanticNode },
    Flow(SemanticTemplateId),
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

/// The part of the query contract that can be compared across revisions
/// without consulting byte locations or an analysis verdict.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticFact {
    MemberType(SemanticType),
    CallableTemplates(Vec<SemanticTemplateId>),
    InitializationSteps(Vec<SemanticInitializationStep>),
    NamespaceTarget(SemanticModuleId),
    TargetLayout(ScalarTargetLayout),
    Definition(SemanticDefinition),
    Layout(SemanticLayout),
    Operation { operation: SemanticOperation, ty: SemanticType, constant: Option<SemanticConstant> },
    Invocation(SemanticInvocation),
    Projection(SemanticProjection),
    Storage(SemanticStorageFact),
    Operands(Vec<SemanticOperand>),
    Flow(SemanticFlow),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticStorageFact {
    Module(SemanticSymbolId),
    Local(SemanticLocalSlot),
    Capture { slot: usize },
    Null,
}

impl From<SemanticStorage<'_>> for SemanticStorageFact {
    fn from(storage: SemanticStorage<'_>) -> Self {
        match storage {
            SemanticStorage::Module(symbol) => Self::Module(symbol.clone()),
            SemanticStorage::Local(slot) => Self::Local(slot),
            SemanticStorage::Capture { slot } => Self::Capture { slot },
            SemanticStorage::Null => Self::Null,
        }
    }
}

/// Version of the portable query/result contract, not a cache version.
pub const SEMANTIC_QUERY_CONTRACT: u32 = 1;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticReceipt {
    pub contract: u32,
    pub query: SemanticQuery,
    pub result: SemanticLookup<SemanticFact>,
}

/// Actual reads issued against exactly one accepted Prepare snapshot.
pub struct SemanticQuerySession<'a> {
    prepared: &'a PreparedScalarProject,
    receipts: SemanticReads,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SemanticReads {
    rows: BTreeMap<SemanticQuery, SemanticLookup<SemanticFact>>,
}

impl<'a> SemanticQuerySession<'a> {
    pub(in crate::scalar) fn new(prepared: &'a PreparedScalarProject) -> Self {
        Self { prepared, receipts: SemanticReads::default() }
    }

    pub fn read(&mut self, query: SemanticQuery) -> SemanticLookup<SemanticFact> {
        let fact = compare_query(self.prepared, &query);
        self.receipts.rows.insert(query, fact.clone());
        if let SemanticLookup::Found(SemanticFact::Invocation(row)) = &fact {
            if let Some(owner) = invocation_candidates(row) {
                self.read(SemanticQuery::CallableTemplates(owner));
            }
        }
        fact
    }

    /// Resolve through the exact namespace selected by the prepared package
    /// graph. If the binding is absent, no target-member read is recorded.
    pub fn namespace_member(
        &mut self, module: &SemanticModuleId, binding: &str, name: &str,
    ) -> SemanticLookup<SemanticFact> {
        match self.read(SemanticQuery::NamespaceTarget { module: module.clone(), binding: binding.to_owned() }) {
            SemanticLookup::Found(SemanticFact::NamespaceTarget(target)) =>
                self.read(SemanticQuery::ModuleMember { module: target, name: name.to_owned() }),
            SemanticLookup::Absent => SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
            _ => SemanticLookup::Unavailable,
        }
    }

    /// Observe a prepared invocation with the candidate set actually used by
    /// resolved calls. No read of a candidate set is fabricated for an
    /// indirect call. An invocation borrowed from another Prepare is rejected.
    pub fn selected_invocation(
        &mut self, body: &SemanticBody<'a>, ordinal: usize,
    ) -> SemanticLookup<SemanticInvocation> {
        if !std::ptr::eq(self.prepared.project(), body.project) {
            return SemanticLookup::Unavailable;
        }
        let Some(template) = body.template.clone() else { return SemanticLookup::Unavailable; };
        self.read(SemanticQuery::Invocation { template, ordinal }).and_then(|read| match read {
            SemanticFact::Invocation(row) => Some(row),
            _ => None,
        })
    }

    pub fn finish(self) -> SemanticReads {
        self.receipts
    }
}

impl SemanticReads {
    pub fn reads(&self) -> impl Iterator<Item = (&SemanticQuery, &SemanticLookup<SemanticFact>)> {
        self.rows.iter()
    }

    /// Result values can be handed to an independent consumer without copying
    /// the typed tree or retaining snapshot-local source locations.
    pub fn receipts(&self) -> impl Iterator<Item = SemanticReceipt> + '_ {
        self.rows.iter().map(|(query, result)| SemanticReceipt {
            contract: SEMANTIC_QUERY_CONTRACT,
            query: query.clone(),
            result: result.clone(),
        })
    }

    /// Re-read precisely the addresses observed previously. Unknown results
    /// never authorize reuse, even when both lookups are unknown.
    pub fn changed(&self, prepared: &PreparedScalarProject) -> Vec<SemanticQuery> {
        self.rows.iter().filter_map(|(query, previous)| {
            let now = compare_query(prepared, query);
            if matches!(previous, SemanticLookup::AmbiguousModule | SemanticLookup::Unavailable)
                || previous != &now
            {
                return Some(query.clone());
            }
            None
        }).collect()
    }
}

fn invocation_candidates(row: &SemanticInvocation) -> Option<SemanticBodyId> {
    match &row.target {
        SemanticInvocationTarget::Instance(id) => Some(id.template.function.clone()),
        SemanticInvocationTarget::Template { target, .. } => Some(target.function.clone()),
        _ => None,
    }
}

fn template_body<'a>(
    prepared: &'a PreparedScalarProject, template: &SemanticTemplateId,
) -> SemanticLookup<SemanticBody<'a>> {
    match prepared.semantic_templates(&template.function).result {
        SemanticLookup::Found(templates) => templates.into_iter().find(|row| row.id == *template)
            .map_or(SemanticLookup::Absent, |row| SemanticLookup::Found(row.body)),
        SemanticLookup::Absent => SemanticLookup::Absent,
        SemanticLookup::AmbiguousModule => SemanticLookup::AmbiguousModule,
        SemanticLookup::Unavailable => SemanticLookup::Unavailable,
    }
}

fn compare_query(
    prepared: &PreparedScalarProject, query: &SemanticQuery,
) -> SemanticLookup<SemanticFact> {
    match query {
        SemanticQuery::ModuleMember { module, name } =>
            prepared.semantic_module_member(module, name).result.map(SemanticFact::MemberType),
        SemanticQuery::CallableTemplates(id) =>
            prepared.semantic_templates(id).result.map(|templates| {
                let mut identities = templates.into_iter().map(|template| template.id).collect::<Vec<_>>();
                identities.sort_unstable();
                SemanticFact::CallableTemplates(identities)
            }),
        SemanticQuery::InitializationSteps(module) =>
            prepared.semantic_initialization(module).result.map(|initialization| {
                SemanticFact::InitializationSteps(initialization.steps().collect())
            }),
        SemanticQuery::NamespaceTarget { module, binding } =>
            prepared.semantic_namespace_target(module, binding).map(SemanticFact::NamespaceTarget),
        SemanticQuery::TargetLayout(module) =>
            prepared.semantic_target_layout(module).map(SemanticFact::TargetLayout),
        SemanticQuery::NominalDefinition(id) =>
            prepared.semantic_definition(id).map(SemanticFact::Definition),
        SemanticQuery::NominalLayout(id) =>
            prepared.semantic_layout(id).map(SemanticFact::Layout),
        SemanticQuery::Operation { template, ordinal } => template_body(prepared, template)
            .bind(|body| {
                let Some(row) = body.prepared.occurrences.get(*ordinal) else {
                    return SemanticLookup::Absent;
                };
                let Some(ty) = body.canonical_type(*ordinal) else {
                    return SemanticLookup::Unavailable;
                };
                let constant = body.prepared.structure.constants.get(&reference::OccurrenceOrdinal(*ordinal)).cloned();
                SemanticLookup::Found(SemanticFact::Operation { operation: row.operation, ty, constant })
            }),
        SemanticQuery::Invocation { template, ordinal } => template_body(prepared, template)
            .bind(|body| body.invocation(*ordinal).map(SemanticFact::Invocation)),
        SemanticQuery::Projection { template, ordinal } => template_body(prepared, template)
            .bind(|body| {
                if let Some(projection) = body.projection(*ordinal) {
                    return SemanticLookup::Found(SemanticFact::Projection(projection));
                }
                match body.prepared.occurrences.get(*ordinal).map(|row| row.operation) {
                    Some(SemanticOperation::ProjectField | SemanticOperation::FieldPlace
                         | SemanticOperation::ConstructEnum | SemanticOperation::ReadMember) =>
                        SemanticLookup::Unavailable,
                    _ => SemanticLookup::Absent,
                }
            }),
        SemanticQuery::Storage { template, ordinal } => template_body(prepared, template)
            .bind(|body| {
                let key = reference::OccurrenceOrdinal(*ordinal);
                if let Some(storage) = storage::callable(body.prepared, body.symbols, key) {
                    return SemanticLookup::Found(SemanticFact::Storage(storage.into()));
                }
                match body.prepared.occurrences.get(*ordinal).map(|row| row.operation) {
                    Some(SemanticOperation::ReadName | SemanticOperation::ReadMember
                         | SemanticOperation::NamedPlace) => SemanticLookup::Unavailable,
                    _ => SemanticLookup::Absent,
                }
            }),
        SemanticQuery::Operands { template, parent } => template_body(prepared, template)
            .bind(|body| body.operands(*parent)
                .map_or(SemanticLookup::Absent, |operands| SemanticLookup::Found(SemanticFact::Operands(operands)))),
        SemanticQuery::Flow(template) => template_body(prepared, template)
            .map(|body| SemanticFact::Flow(body.flow())),
        // These borrowed results include provenance. An observer cannot
        // accidentally claim equivalence on those whole nodes.
        SemanticQuery::ModuleInitialization(_) | SemanticQuery::OrdinaryBody(_) =>
            SemanticLookup::Unavailable,
    }
}

impl<T> SemanticLookup<T> {
    pub(super) fn bind<U>(self, map: impl FnOnce(T) -> SemanticLookup<U>) -> SemanticLookup<U> {
        match self {
            Self::Found(value) => map(value),
            Self::Absent => SemanticLookup::Absent,
            Self::AmbiguousModule => SemanticLookup::AmbiguousModule,
            Self::Unavailable => SemanticLookup::Unavailable,
        }
    }

    pub(super) fn and_then<U>(self, map: impl FnOnce(T) -> Option<U>) -> SemanticLookup<U> {
        match self {
            Self::Found(value) => map(value).map_or(SemanticLookup::Unavailable, SemanticLookup::Found),
            Self::Absent => SemanticLookup::Absent,
            Self::AmbiguousModule => SemanticLookup::AmbiguousModule,
            Self::Unavailable => SemanticLookup::Unavailable,
        }
    }

    pub(in crate::scalar) fn map<U>(self, map: impl FnOnce(T) -> U) -> SemanticLookup<U> {
        match self {
            Self::Found(value) => SemanticLookup::Found(map(value)),
            Self::Absent => SemanticLookup::Absent,
            Self::AmbiguousModule => SemanticLookup::AmbiguousModule,
            Self::Unavailable => SemanticLookup::Unavailable,
        }
    }
}
