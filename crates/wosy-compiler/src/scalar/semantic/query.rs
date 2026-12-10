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
    Operation { root: SemanticExecutionAddress, ordinal: usize },
    Invocation { root: SemanticExecutionAddress, ordinal: usize },
    Projection { root: SemanticExecutionAddress, ordinal: usize },
    Storage { root: SemanticExecutionAddress, ordinal: usize },
    Operands { root: SemanticExecutionAddress, parent: SemanticNode },
    Flow(SemanticExecutionAddress),
    Capture { root: SemanticExecutionAddress, slot: usize },
    /// Resolve a lexical position assigned by proof typing to the
    /// existing capture receipt, not to a name or a runtime value.
    ProofLexicalCapture { root: SemanticExecutionAddress, position: usize },
    /// Exact proof membership, including the authoritative empty set.
    ProofAttachments { module: SemanticModuleId, member: String },
}

impl SemanticQuery {
    fn execution_root(&self) -> Option<&SemanticExecutionAddress> {
        match self {
            Self::Operation { root, .. } | Self::Invocation { root, .. }
            | Self::Projection { root, .. } | Self::Storage { root, .. } | Self::Operands { root, .. }
            | Self::Flow(root) | Self::Capture { root, .. } | Self::ProofLexicalCapture { root, .. } => Some(root),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticLexicalRoot {
    Callable(SemanticTemplateId),
    ModuleInitialization(SemanticModuleId),
    ProofTerm { module: SemanticModuleId, proof: String, ordinal: usize },
    InstantiatedProofTerm { module: SemanticModuleId, proof: String, instance: SemanticInstanceId, ordinal: usize },
    ParametricProofTerm { module: SemanticModuleId, proof: String, template: SemanticTemplateId, ordinal: usize },
}

/// A selector for a live executable or check-only scope. Its relative positions are not
/// part of the persistent identity of occurrences within that scope.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticExecutionAddress {
    Callable(SemanticTemplateId),
    ModuleInitialization(SemanticModuleId),
    ProofTerm { module: SemanticModuleId, proof: String, ordinal: usize },
    Closure { root: SemanticLexicalRoot, path: Vec<SemanticClosureSite> },
    InstantiatedProofTerm { module: SemanticModuleId, proof: String, instance: SemanticInstanceId, ordinal: usize },
    ParametricProofTerm { module: SemanticModuleId, proof: String, template: SemanticTemplateId, ordinal: usize },
}

impl From<SemanticTemplateId> for SemanticExecutionAddress {
    fn from(template: SemanticTemplateId) -> Self { Self::Callable(template) }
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
    Capture(SemanticCaptureFact),
    ProofAttachments(Vec<super::super::proof::SemanticProofAttachment>),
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

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticCaptureFact {
    pub owner: SemanticExecutionAddress,
    pub storage: SemanticStorageFact,
    pub ty: SemanticType,
}

/// Version of the portable query/result contract, not a cache version.
pub const SEMANTIC_QUERY_CONTRACT: u32 = 4;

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
        self.read(SemanticQuery::Invocation { root: template.into(), ordinal }).and_then(|read| match read {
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
        // Recreate live typing for the exact generic proof addresses that
        // were read. Prior derivations and activations are never restored.
        use SemanticExecutionAddress as Address;
        let prior = self.rows.keys().filter_map(SemanticQuery::execution_root).filter_map(|root| match root {
            Address::InstantiatedProofTerm { module, proof, instance, .. } |
            Address::Closure { root: SemanticLexicalRoot::InstantiatedProofTerm { module, proof, instance, .. }, .. } =>
                Some((module, proof, instance)),
            _ => None,
        }).collect::<std::collections::BTreeSet<_>>();
        for (module, proof, instance) in prior {
            prepared.prepare_proof_region_for_read(module, proof, instance);
        }
        let templates = self.rows.keys().filter_map(SemanticQuery::execution_root).filter_map(|root| match root {
            Address::ParametricProofTerm { module, proof, template, .. }
            | Address::Closure { root: SemanticLexicalRoot::ParametricProofTerm { module, proof, template, .. }, .. } =>
                Some((module, proof, template)),
            _ => None,
        }).collect::<std::collections::BTreeSet<_>>();
        for (module, proof, template) in templates {
            prepared.prepare_parametric_proof_for_read(module, proof, template);
        }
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

enum Execution<'a> {
    Body(SemanticBody<'a>),
    Initialization(SemanticInitialization<'a>),
    Closure(SemanticClosure<'a>),
    ProofTerm {
        body: &'a reference::FunctionCallSites,
        source: &'a SourceIdentity,
        symbols: &'a SemanticModuleIndex,
        project: &'a ScalarProject,
    },
}

fn instantiated_owner(
    prepared: &PreparedScalarProject, root: &SemanticExecutionAddress,
) -> Option<std::sync::Arc<PreparedProofInstance>> {
    use SemanticExecutionAddress as Address;
    match root {
        Address::InstantiatedProofTerm { module, proof, instance, .. } |
        Address::Closure { root: SemanticLexicalRoot::InstantiatedProofTerm { module, proof, instance, .. }, .. } =>
            prepared.instantiated_proof_region_owner(module, proof, instance),
        Address::ParametricProofTerm { module, proof, template, .. }
        | Address::Closure { root: SemanticLexicalRoot::ParametricProofTerm { module, proof, template, .. }, .. } =>
            prepared.parametric_proof_region_owner(module, proof, template),
        _ => None,
    }
}

fn instantiated_region(
    owner: &PreparedProofInstance, ordinal: usize,
) -> SemanticLookup<&super::super::proof::PreparedProofRegion> {
    match owner.regions.get(ordinal) {
        Some(Some(region)) => SemanticLookup::Found(region),
        Some(None) => SemanticLookup::Unavailable,
        None => SemanticLookup::Absent,
    }
}

fn execution<'a>(
    prepared: &'a PreparedScalarProject, subject: &SemanticExecutionAddress,
    instantiation: Option<&'a PreparedProofInstance>,
) -> SemanticLookup<Execution<'a>> {
    use SemanticExecutionAddress as Address;
    match subject {
        Address::Callable(template) => template_body(prepared, template).map(Execution::Body),
        Address::ModuleInitialization(module) => prepared.semantic_initialization(module).result.map(Execution::Initialization),
        Address::ProofTerm { module, proof, ordinal } => prepared.proof_region(module, proof, *ordinal)
            .map(|(declaration, region)| Execution::ProofTerm {
                body: &region.calls, source: &declaration.source,
                symbols: prepared.semantic_modules(), project: prepared.project(),
            }),
        Address::InstantiatedProofTerm { ordinal, .. } | Address::ParametricProofTerm { ordinal, .. } => {
            let Some(owner) = instantiation else { return SemanticLookup::Unavailable; };
            instantiated_region(owner, *ordinal).map(|region| Execution::ProofTerm {
                body: &region.calls, source: &owner.source,
                symbols: prepared.semantic_modules(), project: prepared.project(),
            })
        }
        Address::Closure { root, path } => {
            let Some((first, rest)) = path.split_first() else { return SemanticLookup::Absent; };
            let mut result = match root {
                SemanticLexicalRoot::Callable(template) => template_body(prepared, template)
                    .bind(|body| body.closure(*first)),
                SemanticLexicalRoot::ModuleInitialization(module) => prepared.semantic_initialization(module)
                    .result.bind(|body| body.closure(*first)),
                SemanticLexicalRoot::ProofTerm { module, proof, ordinal } => prepared.proof_region(module, proof, *ordinal)
                    .bind(|(_, region)| lexical::callable_closure(&region.calls, prepared.semantic_modules(), prepared.project(), *first)),
                SemanticLexicalRoot::InstantiatedProofTerm { ordinal, .. }
                | SemanticLexicalRoot::ParametricProofTerm { ordinal, .. } => {
                    let Some(owner) = instantiation else { return SemanticLookup::Unavailable; };
                    instantiated_region(owner, *ordinal).bind(|region|
                        lexical::callable_closure(&region.calls, prepared.semantic_modules(), prepared.project(), *first))
                }
            };
            for site in rest {
                result = result.bind(|closure| closure.closure(*site));
            }
            result.map(Execution::Closure)
        }
    }
}

impl PreparedScalarProject {
    /// Physical source provenance for an analyzed program occurrence.
    /// This is for diagnostics only, never a semantic or incremental key.
    pub fn semantic_program_occurrence_provenance(
        &self, root: &SemanticExecutionAddress, ordinal: usize,
    ) -> SemanticLookup<SourceSpan> {
        use SemanticExecutionAddress as Address;
        let module = match root {
            Address::Callable(template) => &template.function.module,
            Address::ModuleInitialization(module) => module,
            Address::Closure { root: SemanticLexicalRoot::Callable(template), .. } => &template.function.module,
            Address::Closure { root: SemanticLexicalRoot::ModuleInitialization(module), .. } => module,
            Address::Closure { root: SemanticLexicalRoot::ProofTerm { .. }
                | SemanticLexicalRoot::InstantiatedProofTerm { .. } | SemanticLexicalRoot::ParametricProofTerm { .. }, .. }
            | Address::ProofTerm { .. } | Address::InstantiatedProofTerm { .. } | Address::ParametricProofTerm { .. } =>
                return SemanticLookup::Absent,
        };
        self.semantic_modules().module(self.project(), module).bind(|module| {
            execution(self, root, None).bind(|body| body.structure().1.get(ordinal).map_or(
                SemanticLookup::Absent,
                |metadata| SemanticLookup::Found(SourceSpan::new(module.source.clone(), metadata.span)),
            ))
        })
    }
}

impl<'a> Execution<'a> {
    fn structure(&self) -> (&reference::OccurrenceStructure, &[reference::OccurrenceMetadata]) {
        match self {
            Self::Body(body) => (&body.prepared.structure, &body.prepared.occurrences),
            Self::Initialization(init) => (&init.topology.structure, &init.topology.occurrences),
            Self::Closure(closure) => (&closure.body.structure, &closure.body.occurrences),
            Self::ProofTerm { body, .. } => (&body.structure, &body.occurrences),
        }
    }

    fn invocation(&self, ordinal: usize) -> SemanticLookup<SemanticInvocation> {
        match self {
            Self::Body(body) => body.invocation(ordinal),
            Self::Initialization(init) => init.invocation(ordinal),
            Self::Closure(closure) => invocation::callable(closure.body, closure.symbols, closure.project, ordinal),
            Self::ProofTerm { body, symbols, project, .. } => invocation::callable(body, symbols, project, ordinal),
        }
    }

    fn projection(&self, ordinal: usize) -> Option<SemanticProjection> {
        match self {
            Self::Body(body) => body.projection(ordinal),
            Self::Initialization(init) => init.projection(ordinal),
            Self::Closure(closure) => projection::callable(closure.body, closure.symbols, closure.project, ordinal),
            Self::ProofTerm { body, symbols, project, .. } => projection::callable(body, symbols, project, ordinal),
        }
    }

    fn storage(&self, ordinal: reference::OccurrenceOrdinal) -> Option<SemanticStorage<'a>> {
        match self {
            Self::Body(body) => storage::callable(body.prepared, body.symbols, ordinal),
            Self::Initialization(init) => storage::initialization(init, ordinal),
            Self::Closure(closure) => storage::callable(closure.body, closure.symbols, ordinal),
            Self::ProofTerm { body, symbols, .. } => storage::callable(body, symbols, ordinal),
        }
    }

    fn ty(&self, ordinal: usize) -> Option<SemanticType> {
        match self {
            Self::Body(body) => body.canonical_type(ordinal),
            Self::Initialization(init) => init.canonical_type(ordinal),
            Self::Closure(closure) => {
                let row = closure.body.occurrences.get(ordinal)?;
                let (_, ty) = checked_occurrence_type(
                    &closure.body.structure, row.role, reference::OccurrenceOrdinal(ordinal),
                );
                closure.symbols.resolve_bound_type(closure.project, ty?, &closure.body.boundary.generics)
            }
            Self::ProofTerm { body, symbols, project, .. } => {
                let row = body.occurrences.get(ordinal)?;
                let (_, ty) = checked_occurrence_type(&body.structure, row.role, reference::OccurrenceOrdinal(ordinal));
                symbols.resolve_bound_type(project, ty?, &body.boundary.generics)
            }
        }
    }

    fn flow(&self) -> SemanticFlow {
        match self {
            Self::Body(body) => body.flow(),
            Self::Initialization(init) => init.flow(),
            Self::Closure(closure) => closure.flow(),
            Self::ProofTerm { body, .. } => callable_flow(body),
        }
    }

    fn operands(&self, parent: SemanticNode) -> Option<Vec<SemanticOperand>> {
        let (structure, occurrences) = self.structure();
        let correct = match parent {
            SemanticNode::Block(ordinal) => structure.blocks.get(ordinal).is_some(),
            SemanticNode::Expression(ordinal) => occurrences.get(ordinal)
                .is_some_and(|row| row.role == reference::OccurrenceRole::Expression),
            SemanticNode::Place(ordinal) => occurrences.get(ordinal)
                .is_some_and(|row| row.role == reference::OccurrenceRole::Place),
        };
        correct.then(|| operand_row(structure, parent).to_vec())
    }
}

fn lexical_execution(outer: &SemanticLexicalRoot) -> SemanticExecutionAddress {
    use SemanticExecutionAddress as Address;
    match outer {
        SemanticLexicalRoot::Callable(template) => SemanticExecutionAddress::Callable(template.clone()),
        SemanticLexicalRoot::ModuleInitialization(module) => SemanticExecutionAddress::ModuleInitialization(module.clone()),
        SemanticLexicalRoot::ProofTerm { module, proof, ordinal } => SemanticExecutionAddress::ProofTerm {
            module: module.clone(), proof: proof.clone(), ordinal: *ordinal,
        },
        SemanticLexicalRoot::InstantiatedProofTerm { module, proof, instance, ordinal } =>
            Address::InstantiatedProofTerm { module: module.clone(), proof: proof.clone(), instance: instance.clone(), ordinal: *ordinal },
        SemanticLexicalRoot::ParametricProofTerm { module, proof, template, ordinal } =>
            Address::ParametricProofTerm { module: module.clone(), proof: proof.clone(), template: template.clone(), ordinal: *ordinal },
    }
}

fn capture_fact(
    prepared: &PreparedScalarProject, root: &SemanticExecutionAddress, slot: usize,
    instantiation: Option<&PreparedProofInstance>,
) -> SemanticLookup<SemanticCaptureFact> {
    use SemanticExecutionAddress as Address;
    let proof_term = match root {
        Address::ProofTerm { module, proof, ordinal } =>
            Some(prepared.proof_region(module, proof, *ordinal).map(|(_, region)| region)),
        Address::InstantiatedProofTerm { ordinal, .. } | Address::ParametricProofTerm { ordinal, .. } => {
            let Some(owner) = instantiation else { return SemanticLookup::Unavailable; };
            Some(instantiated_region(owner, *ordinal))
        }
        _ => None,
    };
    if let Some(region) = proof_term {
        return region.bind(|region| {
            let Some(parent) = region.captures.as_ref() else { return SemanticLookup::Absent; };
            let Some(capture) = region.calls.semantic_captures().get(slot) else { return SemanticLookup::Absent; };
            let Some(Some(storage)) = parent.sources.get(slot) else { return SemanticLookup::Unavailable; };
            let Some(ty) = prepared.semantic_modules().resolve_bound_type(
                prepared.project(), &capture.ty, &region.calls.boundary.generics,
            ) else { return SemanticLookup::Unavailable; };
            let ordinal = parent.parent_term;
            let parent_root = match root {
                Address::ProofTerm { module, proof, .. } =>
                    SemanticLexicalRoot::ProofTerm { module: module.clone(), proof: proof.clone(), ordinal },
                Address::InstantiatedProofTerm { module, proof, instance, .. } =>
                    SemanticLexicalRoot::InstantiatedProofTerm { module: module.clone(), proof: proof.clone(), instance: instance.clone(), ordinal },
                Address::ParametricProofTerm { module, proof, template, .. } =>
                    SemanticLexicalRoot::ParametricProofTerm { module: module.clone(), proof: proof.clone(), template: template.clone(), ordinal },
                _ => return SemanticLookup::Unavailable,
            };
            let owner = if parent.closure_path.is_empty() {
                lexical_execution(&parent_root)
            } else { Address::Closure { root: parent_root, path: parent.closure_path.clone() } };
            SemanticLookup::Found(SemanticCaptureFact { owner, storage: storage.clone(), ty })
        });
    }

    let SemanticExecutionAddress::Closure { root: outer, path } = root else {
        return SemanticLookup::Absent;
    };
    let first = lexical_execution(outer);
    let mut value = execution(prepared, &first, instantiation);
    let mut owners = Vec::with_capacity(path.len());
    for site in path {
        let owner = match value {
            SemanticLookup::Found(owner) => owner,
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        };
        value = match &owner {
            Execution::Body(body) => body.closure(*site),
            Execution::Initialization(init) => init.closure(*site),
            Execution::Closure(closure) => closure.closure(*site),
            Execution::ProofTerm { body, symbols, project, .. } => lexical::callable_closure(body, symbols, project, *site),
        }.map(Execution::Closure);
        owners.push(owner);
    }
    let closure = match value {
        SemanticLookup::Found(Execution::Closure(closure)) => closure,
        SemanticLookup::Found(_) | SemanticLookup::Absent => return SemanticLookup::Absent,
        SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
        SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
    };
    let Some(capture) = closure.body.semantic_captures().get(slot) else { return SemanticLookup::Absent; };
    let binding = &capture.identity;
    if let Some(symbol) = closure.symbols.symbol(&binding.source, binding.declaration_span) {
        let Some(ty) = closure.symbols.resolved_type(closure.project, &capture.ty) else {
            return SemanticLookup::Unavailable;
        };
        return SemanticLookup::Found(SemanticCaptureFact {
            owner: SemanticExecutionAddress::ModuleInitialization(symbol.module.clone()),
            storage: SemanticStorageFact::Module(symbol.clone()),
            ty,
        });
    }
    for (depth, owner) in owners.iter().enumerate().rev() {
        let (slot, binders): (_, &[ScalarGenericParameter]) = match owner {
            Execution::Body(body) if &binding.source == body.provenance => (
                storage::lexical_slot(body.prepared, binding), &body.prepared.boundary.generics,
            ),
            Execution::ProofTerm { body, source, .. } if &binding.source == *source => (
                storage::lexical_slot(body, binding), &body.boundary.generics,
            ),
            Execution::Closure(parent) => (
                storage::lexical_slot(parent.body, binding), &parent.body.boundary.generics,
            ),
            Execution::Initialization(init) if binding.source == init.region.source => (
                init.topology.structure.binding_slots.get(&(binding.declaration_span, binding.block_span)).copied().flatten(),
                &[],
            ),
            _ => continue,
        };
        let Some(slot) = slot else { continue; };
        let Some(ty) = closure.symbols.resolve_bound_type(closure.project, &capture.ty, binders) else {
            return SemanticLookup::Unavailable;
        };
        let owner = if depth == 0 { first.clone() } else {
            SemanticExecutionAddress::Closure { root: outer.clone(), path: path[..depth].to_vec() }
        };
        return SemanticLookup::Found(SemanticCaptureFact {
            owner, storage: SemanticStorageFact::Local(slot), ty,
        });
    }
    SemanticLookup::Unavailable
}

fn proof_lexical_capture(
    prepared: &PreparedScalarProject, root: &SemanticExecutionAddress, position: usize,
    instantiation: Option<&PreparedProofInstance>,
) -> SemanticLookup<SemanticCaptureFact> {
    use SemanticExecutionAddress as Address;
    let region = match root {
        Address::ProofTerm { module, proof, ordinal } =>
            prepared.proof_region(module, proof, *ordinal).map(|(_, record)| record),
        Address::InstantiatedProofTerm { ordinal, .. } | Address::ParametricProofTerm { ordinal, .. } => {
            let Some(instantiation) = instantiation else { return SemanticLookup::Unavailable; };
            instantiated_region(instantiation, *ordinal)
        }
        _ => return SemanticLookup::Absent,
    };
    region.bind(|record| {
        let Some(slot) = record.captures.as_ref().and_then(|captures|
            captures.lexical_capture_slots.get(position).copied().flatten())
        else { return SemanticLookup::Absent; };
        capture_fact(prepared, root, slot, instantiation)
    })
}

fn compare_query(
    prepared: &PreparedScalarProject, query: &SemanticQuery,
) -> SemanticLookup<SemanticFact> {
    let instantiation = query.execution_root().and_then(|root| instantiated_owner(prepared, root));
    let instantiation = instantiation.as_deref();
    match query {
        SemanticQuery::ModuleMember { module, name } =>
            prepared.semantic_module_member(module, name).result.map(SemanticFact::MemberType),
        SemanticQuery::ProofAttachments { module, member } =>
            prepared.semantic_modules().module(prepared.project(), module).bind(|_| {
                let ordinals = prepared.proof_attachments(module, member).unwrap_or_default();
                let attached = ordinals.iter().map(|ordinal| Some(super::super::proof::SemanticProofAttachment::from_prepared(
                    prepared.proof_declarations().get(*ordinal)?,
                    prepared.proof_binding_selector(*ordinal)?,
                ))).collect::<Option<Vec<_>>>();
                attached.map_or(SemanticLookup::Unavailable, |attached| SemanticLookup::Found(SemanticFact::ProofAttachments(attached)))
            }),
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
        SemanticQuery::Operation { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| {
                let (structure, occurrences) = body.structure();
                let Some(row) = occurrences.get(*ordinal) else {
                    return SemanticLookup::Absent;
                };
                let Some(ty) = body.ty(*ordinal) else {
                    return SemanticLookup::Unavailable;
                };
                let constant = structure.constants.get(&reference::OccurrenceOrdinal(*ordinal)).cloned();
                SemanticLookup::Found(SemanticFact::Operation { operation: row.operation, ty, constant })
            }),
        SemanticQuery::Invocation { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| body.invocation(*ordinal).map(SemanticFact::Invocation)),
        SemanticQuery::Projection { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| {
                if let Some(projection) = body.projection(*ordinal) {
                    return SemanticLookup::Found(SemanticFact::Projection(projection));
                }
                match body.structure().1.get(*ordinal).map(|row| row.operation) {
                    Some(SemanticOperation::ProjectField | SemanticOperation::FieldPlace
                         | SemanticOperation::ConstructEnum | SemanticOperation::ReadMember) =>
                        SemanticLookup::Unavailable,
                    _ => SemanticLookup::Absent,
                }
            }),
        SemanticQuery::Storage { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| {
                let key = reference::OccurrenceOrdinal(*ordinal);
                if let Some(storage) = body.storage(key) {
                    return SemanticLookup::Found(SemanticFact::Storage(storage.into()));
                }
                match body.structure().1.get(*ordinal).map(|row| row.operation) {
                    Some(SemanticOperation::ReadName | SemanticOperation::ReadMember
                         | SemanticOperation::NamedPlace) => SemanticLookup::Unavailable,
                    _ => SemanticLookup::Absent,
                }
            }),
        SemanticQuery::Operands { root, parent } => execution(prepared, root, instantiation)
            .bind(|body| body.operands(*parent)
                .map_or(SemanticLookup::Absent, |operands| SemanticLookup::Found(SemanticFact::Operands(operands)))),
        SemanticQuery::Flow(root) => execution(prepared, root, instantiation)
            .map(|body| SemanticFact::Flow(body.flow())),
        SemanticQuery::Capture { root, slot } =>
            capture_fact(prepared, root, *slot, instantiation).map(SemanticFact::Capture),
        SemanticQuery::ProofLexicalCapture { root, position } =>
            proof_lexical_capture(prepared, root, *position, instantiation).map(SemanticFact::Capture),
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
