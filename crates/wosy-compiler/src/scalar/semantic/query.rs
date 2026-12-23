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
    TypeLayout { module: SemanticModuleId, ty: SemanticType },
    /// An operation at a snapshot-relative position, not a claim that the
    /// occurrence itself survives a structural edit.
    Operation { root: SemanticExecutionAddress, ordinal: usize },
    OccurrenceLocation { root: SemanticExecutionAddress, ordinal: usize },
    Invocation { root: SemanticExecutionAddress, ordinal: usize },
    SelectedIntegerMode { root: SemanticExecutionAddress, ordinal: usize, type_arguments: Vec<SemanticType> },
    EffectiveIntegerPolicySource,
    SelectedCompoundIntegerMode {
        root: SemanticExecutionAddress, site: super::SemanticAssignmentSite, lane: usize, type_arguments: Vec<SemanticType>,
    },
    Projection { root: SemanticExecutionAddress, ordinal: usize },
    ValueProjection { root: SemanticExecutionAddress, ordinal: usize },
    LiteralField { root: SemanticExecutionAddress, ordinal: usize },
    VariantConstructor { root: SemanticExecutionAddress, ordinal: usize },
    MatchPayload { root: SemanticExecutionAddress, block: usize },
    Storage { root: SemanticExecutionAddress, ordinal: usize },
    Operands { root: SemanticExecutionAddress, parent: SemanticNode },
    Flow(SemanticExecutionAddress),
    Capture { root: SemanticExecutionAddress, slot: usize },
    /// Resolve a lexical position assigned by proof typing to the
    /// existing capture receipt, not to a name or a runtime value.
    ProofLexicalCapture { root: SemanticExecutionAddress, position: usize },
    /// Exact proof membership, including the authoritative empty set.
    ProofAttachments { module: SemanticModuleId, member: String },
    LocalClosureBinding { root: SemanticExecutionAddress, block: usize, item: usize },
    /// Actual prepared projections, not a new traversal of the assignment.
    AssignmentGroup { root: SemanticExecutionAddress, block: usize, item: usize },
    ExpressionAssignment { root: SemanticExecutionAddress, ordinal: usize },
    BindingInstall { root: SemanticExecutionAddress, block: usize, item: usize },
    AllocatorProtocol(SemanticNominalId),
    PublishedOutputs { root: SemanticExecutionAddress, block: usize },
    InitializationDispatch { module: SemanticModuleId, item: usize },
    AnalysisContainer { root: SemanticExecutionAddress, ordinal: usize },
    PackageCallables { project: String, package: String },
    PackageCallableBindings { project: String, package: String },
    GeneratorMaterialization { root: SemanticExecutionAddress, ordinal: usize },
    EffectiveCheckedAccessPolicy,
    CheckedAccessSite { root: SemanticExecutionAddress, occurrence: usize, type_arguments: Vec<SemanticType> },
    CheckedAccessExpressionLeaves(SemanticExecutionAddress),
    AuthoredIndexedPlace { root: SemanticExecutionAddress, ordinal: usize },
    QualifiedArrayField { root: SemanticExecutionAddress, value: usize, type_arguments: Vec<SemanticType> },
    QualifiedArrayFieldValues(SemanticExecutionAddress),
    QualifiedArrayContext { root: SemanticExecutionAddress, producer: usize },
}

impl SemanticQuery {
    fn execution_root(&self) -> Option<&SemanticExecutionAddress> {
        use SemanticQuery as Q;
        match self {
            Q::Operation { root, .. } | Q::OccurrenceLocation { root, .. } | Q::Invocation { root, .. }
            | Q::SelectedIntegerMode { root, .. } | Q::SelectedCompoundIntegerMode { root, .. }
            | Q::Projection { root, .. } | Q::ValueProjection { root, .. } | Q::LiteralField { root, .. }
            | Q::VariantConstructor { root, .. } | Q::MatchPayload { root, .. } | Q::Storage { root, .. }
            | Q::ProofLexicalCapture { root, .. } | Q::Operands { root, .. } | Q::Flow(root) | Q::Capture { root, .. }
            | Q::LocalClosureBinding { root, .. } | Q::AssignmentGroup { root, .. } | Q::ExpressionAssignment { root, .. }
            | Q::BindingInstall { root, .. } | Q::PublishedOutputs { root, .. } | Q::AnalysisContainer { root, .. }
            | Q::QualifiedArrayField { root, .. } | Q::QualifiedArrayContext { root, .. } | Q::QualifiedArrayFieldValues(root) | Q::AuthoredIndexedPlace { root, .. } | Q::GeneratorMaterialization { root, .. } | Q::CheckedAccessSite { root, .. } | Q::CheckedAccessExpressionLeaves(root) => Some(root),
            _ => None,
        }
    }

    fn exact_module(&self) -> Option<&SemanticModuleId> {
        use SemanticQuery as Q;
        let Some(root) = self.execution_root() else {
            return match self {
            Q::OrdinaryBody(body) | Q::CallableTemplates(body) => Some(&body.module),
            Q::ModuleMember { module, .. } | Q::ModuleInitialization(module) | Q::InitializationSteps(module)
            | Q::NamespaceTarget { module, .. } | Q::TargetLayout(module) | Q::TypeLayout { module, .. }
            | Q::InitializationDispatch { module, .. } | Q::ProofAttachments { module, .. } => Some(module),
            Q::AllocatorProtocol(id) | Q::NominalDefinition(id) | Q::NominalLayout(id) => Some(&id.module),
            Q::PackageCallables { .. } | Q::PackageCallableBindings { .. } | Q::EffectiveIntegerPolicySource | Q::EffectiveCheckedAccessPolicy => None,
                _ => None,
            };
        };
        Some(match root {
            SemanticExecutionAddress::Callable(template) |
            SemanticExecutionAddress::Closure { root: SemanticLexicalRoot::Callable(template), .. } => &template.function.module,
            SemanticExecutionAddress::ModuleInitialization(module) |
            SemanticExecutionAddress::Closure { root: SemanticLexicalRoot::ModuleInitialization(module), .. } => module,
            SemanticExecutionAddress::External(symbol) => &symbol.module,
            SemanticExecutionAddress::ProofTerm { module, .. }
            | SemanticExecutionAddress::InstantiatedProofTerm { module, .. }
            | SemanticExecutionAddress::ParametricProofTerm { module, .. }
            | SemanticExecutionAddress::Closure {
                root: SemanticLexicalRoot::ProofTerm { module, .. }
                    | SemanticLexicalRoot::InstantiatedProofTerm { module, .. }
                    | SemanticLexicalRoot::ParametricProofTerm { module, .. }, ..
            } => module,
        })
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
    /// Exact ABI declaration with no Wosy implementation body.
    External(SemanticSymbolId),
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
    TypeLayout(ScalarLayout),
    Operation { operation: SemanticOperation, ty: SemanticType, constant: Option<SemanticConstant> },
    Invocation(SemanticInvocation),
    SelectedIntegerMode(SemanticInstanceId),
    EffectiveIntegerPolicySource(wosy_syntax::SourceIdentity),
    Projection(SemanticProjection),
    Storage(SemanticStorageFact),
    Operands(Vec<SemanticOperand>),
    Flow(SemanticFlow),
    Capture(SemanticCaptureFact),
    ProofAttachments(Vec<super::super::proof::SemanticProofAttachment>),
    LocalClosureBinding { slot: SemanticLocalSlot, signature: SemanticType },
    AssignmentGroup(SemanticAssignment),
    ExpressionAssignment(SemanticExpressionAssignment),
    BindingInstall(SemanticBindingInstall),
    AllocatorProtocol(SemanticAllocatorProtocol),
    PublishedOutputs(Vec<SemanticPublishedOutput>),
    OccurrenceLocation(wosy_syntax::SourceSpan),
    MatchPayload(Vec<SemanticLocalSlot>),
    InitializationDispatch(Option<SemanticModuleId>),
    PackageCallables(Vec<SemanticBodyId>),
    PackageCallableBindings(Vec<(SemanticSymbolId, SemanticType)>),
    AnalysisContainer(AnalysisContainer),
    GeneratorMaterialization { block: usize, item: usize },
    EffectiveCheckedAccessPolicy(SemanticCheckedAccessPolicy),
    CheckedAccessSite(SemanticCheckedAccessSite),
    CheckedAccessExpressionLeaves(Vec<usize>),
    AuthoredIndexedPlace(SemanticAuthoredIndexedPlace),
    QualifiedArrayField(SemanticQualifiedArrayField),
    QualifiedArrayFieldValues(Vec<usize>),
    QualifiedArrayContext { authored_initializer: usize },
}

/// The exact ordinary source role that traverses an indexed place.
/// This describes authored syntax; it does not assert that a target emits
/// physical storage or that a selected std guard has run.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticAuthoredIndexUse {
    IndexedRead { expression: usize },
    IndexedCall { expression: usize },
    CheckedAddress { expression: usize },
    BlockAssignment { block: usize, item: usize, destination: usize },
    ExpressionAssignment { expression: usize, destination: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticAuthoredIndexedPlace {
    pub outer_place: usize,
    pub origin: SemanticAuthoredIndexUse,
}

/// A contextual runtime-array field uses the authored qualifier at
/// this exact initializer occurrence. No backing/region/lifetime is implied.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticQualifiedArrayField {
    pub authored_initializer: usize,
    pub literal: usize,
    pub position: usize,
    pub allocator: SemanticNode,
    pub allocator_type: SemanticType,
    pub projection: SemanticProjection,
    pub element: SemanticType,
    pub widened_length: Option<u64>,
    pub existing_runtime_value: bool,
}

/// A guard demanded by this exact prepared place, independent of its
/// current dynamic arrival and of any Build or Check verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum SemanticCheckedAccessSite {
    NonNull { pointer: SemanticNode },
    ArrayLengthNonNull { pointer: SemanticNode },
    MatchNonNull { pointer: SemanticNode },
    AllocatorNonNull { pointer: SemanticNode, acquisition: SemanticFlowPoint },
    RuntimeExtent { base: SemanticNode, index: SemanticNode },
    FixedAuthoredExtent { base: SemanticNode, index: SemanticNode, length: u64, author: SemanticAuthoredIndexedPlace },
    FixedValueFieldExtent { projection: usize, position: usize, index: SemanticNode, length: u64 },
}

impl SemanticCheckedAccessSite {
    pub fn continuation(self, occurrence: usize) -> SemanticFlowPoint {
        let place = SemanticNode::Place(occurrence);
        match self {
            Self::NonNull { .. } => SemanticFlowPoint::Execute(place),
            Self::AllocatorNonNull { acquisition, .. } => acquisition,
            Self::ArrayLengthNonNull { .. } => SemanticFlowPoint::Execute(SemanticNode::Expression(occurrence)),
            Self::RuntimeExtent { .. } | Self::FixedAuthoredExtent { .. } => SemanticFlowPoint::Leave(place),
            Self::FixedValueFieldExtent { .. } | Self::MatchNonNull { .. } => SemanticFlowPoint::Leave(SemanticNode::Expression(occurrence)),
        }
    }

    pub fn target(self, policy: SemanticCheckedAccessPolicy) -> SemanticInstanceId {
        match self {
            Self::NonNull { .. } | Self::ArrayLengthNonNull { .. } | Self::MatchNonNull { .. } | Self::AllocatorNonNull { .. } => policy.non_null,
            Self::RuntimeExtent { .. } | Self::FixedAuthoredExtent { .. } | Self::FixedValueFieldExtent { .. } => policy.in_extent,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticCheckedAccessPolicy {
    pub source: wosy_syntax::SourceIdentity,
    pub non_null: SemanticInstanceId,
    pub in_extent: SemanticInstanceId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticPublishedOutput {
    pub position: usize,
    pub producer: SemanticNode,
    pub projection: usize,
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
    check_only: bool,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SemanticReads {
    rows: BTreeMap<SemanticQuery, SemanticLookup<SemanticFact>>,
}

impl<'a> SemanticQuerySession<'a> {
    pub(in crate::scalar) fn new(prepared: &'a PreparedScalarProject) -> Self {
        Self { prepared, receipts: SemanticReads::default(), check_only: false }
    }

    pub(in crate::scalar) fn begin_check(&mut self) -> bool {
        !std::mem::replace(&mut self.check_only, true)
    }

    pub(in crate::scalar) fn is_check_only(&self) -> bool { self.check_only }

    pub(in crate::scalar) fn drain(&mut self) -> SemanticReads { std::mem::take(&mut self.receipts) }

    fn query_in_scope(&self, query: &SemanticQuery) -> SemanticLookup<SemanticFact> {
        let check = self.check_only.then(|| self.prepared.check_integer_policies()).flatten();
        let extension = check.and_then(|policies| query.exact_module().and_then(|module| policies.lookup(module)));
        let prepared = extension.as_deref().unwrap_or(self.prepared);
        if matches!(query, SemanticQuery::SelectedIntegerMode { .. } | SemanticQuery::SelectedCompoundIntegerMode { .. }) {
            if let Some(policies) = check {
                return integer_policy_request(prepared, query).bind(|mode| {
                    if mode.is_shift() && (extension.is_some()
                        || query.exact_module().is_some_and(|module| self.prepared.is_runtime_policy_module(module)))
                    {
                        // The typed companion owns the implementation of
                        // the selected policy. Its own shift is mechanical.
                        return SemanticLookup::Absent;
                    }
                    self.prepared.integer_mode_binding(&mode).map(|binding| binding.instance.clone())
                        .or_else(|| policies.resolve(&mode))
                        .map_or(SemanticLookup::Unavailable, |instance|
                            SemanticLookup::Found(SemanticFact::SelectedIntegerMode(instance)))
                });
            }
        }
        compare_query(prepared, query)
    }

    pub fn read(&mut self, query: SemanticQuery) -> SemanticLookup<SemanticFact> {
        if let Some(previous) = self.receipts.rows.get(&query) {
            return previous.clone();
        }
        let fact = self.query_in_scope(&query);
        if self.check_only && matches!(query, SemanticQuery::SelectedIntegerMode { .. } | SemanticQuery::SelectedCompoundIntegerMode { .. }) {
            if let SemanticLookup::Found(SemanticFact::SelectedIntegerMode(instance)) = &fact {
                if self.prepared.check_integer_policies().is_some_and(|scope| scope.lookup(&instance.template.function.module).is_some()) {
                    self.read(SemanticQuery::EffectiveIntegerPolicySource);
                }
            }
        }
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
    let owner = match root {
        Address::InstantiatedProofTerm { module, proof, instance, .. } |
        Address::Closure { root: SemanticLexicalRoot::InstantiatedProofTerm { module, proof, instance, .. }, .. } =>
            prepared.instantiated_proof_region_owner(module, proof, instance),
        Address::ParametricProofTerm { module, proof, template, .. }
        | Address::Closure { root: SemanticLexicalRoot::ParametricProofTerm { module, proof, template, .. }, .. } =>
            prepared.parametric_proof_region_owner(module, proof, template),
        _ => None,
    }?;
    owner.matches_prepared(prepared).then_some(owner)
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
        Address::External(_) => SemanticLookup::Absent,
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
            Address::External(_) => return SemanticLookup::Absent,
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

    fn location(&self, prepared: &PreparedScalarProject, address: &SemanticExecutionAddress, ordinal: usize) -> Option<wosy_syntax::SourceSpan> {
        let (_, occurrences) = self.structure();
        let occurrence = occurrences.get(ordinal)?;
        let source = match self {
            Self::Body(body) => body.provenance,
            Self::Initialization(init) => &init.region.source,
            Self::ProofTerm { source, .. } => source,
            Self::Closure(_) => {
                let source = match address {
                SemanticExecutionAddress::Closure { root: SemanticLexicalRoot::Callable(template), .. } =>
                    template_body(prepared, template).map(|body| body.provenance.clone()),
                SemanticExecutionAddress::Closure { root: SemanticLexicalRoot::ModuleInitialization(module), .. } =>
                    prepared.semantic_initialization(module).result.map(|init| init.region.source.clone()),
                _ => SemanticLookup::Absent,
            };
                let SemanticLookup::Found(source) = source else { return None; };
                return prepared.authored_occurrence_location(&source, occurrence.span);
            }
        };
        prepared.authored_occurrence_location(source, occurrence.span)
    }

    fn local_closure_binding(&self, block: usize, item: usize) -> SemanticLookup<SemanticFact> {
        let (structure, occurrences) = self.structure();
        let site = SemanticClosureSite::LocalFunction { block, item };
        if lexical::site_span(structure, occurrences, site).is_none() { return SemanticLookup::Absent; }
        let slot = SemanticLocalSlot::Item { block, item, slot: 0 };
        if !structure.binding_slots.values().any(|found| *found == Some(slot)) {
            return SemanticLookup::Unavailable;
        }
        let (closure, binders): (_, &[ScalarGenericParameter]) = match self {
            Self::Body(body) => (body.closure(site), &body.prepared.boundary.generics),
            Self::Initialization(init) => (init.closure(site), &[]),
            Self::Closure(parent) => (parent.closure(site), &parent.body.boundary.generics),
            Self::ProofTerm { body, symbols, project, .. } =>
                (lexical::callable_closure(body, symbols, project, site), &body.boundary.generics),
        };
        closure.and_then(|closure| {
            let boundary = &closure.body.boundary;
            let resolve = |ty| closure.symbols.resolve_bound_type(closure.project, ty, binders);
            let parameters = boundary.parameters.iter().map(|slot| resolve(&slot.ty)).collect::<Option<Vec<_>>>()?;
            let outputs = boundary.results.iter().map(|slot| resolve(&slot.ty)).collect::<Option<Vec<_>>>()?;
            Some(SemanticFact::LocalClosureBinding { slot, signature: SemanticType::Callable { outputs, parameters } })
        })
    }

    fn published_outputs(&self, block: usize) -> SemanticLookup<Vec<SemanticPublishedOutput>> {
        let (structure, _) = self.structure();
        let Some(region) = structure.blocks.get(block) else { return SemanticLookup::Absent; };
        let mut outputs = region.final_outputs().collect::<Vec<_>>();
        outputs.sort_unstable_by_key(|row| row.output);
        if outputs.windows(2).any(|pair| pair[0].output == pair[1].output) {
            return SemanticLookup::Unavailable;
        }
        let mut projection = BTreeMap::new();
        let result = outputs.into_iter().map(|row| {
            // The Prepare region repeats a single tail occurrence for a
            // projected output tuple. Multiple authored expressions instead
            // have distinct occurrences, each with its own primary output.
            let position = projection.entry(row.expression.0).or_insert(0);
            let fact = SemanticPublishedOutput {
                position: row.output,
                producer: SemanticNode::Expression(row.expression.0),
                projection: *position,
            };
            *position += 1;
            fact
        }).collect();
        SemanticLookup::Found(result)
    }

    fn binding_install(&self, block: usize, item: usize) -> SemanticLookup<SemanticBindingInstall> {
        let (structure, _) = self.structure();
        let Some(region) = structure.blocks.get(block) else { return SemanticLookup::Absent; };
        let Some(row) = region.items.iter().find(|row| row.position == item) else {
            return SemanticLookup::Absent;
        };
        let control::BlockItemKind::Binding(binding) = &row.kind else { return SemanticLookup::Absent; };
        let (symbols, project, binders): (_, _, &[ScalarGenericParameter]) = match self {
            Self::Body(body) => (body.symbols, body.project, &body.prepared.boundary.generics),
            Self::Closure(body) => (body.symbols, body.project, &body.body.boundary.generics),
            Self::Initialization(init) => (init.symbols, init.project, &[]),
            Self::ProofTerm { body, symbols, project, .. } => (*symbols, *project, &body.boundary.generics),
        };
        let receivers = binding.receivers().iter().map(|slot| {
            let storage = match self {
                Self::Initialization(init) if block == structure.root.0 => symbols
                    .symbol(&init.region.source, slot.span).cloned().map(SemanticStorageFact::Module),
                _ => structure.binding_slots.get(&(slot.span, region.span)).copied().flatten()
                    .map(SemanticStorageFact::Local),
            }?;
            let ty = symbols.resolve_bound_type(project, &slot.ty, binders)?;
            let key = (reference::OccurrenceParent::Block(reference::BlockOrdinal(block)),
                SemanticOperandRole::BindingAllocator { item, position: slot.position });
            let allocator = match structure.edges.get(&key) {
                Some(reference::OccurrenceNode::Expression(ordinal)) =>
                    Some(SemanticNode::Expression(ordinal.0)),
                Some(_) => return None,
                None => None,
            };
            Some(SemanticBindingReceiver { position: slot.position, storage, ty, allocator })
        }).collect::<Option<Vec<_>>>();
        let Some(receivers) = receivers else { return SemanticLookup::Unavailable; };
        SemanticLookup::Found(SemanticBindingInstall {
            receivers,
            initialization: SemanticBindingStep::from_prepared(&binding.initialization),
            materialization: SemanticMaterialization::from_prepared(binding.materialization),
        })
    }

    fn assignment_group(&self, block: usize, item: usize) -> SemanticLookup<SemanticAssignment> {
        let key = (reference::BlockOrdinal(block), item);
        let group = match self {
            Self::Body(body) => body.prepared.assignments.get(&key),
            Self::Initialization(init) => init.topology.assignments.get(&key),
            Self::Closure(closure) => closure.body.assignments.get(&key),
            Self::ProofTerm { body, .. } => body.assignments.get(&key),
        };
        group.map(SemanticAssignment::from_group).map_or(SemanticLookup::Absent, SemanticLookup::Found)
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

    fn ordinary_qualified_value(&self, ordinal: usize) -> bool {
        let key = reference::OccurrenceOrdinal(ordinal);
        let is_module_value = |body: &reference::FunctionCallSites| matches!(
            body.semantic_member(key), Some(reference::PreparedMemberIdentity::QualifiedModuleValue(_)));
        match self {
            Self::Body(body) => is_module_value(body.prepared),
            Self::Initialization(init) => matches!(
                init.topology.identities.members.get(&key), Some(control::InitializationMember::Module { .. })),
            Self::Closure(closure) => is_module_value(closure.body),
            Self::ProofTerm { body, .. } => is_module_value(body),
        }
    }

    fn variant_constructor(&self, ordinal: usize) -> Option<SemanticProjection> {
        let key = reference::OccurrenceOrdinal(ordinal);
        let from_body = |body: &reference::FunctionCallSites, symbols, project| {
            if let Some((id, tag)) = body.structure.enum_constructors.get(&key) {
                return projection::variant(symbols, project, id, *tag);
            }
            let reference::PreparedMemberIdentity::Enumeration { id, tag } = body.semantic_member(key)?
                else { return None; };
            projection::variant(symbols, project, id, *tag)
        };
        match self {
            Self::Body(body) => from_body(body.prepared, body.symbols, body.project),
            Self::Initialization(init) => {
                if let Some((id, tag)) = init.topology.structure.enum_constructors.get(&key) {
                    return projection::variant(init.symbols, init.project, id, *tag);
                }
                // Initialization has its own checked enum member descriptor.
                match projection::initialization(init, ordinal)? {
                    value @ SemanticProjection::Variant { .. } => Some(value),
                    _ => None,
                }
            }
            Self::Closure(closure) => from_body(closure.body, closure.symbols, closure.project),
            Self::ProofTerm { body, symbols, project, .. } => from_body(body, symbols, project),
        }
    }

    fn match_payload(&self, block: usize) -> Option<Vec<SemanticLocalSlot>> {
        let (structure, _) = self.structure();
        structure.blocks.get(block)?;
        let mut slots = structure.binding_slots.values().filter_map(|entry| match entry {
            Some(slot @ SemanticLocalSlot::Pattern { block: owner, .. }) if *owner == block => Some(*slot),
            _ => None,
        }).collect::<Vec<_>>();
        slots.sort_unstable();
        slots.dedup();
        Some(slots)
    }

    fn literal_field(&self, ordinal: usize) -> Option<SemanticProjection> {
        let id = self.structure().0.literal_fields.get(&reference::OccurrenceOrdinal(ordinal))?;
        match self {
            Self::Body(body) => projection::field(body.symbols, body.project, id),
            Self::Initialization(init) => projection::field(init.symbols, init.project, id),
            Self::Closure(closure) => projection::field(closure.symbols, closure.project, id),
            Self::ProofTerm { symbols, project, .. } => projection::field(symbols, project, id),
        }
    }

    fn value_projection(&self, ordinal: usize) -> Option<SemanticProjection> {
        match self {
            Self::Body(body) => projection::callable_value(body.prepared, body.symbols, body.project, ordinal),
            Self::Initialization(init) => projection::initialization_value(init, ordinal),
            Self::Closure(closure) =>
                projection::callable_value(closure.body, closure.symbols, closure.project, ordinal),
            Self::ProofTerm { body, symbols, project, .. } => projection::callable_value(body, symbols, project, ordinal),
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

    fn qualified_array_field(
        &self, prepared: &PreparedScalarProject, value: usize, arguments: &[SemanticType],
    ) -> SemanticLookup<SemanticQualifiedArrayField> {
        let (structure, occurrences) = self.structure();
        if occurrences.get(value).is_none() { return SemanticLookup::Unavailable; }
        let Some(authored_initializer) = super::qualified_array_context(structure, occurrences).get(&value)
            else { return SemanticLookup::Absent; };
        let Some(authored_initializer) = *authored_initializer else { return SemanticLookup::Unavailable; };
        let Some(Some((literal, position, allocator))) = super::qualified_array_fields(structure).get(&authored_initializer).copied()
            else { return SemanticLookup::Unavailable; };
        if occurrences.get(literal).is_none_or(|row| row.operation != SemanticOperation::ConstructStruct) {
            return SemanticLookup::Unavailable;
        }
        let Some(projection @ SemanticProjection::Field { bits: None, raw_receiver: false, .. }) =
            self.literal_field(authored_initializer) else { return SemanticLookup::Unavailable; };
        let SemanticProjection::Field { owner, name, .. } = &projection else { unreachable!() };
        let SemanticLookup::Found(SemanticDefinition::Struct { fields, .. }) = prepared.semantic_definition(owner)
            else { return SemanticLookup::Unavailable; };
        let Some(SemanticType::RuntimeArray { element }) = fields.into_iter()
            .find(|field| &field.name == name).and_then(|field| field.ty.substitute_arguments(arguments))
            else { return SemanticLookup::Unavailable; };
        let Some(allocator_type) = self.ty(allocator).and_then(|ty| ty.substitute_arguments(arguments))
            else { return SemanticLookup::Unavailable; };
        let callable_owner = match &allocator_type { SemanticType::CheckedReference { inner, .. } => inner.as_ref(), ty => ty };
        let SemanticType::Struct { module, name } = callable_owner else { return SemanticLookup::Unavailable; };
        let owner = SemanticNominalId { module: module.clone(), name: name.clone(), kind: super::SemanticNominalKind::Struct };
        if !matches!(prepared.semantic_allocator_protocol(&owner), SemanticLookup::Found(_)) {
            return SemanticLookup::Unavailable;
        }
        let widened_length = super::qualified_fixed_widening(structure, occurrences, value);
        if let Some(length) = widened_length {
            if occurrences.get(value).is_some_and(|row| row.operation == SemanticOperation::InvokeName) {
                let SemanticLookup::Found(call) = self.invocation(value) else { return SemanticLookup::Unavailable; };
                if matches!(call.target, SemanticInvocationTarget::Core(_) | SemanticInvocationTarget::Indirect)
                    || !matches!(call.signature.outputs.as_slice(), [ty]
                        if matches!(ty.substitute_arguments(arguments), Some(SemanticType::Array { element: source, length: output })
                            if source == element && output == length))
                {
                    return SemanticLookup::Unavailable;
                }
            }
        }
        let existing_runtime_value = occurrences.get(value).is_some_and(|row| row.operation == SemanticOperation::ReadName)
            && matches!(self.ty(value).and_then(|ty| ty.substitute_arguments(arguments)),
                Some(SemanticType::RuntimeArray { element: source }) if source == element);
        SemanticLookup::Found(SemanticQualifiedArrayField { authored_initializer, literal, position, allocator: SemanticNode::Expression(allocator),
            allocator_type, projection, element: *element, widened_length,
            existing_runtime_value })
    }

    fn checked_access_site(
        &self, prepared: &PreparedScalarProject, ordinal: usize, arguments: &[SemanticType],
    ) -> SemanticLookup<SemanticCheckedAccessSite> {
        use SemanticCheckedAccessSite as Access;
        use SemanticOperation as Op;
        let (structure, occurrences) = self.structure();
        if let Some(producer) = super::value_field_indices(structure).get(&ordinal) {
            let Some((projection, position)) = *producer else { return SemanticLookup::Unavailable; };
            let Some(SemanticProjection::Field { owner, name, bits: None, raw_receiver: false }) =
                self.value_projection(projection) else { return SemanticLookup::Unavailable; };
            let SemanticLookup::Found(SemanticDefinition::Struct { fields, .. }) = prepared.semantic_definition(&owner)
                else { return SemanticLookup::Unavailable; };
            let Some(field) = fields.into_iter().find(|field| field.name == name)
                .and_then(|field| field.ty.substitute_arguments(arguments)) else { return SemanticLookup::Unavailable; };
            let mut array = &field;
            for _ in 0..position {
                let SemanticType::Array { element, .. } = array else { return SemanticLookup::Unavailable; };
                array = element;
            }
            let SemanticType::Array { length, .. } = array else { return SemanticLookup::Unavailable; };
            if self.ty(ordinal).and_then(|ty| ty.substitute_arguments(arguments))
                != Some(SemanticType::Primitive(SemanticPrimitive::U64))
            { return SemanticLookup::Unavailable; }
            return SemanticLookup::Found(Access::FixedValueFieldExtent {
                projection, position, index: SemanticNode::Expression(ordinal), length: *length,
            });
        }
        if super::match_scrutinees(structure).contains(&ordinal) {
            let pointer = SemanticNode::Expression(ordinal);
            return match self.ty(ordinal).and_then(|ty| ty.substitute_arguments(arguments)) {
                Some(SemanticType::CheckedReference { inner, .. }) if matches!(inner.as_ref(), SemanticType::Enum { .. }) =>
                    SemanticLookup::Found(Access::MatchNonNull { pointer }),
                Some(SemanticType::Enum { .. }) => SemanticLookup::Absent,
                _ => SemanticLookup::Unavailable,
            };
        }
        if (occurrences.get(ordinal).is_some_and(|row| matches!(row.operation, Op::GenerateArray | Op::ConstructArray))
            || super::qualified_fixed_widening(structure, occurrences, ordinal).is_some())
            && super::qualified_array_context(structure, occurrences).contains_key(&ordinal)
        {
            return self.qualified_array_field(prepared, ordinal, arguments).bind(|field| match field.allocator_type {
                SemanticType::CheckedReference { .. } => SemanticLookup::Found(Access::AllocatorNonNull {
                    pointer: field.allocator, acquisition: SemanticFlowPoint::MaterializeQualifiedArray { value: ordinal },
                }),
                SemanticType::Struct { .. } => SemanticLookup::Absent,
                _ => SemanticLookup::Unavailable,
            });
        }
        if let Some(entry) = super::binding_allocator_sites(structure).get(&ordinal) {
            let Some((block, item, position)) = *entry else { return SemanticLookup::Unavailable; };
            let pointer = SemanticNode::Expression(ordinal);
            return self.binding_install(block, item).bind(|binding| {
                let Some(receiver) = binding.receivers.iter().find(|receiver| receiver.position == position)
                    else { return SemanticLookup::Unavailable; };
                if receiver.allocator != Some(pointer) { return SemanticLookup::Unavailable; }
                match self.ty(ordinal).and_then(|ty| ty.substitute_arguments(arguments)) {
                    Some(SemanticType::CheckedReference { inner, .. }) if matches!(inner.as_ref(), SemanticType::Struct { .. }) => (),
                    Some(SemanticType::Struct { .. }) => return SemanticLookup::Absent,
                    _ => return SemanticLookup::Unavailable,
                }
                let acquisition = match (binding.materialization, binding.initialization) {
                    (super::SemanticMaterialization::BeforeInitializer, _) =>
                        SemanticFlowPoint::MaterializeBinding { block, item },
                    (super::SemanticMaterialization::GeneratedArray, super::SemanticBindingStep::Values { primary, .. }) =>
                        SemanticFlowPoint::MaterializeGenerator { occurrence: primary },
                    // Placement outside these explicit acquisition stages is
                    // not an authorized physical allocation site.
                    _ => return SemanticLookup::Unavailable,
                };
                SemanticLookup::Found(Access::AllocatorNonNull { pointer, acquisition })
            });
        }
        if let Some(row) = occurrences.get(ordinal).filter(|row| row.role == reference::OccurrenceRole::Expression) {
            if !matches!(row.operation, Op::InvokeName | Op::InvokePlace) { return SemanticLookup::Absent; }
            return self.invocation(ordinal).bind(|call| {
                if call.target != SemanticInvocationTarget::Core(CoreOperationId::ArrayLen) {
                    return SemanticLookup::Absent;
                }
                let Some(operands) = self.operands(SemanticNode::Expression(ordinal)) else { return SemanticLookup::Unavailable; };
                let Some(pointer @ SemanticNode::Expression(producer)) = operands.iter()
                    .find(|operand| operand.role == SemanticOperandRole::CallArgument(0)).map(|operand| operand.child)
                    else { return SemanticLookup::Unavailable; };
                let Some(operation) = occurrences.get(producer) else { return SemanticLookup::Unavailable; };
                if matches!(operation.operation, Op::CheckedAddress(_)) { return SemanticLookup::Absent; }
                // Ordinary ArrayLen checks the evaluated reference (but
                // omits the guard for a direct checked-address operand).
                match self.ty(producer).and_then(|ty| ty.substitute_arguments(arguments)) {
                    Some(SemanticType::CheckedReference { inner, .. }) if matches!(inner.as_ref(),
                        SemanticType::Array { .. } | SemanticType::RuntimeArray { .. }) =>
                        SemanticLookup::Found(Access::ArrayLengthNonNull { pointer }),
                    _ => SemanticLookup::Unavailable,
                }
            });
        }
        let Some(row) = occurrences.get(ordinal).filter(|row|
            row.role == reference::OccurrenceRole::Place) else { return SemanticLookup::Absent; };
        if !matches!(row.operation, Op::IndexedPlace | Op::IndirectPlace { explicit_raw: false }) {
            return SemanticLookup::Absent;
        }
        let Some(operands) = self.operands(SemanticNode::Place(ordinal)) else { return SemanticLookup::Unavailable; };
        let source = |role| operands.iter().find(|operand| operand.role == role).map(|operand| operand.child);
        let number = |node| match node {
            SemanticNode::Expression(ordinal) | SemanticNode::Place(ordinal) => Some(ordinal),
            _ => None,
        };
        let ty = |node| self.ty(number(node)?).and_then(|ty| ty.substitute_arguments(arguments));
        match row.operation {
            Op::IndexedPlace => {
                let (Some(base), Some(index)) = (source(SemanticOperandRole::PlaceBase), source(SemanticOperandRole::PlaceIndex))
                    else { return SemanticLookup::Unavailable; };
                match ty(base) {
                    Some(SemanticType::RuntimeArray { .. }) => {
                        if ty(index) != Some(SemanticType::Primitive(SemanticPrimitive::U64)) { return SemanticLookup::Unavailable; }
                        SemanticLookup::Found(Access::RuntimeExtent { base, index })
                    }
                    Some(SemanticType::Array { length, .. }) => {
                        // Indexed read/call/address and assignments use the
                        // same authored PlaceBase chain. Internal GEPs, raw
                        // address formations, and bare place inspection do not.
                        match super::authored_indexed_places(structure, occurrences).get(&ordinal) {
                            Some(Some(author)) if ty(index) == Some(SemanticType::Primitive(SemanticPrimitive::U64)) =>
                                SemanticLookup::Found(Access::FixedAuthoredExtent {
                                    base, index, length, author: *author,
                                }),
                            Some(_) => SemanticLookup::Unavailable,
                            None => SemanticLookup::Absent,
                        }
                    }
                    Some(_) => SemanticLookup::Absent,
                    None => SemanticLookup::Unavailable,
                }
            }
            Op::IndirectPlace { explicit_raw: false } => {
                let Some(pointer @ SemanticNode::Expression(ordinal)) = source(SemanticOperandRole::DereferencePointer)
                    else { return SemanticLookup::Unavailable; };
                let Some(producer) = occurrences.get(ordinal) else { return SemanticLookup::Unavailable; };
                if !matches!(producer.operation, Op::ReadName | Op::InvokeName | Op::InvokePlace) {
                    return SemanticLookup::Absent;
                }
                match ty(pointer) {
                    Some(SemanticType::CheckedReference { .. }) => SemanticLookup::Found(Access::NonNull { pointer }),
                    Some(_) => SemanticLookup::Absent,
                    None => SemanticLookup::Unavailable,
                }
            }
            _ => SemanticLookup::Absent,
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

fn normalized_type_layout(
    prepared: &PreparedScalarProject, target: ScalarTargetLayout, ty: &SemanticType,
) -> Option<ScalarLayout> {
    use SemanticPrimitive as P;
    Some(match ty {
        SemanticType::Primitive(primitive) => super::super::primitive_layout_for_query(&match primitive {
            P::Unit => ScalarType::Unit, P::Bool => ScalarType::Bool, P::I8 => ScalarType::I8,
            P::I16 => ScalarType::I16, P::I32 => ScalarType::I32, P::I64 => ScalarType::I64,
            P::I128 => ScalarType::I128, P::U8 => ScalarType::U8, P::U16 => ScalarType::U16,
            P::U32 => ScalarType::U32, P::U64 => ScalarType::U64, P::U128 => ScalarType::U128,
            P::F32 => ScalarType::F32, P::F64 => ScalarType::F64, P::Char => ScalarType::Char,
            P::ArtifactId => ScalarType::ArtifactId, P::StorageRegion => ScalarType::StorageRegion,
        }, target)?,
        SemanticType::RawPointer(_) | SemanticType::CheckedReference { .. } =>
            ScalarLayout { size: target.pointer_size, alignment: target.pointer_alignment },
        SemanticType::Callable { .. } => super::super::callable_descriptor_layout(target),
        SemanticType::RuntimeArray { .. } => super::super::runtime_array_descriptor_layout(target),
        SemanticType::Array { element, length } => {
            let element = normalized_type_layout(prepared, target, element)?;
            ScalarLayout { size: element.size.checked_mul(*length)?, alignment: element.alignment }
        }
        SemanticType::Struct { module, name } | SemanticType::Enum { module, name } => {
            let kind = if matches!(ty, SemanticType::Struct { .. }) {
                SemanticNominalKind::Struct
            } else { SemanticNominalKind::Enum };
            let id = SemanticNominalId { module: module.clone(), name: name.clone(), kind };
            match prepared.semantic_layout(&id) {
                SemanticLookup::Found(SemanticLayout::Struct { target: given, layout: Some(layout), .. }
                    | SemanticLayout::Enum { target: given, layout, .. }) if given == target => layout,
                _ => return None,
            }
        }
        SemanticType::TypeParameter(_) => return None,
    })
}

/// Request resolved in the exact caller, independent of how the selected
/// authored mode is materialized. Both Build-common and check-only lookups
/// must use this same typed authority.
pub(in crate::scalar) fn integer_policy_request(
    prepared: &PreparedScalarProject, query: &SemanticQuery,
) -> SemanticLookup<super::super::integer_mode_policy::ModeHelper> {
    let instantiation = query.execution_root().and_then(|root| instantiated_owner(prepared, root));
    let instantiation = instantiation.as_deref();
    match query {
        SemanticQuery::SelectedIntegerMode { root, ordinal, type_arguments } => execution(prepared, root, instantiation)
            .bind(|body| {
                let (_, occurrences) = body.structure();
                let Some(row) = occurrences.get(*ordinal) else { return SemanticLookup::Absent; };
                use super::super::integer_mode_policy::{binary_policy, ModeHelper};
                let SemanticOperation::Binary(operator) = row.operation else { return SemanticLookup::Absent; };
                let Some((kind, mode)) = binary_policy(operator) else { return SemanticLookup::Absent; };
                let Some(operand) = body.ty(*ordinal).and_then(|ty| ty.substitute_arguments(type_arguments))
                    else { return SemanticLookup::Unavailable; };
                let SemanticType::Primitive(operand) = operand else { return SemanticLookup::Absent; };
                let Some(request) = ModeHelper::prepared(operand, kind, mode) else { return SemanticLookup::Absent; };
                SemanticLookup::Found(request)
            }),
        SemanticQuery::SelectedCompoundIntegerMode { root, site, lane, type_arguments } => execution(prepared, root, instantiation)
            .bind(|body| {
                use super::SemanticAssignmentSite;
                use super::super::integer_mode_policy::{binary_policy, ModeHelper};
                let (operator, destination) = match *site {
                    SemanticAssignmentSite::Expression { occurrence } => {
                        let Some(assignment) = body.structure().0.expression_assignments.get(&reference::OccurrenceOrdinal(occurrence))
                            else { return SemanticLookup::Absent; };
                        (assignment.compound, assignment.destinations.get(*lane).copied())
                    }
                    SemanticAssignmentSite::Block { block, item } => match body.assignment_group(block, item) {
                        SemanticLookup::Found(assignment) => (assignment.compound, assignment.destinations.get(*lane).copied()),
                        SemanticLookup::Absent => return SemanticLookup::Absent,
                        SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
                        SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
                    },
                };
                let (Some((kind, mode)), Some(destination)) = (operator.and_then(binary_policy), destination)
                    else { return SemanticLookup::Absent; };
                let Some(SemanticType::Primitive(operand)) = body.ty(destination)
                    .and_then(|ty| ty.substitute_arguments(type_arguments)) else { return SemanticLookup::Unavailable; };
                let Some(request) = ModeHelper::prepared(operand, kind, mode) else { return SemanticLookup::Unavailable; };
                SemanticLookup::Found(request)
            }),
        _ => SemanticLookup::Absent,
    }
}

fn compare_query(
    prepared: &PreparedScalarProject, query: &SemanticQuery,
) -> SemanticLookup<SemanticFact> {
    let prepared = prepared.checked_access_policy().and_then(|policy|
        query.exact_module().and_then(|module| policy.companion_for(module))).unwrap_or(prepared);
    let instantiation = query.execution_root().and_then(|root| instantiated_owner(prepared, root));
    let instantiation = instantiation.as_deref();
    match query {
        SemanticQuery::QualifiedArrayContext { root, producer } => execution(prepared, root, instantiation).bind(|body| {
            let (structure, occurrences) = body.structure();
            if occurrences.get(*producer).is_none() { return SemanticLookup::Unavailable; }
            match super::qualified_array_context(structure, occurrences).get(producer) {
                Some(Some(authored_initializer)) =>
                    SemanticLookup::Found(SemanticFact::QualifiedArrayContext { authored_initializer: *authored_initializer }),
                Some(None) => SemanticLookup::Unavailable,
                None => SemanticLookup::Absent,
            }
        }),
        SemanticQuery::QualifiedArrayFieldValues(root) => execution(prepared, root, instantiation)
            .map(|body| {
                let (structure, occurrences) = body.structure();
                SemanticFact::QualifiedArrayFieldValues(super::qualified_array_context(structure, occurrences).keys().copied().collect())
            }),
        SemanticQuery::QualifiedArrayField { root, value, type_arguments } => execution(prepared, root, instantiation)
            .bind(|body| body.qualified_array_field(prepared, *value, type_arguments).map(SemanticFact::QualifiedArrayField)),
        SemanticQuery::AuthoredIndexedPlace { root, ordinal } => execution(prepared, root, instantiation).bind(|body| {
            let (structure, occurrences) = body.structure();
            if occurrences.get(*ordinal).is_none() { return SemanticLookup::Unavailable; }
            match super::authored_indexed_places(structure, occurrences).get(ordinal) {
                Some(Some(site)) => SemanticLookup::Found(SemanticFact::AuthoredIndexedPlace(*site)),
                Some(None) => SemanticLookup::Unavailable,
                None => SemanticLookup::Absent,
            }
        }),
        SemanticQuery::CheckedAccessSite { root, occurrence, type_arguments } => execution(prepared, root, instantiation)
            .bind(|body| body.checked_access_site(prepared, *occurrence, type_arguments).map(SemanticFact::CheckedAccessSite)),
        SemanticQuery::CheckedAccessExpressionLeaves(root) => execution(prepared, root, instantiation)
            .map(|body| SemanticFact::CheckedAccessExpressionLeaves({
                let structure = body.structure().0;
                let mut sites = super::match_scrutinees(structure).clone();
                sites.extend(super::value_field_indices(structure).keys().copied());
                sites.into_iter().collect()
            })),
        SemanticQuery::EffectiveCheckedAccessPolicy =>
            prepared.checked_access_policy().map_or(SemanticLookup::Absent, |policy|
                SemanticLookup::Found(SemanticFact::EffectiveCheckedAccessPolicy(policy.selected().clone()))),
        SemanticQuery::EffectiveIntegerPolicySource => prepared.check_integer_policies()
            .map_or(SemanticLookup::Absent, |scope|
                SemanticLookup::Found(SemanticFact::EffectiveIntegerPolicySource(scope.source().clone()))),
        SemanticQuery::PackageCallables { project, package } => {
            let modules = prepared.project().modules.iter().filter(|module|
                module.source.project == *project && module.source.package == *package
                    && !prepared.is_runtime_policy_companion(&module.source));
            let functions = modules.flat_map(|module| module.items.iter().filter_map(move |item| {
                let ScalarItem::Function(function) = item else { return None; };
                Some(SemanticBodyId { module: (&module.source).into(), name: function.name.clone() })
            })).collect::<BTreeSet<_>>();
            SemanticLookup::Found(SemanticFact::PackageCallables(functions.into_iter().collect()))
        }
        SemanticQuery::PackageCallableBindings { project, package } => prepared
            .semantic_package_callable_bindings(project, package).map(SemanticFact::PackageCallableBindings),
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
        SemanticQuery::InitializationDispatch { module, item } =>
            prepared.semantic_initialization(module).result.bind(|initialization| {
                initialization.steps().find_map(|step| match step {
                    SemanticInitializationStep::Dispatch { item: position, target, .. } if position == *item =>
                        Some(SemanticFact::InitializationDispatch(target)),
                    _ => None,
                }).map_or(SemanticLookup::Absent, SemanticLookup::Found)
            }),
        SemanticQuery::NamespaceTarget { module, binding } =>
            prepared.semantic_namespace_target(module, binding).map(SemanticFact::NamespaceTarget),
        SemanticQuery::TargetLayout(module) =>
            prepared.semantic_target_layout(module).map(SemanticFact::TargetLayout),
        SemanticQuery::NominalDefinition(id) =>
            prepared.semantic_definition(id).map(SemanticFact::Definition),
        SemanticQuery::NominalLayout(id) =>
            prepared.semantic_layout(id).map(SemanticFact::Layout),
        SemanticQuery::TypeLayout { module, ty } => prepared.semantic_target_layout(module)
            .and_then(|target| normalized_type_layout(prepared, target, ty).map(SemanticFact::TypeLayout)),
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
        SemanticQuery::SelectedIntegerMode { .. } | SemanticQuery::SelectedCompoundIntegerMode { .. } =>
            integer_policy_request(prepared, query).bind(|request| {
                if request.is_shift()
                    && query.exact_module().is_some_and(|module| prepared.is_runtime_policy_module(module))
                {
                    return SemanticLookup::Absent;
                }
                prepared.integer_mode_binding(&request).map_or(SemanticLookup::Unavailable, |binding|
                    SemanticLookup::Found(SemanticFact::SelectedIntegerMode(binding.instance.clone())))
            }),
        SemanticQuery::Invocation { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| body.invocation(*ordinal).map(SemanticFact::Invocation)),
        SemanticQuery::OccurrenceLocation { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| body.location(prepared, root, *ordinal).map(SemanticFact::OccurrenceLocation)
                .map_or(SemanticLookup::Absent, SemanticLookup::Found)),
        SemanticQuery::Projection { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| {
                if let Some(projection) = body.projection(*ordinal) {
                    return SemanticLookup::Found(SemanticFact::Projection(projection));
                }
                if body.ordinary_qualified_value(*ordinal) {
                    return SemanticLookup::Absent;
                }
                match body.structure().1.get(*ordinal).map(|row| row.operation) {
                    Some(SemanticOperation::ProjectField | SemanticOperation::FieldPlace
                         | SemanticOperation::ConstructEnum | SemanticOperation::ReadMember) =>
                        SemanticLookup::Unavailable,
                    _ => SemanticLookup::Absent,
                }
            }),
        SemanticQuery::LiteralField { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| body.literal_field(*ordinal).map(SemanticFact::Projection)
                .map_or(SemanticLookup::Absent, SemanticLookup::Found)),
        SemanticQuery::VariantConstructor { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| body.variant_constructor(*ordinal).map(SemanticFact::Projection)
                .map_or(SemanticLookup::Absent, SemanticLookup::Found)),
        SemanticQuery::MatchPayload { root, block } => execution(prepared, root, instantiation)
            .bind(|body| body.match_payload(*block).map(SemanticFact::MatchPayload)
                .map_or(SemanticLookup::Absent, SemanticLookup::Found)),
        SemanticQuery::AnalysisContainer { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| body.structure().0.analysis_containers.get(&reference::OccurrenceOrdinal(*ordinal)).cloned()
                .map(SemanticFact::AnalysisContainer).map_or(SemanticLookup::Absent, SemanticLookup::Found)),
        SemanticQuery::ValueProjection { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|body| {
                if let Some(projection) = body.value_projection(*ordinal) {
                    return SemanticLookup::Found(SemanticFact::Projection(projection));
                }
                if body.ordinary_qualified_value(*ordinal) { return SemanticLookup::Absent; }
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
        SemanticQuery::LocalClosureBinding { root, block, item } => execution(prepared, root, instantiation)
            .bind(|scope| scope.local_closure_binding(*block, *item)),
        SemanticQuery::AssignmentGroup { root, block, item } => execution(prepared, root, instantiation)
            .bind(|scope| scope.assignment_group(*block, *item).map(SemanticFact::AssignmentGroup)),
        SemanticQuery::ExpressionAssignment { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|scope| scope.structure().0.expression_assignments.get(&reference::OccurrenceOrdinal(*ordinal))
                .cloned().map_or(SemanticLookup::Absent, |row| SemanticLookup::Found(SemanticFact::ExpressionAssignment(row)))),
        SemanticQuery::GeneratorMaterialization { root, ordinal } => execution(prepared, root, instantiation)
            .bind(|scope| {
                let (structure, _) = scope.structure();
                let mut bindings = super::flow::generator_materializations(structure)
                    .filter(|(generator, _, _)| generator == ordinal);
                let Some((_, block, item)) = bindings.next() else { return SemanticLookup::Absent; };
                if bindings.next().is_some() { return SemanticLookup::Unavailable; }
                SemanticLookup::Found(SemanticFact::GeneratorMaterialization { block, item })
            }),
        SemanticQuery::BindingInstall { root, block, item } => execution(prepared, root, instantiation)
            .bind(|scope| scope.binding_install(*block, *item).map(SemanticFact::BindingInstall)),
        SemanticQuery::AllocatorProtocol(id) =>
            prepared.semantic_allocator_protocol(id).map(SemanticFact::AllocatorProtocol),
        SemanticQuery::PublishedOutputs { root, block } => execution(prepared, root, instantiation)
            .bind(|scope| scope.published_outputs(*block).map(SemanticFact::PublishedOutputs)),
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
