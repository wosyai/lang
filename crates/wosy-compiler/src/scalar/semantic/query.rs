use super::*;

/// A named lookup, also an address for an absent result. A lookup records the
/// actual scope read, rather than only naming a declaration when it succeeds.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticQuery {
    ModuleMember { module: SemanticModuleId, name: String },
    OrdinaryBody(SemanticBodyId),
    ModuleInitialization(SemanticModuleId),
    CallableTemplates(SemanticBodyId),
    /// Project-scope enumeration; no source location or Check result.
    BuildInventory,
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
    LiteralField { root: SemanticExecutionAddress, ordinal: usize },
    Storage { root: SemanticExecutionAddress, ordinal: usize },
    Operands { root: SemanticExecutionAddress, parent: SemanticNode },
    Flow(SemanticExecutionAddress),
    Capture { root: SemanticExecutionAddress, slot: usize },
    /// Actual prepared projections, not a new traversal of the assignment.
    AssignmentGroup { root: SemanticExecutionAddress, block: usize, item: usize },
    ExpressionAssignment { root: SemanticExecutionAddress, ordinal: usize },
    BindingInstall { root: SemanticExecutionAddress, block: usize, item: usize },
    PublishedOutputs { root: SemanticExecutionAddress, block: usize },
    AllocatorProtocol(SemanticNominalId),
    TransferPolicy { root: SemanticExecutionAddress, ordinal: usize },
    ClosureSites(SemanticExecutionAddress),
    ClosureCaptures(SemanticExecutionAddress),
    ValueProjection { root: SemanticExecutionAddress, ordinal: usize },
    ExecutionSignature(SemanticExecutionAddress),
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticLexicalRoot {
    Callable(SemanticTemplateId),
    ModuleInitialization(SemanticModuleId),
}

/// A selector for a live executable scope. Its relative positions are not
/// part of the persistent identity of occurrences within that scope.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum SemanticExecutionAddress {
    Callable(SemanticTemplateId),
    ModuleInitialization(SemanticModuleId),
    Closure { root: SemanticLexicalRoot, path: Vec<SemanticClosureSite> },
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
    BuildInventory(SemanticBuildInventory),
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
    AssignmentGroup(SemanticAssignment),
    ExpressionAssignment(SemanticExpressionAssignment),
    BindingInstall(SemanticBindingInstall),
    PublishedOutputs(Vec<SemanticPublishedOutput>),
    AllocatorProtocol(SemanticAllocatorProtocol),
    TransferPolicy(CopyPolicy),
    ClosureSites(Vec<SemanticClosureSite>),
    ClosureCaptures(Vec<SemanticCaptureFact>),
    ExecutionSignature(SemanticInvocationSignature),
}

/// A Build root enumeration read. Changes of order or identity are
/// observable even when every previously consulted callable still exists.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticBuildInventory {
    pub initialization_order: Vec<SemanticModuleId>,
    pub callables: Vec<SemanticBodyId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SemanticPublishedOutput {
    pub position: usize,
    pub producer: SemanticNode,
    pub projection: usize,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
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

    /// Render provenance against this Prepare only; never keep byte spans
    /// in a memoized semantic answer or use them to select an occurrence.
    pub(in crate::scalar) fn current_source_span(
        &self, root: &SemanticExecutionAddress, node: SemanticNode,
    ) -> SemanticLookup<SourceSpan> {
        use SemanticExecutionAddress as Address;
        use SemanticLexicalRoot as Owner;
        let module = match root {
            Address::Callable(template) | Address::Closure { root: Owner::Callable(template), .. } =>
                &template.function.module,
            Address::ModuleInitialization(module)
            | Address::Closure { root: Owner::ModuleInitialization(module), .. } => module,
        };
        self.prepared.semantic_source(module).bind(|source| {
            execution(self.prepared, root).bind(|scope| {
                let (structure, occurrences) = scope.structure();
                let span = match node {
                    SemanticNode::Block(index) => structure.blocks.get(index).map(|row| row.span),
                    SemanticNode::Expression(index) => occurrences.get(index)
                        .filter(|row| row.role == reference::OccurrenceRole::Expression).map(|row| row.span),
                    SemanticNode::Place(index) => occurrences.get(index)
                        .filter(|row| row.role == reference::OccurrenceRole::Place).map(|row| row.span),
                };
                span.map_or(SemanticLookup::Absent, |span|
                    SemanticLookup::Found(SourceSpan::new(source.clone(), span)))
            })
        })
    }

    /// Source labels are rendered from this live Prepare, not stored in
    /// a portable fact. An assignment's statement range is not the block
    /// range or an arbitrarily selected RHS occurrence.
    pub(in crate::scalar) fn current_flow_source_span(
        &self, root: &SemanticExecutionAddress, point: SemanticFlowPoint,
    ) -> SemanticLookup<SourceSpan> {
        use SemanticAssignmentSite as Site;
        use SemanticFlowPoint as Point;
        match point {
            Point::Enter(node) | Point::Execute(node) | Point::Leave(node) =>
                self.current_source_span(root, node),
            Point::PreviousValues(Site::Expression { occurrence })
            | Point::SelectInvocation { occurrence }
            | Point::MaterializeGenerator { occurrence }
            | Point::Iterate { generator: occurrence } =>
                self.current_source_span(root, SemanticNode::Expression(occurrence)),
            Point::PreviousValues(Site::Block { block, item })
            | Point::Item { block, item } | Point::Install { block, item } => {
                self.current_source_span(root, SemanticNode::Block(block)).bind(|container| {
                    execution(self.prepared, root).bind(|scope| {
                        scope.assignment_group_row(block, item).map_or(SemanticLookup::Absent,
                            |assignment| SemanticLookup::Found(SourceSpan::new(container.source, assignment.span)))
                    })
                })
            }
            // Other structural points lack a unique authored source label.
            // Keep the obligation even when it cannot label source.
            _ => SemanticLookup::Absent,
        }
    }

    pub fn read(&mut self, query: SemanticQuery) -> SemanticLookup<SemanticFact> {
        // This session owns one immutable Prepare snapshot. Never lower the
        // same graph/operation twice merely because independent local clients
        // need its receipt. The first invocation lookup records its candidate
        // dependency below before a repeat can reuse the answer.
        if let Some(previous) = self.receipts.rows.get(&query) {
            return previous.clone();
        }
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
}

fn execution<'a>(
    prepared: &'a PreparedScalarProject, subject: &SemanticExecutionAddress,
) -> SemanticLookup<Execution<'a>> {
    use SemanticExecutionAddress as Address;
    match subject {
        Address::Callable(template) => template_body(prepared, template).map(Execution::Body),
        Address::ModuleInitialization(module) => prepared.semantic_initialization(module).result.map(Execution::Initialization),
        Address::Closure { root, path } => {
            let Some((first, rest)) = path.split_first() else { return SemanticLookup::Absent; };
            let mut result = match root {
                SemanticLexicalRoot::Callable(template) => template_body(prepared, template)
                    .bind(|body| body.closure(*first)),
                SemanticLexicalRoot::ModuleInitialization(module) => prepared.semantic_initialization(module)
                    .result.bind(|body| body.closure(*first)),
            };
            for site in rest {
                result = result.bind(|closure| closure.closure(*site));
            }
            result.map(Execution::Closure)
        }
    }
}

impl<'a> Execution<'a> {
    fn signature(&self) -> SemanticLookup<SemanticInvocationSignature> {
        let (symbols, project, boundary) = match self {
            Self::Body(body) => (body.symbols, body.project, &body.prepared.boundary),
            Self::Closure(closure) => (closure.symbols, closure.project, &closure.body.boundary),
            Self::Initialization(_) => return SemanticLookup::Found(SemanticInvocationSignature {
                inputs: Vec::new(), outputs: Vec::new(),
            }),
        };
        let normalize = |ty: &ScalarType| symbols.resolve_bound_type(project, ty, &boundary.generics);
        let inputs = boundary.parameters.iter().map(|slot| normalize(&slot.ty)).collect::<Option<Vec<_>>>();
        let outputs = boundary.results.iter().map(|slot| normalize(&slot.ty)).collect::<Option<Vec<_>>>();
        match (inputs, outputs) {
            (Some(inputs), Some(outputs)) => SemanticLookup::Found(SemanticInvocationSignature { inputs, outputs }),
            _ => SemanticLookup::Unavailable,
        }
    }

    fn structure(&self) -> (&reference::OccurrenceStructure, &[reference::OccurrenceMetadata]) {
        match self {
            Self::Body(body) => (&body.prepared.structure, &body.prepared.occurrences),
            Self::Initialization(init) => (&init.topology.structure, &init.topology.occurrences),
            Self::Closure(closure) => (&closure.body.structure, &closure.body.occurrences),
        }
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
        // Prepare emits rows in authored item order, with sparse positions
        // for top-level statements. Searching the index avoids a repeated
        // full block scan as each installed binding issues a receipt.
        let Ok(index) = region.items.binary_search_by_key(&item, |row| row.position) else {
            return SemanticLookup::Absent;
        };
        let row = &region.items[index];
        let control::BlockItemKind::Binding(binding) = &row.kind else { return SemanticLookup::Absent; };
        let (symbols, project, binders): (_, _, &[ScalarGenericParameter]) = match self {
            Self::Body(body) => (body.symbols, body.project, &body.prepared.boundary.generics),
            Self::Closure(body) => (body.symbols, body.project, &body.body.boundary.generics),
            Self::Initialization(init) => (init.symbols, init.project, &[]),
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

    fn assignment_group_row(&self, block: usize, item: usize) -> Option<&control::AssignmentGroup> {
        let key = (reference::BlockOrdinal(block), item);
        match self {
            Self::Body(body) => body.prepared.assignments.get(&key),
            Self::Initialization(init) => init.topology.assignments.get(&key),
            Self::Closure(closure) => closure.body.assignments.get(&key),
        }
    }

    fn assignment_group(&self, block: usize, item: usize) -> SemanticLookup<SemanticAssignment> {
        self.assignment_group_row(block, item)
            .map(SemanticAssignment::from_group).map_or(SemanticLookup::Absent, SemanticLookup::Found)
    }

    fn invocation(&self, ordinal: usize) -> SemanticLookup<SemanticInvocation> {
        match self {
            Self::Body(body) => body.invocation(ordinal),
            Self::Initialization(init) => init.invocation(ordinal),
            Self::Closure(closure) => invocation::callable(closure.body, closure.symbols, closure.project, ordinal),
        }
    }

    fn projection(&self, ordinal: usize) -> Option<SemanticProjection> {
        match self {
            Self::Body(body) => body.projection(ordinal),
            Self::Initialization(init) => init.projection(ordinal),
            Self::Closure(closure) => projection::callable(closure.body, closure.symbols, closure.project, ordinal),
        }
    }

    fn literal_field(&self, ordinal: usize) -> Option<SemanticProjection> {
        let id = self.structure().0.literal_fields.get(&reference::OccurrenceOrdinal(ordinal))?;
        match self {
            Self::Body(body) => projection::field(body.symbols, body.project, id),
            Self::Initialization(init) => projection::field(init.symbols, init.project, id),
            Self::Closure(closure) => projection::field(closure.symbols, closure.project, id),
        }
    }

    fn value_projection(&self, ordinal: usize) -> Option<SemanticProjection> {
        match self {
            Self::Body(body) => projection::callable_value(body.prepared, body.symbols, body.project, ordinal),
            Self::Initialization(init) => projection::initialization_value(init, ordinal),
            Self::Closure(closure) =>
                projection::callable_value(closure.body, closure.symbols, closure.project, ordinal),
        }
    }

    fn storage(&self, ordinal: reference::OccurrenceOrdinal) -> Option<SemanticStorage<'a>> {
        match self {
            Self::Body(body) => storage::callable(body.prepared, body.symbols, ordinal),
            Self::Initialization(init) => storage::initialization(init, ordinal),
            Self::Closure(closure) => storage::callable(closure.body, closure.symbols, ordinal),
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
        }
    }

    fn closure_sites(&self) -> Vec<SemanticClosureSite> {
        let (structure, occurrences) = self.structure();
        let mut result = structure.blocks.iter().enumerate().flat_map(|(block, region)| {
            region.items.iter().filter_map(move |row|
                matches!(row.kind, control::BlockItemKind::ClosureConstruction { .. })
                    .then_some(SemanticClosureSite::LocalFunction { block, item: row.position }))
        }).collect::<Vec<_>>();
        result.extend(occurrences.iter().enumerate().filter_map(|(occurrence, row)|
            (row.operation == SemanticOperation::ConstructCallable).then_some(SemanticClosureSite::Literal { occurrence })));
        result
    }

    fn transfer_policy(&self, ordinal: usize) -> SemanticLookup<CopyPolicy> {
        let (structure, rows) = self.structure();
        let Some(row) = rows.get(ordinal) else { return SemanticLookup::Absent; };
        let (_, ty) = checked_occurrence_type(structure, row.role, reference::OccurrenceOrdinal(ordinal));
        let Some(ty) = ty else { return SemanticLookup::Unavailable; };
        let (symbols, project, binders): (_, _, &[ScalarGenericParameter]) = match self {
            Self::Body(body) => (body.symbols, body.project, &body.prepared.boundary.generics),
            Self::Initialization(init) => (init.symbols, init.project, &[]),
            Self::Closure(closure) => (closure.symbols, closure.project, &closure.body.boundary.generics),
        };
        let generics = binders.iter().map(|parameter| parameter.name.clone()).collect();
        let result = copy_policy_with(ty, &generics,
            &mut |id| {
                let module = symbols.module(project, &SemanticModuleId::from(&id.source));
                match module {
                    SemanticLookup::Found(module) if module.source == id.source =>
                        module.structs.iter().find(|row| row.id == *id).map(|row| row.copy_policy),
                    _ => None,
                }
            },
            &mut |id| {
                let module = symbols.module(project, &SemanticModuleId::from(&id.source));
                match module {
                    SemanticLookup::Found(module) if module.source == id.source =>
                        module.enums.iter().find(|row| row.id == *id).map(|row| row.copy_policy),
                    _ => None,
                }
            });
        match result {
            Ok(policy) => SemanticLookup::Found(policy),
            Err(_) => SemanticLookup::Unavailable,
        }
    }

    fn flow(&self) -> SemanticFlow {
        match self {
            Self::Body(body) => body.flow(),
            Self::Initialization(init) => init.flow(),
            Self::Closure(closure) => closure.flow(),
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

fn capture_facts(
    prepared: &PreparedScalarProject, root: &SemanticExecutionAddress, single: Option<usize>,
) -> SemanticLookup<Vec<SemanticCaptureFact>> {
    let SemanticExecutionAddress::Closure { root: outer, path } = root else {
        return SemanticLookup::Absent;
    };
    let first = match outer {
        SemanticLexicalRoot::Callable(template) => SemanticExecutionAddress::Callable(template.clone()),
        SemanticLexicalRoot::ModuleInitialization(module) => SemanticExecutionAddress::ModuleInitialization(module.clone()),
    };
    let mut value = execution(prepared, &first);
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
        }.map(Execution::Closure);
        owners.push(owner);
    }
    let closure = match value {
        SemanticLookup::Found(Execution::Closure(closure)) => closure,
        SemanticLookup::Found(_) | SemanticLookup::Absent => return SemanticLookup::Absent,
        SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
        SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
    };
    let available = closure.body.semantic_captures();
    let source = match single {
        Some(slot) => match available.get(slot) {
            Some(row) => std::slice::from_ref(row),
            None => return SemanticLookup::Absent,
        },
        None => available,
    };
    let resolve = |capture: &reference::PreparedCaptureCell| {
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
    };
    let mut facts = Vec::with_capacity(source.len());
    for capture in source {
        match resolve(capture) {
            SemanticLookup::Found(fact) => facts.push(fact),
            SemanticLookup::Absent => return SemanticLookup::Absent,
            SemanticLookup::AmbiguousModule => return SemanticLookup::AmbiguousModule,
            SemanticLookup::Unavailable => return SemanticLookup::Unavailable,
        }
    }
    SemanticLookup::Found(facts)
}

fn capture_fact(
    prepared: &PreparedScalarProject, root: &SemanticExecutionAddress, slot: usize,
) -> SemanticLookup<SemanticCaptureFact> {
    capture_facts(prepared, root, Some(slot)).bind(|mut rows|
        rows.pop().map_or(SemanticLookup::Absent, SemanticLookup::Found))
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
        SemanticQuery::BuildInventory => {
            let project = prepared.project();
            let callables = project.modules.iter().flat_map(|module| module.items.iter().filter_map(|item| {
                let ScalarItem::Function(declaration) = item else { return None; };
                Some(SemanticBodyId { module: (&module.source).into(), name: declaration.name.clone() })
            })).collect::<std::collections::BTreeSet<_>>().into_iter().collect();
            SemanticLookup::Found(SemanticFact::BuildInventory(SemanticBuildInventory {
                initialization_order: project.initialization_order.iter().map(SemanticModuleId::from).collect(),
                callables,
            }))
        }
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
        SemanticQuery::Operation { root, ordinal } => execution(prepared, root)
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
        SemanticQuery::Invocation { root, ordinal } => execution(prepared, root)
            .bind(|body| body.invocation(*ordinal).map(SemanticFact::Invocation)),
        SemanticQuery::Projection { root, ordinal } => execution(prepared, root)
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
        SemanticQuery::LiteralField { root, ordinal } => execution(prepared, root)
            .bind(|body| body.literal_field(*ordinal).map(SemanticFact::Projection)
                .map_or(SemanticLookup::Absent, SemanticLookup::Found)),
        SemanticQuery::ValueProjection { root, ordinal } => execution(prepared, root)
            .bind(|body| body.value_projection(*ordinal).map(SemanticFact::Projection)
                .map_or(SemanticLookup::Absent, SemanticLookup::Found)),
        SemanticQuery::Storage { root, ordinal } => execution(prepared, root)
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
        SemanticQuery::Operands { root, parent } => execution(prepared, root)
            .bind(|body| body.operands(*parent)
                .map_or(SemanticLookup::Absent, |operands| SemanticLookup::Found(SemanticFact::Operands(operands)))),
        SemanticQuery::Flow(root) => execution(prepared, root)
            .map(|body| SemanticFact::Flow(body.flow())),
        SemanticQuery::ExecutionSignature(root) => execution(prepared, root)
            .bind(|body| body.signature().map(SemanticFact::ExecutionSignature)),
        SemanticQuery::Capture { root, slot } =>
            capture_fact(prepared, root, *slot).map(SemanticFact::Capture),
        SemanticQuery::AssignmentGroup { root, block, item } => execution(prepared, root)
            .bind(|scope| scope.assignment_group(*block, *item).map(SemanticFact::AssignmentGroup)),
        SemanticQuery::ExpressionAssignment { root, ordinal } => execution(prepared, root)
            .bind(|scope| scope.structure().0.expression_assignments.get(&reference::OccurrenceOrdinal(*ordinal))
                .cloned().map_or(SemanticLookup::Absent, |row| SemanticLookup::Found(SemanticFact::ExpressionAssignment(row)))),
        SemanticQuery::BindingInstall { root, block, item } => execution(prepared, root)
            .bind(|scope| scope.binding_install(*block, *item).map(SemanticFact::BindingInstall)),
        SemanticQuery::PublishedOutputs { root, block } => execution(prepared, root)
            .bind(|scope| scope.published_outputs(*block).map(SemanticFact::PublishedOutputs)),
        SemanticQuery::AllocatorProtocol(id) =>
            prepared.semantic_allocator_protocol(id).map(SemanticFact::AllocatorProtocol),
        SemanticQuery::TransferPolicy { root, ordinal } => execution(prepared, root)
            .bind(|scope| scope.transfer_policy(*ordinal).map(SemanticFact::TransferPolicy)),
        SemanticQuery::ClosureSites(root) => execution(prepared, root)
            .map(|scope| SemanticFact::ClosureSites(scope.closure_sites())),
        SemanticQuery::ClosureCaptures(root) => capture_facts(prepared, root, None)
            .map(SemanticFact::ClosureCaptures),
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
